"""Generate the finite knowls from the equation and check the typed Lean results."""

import json
import tempfile
from dataclasses import dataclass, field
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import Annotated, Any

import typer

from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.discriminant import (
    Discriminant,
    MinimalityInconclusive,
    prime_factors,
)
from verified_lmfdb.produce.ec_witness import (
    GENERATED_EVIDENCE,
    atomic_write,
    build_input,
    invalid_constant,
    invoke,
    unique_object,
)
from verified_lmfdb.produce.equation import Equation, primes, valuation
from verified_lmfdb.produce.knowl import PROOF_ATTACHMENTS, Status, compare_reference
from verified_lmfdb.produce.pari import CYPARI_VERSION, PARI_VERSION, session
from verified_lmfdb.produce.tate import tame_tamagawa, wild_data
from verified_lmfdb.produce.torsion import point_order, torsion_bound

MINIMAL = "ec.q.minimal_weierstrass_equation"
TRANSCRIPTS = "local_data"
BAD = "ec.bad_reduction"
CONDUCTOR = "ec.q.conductor"
BOUND = "torsion_bound"
POINTS = "ec.mw_generators"
AP = "aplist"
AN = "anlist"
LOCAL_PREFIX = "ec_localdata."
LOCAL_KNOWLS = {
    "prime": LOCAL_PREFIX + "prime",
    "discriminant_valuation": "ec.discriminant_valuation",
    "j_denominator_valuation": "ec.j_invariant_denominator_valuation",
    "reduction_type": "ec.q.reduction_type",
    "kodaira_symbol": "ec.q.kodaira_symbol",
    "conductor_valuation": "ec.conductor_valuation",
    "root_number": "ec.local_root_number",
    "tamagawa_number": "ec.q.tamagawa_numbers",
}


@dataclass(frozen=True)
class Proposal:
    """One independent acceptance check against a typed certificate projection."""

    knowl: str
    check: str
    fields: dict[str, Any] = field(default_factory=dict)
    rows: dict[int, dict[str, Any]] = field(default_factory=dict)
    requires: tuple[str, ...] = ()
    oracle: str | None = None

    def record(self, status: Status, reason: str) -> dict[str, Any]:
        provenance = {"kind": "computed"}
        if self.oracle:
            provenance = {
                "kind": "oracle",
                "function": self.oracle,
                "cypari2": CYPARI_VERSION,
                "pari": PARI_VERSION,
            }
        return {"status": status, "reason": reason, "provenance": provenance}


@dataclass
class CurveRun:
    """A curve, its isolated candidates, and their check results."""

    ainvs: list[int]
    proposals: list[Proposal] = field(default_factory=list)
    results: dict[str, dict[str, Any]] = field(default_factory=dict)
    omitted_primes: dict[str, list[int]] = field(default_factory=dict)

    def omit(
        self, knowl: str, reason: str, status: Status = Status.NOT_ATTEMPTED
    ) -> None:
        self.results[knowl] = {"status": status, "reason": reason}

    def propose(self, knowl: str, slot: str, **kwargs: Any) -> None:
        self.proposals.append(Proposal(knowl, f"c.{slot}.isSome", **kwargs))

    def local(
        self, column: str, slot: str, rows: dict[int, dict[str, Any]], **kwargs: Any
    ) -> None:
        knowl = LOCAL_KNOWLS[column]
        if not rows:
            self.omit(knowl, "no_rows_in_supported_checker_scope")
            return
        check = f"(c.{slot}.map (fun fact => fact.rows.length)) == some {len(rows)}"
        self.proposals.append(Proposal(knowl, check, rows=rows, **kwargs))


def torsion_candidates(run: CurveRun, e: Equation, pari: Any, curve: Any) -> None:
    """Use independent point coordinates and verify order evidence and exhaustion."""
    bound = torsion_bound(e)
    if bound is None:
        run.omit(BOUND, "no_good_reduction_pair", Status.GENERATION_FAILED)
    else:
        run.propose(BOUND, "torsionDivisor", fields={"torsion_bound": bound})
    n_raw, factors_raw, points_raw = pari.elltors(curve)
    order = int(n_raw)
    factors = sorted(map(int, factors_raw))
    points = []
    for px, py in reversed(list(points_raw)):
        x, y = Fraction(str(px)), Fraction(str(py))
        # A weighted denominator may be any common multiple of both denominators.
        z = lcm(x.denominator, y.denominator)
        points.append([int(x * z * z), int(y * z * z * z), z])
    orders = [point_order(e, point, 16) for point in points]
    if None in orders:
        run.omit(POINTS, "point_order_search_inconclusive", Status.GENERATION_FAILED)
    else:
        run.proposals.append(
            Proposal(
                POINTS,
                "c.mwGenerators.any (fun fact => fact.torsion.any (·.orders.isSome))",
                fields={
                    "torsion_generators": points,
                    "torsion_generator_orders": orders,
                },
                oracle="elltors",
            )
        )
    if bound is None or bound["bound"] != order:
        for knowl in ("ec.torsion_order", "ec.torsion_subgroup", "torsion_primes"):
            run.omit(knowl, "good_reduction_bound_does_not_match_proposed_order")
        return
    run.propose(
        "ec.torsion_order",
        "torsionOrder",
        fields={
            "torsion": order,
            **({"torsion_structure": factors} if len(factors) == 2 else {}),
        },
        requires=(BOUND, POINTS),
        oracle="elltors",
    )
    run.propose(
        "ec.torsion_subgroup",
        "torsionSubgroup",
        fields={"torsion_structure": factors},
        requires=("ec.torsion_order",),
        oracle="elltors",
    )
    run.propose(
        "torsion_primes",
        "torsionPrimes",
        fields={"torsion_primes": sorted(set(prime_factors(order)))},
        requires=("ec.torsion_order",),
        oracle="elltors",
    )
    if order == 1:
        run.propose(
            "intrinsic_torsion",
            "intrinsicTorsion",
            fields={"intrinsic_torsion": 1},
            requires=("ec.torsion_order",),
        )
    else:
        run.omit("ec.intrinsic_torsion", "checker_requires_trivial_rational_torsion")


def reduction_candidates(
    run: CurveRun, e: Equation, bad: list[int], pari: Any, curve: Any
) -> None:
    """Propose local values from the equation and PARI, with separate row checks."""
    basic = {
        "prime": ("localPrimes", {}),
        "discriminant_valuation": ("discriminantValuation", {}),
        "j_denominator_valuation": ("jInvariantDenominatorValuation", {}),
        "reduction_type": ("reductionType", {}),
        "kodaira_symbol": ("kodairaSymbols", {}),
        "conductor_valuation": ("conductorValuation", {}),
        "root_number": ("localRootNumbers", {}),
        "tamagawa_number": ("tamagawaNumbers", {}),
    }
    if any(candidate.knowl == TRANSCRIPTS for candidate in run.proposals):
        run.propose(
            CONDUCTOR,
            "conductor",
            fields={"conductor": int(pari.ellglobalred(curve)[0])},
            requires=(MINIMAL, TRANSCRIPTS),
            oracle="ellglobalred",
        )
        run.propose(
            "ec.root_number",
            "rootNumber",
            fields={"global_root_number": int(pari.ellrootno(curve))},
            requires=(MINIMAL, TRANSCRIPTS),
            oracle="ellrootno",
        )
    else:
        run.omit(CONDUCTOR, "missing_wild_transcripts")
        run.omit("ec.root_number", "missing_wild_transcripts")
    partial: dict[str, list[int]] = {"kodaira_symbol": [], "tamagawa_number": []}
    for p in bad:
        v = valuation(e.discriminant, p)
        exponent, kodaira, _, tamagawa = pari.elllocalred(curve, p)
        values = {
            "prime": p,
            "discriminant_valuation": v,
            "j_denominator_valuation": max(0, v - 3 * valuation(e.c4, p))
            if e.c4
            else 0,
            "reduction_type": 0 if e.c4 % p == 0 else e.ap(p),
            "conductor_valuation": int(exponent),
            "root_number": int(pari.ellrootno(curve, p)),
        }
        if e.c4 % p:
            values["kodaira_symbol"] = int(kodaira)
        else:
            partial["kodaira_symbol"].append(p)
        shift = tame_tamagawa(e, p)
        if (e.c4 % p and v in (1, 2)) or shift is not None:
            values["tamagawa_number"] = int(tamagawa)
        else:
            partial["tamagawa_number"].append(p)
        for column, value in values.items():
            row = {"prime": p, column: value}
            if column == "tamagawa_number" and shift is not None:
                key, evidence = shift
                row[key] = evidence
            basic[column][1][p] = row
    for column, (slot, rows) in basic.items():
        prereqs = (MINIMAL,)
        oracle = None
        if column == "conductor_valuation":
            prereqs += (CONDUCTOR,)
            oracle = "elllocalred"
        elif column == "root_number":
            prereqs += (TRANSCRIPTS,)
            oracle = "ellrootno"
        elif column in ("kodaira_symbol", "tamagawa_number"):
            oracle = "elllocalred"
            if column == "tamagawa_number":
                prereqs = ()
        run.local(column, slot, rows, requires=prereqs, oracle=oracle)
    for column, omitted in partial.items():
        if omitted:
            run.omitted_primes[LOCAL_KNOWLS[column]] = omitted
    if all(e.c4 % p and valuation(e.discriminant, p) == 1 for p in bad):
        run.propose(
            "ec.tamagawa_number",
            "tamagawaProduct",
            fields={"tamagawa_product": 1},
            requires=(MINIMAL,),
        )
    else:
        run.omit("ec.tamagawa_number", "non_I1_bad_reduction_requires_a_proved_product")


def propose(ainvs: list[int], ap_count: int, an_count: int, pari: Any) -> CurveRun:
    """Build finite proposals without access to the supplied reference row."""
    e = Equation(*ainvs)
    if e.discriminant == 0:
        raise ValueError("singular_input")
    run = CurveRun(ainvs)
    curve = pari.ellinit(ainvs.copy())
    j = Fraction(e.c4**3, e.discriminant)
    run.propose(
        "ec.j_invariant", "jInvariant", fields={"jinv": [j.numerator, j.denominator]}
    )
    local = wild_data(e)
    if local is not None:
        run.propose(TRANSCRIPTS, "localTranscripts", fields={"local_data": local})
    else:
        run.omit(TRANSCRIPTS, "wild_tate_search_inconclusive", Status.GENERATION_FAILED)

    indices = primes(10_000)[:ap_count]
    ap = [[p, e.ap(p)] for p in indices if e.minimality_candidate(p)]
    omitted_ap = [p for p in indices if not e.minimality_candidate(p)]
    if omitted_ap:
        run.omitted_primes[AP] = omitted_ap
    if ap:
        run.propose(AP, "primeCoefficients", fields={"ap": ap})
    else:
        run.omit(AP, "no_prime_indices_with_supported_local_minimality")

    try:
        disc = Discriminant.propose(ainvs.copy())
    except MinimalityInconclusive as error:
        run.omit(MINIMAL, str(error))
        run.propose(
            "ec.discriminant",
            # A nonminimal equation can still have its own discriminant sign checked.
            "discriminant",
            fields={"signD": 1 if e.discriminant > 0 else -1},
        )
        for knowl in (
            BAD,
            "ec.semistable",
            "squarefree_disc",
            "potential_good_reduction",
            AN,
            CONDUCTOR,
            "ec.root_number",
        ):
            run.omit(knowl, "missing_global_minimality")
        run.omit("ec.tamagawa_number", "missing_global_minimality")
        for knowl in LOCAL_KNOWLS.values():
            run.omit(knowl, "missing_global_minimality")
    else:
        run.propose(
            MINIMAL, "minimalityTranscript", fields={"minimality": disc.factors}
        )
        run.proposals.append(
            Proposal(
                "ec.discriminant",
                "(c.discriminant.bind (·.absolute)).isSome && (c.discriminant.bind (·.sign)).isSome",
                fields={
                    key: value
                    for key, value in disc.witness().items()
                    if key != "minimality"
                },
                requires=(MINIMAL,),
            )
        )
        bad = sorted(set(disc.factors))
        run.proposals.append(
            Proposal(
                BAD,
                "(c.badReduction.bind (·.primes)).isSome && (c.badReduction.bind (·.count)).isSome",
                fields={"bad_primes": bad, "num_bad_primes": len(bad)},
                requires=(MINIMAL,),
            )
        )
        run.propose(
            "ec.semistable",
            "semistable",
            fields={"semistable": all(e.c4 % p != 0 for p in bad)},
            requires=(MINIMAL,),
        )
        run.propose(
            "squarefree_disc",
            "squarefreeDiscriminant",
            fields={"squarefree_disc": len(bad) == len(disc.factors)},
            requires=(MINIMAL,),
        )
        run.propose(
            "potential_good_reduction",
            "potentialGoodReduction",
            fields={"potential_good_reduction": j.denominator == 1},
            requires=(MINIMAL,),
        )
        run.propose(
            AN,
            "dirichletCoefficients",
            fields={"anlist": e.an(an_count + 1)},
            requires=(MINIMAL,),
        )
        reduction_candidates(run, e, bad, pari, curve)
    torsion_candidates(run, e, pari, curve)
    for knowl, attachment in PROOF_ATTACHMENTS.items():
        run.omit(knowl, f"needs_lean_proof_attachment: {attachment}")
    return run


def payload(ainvs: list[int], proposals: list[Proposal]) -> dict[str, Any]:
    """Combine accepted fields, joining independent local fields by prime."""
    result: dict[str, Any] = {}
    rows: dict[int, dict[str, Any]] = {}
    for proposal in proposals:
        result.update(
            (key, value) for key, value in proposal.fields.items() if key != "ainvs"
        )
        for p, row in proposal.rows.items():
            rows.setdefault(p, {}).update(row)
    if rows:
        result["local_invariants"] = [rows[p] for p in sorted(rows)]
    return {"ainvs": ainvs, **result}


def verify(candidates: list[tuple[list[int], list[Proposal]]]) -> None:
    """Require every listed typed projection with one Lean invocation."""
    with tempfile.TemporaryDirectory(prefix="produce-class-one-") as directory:
        work = Path(directory)
        commands = [
            "import VerifiedLmfdb.Tactic.CertifyEC",
            "set_option Elab.async false",
        ]
        for index, (ainvs, proposals) in enumerate(candidates):
            name = f"ClassOne{index}"
            filename = f"curve-{index}.json"
            (work / filename).write_text(
                json.dumps(payload(ainvs, proposals)), encoding="utf-8"
            )
            commands.append(f'certify_ec {name} from_json "{filename}"')
            commands.extend(
                f"example : (let c := {name}.certificate; {proposal.check}) = true := rfl"
                for proposal in proposals
            )
        check = work / "Check.lean"
        check.write_text("\n".join(commands) + "\n", encoding="utf-8")
        invoke([str(check)])


def reconcile(runs: list[CurveRun]) -> list[list[Proposal]]:
    """Check the whole batch first, then isolate rejected knowls if necessary."""
    try:
        verify([(run.ainvs, run.proposals) for run in runs])
    except ValueError:
        return [reconcile_curve(run) for run in runs]
    return [run.proposals for run in runs]


def reconcile_curve(run: CurveRun) -> list[Proposal]:
    """Keep an independent verified partial certificate when a proposal is rejected."""
    try:
        verify([(run.ainvs, run.proposals)])
    except ValueError:
        pass
    else:
        return run.proposals
    accepted: list[Proposal] = []
    accepted_kn = set()
    for proposal in run.proposals:
        if not accepted_kn.issuperset(proposal.requires):
            run.omit(proposal.knowl, "required_proposal_did_not_verify")
            continue
        try:
            verify([(run.ainvs, [*accepted, proposal])])
        except ValueError as error:
            run.results[proposal.knowl] = proposal.record(
                Status.REJECTED_BY_CHECKER, str(error)
            )
        else:
            accepted.append(proposal)
            accepted_kn.add(proposal.knowl)
    return accepted


def compare(witness: dict[str, Any], reference: dict[str, Any]) -> dict[str, Any]:
    """Compare verified scalar, sequence and local values after the kernel check."""
    compared: dict[str, Any] = {}
    for name in witness.keys() & reference.keys() - {
        "ainvs",
        "torsion_generators",
        "local_invariants",
    }:
        if name == "jinv":
            compared[name] = compare_reference(reference[name], witness[name])
        elif name == AN and isinstance(reference[name], list):
            pairs = list(zip(reference[name], witness[name], strict=False))
            compared[name] = {
                "status": "match"
                if all(str(a) == str(b) for a, b in pairs)
                else "mismatch",
                "compared": len(pairs),
            }
        else:
            observed = reference[name]
            candidate = witness[name]
            if type(candidate) is int and isinstance(observed, str):
                try:
                    observed = int(observed)
                except ValueError:
                    pass
            compared[name] = {
                "status": "match" if observed == candidate else "mismatch",
                "claimed": reference[name],
                "verified": candidate,
            }
    if "aplist" in reference and "ap" in witness:
        expected = dict(zip(primes(10_000), reference["aplist"], strict=False))
        pairs = [(p, expected[p], a) for p, a in witness["ap"] if p in expected]
        if pairs:
            compared[AP] = {
                "status": "match"
                if all(str(a) == str(b) for _, a, b in pairs)
                else "mismatch",
                "compared": len(pairs),
            }
    native_rows = {row["prime"]: row for row in reference.get("local_invariants", [])}
    for row in witness.get("local_invariants", []):
        p = row["prime"]
        native = native_rows.get(p, {})
        for key in (native.keys() & row.keys()) - {"prime"}:
            compared[f"{LOCAL_PREFIX}{p}.{key}"] = {
                "status": "match" if str(native[key]) == str(row[key]) else "mismatch",
                "claimed": native[key],
                "verified": row[key],
            }
    return compared


def summarize(reports: list[dict[str, Any]]) -> dict[str, Any]:
    """Count every status, with rejection rate over actual checker attempts."""
    summary: dict[str, Any] = {}
    for report in reports:
        for knowl, result in report["knowls"].items():
            counts = summary.setdefault(knowl, {status.value: 0 for status in Status})
            counts[result["status"]] += 1
    for counts in summary.values():
        attempted = counts[Status.VERIFIED] + counts[Status.REJECTED_BY_CHECKER]
        counts["checker_attempts"] = attempted
        counts["checker_rejection_rate"] = (
            counts[Status.REJECTED_BY_CHECKER] / attempted if attempted else None
        )
    return summary


def generate_batch(
    sources: list[Path], output_dir: Path, ap_count: int, an_count: int
) -> dict[str, Any]:
    """Generate, verify, compare and publish each input independently."""
    names = [source.name for source in sources]
    if len(set(names)) != len(names):
        raise ValueError("Input file names must be unique")
    destinations = [output_dir / name for name in names]
    if any(
        source.resolve() == output.resolve()
        or (output.exists() and source.exists() and source.samefile(output))
        for source, output in zip(sources, destinations, strict=True)
    ):
        raise ValueError("Output must differ from the input")
    cypari, pari = session()
    output_dir.mkdir(parents=True, exist_ok=True)
    reports: list[dict[str, Any]] = []
    ready = []
    for source, output in zip(sources, destinations, strict=True):
        try:
            raw = json.loads(
                source.read_text(encoding="utf-8"),
                object_pairs_hook=unique_object,
                parse_constant=invalid_constant,
                parse_float=str,
            )
            if isinstance(raw, dict) and "tables" not in raw:
                # Existing checked fixture files may include evidence. It has no role in generation.
                raw = {
                    key: value
                    for key, value in raw.items()
                    if key not in GENERATED_EVIDENCE
                }
            reference, _, _ = build_input(raw)
            run = propose(reference["ainvs"], ap_count, an_count, pari)
        except (KeyError, OSError, TypeError, ValueError, cypari.PariError) as error:
            reports.append({"input": str(source), "error": str(error), "knowls": {}})
        else:
            ready.append((source, output, reference, run))
    if ready:
        runs = [run for _, _, _, run in ready]
        for (source, output, reference, run), accepted in zip(
            ready, reconcile(runs), strict=True
        ):
            report: dict[str, Any] = {"input": str(source), "knowls": run.results}
            if accepted:
                for proposal in accepted:
                    run.results[proposal.knowl] = proposal.record(
                        Status.VERIFIED, "Lean emitted the typed certificate projection"
                    )
                witness = payload(run.ainvs, accepted)
                try:
                    atomic_write(
                        output, (json.dumps(witness, indent=2) + "\n").encode()
                    )
                except OSError as error:
                    report["error"] = str(error)
                else:
                    report["reference"] = compare(witness, reference)
                    report["output"] = str(output)
            else:
                report["error"] = "No class 1 projection verified"
            for knowl, omitted in run.omitted_primes.items():
                run.results[knowl]["omitted_primes"] = omitted
            reports.append(report)
    return {"curves": reports, "knowls": summarize(reports)}


def main(
    inputs: Annotated[list[Path], typer.Argument()],
    output_dir: Annotated[Path, typer.Option()],
    ap_count: Annotated[int, typer.Option(min=1, max=256)] = 25,
    an_count: Annotated[int, typer.Option(min=1, max=255)] = 20,
) -> None:
    """Generate and verify class 1 knowls for each supplied curve."""
    checkout()
    try:
        report = generate_batch(inputs, output_dir, ap_count, an_count)
    except (OSError, ValueError) as error:
        print(json.dumps({"error": str(error)}))
        raise typer.Exit(1) from None
    print(json.dumps(report, sort_keys=True))
    if any("error" in curve for curve in report["curves"]) or any(
        counts[Status.REJECTED_BY_CHECKER] for counts in report["knowls"].values()
    ):
        raise typer.Exit(1)
