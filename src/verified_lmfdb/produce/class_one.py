"""Generate the finite knowls from the equation and check the typed Lean results."""

import json
import re
import tempfile
from collections import Counter
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import lcm, prod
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
    atomic_write,
    build_input,
    invalid_constant,
    invoke,
    object_value,
    same_value,
    unique_object,
)
from verified_lmfdb.produce.equation import Equation, primes, valuation
from verified_lmfdb.produce.knowl import (
    PROOF_ATTACHMENTS,
    Status,
    compare_reference,
    reference_rational,
)
from verified_lmfdb.produce.pari import CYPARI_VERSION, PARI_VERSION, session
from verified_lmfdb.produce.tate import tame_tamagawa, wild_data
from verified_lmfdb.produce.torsion import point_order, torsion_bound

MINIMAL = "ec.q.minimal_weierstrass_equation"
TRANSCRIPTS = "local_data"
BAD = "ec.bad_reduction"
CONDUCTOR = "ec.q.conductor"
SERRE = "ec.q.serre_invariants"
BOUND = "torsion_bound"
POINTS = "ec.mw_generators"
TORSION_ORDER = "ec.torsion_order"
INTRINSIC_TORSION = "ec.intrinsic_torsion"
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

LOCAL_SLOTS = {
    "prime": "localPrimes",
    "discriminant_valuation": "discriminantValuation",
    "j_denominator_valuation": "jInvariantDenominatorValuation",
    "reduction_type": "reductionType",
    "kodaira_symbol": "kodairaSymbols",
    "conductor_valuation": "conductorValuation",
    "root_number": "localRootNumbers",
    "tamagawa_number": "checkedTamagawaRows",
}
LOCAL_PROJECTIONS = {
    knowl: (column, LOCAL_SLOTS[column]) for column, knowl in LOCAL_KNOWLS.items()
}
TAMAGAWA_EVIDENCE = {"tamagawa_type_ii", "tamagawa_type_iii", "tamagawa_type_iv"}


@dataclass(frozen=True)
class Projection:
    """Trusted field contract and Lean assertion for a supported scalar route."""

    fields: tuple[str, ...]
    check: str
    optional: tuple[str, ...] = ()


PROJECTIONS = {
    MINIMAL: Projection(("minimality",), "c.minimalityTranscript.isSome"),
    TRANSCRIPTS: Projection(("local_data",), "c.localTranscripts.isSome"),
    BAD: Projection(
        ("bad_primes", "num_bad_primes"),
        "(c.badReduction.bind (·.primes)).isSome && (c.badReduction.bind (·.count)).isSome",
    ),
    CONDUCTOR: Projection(("conductor",), "c.conductor.isSome"),
    BOUND: Projection(("torsion_bound",), "c.torsionDivisor.isSome"),
    POINTS: Projection(
        ("torsion_generators", "torsion_generator_orders"),
        "c.mwGenerators.any (fun fact => fact.torsion.any (·.orders.isSome))",
    ),
    TORSION_ORDER: Projection(
        ("torsion",), "c.torsionOrder.isSome", ("torsion_structure",)
    ),
    "ec.torsion_subgroup": Projection(
        ("torsion_structure",), "c.torsionSubgroup.isSome"
    ),
    "torsion_primes": Projection(("torsion_primes",), "c.torsionPrimes.isSome"),
    INTRINSIC_TORSION: Projection(("intrinsic_torsion",), "c.intrinsicTorsion.isSome"),
    "ec.discriminant": Projection(
        ("signD",), "(c.discriminant.bind (·.sign)).isSome", ("absD",)
    ),
    "ec.j_invariant": Projection(("jinv",), "c.jInvariant.isSome"),
    "ec.semistable": Projection(("semistable",), "c.semistable.isSome"),
    SERRE: Projection(("serre_invariants",), "c.serreInvariants.isSome"),
    "squarefree_disc": Projection(
        ("squarefree_disc",), "c.squarefreeDiscriminant.isSome"
    ),
    "potential_good_reduction": Projection(
        ("potential_good_reduction",), "c.potentialGoodReduction.isSome"
    ),
    "ec.root_number": Projection(("global_root_number",), "c.rootNumber.isSome"),
    "ec.tamagawa_number": Projection(("tamagawa_product",), "c.tamagawaProduct.isSome"),
    AP: Projection(("ap",), "c.primeCoefficients.any (fun fact => !fact.rows.isEmpty)"),
    AN: Projection(
        ("anlist",), "c.dirichletCoefficients.any (fun fact => !fact.values.isEmpty)"
    ),
}


@dataclass(frozen=True)
class Proposal:
    """Untrusted witness fields proposed for a knowl."""

    knowl: str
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

    proposals: list[Proposal] = field(default_factory=list)
    results: dict[str, dict[str, Any]] = field(default_factory=dict)
    omitted_primes: dict[str, list[int]] = field(default_factory=dict)

    def omit(
        self, knowl: str, reason: str, status: Status = Status.NOT_ATTEMPTED
    ) -> None:
        self.results[knowl] = {"status": status, "reason": reason}

    def propose(self, knowl: str, **kwargs: Any) -> None:
        self.proposals.append(Proposal(knowl, **kwargs))

    def local(
        self, column: str, rows: dict[int, dict[str, Any]], **kwargs: Any
    ) -> None:
        knowl = LOCAL_KNOWLS[column]
        if not rows:
            self.omit(knowl, "no_rows_in_supported_checker_scope")
            return
        self.propose(knowl, rows=rows, **kwargs)


def torsion_candidates(run: CurveRun, e: Equation, pari: Any, curve: Any) -> None:
    """Use independent point coordinates and verify order evidence and exhaustion."""
    bound = torsion_bound(e)
    if bound is None:
        run.omit(BOUND, "no_good_reduction_pair", Status.GENERATION_FAILED)
    else:
        run.propose(BOUND, fields={"torsion_bound": bound})
    n_raw, factors_raw, points_raw = pari.elltors(curve)
    order = int(n_raw)
    factors = sorted(map(int, factors_raw))
    points = []
    for px, py in reversed(list(points_raw)):
        x, y = Fraction(str(px)), Fraction(str(py))
        # A weighted denominator may be any common multiple of both denominators.
        z = lcm(x.denominator, y.denominator)
        points.append([int(x * z * z), int(y * z * z * z), z])
    orders = [point_order(e, tuple(point), 16) for point in points]
    if None in orders:
        run.omit(POINTS, "point_order_search_inconclusive", Status.GENERATION_FAILED)
    else:
        run.proposals.append(
            Proposal(
                POINTS,
                fields={
                    "torsion_generators": points,
                    "torsion_generator_orders": orders,
                },
                oracle="elltors",
            )
        )
    if bound is None or bound["bound"] != order:
        for knowl in (
            TORSION_ORDER,
            "ec.torsion_subgroup",
            "torsion_primes",
            INTRINSIC_TORSION,
        ):
            run.omit(knowl, "good_reduction_bound_does_not_match_proposed_order")
        return
    run.propose(
        TORSION_ORDER,
        fields={
            "torsion": order,
            **({"torsion_structure": factors} if len(factors) == 2 else {}),
        },
        requires=(BOUND, POINTS),
        oracle="elltors",
    )
    run.propose(
        "ec.torsion_subgroup",
        fields={"torsion_structure": factors},
        requires=(TORSION_ORDER,),
        oracle="elltors",
    )
    run.propose(
        "torsion_primes",
        fields={"torsion_primes": sorted(set(prime_factors(order)))},
        requires=(TORSION_ORDER,),
        oracle="elltors",
    )
    if order == 1:
        run.propose(
            INTRINSIC_TORSION,
            fields={"intrinsic_torsion": 1},
            requires=(TORSION_ORDER,),
        )
    else:
        run.omit(INTRINSIC_TORSION, "checker_requires_trivial_rational_torsion")


def reduction_candidates(
    run: CurveRun, e: Equation, bad: list[int], pari: Any, curve: Any
) -> None:
    """Propose local values from the equation and PARI, with separate row checks."""
    basic: dict[str, dict[int, dict[str, Any]]] = {
        column: {} for column in LOCAL_KNOWLS
    }
    if any(candidate.knowl == TRANSCRIPTS for candidate in run.proposals):
        run.propose(
            CONDUCTOR,
            fields={"conductor": int(pari.ellglobalred(curve)[0])},
            requires=(MINIMAL, TRANSCRIPTS),
            oracle="ellglobalred",
        )
        run.propose(
            "ec.root_number",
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
        root_number = int(pari.ellrootno(curve, p))
        multiplicative = e.c4 % p != 0
        values = {
            "prime": p,
            "discriminant_valuation": v,
            "j_denominator_valuation": max(0, v - 3 * valuation(e.c4, p))
            if e.c4
            else 0,
            "reduction_type": -root_number if multiplicative else 0,
            "conductor_valuation": int(exponent),
            "root_number": root_number,
        }
        if multiplicative:
            values["kodaira_symbol"] = int(kodaira)
        else:
            partial["kodaira_symbol"].append(p)
        shift = tame_tamagawa(e, p)
        if (multiplicative and v in (1, 2)) or shift is not None:
            values["tamagawa_number"] = int(tamagawa)
        else:
            partial["tamagawa_number"].append(p)
        for column, value in values.items():
            row = {"prime": p, column: value}
            if column == "tamagawa_number" and shift is not None:
                key, evidence = shift
                row[key] = evidence
            basic[column][p] = row
    for column, rows in basic.items():
        prereqs = (MINIMAL,)
        oracle = None
        if column == "conductor_valuation":
            prereqs += (CONDUCTOR,)
            oracle = "elllocalred"
        elif column in ("reduction_type", "root_number"):
            if column == "root_number":
                prereqs += (TRANSCRIPTS,)
            oracle = "ellrootno"
        elif column in ("kodaira_symbol", "tamagawa_number"):
            oracle = "elllocalred"
            if column == "tamagawa_number":
                prereqs = ()
        run.local(column, rows, requires=prereqs, oracle=oracle)
    for column, omitted in partial.items():
        if omitted:
            run.omitted_primes[LOCAL_KNOWLS[column]] = omitted
    factors = basic["tamagawa_number"]
    if all(p in factors for p in bad):
        run.propose(
            "ec.tamagawa_number",
            fields={
                "tamagawa_product": prod(factors[p]["tamagawa_number"] for p in bad)
            },
            requires=(MINIMAL, BAD, LOCAL_KNOWLS["tamagawa_number"]),
            oracle="elllocalred",
        )
    else:
        run.omit("ec.tamagawa_number", "missing_supported_tamagawa_factors")


def propose_serre_invariants(factors: list[int]) -> list[list[int]]:
    """Propose Serre's exceptional triples from the minimal discriminant factors."""
    valuations = Counter(factors)
    usual = (2, prod(valuations))
    exceptional = valuations.keys() | {
        p for exponent in valuations.values() for p in prime_factors(exponent)
    }
    rows = []
    for p in sorted(exceptional):
        weight = 2 if valuations[p] % p == 0 else p + 1
        conductor = prod(
            q for q, exponent in valuations.items() if q != p and exponent % p
        )
        if (weight, conductor) != usual:
            rows.append([p, weight, conductor])
    return rows


def propose(ainvs: list[int], ap_count: int, an_count: int, pari: Any) -> CurveRun:
    """Build finite proposals without access to the supplied reference row."""
    e = Equation(*ainvs)
    if e.discriminant == 0:
        raise ValueError("singular_input")
    run = CurveRun()
    curve = pari.ellinit(ainvs.copy())
    j = Fraction(e.c4**3, e.discriminant)
    run.propose("ec.j_invariant", fields={"jinv": [j.numerator, j.denominator]})
    local = wild_data(e)
    if local is not None:
        run.propose(TRANSCRIPTS, fields={"local_data": local})
    else:
        run.omit(TRANSCRIPTS, "wild_tate_search_inconclusive", Status.GENERATION_FAILED)

    indices = primes(10_000)[:ap_count]
    ap = [[p, e.ap(p)] for p in indices if e.minimality_candidate(p)]
    omitted_ap = [p for p in indices if not e.minimality_candidate(p)]
    if omitted_ap:
        run.omitted_primes[AP] = omitted_ap
    if ap:
        run.propose(AP, fields={"ap": ap})
    else:
        run.omit(AP, "no_prime_indices_with_supported_local_minimality")

    try:
        disc = Discriminant.propose(ainvs.copy())
    except MinimalityInconclusive as error:
        run.omit(MINIMAL, str(error))
        run.propose(
            "ec.discriminant",
            # A nonminimal equation can still have its own discriminant sign checked.
            fields={"signD": 1 if e.discriminant > 0 else -1},
        )
        for knowl in (
            BAD,
            "ec.semistable",
            SERRE,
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
        run.propose(MINIMAL, fields={"minimality": disc.factors})
        run.proposals.append(
            Proposal(
                "ec.discriminant",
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
                fields={"bad_primes": bad, "num_bad_primes": len(bad)},
                requires=(MINIMAL,),
            )
        )
        semistable = all(e.c4 % p != 0 for p in bad)
        run.propose(
            "ec.semistable",
            fields={"semistable": semistable},
            requires=(MINIMAL,),
        )
        if semistable and 2 not in bad:
            run.propose(
                SERRE,
                fields={"serre_invariants": propose_serre_invariants(disc.factors)},
                requires=(MINIMAL,),
            )
        else:
            run.omit(SERRE, "requires_semistability_and_good_reduction_at_two")
        run.propose(
            "squarefree_disc",
            fields={"squarefree_disc": len(bad) == len(disc.factors)},
            requires=(MINIMAL,),
        )
        run.propose(
            "potential_good_reduction",
            fields={"potential_good_reduction": j.denominator == 1},
            requires=(MINIMAL,),
        )
        run.propose(
            AN,
            fields={"anlist": e.an(an_count + 1)},
            requires=(MINIMAL,),
        )
        reduction_candidates(run, e, bad, pari, curve)
    torsion_candidates(run, e, pari, curve)
    for knowl, attachment in PROOF_ATTACHMENTS.items():
        run.omit(knowl, f"needs_lean_proof_attachment: {attachment}")
    return run


def projection_check(proposal: Proposal) -> str:
    """Resolve a proof check using the verifier's own knowl contract."""
    knowl = proposal.knowl
    if contract := PROJECTIONS.get(knowl):
        required = set(contract.fields)
        allowed = required.union(contract.optional)
        if (
            proposal.rows
            or not required <= proposal.fields.keys() <= allowed
            or any(value is None for value in proposal.fields.values())
        ):
            raise ValueError(f"Unexpected witness fields for {knowl}")
        if knowl == "ec.j_invariant":
            # Use the same exact fraction encoding for the proof input and the report.
            reference_rational(proposal.fields["jinv"])
        check = contract.check
        if knowl == "ec.discriminant" and "absD" in proposal.fields:
            check += " && (c.discriminant.bind (·.absolute)).isSome"
        if knowl == TORSION_ORDER and "torsion_structure" in proposal.fields:
            check += " && c.torsionSubgroup.isSome"
        return check

    if local := LOCAL_PROJECTIONS.get(knowl):
        column, slot = local
        mandatory = {"prime", column}
        allowed = (
            mandatory | TAMAGAWA_EVIDENCE if column == "tamagawa_number" else mandatory
        )
        if (
            proposal.fields
            or not proposal.rows
            or any(
                type(prime) is not int
                or type(row.get("prime")) is not int
                or row["prime"] != prime
                or not mandatory <= row.keys() <= allowed
                or any(value is None for value in row.values())
                for prime, row in proposal.rows.items()
            )
        ):
            raise ValueError(f"Unexpected local witness fields for {knowl}")
        if column == "tamagawa_number":
            return f"c.{slot}.length == {len(proposal.rows)}"
        return f"(c.{slot}.map (fun fact => fact.rows.length)) == some {len(proposal.rows)}"

    raise ValueError(f"Unknown class 1 knowl {knowl}")


def merge_fields(target: dict[str, Any], fields: dict[str, Any]) -> None:
    """Combine compatible fragments without overriding a checked value."""
    for key, value in fields.items():
        if key == "ap" and key in target:
            rows: dict[int, int] = {}
            for prime, trace in [*target[key], *value]:
                if prime in rows and not same_value(rows[prime], trace):
                    raise ValueError(f"Conflicting prime coefficient at {prime}")
                rows[prime] = trace
            value = [[prime, rows[prime]] for prime in sorted(rows)]
        elif key in target and not same_value(target[key], value):
            raise ValueError(f"Conflicting class 1 witness field {key}")
        target[key] = value


def payload(ainvs: Sequence[int], proposals: list[Proposal]) -> dict[str, Any]:
    """Combine accepted fields, joining independent local fields by prime."""
    result: dict[str, Any] = {"ainvs": list(ainvs)}
    rows: dict[int, dict[str, Any]] = {}
    for proposal in proposals:
        merge_fields(result, proposal.fields)
        for p, row in proposal.rows.items():
            merge_fields(rows.setdefault(p, {}), row)
    if rows:
        result["local_invariants"] = [rows[p] for p in sorted(rows)]
    return result


def verify(candidates: list[tuple[Sequence[int], list[Proposal]]]) -> None:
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
            checks = [projection_check(proposal) for proposal in proposals]
            (work / filename).write_text(
                json.dumps(payload(ainvs, proposals)), encoding="utf-8"
            )
            commands.append(f'certify_ec {name} from_json "{filename}"')
            commands.extend(
                f"example : (let c := {name}.certificate; {projection}) = true := rfl"
                for projection in checks
            )
        check = work / "Check.lean"
        check.write_text("\n".join(commands) + "\n", encoding="utf-8")
        invoke([str(check)])


def reconcile(runs: list[tuple[tuple[int, ...], CurveRun]]) -> list[list[Proposal]]:
    """Check the whole batch first, then isolate rejected knowls if necessary."""
    try:
        verify([(ainvs, run.proposals) for ainvs, run in runs])
    except ValueError:
        return [reconcile_curve(ainvs, run) for ainvs, run in runs]
    return [run.proposals for _, run in runs]


def reconcile_curve(ainvs: tuple[int, ...], run: CurveRun) -> list[Proposal]:
    """Keep an independent verified partial certificate when a proposal is rejected."""
    try:
        verify([(ainvs, run.proposals)])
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
            verify([(ainvs, [*accepted, proposal])])
        except ValueError as error:
            run.results[proposal.knowl] = proposal.record(
                Status.REJECTED_BY_CHECKER, str(error)
            )
        else:
            accepted.append(proposal)
            accepted_kn.add(proposal.knowl)
    return accepted


def reference_value(observed: Any, candidate: Any) -> Any:
    """Read the exact JSON value type used by the checked field."""
    if type(candidate) is bool and type(observed) is bool:
        return observed
    if type(candidate) is int:
        if type(observed) is int:
            return observed
        if (
            isinstance(observed, str)
            and len(observed) <= 512
            and re.fullmatch(r"0|-?[1-9][0-9]*", observed)
        ):
            return int(observed)
    if isinstance(candidate, list) and isinstance(observed, list):
        # The reference lists in this report are vectors of exact integers.
        return [reference_value(value, 0) for value in observed]
    raise ValueError("Invalid reference value")


def compare_field(observed: Any, candidate: Any) -> dict[str, Any]:
    """Compare one reference value with an already checked witness value."""
    try:
        value = reference_value(observed, candidate)
    except ValueError:
        return {"status": "invalid", "supplied": observed}
    return {
        "status": "match" if value == candidate else "mismatch",
        "claimed": observed,
        "verified": candidate,
    }


def compare_coefficients(
    observed: Any, indices: Sequence[int], checked: list[tuple[int, int]]
) -> dict[str, Any]:
    """Compare only the indices shared by the checked and reference vectors."""
    try:
        values = reference_value(observed, [])
    except ValueError:
        return {"status": "invalid", "supplied": observed}
    expected = dict(zip(indices, values, strict=False))
    pairs = [(expected[index], value) for index, value in checked if index in expected]
    return {
        "status": ("match" if all(a == b for a, b in pairs) else "mismatch")
        if pairs
        else "not_compared",
        "compared": len(pairs),
    }


def reference_rows(rows: Any, compared: dict[str, Any]) -> dict[int, dict[str, Any]]:
    """Index valid local reference rows and record malformed row identities."""
    if not isinstance(rows, list):
        compared["local_invariants"] = {"status": "invalid", "supplied": rows}
        return {}
    indexed = {}
    duplicates = set()
    for index, row in enumerate(rows):
        prime = row.get("prime") if isinstance(row, dict) else None
        if type(prime) is not int or prime < 2 or prime in indexed:
            compared[f"local_invariants[{index}]"] = {
                "status": "invalid",
                "supplied": row,
            }
            if type(prime) is int and prime in indexed:
                duplicates.add(prime)
            continue
        indexed[prime] = row
    return {prime: row for prime, row in indexed.items() if prime not in duplicates}


def compare(witness: dict[str, Any], reference: dict[str, Any]) -> dict[str, Any]:
    """Compare verified scalar, sequence and local values after the kernel check."""
    compared: dict[str, Any] = {}
    for name in witness.keys() & reference.keys() - {
        "ainvs",
        "torsion_generators",
        "local_invariants",
        "ap",
        "local_data",
        "minimality",
        "torsion_bound",
        "torsion_generator_orders",
        "serre_invariants",
    }:
        observed = reference[name]
        if observed is None:
            continue
        if name == "jinv":
            checked = reference_rational(witness[name])
            compared[name] = compare_reference(
                observed, [checked.numerator, checked.denominator]
            )
        elif name == AN:
            checked = witness[name]
            compared[name] = compare_coefficients(
                observed, range(len(checked)), list(enumerate(checked))
            )
        else:
            compared[name] = compare_field(observed, witness[name])
    if reference.get(AP) is not None and "ap" in witness:
        compared[AP] = compare_coefficients(
            reference[AP], primes(10_000), witness["ap"]
        )
    native_rows = reference_rows(reference.get("local_invariants", []), compared)
    for row in witness.get("local_invariants", []):
        p = row["prime"]
        native = native_rows.get(p, {})
        for key in native.keys() & row.keys() & LOCAL_KNOWLS.keys() - {"prime"}:
            if native[key] is not None:
                compared[f"{LOCAL_PREFIX}{p}.{key}"] = compare_field(
                    native[key], row[key]
                )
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


def file_id(path: Path) -> tuple[int, int] | None:
    """Read the file identity for a hard-link check, if the path exists."""
    try:
        stat = path.stat()
    except FileNotFoundError:
        return None
    return stat.st_dev, stat.st_ino


def check_destinations(sources: list[Path], destinations: list[Path]) -> None:
    """Exclude any destination that aliases any input, even in another entry."""
    source_paths = {source.resolve() for source in sources}
    source_ids = {
        identity for source in sources if (identity := file_id(source)) is not None
    }
    if any(
        output.resolve() in source_paths or file_id(output) in source_ids
        for output in destinations
    ):
        raise ValueError("Output must differ from every input")


def check_output_names(output_dir: Path, names: list[str]) -> None:
    """Check uniqueness with the destination filesystem's own name rules."""
    with tempfile.TemporaryDirectory(
        prefix=".verified-lmfdb-names-", dir=output_dir
    ) as staging:
        for name in names:
            try:
                (Path(staging) / name).touch(exist_ok=False)
            except FileExistsError as error:
                raise ValueError(
                    f"Output names collide in the destination directory: {name}"
                ) from error


def load_reference(source: Path) -> dict[str, Any]:
    """Validate joined identity and keep flat reference values for later comparison."""
    raw = object_value(
        json.loads(
            source.read_text(encoding="utf-8"),
            object_pairs_hook=unique_object,
            parse_constant=invalid_constant,
            parse_float=str,
        ),
        "input",
    )
    if {"tables", "data", "labels", "label_cols"} & raw.keys():
        reference, _, _ = build_input(raw)
        return reference
    return raw


def generate_batch(
    sources: list[Path], output_dir: Path, ap_count: int, an_count: int
) -> dict[str, Any]:
    """Generate, verify, compare and publish each input independently."""
    names = [source.name for source in sources]
    if len(set(names)) != len(names):
        raise ValueError("Input file names must be unique")
    destinations = [output_dir / name for name in names]
    check_destinations(sources, destinations)
    output_dir.mkdir(parents=True, exist_ok=True)
    check_output_names(output_dir, names)
    cypari, pari = session()
    reports: list[dict[str, Any]] = []
    ready = []
    for source, output in zip(sources, destinations, strict=True):
        try:
            reference = load_reference(source)
            coefficients = reference.get("ainvs")
            if (
                not isinstance(coefficients, list)
                or len(coefficients) != 5
                or any(type(value) is not int for value in coefficients)
            ):
                raise ValueError(
                    "Expected five integer Weierstrass coefficients in ainvs"
                )
            ainvs = tuple(coefficients)
            run = propose(list(ainvs), ap_count, an_count, pari)
            # A proposer can explain omissions, but only the verifier records a check outcome.
            run.results = {
                knowl: record
                for knowl, record in run.results.items()
                if record.get("status")
                in (Status.GENERATION_FAILED, Status.NOT_ATTEMPTED)
            }
        except (KeyError, OSError, TypeError, ValueError, cypari.PariError) as error:
            reports.append({"input": str(source), "error": str(error), "knowls": {}})
        else:
            ready.append((source, output, reference, ainvs, run))
    if ready:
        accepted_runs = reconcile([(ainvs, run) for _, _, _, ainvs, run in ready])
        check_destinations(sources, destinations)
        for (source, output, reference, ainvs, run), accepted in zip(
            ready, accepted_runs, strict=True
        ):
            report: dict[str, Any] = {"input": str(source), "knowls": run.results}
            if accepted:
                for proposal in accepted:
                    run.results[proposal.knowl] = proposal.record(
                        Status.VERIFIED, "Lean emitted the typed certificate projection"
                    )
                witness = payload(ainvs, accepted)
                report["reference"] = compare(witness, reference)
                try:
                    atomic_write(
                        output, (json.dumps(witness, indent=2) + "\n").encode()
                    )
                except OSError as error:
                    report["error"] = str(error)
                else:
                    report["output"] = str(output)
            else:
                report["error"] = "No class 1 projection verified"
            for knowl, omitted in run.omitted_primes.items():
                if knowl in run.results:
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
