"""Propose a knowl-keyed JSON witness and publish it after Lean checks the Fact."""

import json
import re
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from enum import StrEnum
from fractions import Fraction
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.discriminant import (
    Discriminant,
    MinimalityInconclusive,
    PrattMinimality,
    propose_pratt,
)
from verified_lmfdb.produce.ec_witness import (
    atomic_write,
    invalid_constant,
    invoke,
    object_value,
    unique_object,
)
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.integral_point_count import (
    generate_complete_integral_points_from_congruence,
)
from verified_lmfdb.produce.pari import CYPARI_VERSION, PARI_VERSION, session


class Status(StrEnum):
    """Outcomes in a per-knowl witness report."""

    VERIFIED = "verified"
    GENERATION_FAILED = "generation_failed"
    REJECTED_BY_CHECKER = "rejected_by_checker"
    NOT_ATTEMPTED = "not_attempted"
    CLAIM_ONLY = "claim_only"


def j_invariant(ainvs: list[int]) -> list[int]:
    """Ask the pinned PARI ellinit routine for a candidate rational j-invariant."""
    cypari, pari = session()
    try:
        curve = pari.ellinit(ainvs)
        if not len(curve):
            raise ValueError("The supplied equation is singular")
        candidate = pari("e->e.j")(curve)
        return [int(candidate.numerator()), int(candidate.denominator())]
    except cypari.PariError as error:
        raise ValueError(f"PARI ellinit failed: {error}") from error


type WitnessFields = dict[str, int | list[int] | PrattMinimality]


def propose_j(ainvs: list[int]) -> WitnessFields:
    """Encode PARI's rational candidate using the curve-data JSON key."""
    return {"jinv": j_invariant(ainvs)}


def propose_discriminant(ainvs: list[int]) -> WitnessFields:
    """Propose the discriminant and the shared minimality data it needs."""
    return dict(Discriminant.propose(ainvs).witness())


def propose_integral_point_obstruction(ainvs: list[int]) -> WitnessFields | None:
    """Propose an empty integral-point set from the equation alone."""
    witness = generate_complete_integral_points_from_congruence(Equation(*ainvs))
    if witness is None:
        return None
    return {
        "integral_point_obstruction_modulus": witness[
            "integral_point_obstruction_modulus"
        ],
        "xcoord_integral_points": witness["xcoord_integral_points"],
        "num_int_pts": witness["num_int_pts"],
    }


@dataclass(frozen=True)
class Generator:
    """An untrusted JSON proposer and the typed Lean fact its witness must emit."""

    fields: frozenset[str]
    projection: str
    propose: Callable[[list[int]], WitnessFields | None]
    provenance: dict[str, str]
    reference_fields: tuple[str, ...]
    components: tuple[str, ...] = ()


GENERATORS = {
    "ec.j_invariant": Generator(
        frozenset({"jinv"}),
        "jInvariant",
        propose_j,
        {
            "kind": "oracle",
            "cypari2": CYPARI_VERSION,
            "pari": PARI_VERSION,
            "function": "ellinit",
        },
        ("jinv",),
    ),
    "ec.discriminant": Generator(
        frozenset({"minimality", "absD", "signD"}),
        "discriminant",
        propose_discriminant,
        {"kind": "computed", "function": "discriminant trial division"},
        ("absD", "signD"),
        ("absolute", "sign"),
    ),
    "ec.q.integral_points": Generator(
        frozenset(
            {
                "integral_point_obstruction_modulus",
                "xcoord_integral_points",
                "num_int_pts",
            }
        ),
        "integralPoints",
        propose_integral_point_obstruction,
        {"kind": "computed", "function": "affine congruence obstruction"},
        ("num_int_pts",),
        ("complete",),
    ),
}

PRATT_DISCRIMINANT = replace(
    GENERATORS["ec.discriminant"],
    propose=propose_pratt,
    provenance={
        "kind": "oracle",
        "cypari2": CYPARI_VERSION,
        "pari": PARI_VERSION,
        "function": "factor, znprimroot",
    },
)

PROOF_ATTACHMENTS = {
    "trace_hash": "IntegralCurveProofs.traceHashCoefficients",
    "ec.q.cremona_label": "IntegralCurveProofs.cremonaSingleton",
}


@dataclass(frozen=True)
class Report:
    """One knowl's verification status and optional post-check comparison."""

    status: Status
    reason: str
    reference: Mapping[str, object] | None = None


def reference_rational(value: object) -> Fraction:
    """Read the exact rational encodings used by the LMFDB j-invariant claim."""
    if isinstance(value, str) and "/" in value:
        terms: Sequence[object] = value.split("/")
    elif isinstance(value, list):
        terms = value
    else:
        terms = [value, 1]
    if len(terms) != 2 or any(
        type(part) is not int
        and (
            not isinstance(part, str) or not re.fullmatch(r"-?(?:0|[1-9][0-9]*)", part)
        )
        for part in terms
    ):
        raise ValueError("Expected an exact rational")
    numerator, denominator = (int(str(part)) for part in terms)
    if denominator <= 0:
        raise ValueError("Expected a positive denominator")
    return Fraction(numerator, denominator)


def compare_reference(value: object, verified: list[int]) -> dict[str, object]:
    """Report reference agreement without affecting the checked witness."""
    if value is None:
        return {"status": "not_provided"}
    try:
        claimed = reference_rational(value)
    except ValueError:
        return {"status": "invalid", "supplied": value}
    return {
        "status": "match" if claimed == Fraction(*verified) else "mismatch",
        "claimed": [claimed.numerator, claimed.denominator],
        "verified": verified,
    }


def reference_pair(candidate: int | list[int] | PrattMinimality) -> list[int]:
    """Embed an integral candidate in the exact rational comparison format."""
    if isinstance(candidate, int):
        return [candidate, 1]
    if isinstance(candidate, list):
        return candidate
    raise ValueError("Expected an integral or rational reference field")


def certificate_check(entry: Generator, name: str, witness_file: str) -> str:
    """Check the generated certificate slot and all required grouped components."""
    projection = f"{name}.certificate.{entry.projection}"
    checks = [
        f"certify_ec {name} from_json {json.dumps(witness_file)}",
        f"example : {projection}.isSome = true := rfl",
    ]
    checks.extend(
        f"example : ({projection}.bind (·.{field})).isSome = true := rfl"
        for field in entry.components
    )
    return "\n".join(checks) + "\n"


def generate(knowl: str, source: Path, output: Path, *, pratt: bool = False) -> Report:
    """Verify one generated witness, and save it only when its Fact is present."""
    if pratt and knowl != "ec.discriminant":
        return Report(
            Status.NOT_ATTEMPTED, "Pratt generation is available for ec.discriminant"
        )
    entry = PRATT_DISCRIMINANT if pratt else GENERATORS.get(knowl)
    if entry is None:
        attachment = PROOF_ATTACHMENTS.get(knowl)
        reason = (
            f"needs_lean_proof_attachment: {attachment}"
            if attachment
            else "No generator is registered for this knowl"
        )
        return Report(Status.NOT_ATTEMPTED, reason)
    try:
        if source.resolve() == output.resolve() or (
            output.exists() and source.samefile(output)
        ):
            raise ValueError("Output must differ from the input")
        subject = object_value(
            json.loads(
                source.read_text(encoding="utf-8"),
                object_pairs_hook=unique_object,
                parse_constant=invalid_constant,
                parse_float=str,
            ),
            "input",
        )
        ainvs = subject.get("ainvs")
        if (
            not isinstance(ainvs, list)
            or len(ainvs) != 5
            or any(type(value) is not int for value in ainvs)
        ):
            raise ValueError("Expected exactly five integral a-invariants")
        # The submitted subject stays separate from the untrusted proposer.
        candidate = entry.propose(ainvs.copy())
        if candidate is None:
            return Report(Status.NOT_ATTEMPTED, "No witness found by the generator")
        if candidate.keys() != entry.fields:
            raise ValueError(
                "The proposer did not supply exactly its registered fields"
            )
        witness = {**candidate, "ainvs": ainvs}
        data = (json.dumps(witness, indent=2) + "\n").encode("utf-8")
    except MinimalityInconclusive as error:
        return Report(Status.NOT_ATTEMPTED, str(error))
    except (OSError, ValueError) as error:
        return Report(Status.GENERATION_FAILED, str(error))
    with tempfile.TemporaryDirectory(prefix="produce-knowl-") as directory:
        work = Path(directory)
        (work / "witness.json").write_bytes(data)
        check = work / "Check.lean"
        check.write_text(
            "import VerifiedLmfdb.Tactic.CertifyEC\n\n"
            + certificate_check(entry, "Generated", "witness.json"),
            encoding="utf-8",
        )
        try:
            invoke([str(check)])
        except ValueError as error:
            return Report(Status.REJECTED_BY_CHECKER, str(error))
    try:
        atomic_write(output, data)
    except OSError as error:
        return Report(Status.GENERATION_FAILED, str(error))
    comparisons = {
        field: compare_reference(subject.get(field), reference_pair(candidate[field]))
        for field in entry.reference_fields
    }
    reference = (
        next(iter(comparisons.values())) if len(comparisons) == 1 else comparisons
    )
    return Report(
        Status.VERIFIED, f"Lean emitted the typed {entry.projection} Fact", reference
    )


def main(
    knowl: Annotated[str, typer.Argument()],
    input: Annotated[Path, typer.Argument()],
    output: Annotated[Path, typer.Option()],
    pratt: Annotated[
        bool, typer.Option(help="Use PARI Pratt witnesses for discriminant primes.")
    ] = False,
) -> None:
    """Generate and verify a JSON witness for one LMFDB knowl."""
    checkout()
    result = generate(knowl, input, output, pratt=pratt)
    report: dict[str, object] = {"status": result.status, "reason": result.reason}
    if result.status == Status.VERIFIED:
        report["provenance"] = (
            PRATT_DISCRIMINANT if pratt else GENERATORS[knowl]
        ).provenance
        report["reference"] = result.reference
    typer.echo(json.dumps({knowl: report}, sort_keys=True, allow_nan=False))
    if result.status != Status.VERIFIED:
        raise typer.Exit(1)
