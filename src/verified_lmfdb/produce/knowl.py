"""Propose a knowl-keyed JSON witness and publish it after Lean checks the Fact."""

import json
import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from enum import StrEnum
from importlib import import_module
from importlib.metadata import version
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.ec_witness import (
    atomic_write,
    invalid_constant,
    invoke,
    object_value,
    unique_object,
)


class Status(StrEnum):
    """Outcomes in a per-knowl witness report."""

    VERIFIED = "verified"
    GENERATION_FAILED = "generation_failed"
    REJECTED_BY_CHECKER = "rejected_by_checker"
    NOT_ATTEMPTED = "not_attempted"
    CLAIM_ONLY = "claim_only"


CYPARI_VERSION = "2.2.9"
PARI_VERSION = "2.19.1"


def j_invariant(ainvs: list[int]) -> list[int]:
    """Ask the pinned PARI ellinit routine for a candidate rational j-invariant."""
    try:
        cypari = import_module("cypari2")
    except ImportError as error:
        raise ValueError("Install the pinned PARI wheels with --extra pari") from error
    pari = cypari.Pari()
    libpari = ".".join(str(part) for part in pari("version()"))
    if version("cypari2") != CYPARI_VERSION or libpari != PARI_VERSION:
        raise ValueError(f"Expected cypari2 {CYPARI_VERSION} with PARI {PARI_VERSION}")
    try:
        curve = pari.ellinit(ainvs)
        if not len(curve):
            raise ValueError("The supplied equation is singular")
        candidate = pari("e->e.j")(curve)
        return [int(candidate.numerator()), int(candidate.denominator())]
    except cypari.PariError as error:
        raise ValueError(f"PARI ellinit failed: {error}") from error


@dataclass(frozen=True)
class Generator:
    """An untrusted JSON proposer and the typed Lean fact its witness must emit."""

    field: str
    projection: str
    propose: Callable[[list[int]], list[int]]
    provenance: dict[str, str]


GENERATORS = {
    "ec.j_invariant": Generator(
        "jinv",
        "jInvariant",
        j_invariant,
        {
            "kind": "oracle",
            "cypari2": CYPARI_VERSION,
            "pari": PARI_VERSION,
            "function": "ellinit",
        },
    ),
}


def generate(knowl: str, source: Path, output: Path) -> tuple[Status, str]:
    """Verify one generated witness, and save it only when its Fact is present."""
    entry = GENERATORS.get(knowl)
    if entry is None:
        return Status.NOT_ATTEMPTED, "No generator is registered for this knowl"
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
        witness = {"ainvs": ainvs, entry.field: entry.propose(ainvs)}
        data = (json.dumps(witness, indent=2) + "\n").encode("utf-8")
    except (OSError, ValueError) as error:
        return Status.GENERATION_FAILED, str(error)
    with tempfile.TemporaryDirectory(prefix="produce-knowl-") as directory:
        work = Path(directory)
        (work / "witness.json").write_bytes(data)
        check = work / "Check.lean"
        check.write_text(
            f"""import VerifiedLmfdb.Tactic.CertifyEC

certify_ec Generated from_json "witness.json"

example : Generated.certificate.{entry.projection}.isSome = true := rfl
""",
            encoding="utf-8",
        )
        try:
            invoke([str(check)])
        except ValueError as error:
            return Status.REJECTED_BY_CHECKER, str(error)
    try:
        atomic_write(output, data)
    except OSError as error:
        return Status.GENERATION_FAILED, str(error)
    return Status.VERIFIED, f"Lean emitted the typed {entry.projection} Fact"


def main(
    knowl: Annotated[str, typer.Argument()],
    input: Annotated[Path, typer.Argument()],
    output: Annotated[Path, typer.Option()],
) -> None:
    """Generate and verify a JSON witness for one LMFDB knowl."""
    checkout()
    status, reason = generate(knowl, input, output)
    report: dict[str, object] = {"status": status, "reason": reason}
    if status == Status.VERIFIED:
        report["provenance"] = GENERATORS[knowl].provenance
    typer.echo(json.dumps({knowl: report}, sort_keys=True))
    if status != Status.VERIFIED:
        raise typer.Exit(1)
