"""Propose the integer claim for the checked-row Tamagawa product route."""

from collections.abc import Mapping, Sequence
from dataclasses import astuple
from math import prod
from typing import TypedDict

from verified_lmfdb.produce.tate.tamagawa import (
    BadReductionFact,
    LocalTamagawaWitness,
)


class TamagawaProductReport(TypedDict):
    """The integer claim that activates the existing Lean product verifier."""

    tamagawa_product: int


def generate_tamagawa_product(
    bad_reduction: BadReductionFact, rows: Sequence[LocalTamagawaWitness]
) -> TamagawaProductReport | None:
    """Multiply proposals only with one row per bad prime of the input equation."""
    roster = bad_reduction.primes
    if (
        roster is None
        or len(roster) != len(set(roster))
        or sorted(row["prime"] for row in rows) != sorted(roster)
    ):
        return None
    return TamagawaProductReport(
        tamagawa_product=prod(row["tamagawa_number"] for row in rows)
    )


def _integer_strings(value: object) -> tuple[str, ...] | None:
    """Read JSON integer encodings without admitting float or Boolean equality."""
    if not isinstance(value, (list, tuple)) or any(
        type(item) not in (int, str) for item in value
    ):
        return None
    try:
        return tuple(map(str, value))
    except ValueError:
        return None


def complete_tamagawa_replay(
    roster_witness: Mapping[str, object],
    bad_reduction: BadReductionFact,
    rows: Sequence[LocalTamagawaWitness],
) -> dict[str, object] | None:
    """Add terminal rows and their product to the matching flat roster witness."""
    equation = tuple(map(str, astuple(bad_reduction.equation)))
    if _integer_strings(roster_witness.get("ainvs")) != equation:
        return None
    roster = bad_reduction.primes
    witness_primes = _integer_strings(roster_witness.get("bad_primes"))
    if (
        roster is None
        or witness_primes is None
        or sorted(witness_primes) != sorted(map(str, roster))
    ):
        return None
    report = generate_tamagawa_product(bad_reduction, rows)
    if report is None:
        return None
    return {**roster_witness, "terminal_tamagawa": list(rows), **report}
