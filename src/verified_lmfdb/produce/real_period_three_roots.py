"""Propose a real period report and three disjoint brackets on a three-root curve."""

from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.real_period import (
    DecimalEnclosureClaim,
    GlobalMinimalityFact,
    ThreeRootRealPeriodWitness,
    bracket,
    period_report,
    propose_three_root_period,
)


def propose_three_root_enclosure(
    equation: Equation,
) -> tuple[ThreeRootRealPeriodWitness, DecimalEnclosureClaim] | None:
    """Propose an AGM enclosure, leaving minimality and the brackets to Lean."""
    witness = propose_three_root_period(equation)
    if witness is None:
        return None
    first = bracket(witness["root1"])
    second = bracket(witness["root2"])
    third = bracket(witness["root3"])
    report = period_report(
        (first[0] - third[1], first[1] - third[0]),
        (first[0] - second[1], first[1] - second[0]),
        witness["precision_bits"],
        witness["steps"],
    )
    return (witness, report) if report is not None else None


def generate_real_period_three_roots(
    equation: Equation, minimality: GlobalMinimalityFact
) -> tuple[ThreeRootRealPeriodWitness, DecimalEnclosureClaim] | None:
    """Propose the witness for the same equation as the checked minimality fact."""
    return (
        propose_three_root_enclosure(equation)
        if equation == minimality.equation
        else None
    )
