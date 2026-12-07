"""Propose a real period report and sign-changing bracket on a one-root curve."""

from fractions import Fraction

from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.numeric_recipe import multiply
from verified_lmfdb.produce.real_period import (
    DecimalEnclosureClaim,
    GlobalMinimalityFact,
    OneRootRealPeriodWitness,
    add,
    bracket,
    period_report,
    propose_one_root_period,
    round_out,
    scale,
    sqrt_bounds,
)


def propose_one_root_enclosure(
    equation: Equation,
) -> tuple[OneRootRealPeriodWitness, DecimalEnclosureClaim] | None:
    """Propose an AGM enclosure, leaving minimality and the bracket to Lean."""
    witness = propose_one_root_period(equation)
    if witness is None:
        return None
    root = bracket(witness["root"])
    c2, c1 = Fraction(equation.b2, 4), Fraction(equation.b4, 2)
    q = add((c2, c2), root)
    a = scale(q, Fraction(-1, 2))
    b_squared = add(
        (c1, c1), add(multiply(root, q), scale(multiply(a, a), Fraction(-1)))
    )
    if b_squared[0] <= 0:
        return None
    d = add(root, scale(a, Fraction(-1)))
    bits = witness["precision_bits"]
    distance = sqrt_bounds(round_out(add(multiply(d, d), b_squared), bits), bits)
    first, second = scale(distance, Fraction(4)), scale(add(distance, d), Fraction(2))
    report = period_report(first, second, bits, witness["steps"])
    return (witness, report) if report is not None else None


def generate_real_period_one_root(
    equation: Equation, minimality: GlobalMinimalityFact
) -> tuple[OneRootRealPeriodWitness, DecimalEnclosureClaim] | None:
    """Propose the witness for the same equation as the checked minimality fact."""
    return (
        propose_one_root_enclosure(equation)
        if equation == minimality.equation
        else None
    )
