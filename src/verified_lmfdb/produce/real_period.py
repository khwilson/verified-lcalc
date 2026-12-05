"""Propose rational root brackets for Lean's three-real-root period verifier."""

from fractions import Fraction
from math import isqrt

from verified_lmfdb.produce.equation import Equation


def propose_three_root_period(equation: Equation) -> dict[str, list[str] | int] | None:
    """Isolate the roots of the doubled-ordinate cubic without using the period claim."""
    b, c, d = equation.b2, 2 * equation.b4, equation.b6
    discriminant = b * b - 12 * c
    if equation.discriminant <= 0 or discriminant <= 0:
        return None

    def value(x: Fraction) -> Fraction:
        return ((4 * x + b) * x + c) * x + d

    # The two stationary points separate the three roots when the discriminant
    # is positive. Refine rational approximations until the signs separate them.
    for bits in (16, 32, 64, 128, 256):
        root = Fraction(isqrt(discriminant << (2 * bits)), 1 << bits)
        left, right = (-b - root) / 12, (-b + root) / 12
        if value(left) > 0 > value(right):
            break
    else:
        return None

    def refine(lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
        negative = value(lo) < 0
        for _ in range(56):
            middle = (lo + hi) / 2
            sign = value(middle)
            if sign == 0:
                lo, hi = (lo + middle) / 2, (middle + hi) / 2
            elif (sign < 0) == negative:
                lo = middle
            else:
                hi = middle
        return lo, hi

    bound = Fraction(2 + max(abs(b), abs(c), abs(d)))
    largest = refine(right, bound)
    middle = refine(left, right)
    smallest = refine(-bound, left)
    if not (smallest[1] < middle[0] and middle[1] < largest[0]):
        return None
    return {
        "root1": [str(endpoint) for endpoint in largest],
        "root2": [str(endpoint) for endpoint in middle],
        "root3": [str(endpoint) for endpoint in smallest],
        "steps": 6,
        "precision_bits": 64,
    }
