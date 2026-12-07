"""Propose rational root brackets for Lean’s real-period verifiers."""

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, isqrt
from typing import TypedDict

from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.numeric_recipe import PI_HI, PI_LO, Interval, multiply


class OneRootRealPeriodWitness(TypedDict):
    """Sign-changing bracket and AGM schedule on a one-root curve."""

    root: list[str]
    steps: int
    precision_bits: int


class ThreeRootRealPeriodWitness(TypedDict):
    """Three ordered sign-changing brackets and the AGM schedule."""

    root1: list[str]
    root2: list[str]
    root3: list[str]
    steps: int
    precision_bits: int


@dataclass(frozen=True)
class GlobalMinimalityFact:
    """Equation projection of an independently checked global minimality fact."""

    equation: Equation


@dataclass(frozen=True)
class DecimalEnclosureClaim:
    """Finite decimal center and exact error to submit for Lean replay."""

    reported: str
    error: Fraction


def bracket(endpoints: list[str]) -> Interval:
    """Read the exact rational endpoints of a generated bracket."""
    lo, hi = endpoints
    return Fraction(lo), Fraction(hi)


def add(left: Interval, right: Interval) -> Interval:
    """Add lower and upper endpoints of rational intervals."""
    return left[0] + right[0], left[1] + right[1]


def scale(bounds: Interval, scalar: Fraction) -> Interval:
    """Multiply an interval by a rational scalar, ordering the result."""
    lo, hi = bounds[0] * scalar, bounds[1] * scalar
    return min(lo, hi), max(lo, hi)


def round_out(bounds: Interval, bits: int) -> Interval:
    """Round a rational interval outward to the dyadic grid."""
    grid = 1 << bits
    return Fraction(bounds[0] * grid // 1, grid), Fraction(ceil(bounds[1] * grid), grid)


def sqrt_bounds(bounds: Interval, bits: int) -> Interval:
    """Round nonnegative square-root endpoints outward without floating point."""
    grid = 1 << bits
    lo = isqrt(max(0, bounds[0] * grid**2 // 1))
    hi_input = max(0, ceil(bounds[1] * grid**2))
    hi = isqrt(hi_input)
    return Fraction(lo, grid), Fraction(hi + (hi**2 < hi_input), grid)


def period_report(
    first: Interval, second: Interval, bits: int, steps: int
) -> DecimalEnclosureClaim | None:
    """Propose an enclosure of twice pi divided by the AGM of two square roots."""
    g, m = (sqrt_bounds(round_out(bounds, bits), bits) for bounds in (first, second))
    if g[0] <= 0 or m[0] <= 0:
        return None
    for _ in range(steps):
        g, m = (
            sqrt_bounds(multiply(g, m), bits),
            round_out(scale(add(g, m), Fraction(1, 2)), bits),
        )
    lo = 2 * PI_LO / (m[1] if steps else max(g[1], m[1]))
    hi = 2 * PI_HI / (g[0] if steps else min(g[0], m[0]))
    text = f"{(lo + hi) / 2:.15f}"
    center = Fraction(text)
    return DecimalEnclosureClaim(text, max(center - lo, hi - center))


def _refine(
    value: Callable[[Fraction], Fraction], lo: Fraction, hi: Fraction
) -> tuple[Fraction, Fraction]:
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


def propose_three_root_period(equation: Equation) -> ThreeRootRealPeriodWitness | None:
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

    bound = Fraction(2 + max(abs(b), abs(c), abs(d)))
    largest = _refine(value, right, bound)
    middle = _refine(value, left, right)
    smallest = _refine(value, -bound, left)
    if not (smallest[1] < middle[0] and middle[1] < largest[0]):
        return None
    return {
        "root1": [str(endpoint) for endpoint in largest],
        "root2": [str(endpoint) for endpoint in middle],
        "root3": [str(endpoint) for endpoint in smallest],
        "steps": 6,
        "precision_bits": 64,
    }


def propose_one_root_period(equation: Equation) -> OneRootRealPeriodWitness | None:
    """Isolate the real root of the negative-discriminant two-division cubic."""
    if equation.discriminant >= 0:
        return None
    b, c, d = equation.b2, 2 * equation.b4, equation.b6

    def value(x: Fraction) -> Fraction:
        return ((4 * x + b) * x + c) * x + d

    bound = Fraction(2 + max(abs(b), abs(c), abs(d)))
    lo, hi = _refine(value, -bound, bound)
    return {
        "root": [str(lo), str(hi)],
        "steps": 6,
        "precision_bits": 64,
    }
