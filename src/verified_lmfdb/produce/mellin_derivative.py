"""Propose finite Mellin quadrature schedules for replay in Lean."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, isqrt

from verified_lmfdb.produce.canonical_height import (
    MAX_INTEGER_LENGTH,
    rational_coordinate,
)
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.numeric_recipe import (
    PI_LO,
    exp_bounds,
    series_tail,
)


@dataclass(frozen=True)
class ConductorFact:
    """Numerical projection of the checked conductor."""

    equation: Equation
    value: int


@dataclass(frozen=True)
class RootNumberFact:
    """Numerical projection of the checked root number."""

    equation: Equation
    value: int


@dataclass(frozen=True)
class DirichletCoefficientsFact:
    """Values of a checked consecutive prefix starting at a₁."""

    equation: Equation
    values: tuple[int, ...]


@dataclass(frozen=True)
class MellinMomentPayload:
    """Exact report data for a single Mellin derivative order."""

    order: int
    precision_bits: int
    cutoff: int
    steps_per_unit: int
    tail_upper: str


def generate_mellin_moment(
    order: int,
    conductor: ConductorFact,
    root_number: RootNumberFact,
    coefficients: DirichletCoefficientsFact,
    *,
    max_cutoff: int,
    max_steps_per_unit: int,
    max_precision_bits: int,
) -> MellinMomentPayload | None:
    """Propose a schedule inside the requested budget with a computed upper tail."""
    if (
        root_number.equation != conductor.equation
        or coefficients.equation != conductor.equation
    ):
        return None
    if conductor.value <= 0 or root_number.value not in (-1, 1) or order < 0:
        return None
    if order >= 10**MAX_INTEGER_LENGTH:
        return None
    if max_cutoff < 2 or max_steps_per_unit < 1 or max_precision_bits < 1:
        return None

    # A vanishing Fricke factor uses only the basic grid checks in Lean.
    if root_number.value == (-1 if order % 2 == 0 else 1):
        return MellinMomentPayload(order, 1, 2, 1, "0/1")

    # Try the fixture precision first, with a finer dyadic grid available when
    # rounding the exponential makes either geometric ratio inconclusive.
    precisions = sorted({min(24, max_precision_bits), min(64, max_precision_bits)})
    for bits in precisions:
        grid = 1 << bits
        alpha_lower = 2 * PI_LO * grid / (isqrt(conductor.value * grid**2) + 1)
        cutoff = min(max_cutoff, max(2, ceil(max(12, 2 * order) / alpha_lower)))
        if 2 * order > alpha_lower * cutoff:
            continue
        q_first = exp_bounds(-alpha_lower, -alpha_lower, bits)[1]
        # Every later cell has a smaller exponential upper endpoint. The
        # first one therefore controls the prefix-series ratio on the grid.
        if series_tail(q_first, len(coefficients.values), 3) is None:
            continue
        argument = -alpha_lower * cutoff
        q_tail = exp_bounds(argument, argument, bits)[1]
        if 8 * q_tail >= 1:
            continue
        tail_upper = (
            2 * Fraction(cutoff) ** order / alpha_lower * q_tail / (1 - 8 * q_tail)
        )
        tail = rational_coordinate(tail_upper)
        if tail is not None:
            return MellinMomentPayload(order, bits, cutoff, 1, tail)
    return None
