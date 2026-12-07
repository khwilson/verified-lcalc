"""Construct exact candidates for the existing finite rank payload checker.

The nonpositive exponential evaluator mirrors the low-precision branch of
David Ledvinka's Apache-2.0 implementation in Lean
(`VerifiedLmfdb/Upstream/LedvinkaExponentialCore.lean`, Mathlib PR #45193,
revision 9c80a26d5b6a5b4ec14d6db0aba596463c6b281f).
Only Lean establishes correctness of a returned payload.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, isqrt
from typing import Any

from verified_lmfdb.produce.equation import Equation, primes

BITS = 53
GRID = 1 << BITS
PI_LO = Fraction(314159265358979323846, 10**20)
PI_HI = Fraction(314159265358979323847, 10**20)
MAX_DERIVATIVE_CUTOFF = 64

type Interval = tuple[Fraction, Fraction]


def encode_rat(q: Fraction) -> str:
    """Serialize an exact rational in the rank JSON format."""
    return f"{q.numerator}/{q.denominator}"


def encode_interval(bounds: Interval) -> list[str]:
    """Serialize the two endpoints of a closed interval."""
    return [encode_rat(bound) for bound in bounds]


def round_interval(lo: Fraction, hi: Fraction) -> Interval:
    """Match Lean's outward rounding on the fixed dyadic grid."""
    return Fraction(lo * GRID // 1, GRID), Fraction(ceil(hi * GRID), GRID)


def multiply(left: Interval, right: Interval) -> Interval:
    """Give the extrema of interval endpoint products."""
    endpoints = [x * y for x in left for y in right]
    return min(endpoints), max(endpoints)


def exp_grid(value: Fraction, bits: int = BITS) -> Interval:
    """Mirror the checked exponential kernel for a nonpositive dyadic argument."""
    grid = 1 << bits
    if not value:
        return Fraction(1), Fraction(1)
    if value > 0 or value.denominator & (value.denominator - 1):
        raise ValueError("Expected a nonpositive dyadic argument")
    num = -value.numerator
    zeros = (num & -num).bit_length() - 1
    num >>= zeros
    exponent = value.denominator.bit_length() - 1 - zeros
    magnitude = num.bit_length() - exponent
    if magnitude <= -(bits + 1):
        return Fraction(grid - 1, grid), Fraction(1)
    if magnitude > (bits + 1).bit_length() or -value >= bits + 1:
        return Fraction(0), Fraction(1, grid)

    target = bits + 16
    reduction = max(2, isqrt(target) // 2)
    squarings = max(0, magnitude + reduction)
    working = target + squarings
    exponent = max(0, exponent + squarings)
    num >>= max(0, exponent - working)
    exponent = min(exponent, working)
    scale = 1 << working
    # The summed integer log2s bound the factorial as in expFactorialBits.
    factorial_bits = 0
    omitted = 0
    while omitted * reduction + factorial_bits < working + 1:
        omitted += 1
        factorial_bits += omitted.bit_length() - 1
    partial = scale
    for k in range(omitted - 1, 0, -1):
        partial = scale + ((num * partial) >> exponent) // k
    lower = scale * scale // (partial + 5)
    error = 6
    for _ in range(squarings):
        lower, error = (
            (lower * lower) >> working,
            ((2 * lower * error + error * error) >> working) + 2,
        )
    shift = working - bits
    upper = min(((lower + error - 1) >> shift) + 1, grid)
    return Fraction(lower >> shift, grid), Fraction(upper, grid)


def exp_bounds(lo: Fraction, hi: Fraction, bits: int = BITS) -> Interval:
    """Round the arguments before running Lean's dyadic exponential recipe."""
    grid = 1 << bits
    left = Fraction(lo * grid // 1, grid)
    right = Fraction(ceil(hi * grid), grid)
    return exp_grid(left, bits)[0], exp_grid(right, bits)[1]


def series_tail(q: Fraction, terms: int, power: int) -> Fraction | None:
    """Return the same ratio-tested polynomial-geometric tail submitted to Lean."""
    ratio = q * Fraction(terms + 2, terms + 1) ** power
    if ratio >= 1:
        return None
    return (terms + 1) ** power * q ** (terms + 1) / (1 - ratio)


def log_bounds(t: Fraction) -> Interval:
    """Mirror the checker's eight-term atanh logarithm enclosure."""
    y = (t - 1) / (t + 1)
    lo = 2 * sum((y ** (2 * k + 1) / (2 * k + 1) for k in range(8)), Fraction())
    return round_interval(lo, lo + 2 * y**17 / (1 - y * y))


def derivative_finite(
    coefficients: list[int], alpha: Interval, steps: int, cutoff: int
) -> Interval | None:
    """Replay the fixed quadrature cells on a dyadic grid in Python."""
    al, ah = alpha
    lo = hi = Fraction()
    for j in range(steps * (cutoff - 1)):
        left = 1 + Fraction(j, steps)
        right = 1 + Fraction(j + 1, steps)
        q = exp_bounds(-ah * right, -al * left)
        remainder = series_tail(q[1], len(coefficients), 3)
        if remainder is None:
            return None
        poly = (Fraction(0), Fraction(0))
        for coefficient in reversed(coefficients):
            lower, upper = multiply(q, poly)
            poly = round_interval(lower + coefficient, upper + coefficient)
        lower, upper = multiply(q, poly)
        integrand = multiply(
            (log_bounds(left)[0], log_bounds(right)[1]),
            (lower - remainder, upper + remainder),
        )
        cell_lo, cell_hi = round_interval(integrand[0] / steps, integrand[1] / steps)
        lo += cell_lo
        hi += cell_hi
    return lo, hi


@dataclass(frozen=True)
class RankRecipe:
    """A candidate and a value interval derived from its checked payload formula."""

    body: dict[str, Any]
    special_bounds: Interval
    prime_rows: list[list[int]]

    @property
    def order(self) -> int:
        return int(self.body["rank"])


def rank_recipe(
    ainvs: list[int],
    conductor: int,
    sign: int,
    terms: int,
    steps: int = 0,
    cutoff: int = 0,
) -> RankRecipe | None:
    """Construct a single rank-zero or rank-one payload from its recipe parameters."""
    root = isqrt(conductor * GRID**2)
    al = 2 * PI_LO * GRID / (root + 1)
    ah = 2 * PI_HI * GRID / root
    equation = Equation(*ainvs)
    traces = {p: equation.ap(p) for p in primes(terms)}
    coefficients = equation.an(terms + 1, prime_traces=traces)[1:]
    evaluator: dict[str, Any] = {"alpha": encode_interval((al, ah))}
    if sign == 1:
        q = exp_bounds(-al, -al)[1]
        remainder = series_tail(q, terms, 2)
        if remainder is None:
            return None
        tail = 2 * remainder
        lo = hi = Fraction()
        for n, coefficient in enumerate(coefficients, 1):
            weight = Fraction(2 * coefficient, n)
            lower, upper = multiply((weight, weight), exp_bounds(-ah * n, -al * n))
            lo += lower
            hi += upper
        box = lo - tail, hi + tail
        special = box
        evaluator["geometric_upper"] = encode_rat(q)
    else:
        if al * cutoff < 2:
            return None
        q = exp_bounds(-al * cutoff, -al * cutoff)[1]
        if 8 * q >= 1:
            return None
        tail = 2 * cutoff / al * q / (1 - 8 * q)
        finite = derivative_finite(coefficients, (al, ah), steps, cutoff)
        if finite is None:
            return None
        box = finite[0] - tail, finite[1] + tail
        special = multiply((2 * al, 2 * ah), box)
        evaluator["finite"] = encode_interval(finite)
    if box[0] <= 0 <= box[1]:
        return None
    evaluator["tail"] = encode_rat(tail)
    return RankRecipe(
        {
            "schema": "lcalc.ec-rank.v1",
            "subject": {"ainvs": list(map(str, ainvs)), "conductor": str(conductor)},
            "parameters": {
                "precision_bits": str(BITS),
                "terms": str(terms),
                "steps_per_unit": str(steps),
                "cutoff": str(cutoff),
            },
            "rank": "0" if sign == 1 else "1",
            "coefficients": list(map(str, coefficients)),
            "enclosure": {"real": encode_interval(box), "imag": ["0/1", "0/1"]},
            "evaluator": evaluator,
        },
        special,
        [[p, a] for p, a in traces.items()],
    )


def choose_rank_recipe(
    ainvs: list[int], conductor: int, sign: int
) -> RankRecipe | None:
    """Choose a bounded schedule from exponential decay and the functional-equation sign."""
    if conductor <= 0 or sign not in (1, -1):
        return None
    al = 2 * PI_LO * GRID / (isqrt(conductor * GRID**2) + 1)
    if sign == 1:
        return rank_recipe(ainvs, conductor, sign, min(128, max(8, ceil(40 / al))))
    terms = min(128, max(24, ceil(20 / al)))
    preferred = max(8, ceil(12 / al))
    schedules = [(steps, preferred) for steps in (2, 4, 8) if preferred <= 32]
    # Try shorter integrals before refining the grid. Lean still checks the
    # resulting tail and whether the final enclosure excludes zero.
    cutoffs = sorted(
        {
            min(MAX_DERIVATIVE_CUTOFF, max(8, ceil(scale / al)))
            for scale in (6, 8, 10, 12)
        }
        - ({preferred} if preferred <= 32 else set())
    )
    schedules.extend((steps, cutoff) for steps in (2, 4, 8) for cutoff in cutoffs)
    for steps, cutoff in schedules:
        recipe = rank_recipe(ainvs, conductor, sign, terms, steps, cutoff)
        if recipe is not None:
            return recipe
    return None
