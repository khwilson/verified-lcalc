"""Propose exact doubling and height-gap data for a canonical-height check."""

from collections.abc import Sequence
from decimal import Decimal
from fractions import Fraction
from math import lcm
from typing import TypedDict

from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.torsion import Point, add

type AffineCoordinates = tuple[str, str]


class DuplicationIdentity(TypedDict):
    """Two degree-three multipliers in increasing powers of X, and a positive RHS coefficient."""

    numerator_multiplier: list[int]
    denominator_multiplier: list[int]
    constant: int


class HeightGapWitness(TypedDict):
    """Degree-seven identities with right-hand sides proportional to X^7 and Z^7."""

    x_identity: DuplicationIdentity
    z_identity: DuplicationIdentity


class DoublingTrace(TypedDict):
    """Ordered exact doubles and the recipe for the final abscissa's logarithm."""

    start: AffineCoordinates
    doublings: int
    doubles: list[AffineCoordinates | None]
    precision_bits: int
    terms: int


class CanonicalHeightWitness(TypedDict):
    """Candidate evidence for the `canonical_height_doubling` JSON object."""

    gap: HeightGapWitness
    points: list[DoublingTrace]


def duplication_identities(equation: Equation) -> HeightGapWitness | None:
    """Solve for the two Bézout identities using exact rational elimination."""
    numerator = [-equation.b8, -2 * equation.b6, -equation.b4, 0, 1]
    denominator = [equation.b6, 2 * equation.b4, equation.b2, 4, 0]
    columns = [
        [0] * i + coeffs + [0] * (3 - i)
        for coeffs in (numerator, denominator)
        for i in range(4)
    ]
    rows = [
        [Fraction(value) for value in row] + [Fraction(i == 7), Fraction(i == 0)]
        for i, row in enumerate(zip(*columns, strict=True))
    ]
    for col in range(8):
        pivot = next((i for i in range(col, 8) if rows[i][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        divisor = rows[col][col]
        rows[col] = [entry / divisor for entry in rows[col]]
        for i, row in enumerate(rows):
            if i != col and (factor := row[col]):
                rows[i] = [
                    entry - factor * normalized
                    for entry, normalized in zip(row, rows[col], strict=True)
                ]

    def clear_denominators(column: int) -> DuplicationIdentity:
        solution = [row[column] for row in rows]
        constant = lcm(*(entry.denominator for entry in solution))
        coefficients = [int(entry * constant) for entry in solution]
        return {
            "numerator_multiplier": coefficients[:4],
            "denominator_multiplier": coefficients[4:],
            "constant": constant,
        }

    return {"x_identity": clear_denominators(8), "z_identity": clear_denominators(9)}


def coordinates(point: Point) -> AffineCoordinates:
    """Encode affine rational coordinates with exact decimal integer components."""
    x, y = point
    # Decimal renders large exact integers without the interpreter's int-to-string cap.
    return (
        f"{Decimal(x.numerator)}/{Decimal(x.denominator)}",
        f"{Decimal(y.numerator)}/{Decimal(y.denominator)}",
    )


def generate_canonical_height(
    equation: Equation,
    points: Sequence[Point],
    doublings: Sequence[int],
    *,
    precision_bits: int,
) -> CanonicalHeightWitness | None:
    """Propose one exact trace per ordered input point and a shared gap witness."""
    if len(points) != len(doublings) or any(count < 0 for count in doublings):
        raise ValueError("Supply one nonnegative doubling count per point")
    if not 1 <= precision_bits <= 512:
        raise ValueError("Logarithm precision must be between 1 and 512 bits")
    gap = duplication_identities(equation)
    if gap is None:
        return None
    terms = (precision_bits + 3) // 3
    traces: list[DoublingTrace] = []
    for point, count in zip(points, doublings, strict=True):
        x, y = point
        if y * (y + equation.a1 * x + equation.a3) != (
            x**3 + equation.a2 * x**2 + equation.a4 * x + equation.a6
        ):
            return None
        doubles: list[AffineCoordinates | None] = []
        current: Point | None = point
        for _ in range(count):
            current = None if current is None else add(equation, current, current)
            doubles.append(None if current is None else coordinates(current))
        traces.append(
            {
                "start": coordinates(point),
                "doublings": count,
                "doubles": doubles,
                "precision_bits": precision_bits,
                "terms": terms,
            }
        )
    return {"gap": gap, "points": traces}
