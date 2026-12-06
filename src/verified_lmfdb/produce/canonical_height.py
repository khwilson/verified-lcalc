"""Propose exact doubling and height-gap data for a canonical-height check."""

import json
from collections.abc import Sequence
from decimal import Decimal
from fractions import Fraction
from math import lcm
from typing import TypedDict

from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.torsion import Point, add

type AffineCoordinates = tuple[str, str]

# Keep the proposal within the limits of CurveDataJson and CertificateJson.
MAX_ROWS = 256
MAX_DOUBLES = 256
MAX_INTEGER_LENGTH = 512
MAX_RATIONAL_COMPONENT_LENGTH = 8192
MAX_RATIONAL_LENGTH = 16384
MAX_JSON_BYTES = 2 * 1024 * 1024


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


def rational_coordinate(value: Fraction) -> str | None:
    """Encode a rational if both it and its components fit the Lean reader."""
    # Decimal renders large exact integers without the interpreter's int-to-string cap.
    numerator = str(Decimal(value.numerator))
    denominator = str(Decimal(value.denominator))
    if max(len(numerator), len(denominator)) > MAX_RATIONAL_COMPONENT_LENGTH:
        return None
    encoded = f"{numerator}/{denominator}"
    return encoded if len(encoded) <= MAX_RATIONAL_LENGTH else None


def coordinates(point: Point) -> AffineCoordinates | None:
    """Encode affine rational coordinates if they fit the witness format."""
    x, y = map(rational_coordinate, point)
    return (x, y) if x is not None and y is not None else None


def generate_canonical_height(
    equation: Equation,
    points: Sequence[Point],
    doublings: Sequence[int],
    *,
    precision_bits: int,
) -> CanonicalHeightWitness | None:
    """Propose exact ordered traces and a shared gap, or omit unreplayable data."""
    if len(points) != len(doublings) or any(count < 0 for count in doublings):
        raise ValueError("Supply one nonnegative doubling count per point")
    if not 1 <= precision_bits <= 512:
        raise ValueError("Logarithm precision must be between 1 and 512 bits")
    if len(points) > MAX_ROWS or any(count > MAX_DOUBLES for count in doublings):
        return None
    gap = duplication_identities(equation)
    if gap is None:
        return None
    for identity in (gap["x_identity"], gap["z_identity"]):
        coefficients = [
            *identity["numerator_multiplier"],
            *identity["denominator_multiplier"],
            identity["constant"],
        ]
        if any(len(str(Decimal(value))) > MAX_INTEGER_LENGTH for value in coefficients):
            return None
    terms = (precision_bits + 3) // 3
    traces: list[DoublingTrace] = []
    witness: CanonicalHeightWitness = {"gap": gap, "points": traces}
    # The enclosing request can add other fields. Limit this object on its own.
    witness_bytes = len(json.dumps(witness).encode())
    for point, count in zip(points, doublings, strict=True):
        start = coordinates(point)
        if start is None:
            return None
        x, y = point
        if y * (y + equation.a1 * x + equation.a3) != (
            x**3 + equation.a2 * x**2 + equation.a4 * x + equation.a6
        ):
            return None
        doubles: list[AffineCoordinates | None] = []
        current: Point | None = point
        for _ in range(count):
            current = None if current is None else add(equation, current, current)
            encoded = None if current is None else coordinates(current)
            if current is not None and encoded is None:
                return None
            doubles.append(encoded)
        row = DoublingTrace(
            start=start,
            doublings=count,
            doubles=doubles,
            precision_bits=precision_bits,
            terms=terms,
        )
        witness_bytes += len(json.dumps(row).encode()) + (2 if traces else 0)
        if witness_bytes > MAX_JSON_BYTES:
            return None
        traces.append(row)
    return witness
