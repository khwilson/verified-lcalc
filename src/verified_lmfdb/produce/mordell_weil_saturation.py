"""Propose modular left inverses for supplied Mordell–Weil observations."""

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

from verified_lmfdb.produce.discriminant import prime_factors
from verified_lmfdb.produce.equation import Equation

Matrix = tuple[tuple[int, ...], ...]
# A point may be given by exact affine coordinates or a stable Lean term reference.
Point = tuple[Fraction, Fraction] | str


@dataclass(frozen=True)
class MwGeneratorsFact:
    """External reference and identity of a Lean-checked ordered point family."""

    equation: Equation
    points: tuple[Point, ...]
    proof: str


@dataclass(frozen=True)
class SaturationPrerequisites:
    """Supplied index multiple and Lean proof references for the same family."""

    family: MwGeneratorsFact
    index_multiple: int
    annihilates: str
    independent: str


@dataclass(frozen=True)
class ObservedCoordinates:
    """Rows of the observation matrix, with columns in the family's exact order."""

    family: MwGeneratorsFact
    prime: int
    observation: str
    images: Matrix


@dataclass(frozen=True)
class SaturationCacheKey:
    """Identity of the finite data used to propose one obstruction-prime row."""

    family: MwGeneratorsFact
    index_multiple: int
    prime: int
    observation: str


@dataclass(frozen=True)
class MordellWeilPrimeCandidate:
    """Untrusted data to match to the proof of observation before Lean verifies it."""

    key: SaturationCacheKey
    images: Matrix
    left_inverse: Matrix

    @property
    def prime(self) -> int:
        """The obstruction prime for this observation."""
        return self.key.prime


@dataclass(frozen=True)
class SaturationOmission:
    """One unresolved obstruction prime and the reason it could not be proposed."""

    prime: int
    reason: Literal["missing_observation", "rank_deficient"]


@dataclass(frozen=True)
class SaturationProposal:
    """Compatible candidates and outstanding primes for an opt-in saturation run."""

    candidates: tuple[MordellWeilPrimeCandidate, ...]
    omissions: tuple[SaturationOmission, ...]


def _left_inverse(images: Matrix, columns: int, prime: int) -> Matrix | None:
    """Row-reduce [A | I] over the given field, preserving the column order."""
    dimension = len(images)
    rows = [
        [*row, *(int(i == j) for j in range(dimension))] for i, row in enumerate(images)
    ]
    for col in range(columns):
        pivot = next((i for i in range(col, dimension) if rows[i][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = pow(rows[col][col], -1, prime)
        rows[col] = [value * scale % prime for value in rows[col]]
        for i, row in enumerate(rows):
            coefficient = row[col]
            if i != col and coefficient:
                rows[i] = [
                    (value - coefficient * leading) % prime
                    for value, leading in zip(row, rows[col], strict=True)
                ]
    return tuple(tuple(row[columns:]) for row in rows[:columns])


def propose_mordell_weil_saturation(
    points: MwGeneratorsFact,
    prerequisites: SaturationPrerequisites,
    observations: Mapping[int, ObservedCoordinates],
) -> SaturationProposal:
    """Propose the available prime rows and report unresolved primes individually."""
    if prerequisites.family != points:
        raise ValueError(
            "Saturation proofs must refer to the same ordered point family"
        )
    if prerequisites.index_multiple < 1:
        raise ValueError("Saturation requires a positive index multiple")
    if not (points.proof and prerequisites.annihilates and prerequisites.independent):
        raise ValueError(
            "Saturation requires Lean references for the family and prerequisites"
        )

    columns = len(points.points)
    candidates: list[MordellWeilPrimeCandidate] = []
    omissions: list[SaturationOmission] = []
    for prime in dict.fromkeys(prime_factors(prerequisites.index_multiple)):
        observed = observations.get(prime)
        if observed is None:
            omissions.append(SaturationOmission(prime, "missing_observation"))
            continue
        if (
            observed.family != points
            or observed.prime != prime
            or not observed.observation
        ):
            raise ValueError(
                "Observation must identify the same ordered family and prime"
            )
        if any(len(row) != columns for row in observed.images):
            raise ValueError(
                "Each observation row must have one column per submitted point"
            )
        images = tuple(tuple(value % prime for value in row) for row in observed.images)
        inverse = _left_inverse(images, columns, prime)
        if inverse is None:
            omissions.append(SaturationOmission(prime, "rank_deficient"))
            continue
        key = SaturationCacheKey(
            points, prerequisites.index_multiple, prime, observed.observation
        )
        candidates.append(MordellWeilPrimeCandidate(key, images, inverse))
    return SaturationProposal(tuple(candidates), tuple(omissions))


def generate_mordell_weil_basis_from_saturation(
    points: MwGeneratorsFact,
    prerequisites: SaturationPrerequisites,
    observations: Mapping[int, ObservedCoordinates],
) -> list[MordellWeilPrimeCandidate] | None:
    """Return a complete finite proposal, or omit it when any prime is unresolved."""
    result = propose_mordell_weil_saturation(points, prerequisites, observations)
    return None if result.omissions else list(result.candidates)
