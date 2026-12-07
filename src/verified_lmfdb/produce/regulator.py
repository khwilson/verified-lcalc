"""Propose a rank-one regulator report from a matched basis and height."""

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import TypedDict

from verified_lmfdb.produce.canonical_height import (
    MAX_INTEGER_LENGTH,
    rational_coordinate,
)
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.knowl import Report, Status
from verified_lmfdb.produce.mordell_weil_saturation import MwGeneratorsFact
from verified_lmfdb.produce.numeric_recipe import Interval
from verified_lmfdb.produce.torsion import Point

REPORT_PLACES = 15


@dataclass(frozen=True)
class MordellWeilSaturationWitness:
    """The exact ordered point family and reference to its saved Lean saturation witness."""

    family: MwGeneratorsFact
    reference: str

    def matches(self, equation: Equation) -> bool:
        """The rank-one route requires a stored witness for exactly one point."""
        return (
            self.family.equation == equation
            and len(self.family.points) == 1
            and bool(self.family.proof)
            and bool(self.reference)
        )


@dataclass(frozen=True)
class CanonicalHeightFact:
    """A saved height report and replay reference for a specified affine point."""

    equation: Equation
    point: Point
    reported: Fraction
    error: Fraction
    reference: str

    def matches(self, basis: MordellWeilSaturationWitness) -> bool:
        """Match the full affine point and equation before reusing its height."""
        return (
            self.equation == basis.family.equation
            and basis.family.points == (self.point,)
            and self.error >= 0
            and bool(self.reference)
        )


class RegulatorEvidenceJSON(TypedDict):
    """Exact error in the existing regulator report format."""

    error: str


class RegulatorJSON(TypedDict):
    """The numerical fields to replay with the regulator proof attachment."""

    regulator: str
    regulator_evidence: RegulatorEvidenceJSON


@dataclass(frozen=True)
class RankOneRegulatorReplay:
    """A report together with the saved input evidence required to verify it."""

    basis: MordellWeilSaturationWitness
    height: CanonicalHeightFact
    gram: Interval
    reported: Fraction
    error: Fraction

    def json_fields(self) -> RegulatorJSON:
        """Return the report for `certify_ec`, with the proofs passed separately."""
        error = rational_coordinate(self.error)
        if error is None:
            raise ValueError("Regulator radius exceeds the Lean rational limit")
        return {
            "regulator": f"{self.reported:.{REPORT_PLACES}f}",
            "regulator_evidence": {"error": error},
        }


def generate_regulator_rank_one(
    basis_witness: MordellWeilSaturationWitness,
    height: CanonicalHeightFact,
) -> tuple[Interval, Fraction, Fraction] | None:
    """Propose the Gram interval and an outward report for its absolute determinant."""
    if not (basis_witness.matches(height.equation) and height.matches(basis_witness)):
        return None
    lo, hi = height.reported - height.error, height.reported + height.error
    reg_lo = Fraction(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))
    reg_hi = max(abs(lo), abs(hi))
    midpoint = (reg_lo + reg_hi) / 2
    if midpoint >= 10 ** (MAX_INTEGER_LENGTH - REPORT_PLACES - 1):
        return None
    text = f"{midpoint:.{REPORT_PLACES}f}"
    if len(text) > MAX_INTEGER_LENGTH:
        return None
    center = Fraction(text)
    radius = max(center - reg_lo, reg_hi - center)
    if rational_coordinate(radius) is None:
        return None
    return (lo, hi), center, radius


def select_rank_one_regulator(
    equation: Equation,
    *,
    saved_basis: MordellWeilSaturationWitness | None = None,
    saved_height: CanonicalHeightFact | None = None,
    generate_basis: Callable[[], MordellWeilSaturationWitness | None] | None = None,
    generate_height: Callable[
        [MordellWeilSaturationWitness], CanonicalHeightFact | None
    ]
    | None = None,
) -> RankOneRegulatorReplay | Report:
    """Reuse the saved basis and height before calling either eligible producer."""
    basis = saved_basis
    if (basis is None or not basis.matches(equation)) and generate_basis is not None:
        basis = generate_basis()
    if basis is None or not basis.matches(equation):
        return Report(Status.NOT_ATTEMPTED, "no matching rank-one basis witness")

    height = saved_height
    if (height is None or not height.matches(basis)) and generate_height is not None:
        height = generate_height(basis)
    if height is None or not height.matches(basis):
        return Report(Status.NOT_ATTEMPTED, "no matching canonical-height witness")

    proposal = generate_regulator_rank_one(basis, height)
    if proposal is None:
        return Report(
            Status.NOT_ATTEMPTED, "regulator enclosure exceeds the replay format"
        )
    gram, reported, error = proposal
    return RankOneRegulatorReplay(basis, height, gram, reported, error)
