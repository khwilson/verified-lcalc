"""Propose analytic Sha reports for replay against the checked BSD factors."""

from dataclasses import dataclass
from fractions import Fraction
from typing import TypedDict

from verified_lmfdb.produce.canonical_height import (
    MAX_INTEGER_LENGTH,
    rational_coordinate,
)
from verified_lmfdb.produce.discriminant import prime_factors
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.numeric_recipe import (
    Interval,
    multiply,
)

REPORT_PLACES = 15


@dataclass(frozen=True)
class _Enclosure:
    equation: Equation
    reported: Fraction
    error: Fraction

    def bounds(self) -> Interval:
        return self.reported - self.error, self.reported + self.error


@dataclass(frozen=True)
class SpecialLValueFacts(_Enclosure):
    """Numerical projection of the checked Taylor leading coefficient."""

    order: int


@dataclass(frozen=True)
class RealPeriodFact(_Enclosure):
    """Numerical projection of the checked full real period."""


@dataclass(frozen=True)
class RegulatorFact(_Enclosure):
    """Numerical projection of the checked real regulator."""


@dataclass(frozen=True)
class TorsionOrderFact:
    """Numerical projection of the checked rational torsion order."""

    equation: Equation
    value: int


@dataclass(frozen=True)
class TamagawaProductFact:
    """Numerical projection of the checked Tamagawa product."""

    equation: Equation
    value: int


class RadiusJSON(TypedDict):
    """An exact radius in the existing JSON witness format."""

    error: str


class AnalyticShaJSON(TypedDict):
    """Existing JSON report keys for the enclosure route."""

    sha: int
    sha_an: str
    sha_an_evidence: RadiusJSON


class ExactAnalyticShaJSON(AnalyticShaJSON):
    """Existing JSON report keys for the exact attachment route."""

    sha_primes: list[int]


@dataclass(frozen=True)
class AnalyticShaWitness:
    """Proposed report data for a specified equation and analytic order."""

    equation: Equation
    order: int
    sha: int
    sha_an: str
    error: Fraction

    def json_fields(self) -> AnalyticShaJSON:
        """Return just the report fields to replay with the original factor evidence."""
        error = rational_coordinate(self.error)
        if error is None:
            raise ValueError("Analytic Sha radius exceeds the Lean rational limit")
        return {
            "sha": self.sha,
            "sha_an": self.sha_an,
            "sha_an_evidence": {"error": error},
        }


@dataclass(frozen=True)
class AnalyticShaFact:
    """Existing report and recentered radius projected from the checked enclosure."""

    witness: AnalyticShaWitness
    recentered_error: Fraction


@dataclass(frozen=True)
class LeanProofAttachment:
    """External reference to the curve-indexed Lean exact Sha attachment."""

    equation: Equation
    order: int
    value: int
    reference: str


@dataclass(frozen=True)
class ExactAnalyticShaReplay:
    """The report, candidate prime support, and opaque reference used in Lean replay."""

    witness: AnalyticShaWitness
    sha_primes: tuple[int, ...]
    attachment: LeanProofAttachment

    def json_fields(self) -> ExactAnalyticShaJSON:
        """Return the replay fields, leaving the proof attachment to the caller."""
        return {**self.witness.json_fields(), "sha_primes": list(self.sha_primes)}


def generate_analytic_sha_from_factors(
    leading: SpecialLValueFacts,
    torsion: TorsionOrderFact,
    period: RealPeriodFact,
    regulator: RegulatorFact,
    tamagawa: TamagawaProductFact,
) -> AnalyticShaWitness | None:
    """Propose a report containing the interval quotient from the five projections."""
    if any(
        factor.equation != leading.equation
        for factor in (torsion, period, regulator, tamagawa)
    ):
        return None
    if leading.order < 0 or min(leading.error, period.error, regulator.error) < 0:
        return None
    if torsion.value <= 0 or tamagawa.value <= 0:
        return None

    local_product = Fraction(tamagawa.value)
    den_lo, den_hi = multiply(
        multiply(period.bounds(), regulator.bounds()), (local_product, local_product)
    )
    if den_lo <= 0:
        return None
    torsion_squared = Fraction(torsion.value**2)
    lo, hi = multiply(
        multiply(leading.bounds(), (torsion_squared, torsion_squared)),
        (1 / den_hi, 1 / den_lo),
    )
    midpoint = (lo + hi) / 2
    # Avoid rendering unbounded integers and check any sign or carry after rounding.
    if abs(midpoint) >= 10 ** (MAX_INTEGER_LENGTH - REPORT_PLACES - 1):
        return None
    report = f"{midpoint:.{REPORT_PLACES}f}"
    if len(report) > MAX_INTEGER_LENGTH:
        return None
    center = Fraction(report)
    error = max(center - lo, hi - center)
    if rational_coordinate(error) is None:
        return None
    return AnalyticShaWitness(
        leading.equation,
        leading.order,
        max(1, round(midpoint)),
        report if center else "0",
        error,
    )


def generate_analytic_sha_from_attachment(
    enclosure: AnalyticShaFact, exact_attachment: LeanProofAttachment
) -> ExactAnalyticShaReplay | None:
    """Propose exact support when the checked recentered radius is strictly below one."""
    witness = enclosure.witness
    if not (
        exact_attachment.reference
        and exact_attachment.equation == witness.equation
        and exact_attachment.order == witness.order
        and exact_attachment.value == witness.sha
        and witness.sha > 0
        and 0 <= enclosure.recentered_error < 1
    ):
        return None
    primes = tuple(dict.fromkeys(prime_factors(witness.sha)))
    return ExactAnalyticShaReplay(witness, primes, exact_attachment)
