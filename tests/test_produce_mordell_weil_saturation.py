"""Exercise modular proposals and replay them through the Lean saturation route."""

import os
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.mordell_weil_saturation import (
    Matrix,
    MordellWeilPrimeCandidate,
    MwGeneratorsFact,
    ObservedCoordinates,
    SaturationOmission,
    SaturationPrerequisites,
    generate_mordell_weil_basis_from_saturation,
    propose_mordell_weil_saturation,
)

CURVE = Equation(0, 0, 0, -1, 1)
FAMILY = MwGeneratorsFact(CURVE, ("MordellWeilSaturation.point 1",), "generators 1")
PREREQUISITES = SaturationPrerequisites(FAMILY, 2, "annihilates", "independent")
OBSERVATION = ObservedCoordinates(FAMILY, 2, "observation 2", ((1,),))


def test_saturation_keeps_compatible_rows_when_an_obstruction_is_unresolved() -> None:
    prerequisites = replace(PREREQUISITES, index_multiple=2**2 * 3 * 5)
    observations = {
        2: OBSERVATION,
        5: replace(OBSERVATION, prime=5, observation="observation 5", images=((10,),)),
    }
    proposal = propose_mordell_weil_saturation(FAMILY, prerequisites, observations)
    assert [row.prime for row in proposal.candidates] == [2]
    assert proposal.candidates[0].key.index_multiple == prerequisites.index_multiple
    assert proposal.omissions == (
        SaturationOmission(3, "missing_observation"),
        SaturationOmission(5, "rank_deficient"),
    )
    assert (
        generate_mordell_weil_basis_from_saturation(FAMILY, prerequisites, observations)
        is None
    )
    assert (
        generate_mordell_weil_basis_from_saturation(
            FAMILY, replace(prerequisites, index_multiple=1), {}
        )
        == []
    )


def test_saturation_inverse_uses_the_original_column_order() -> None:
    points = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(1)))
    family = replace(FAMILY, points=points)
    prerequisites = replace(PREREQUISITES, family=family, index_multiple=5)
    observed = ObservedCoordinates(
        family, 5, "observation 5", ((0, -2), (3, 2), (4, 4))
    )
    rows = generate_mordell_weil_basis_from_saturation(
        family, prerequisites, {5: observed}
    )
    assert rows is not None
    (row,) = rows
    assert row.images == ((0, 3), (3, 2), (4, 4))
    assert row.left_inverse == ((2, 2, 0), (2, 0, 0))
    assert row.key.family.points == points

    reordered = replace(family, points=tuple(reversed(points)))
    with pytest.raises(ValueError, match="same ordered family"):
        propose_mordell_weil_saturation(
            reordered, replace(prerequisites, family=reordered), {5: observed}
        )
    with pytest.raises(ValueError, match="one column per submitted point"):
        propose_mordell_weil_saturation(
            family, prerequisites, {5: replace(observed, images=((3,),))}
        )


def matrix_literal(matrix: Matrix) -> str:
    """Render the nonempty matrices in this fixture as exact Lean literals."""
    return "!![" + "; ".join(", ".join(map(str, row)) for row in matrix) + "]"


def replay(
    tmp_path: Path, row: MordellWeilPrimeCandidate | None, *, doubled: bool = False
) -> None:
    term = (
        "none"
        if row is None
        else (
            f"if p.val = {row.prime} then some "
            f"({matrix_literal(row.images)}, {matrix_literal(row.left_inverse)}) else none"
        )
    )
    if doubled:
        source = "evidence 2 two_ne_zero dvd_rfl"
        generators = "generators 2 two_ne_zero"
    else:
        source = "evidence 1 one_ne_zero (one_dvd _)"
        generators = "generators 1 one_ne_zero"
    path = tmp_path / "ReplaySaturation.lean"
    path.write_text(
        f"""import VerifiedLmfdbTests.Fixtures.MordellWeilSaturation
import VerifiedLmfdb.Verification.MordellWeilSaturation

open Lean Elab Command VerifiedLmfdb
open VerifiedLmfdbTests.MordellWeilSaturation
open scoped Matrix

noncomputable section

abbrev source := {source}

def proposals (p : (source.indexMultiple : ℕ).primeFactors) :
    Option (Matrix (Fin (source.prime p).dimension) (Fin 1) (ZMod p.val) ×
      Matrix (Fin 1) (Fin (source.prime p).dimension) (ZMod p.val)) :=
  {term}

private theorem onlyObstruction (p : (source.indexMultiple : ℕ).primeFactors) :
    p = ⟨2, by decide +kernel⟩ := by
  apply Subtype.ext
  have hp := p.property
  change p.val ∈ (2 : ℕ).primeFactors at hp
  simpa only [Nat.prime_two.primeFactors, Finset.mem_singleton] using hp

theorem covers (p : (source.indexMultiple : ℕ).primeFactors) : (proposals p).isSome := by
  obtain rfl := onlyObstruction p
  first | decide +kernel | fail "Candidate is missing an obstruction prime"

theorem matchesImages (p : (source.indexMultiple : ℕ).primeFactors) :
    ((proposals p).get (covers p)).1 = (source.prime p).images := by
  obtain rfl := onlyObstruction p
  ext i j
  change Fin 1 at i
  rw [Fin.eq_zero i, Fin.eq_zero j]
  first | rfl | decide +kernel | fail "Candidate differs from the proved observation"

def generated : IntegralCurveProofs curve where
  mordellWeilSaturation := some ⟨{generators},
    source.withFiniteMatrices proposals covers matchesImages⟩

certify_ec Generated from {{ equation := curve, generatorCount := some 1 }}
  with_proofs generated

-- Reuse the already checked basis without invoking a producer or a verifier.
def savedFamily : MwGeneratorsFact Generated.curve :=
  (Generated.certificate.mwGenerators.bind MordellWeilGeneratorsFact.free).get (by rfl)
def savedBasis : MordellWeilBasisFact savedFamily.family.2 := savedFamily.basis.get (by rfl)

run_cmd do
  for name in [``MordellWeilSaturationWitness.withFiniteMatrices, ``savedBasis] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected saturation axiom: {{ax}}"
""",
        encoding="utf-8",
    )
    invoke([str(path)])


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_generated_saturation_replay_rejects_forgery_and_missing_primes(
    tmp_path: Path,
) -> None:
    rows = generate_mordell_weil_basis_from_saturation(
        FAMILY, PREREQUISITES, {2: OBSERVATION}
    )
    assert rows is not None
    (row,) = rows
    replay(tmp_path, row)
    with pytest.raises(ValueError, match="missing an obstruction prime"):
        replay(tmp_path, None)
    with pytest.raises(ValueError, match="differs from the proved observation"):
        replay(tmp_path, replace(row, images=((0,),)))
    with pytest.raises(ValueError, match="mordell_weil_saturation_valid"):
        replay(tmp_path, replace(row, left_inverse=((0,),)))

    doubled = replace(
        FAMILY, points=("MordellWeilSaturation.point 2",), proof="generators 2"
    )
    doubled_proofs = replace(PREREQUISITES, family=doubled)
    observed = replace(OBSERVATION, family=doubled, images=((0,),))
    assert (
        generate_mordell_weil_basis_from_saturation(
            doubled, doubled_proofs, {2: observed}
        )
        is None
    )
    # Even if a caller supplies an inverse, the real zero observation cannot be inverted.
    with pytest.raises(ValueError, match="mordell_weil_saturation_valid"):
        replay(tmp_path, replace(row, images=((0,),)), doubled=True)
