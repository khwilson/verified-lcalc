/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
-- The public checker reduces to this exact arithmetic during kernel replay.
public import VerifiedLmfdb.Numerics.IntervalDeterminant
-- The rank-one witness composition reduces both replay checkers in the kernel.
public import VerifiedLmfdb.Verification.CanonicalHeight
public import VerifiedLmfdb.Verification.MordellWeilSaturation
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-! # Regulator verification from checked bases or rank zero -/

@[expose] public section

namespace VerifiedLmfdb.Certification

open Numerics
open WeierstrassCurve.Affine

/-- Check a report against the determinant enclosure of the Néron–Tate Gram matrix of a
checked Mordell–Weil basis. The rational arithmetic uses only the entry enclosures and report. -/
def verifyRegulator {W : WeierstrassCurve ℚ} [W.IsElliptic] {n : ℕ}
    {points : Fin n → W.toAffine.Point}
    (basis : MordellWeilBasisFact points)
    (gram : (i j : Fin n) → {bounds : RealInterval //
      bounds.Contains (W.toAffine.neronTatePairing (points i) (points j))})
    (reported error : ℚ) : Except String (RegulatorFact W) := by
  let bounds := intervalAbs (intervalDeterminant (fun i j => (gram i j).val))
  if h : 0 ≤ error ∧ reported - error ≤ bounds.1 ∧ bounds.2 ≤ reported + error then
    have hdet : (intervalDeterminant (fun i j => (gram i j).val)).Contains
        (neronTateGramMatrix W basis.basis).det := by
      apply intervalDeterminant_sound
      intro i j
      rw [neronTateGramMatrix_apply, ← basis.correct i, ← basis.correct j,
        neronTatePairingModTorsion_mk]
      exact (gram i j).property
    have hreg : bounds.Contains W.toAffine.regulator := by
      rw [regulator_eq_abs_det_neronTateGramMatrix W basis.basis]
      exact intervalAbs_sound _ _ hdet
    have hlo : (reported : ℝ) - (error : ℝ) ≤ (bounds.1 : ℝ) := by exact_mod_cast h.2.1
    have hhi : (bounds.2 : ℝ) ≤ (reported : ℝ) + (error : ℝ) := by exact_mod_cast h.2.2
    have within : |W.toAffine.regulator - (reported : ℝ)| ≤ (error : ℝ) :=
      abs_le.mpr ⟨by linarith [hlo.trans hreg.1], by linarith [hreg.2.trans hhi]⟩
    exact .ok ⟨⟨reported, error, h.1, within, none⟩, h.1, within⟩
  else
    exact .error "Regulator report has a negative radius or does not contain the checked enclosure"

/-- Check the rank-one regulator using the canonical-height enclosure of its exact basis point. -/
def verifyRankOneRegulator {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {points : Fin 1 → W.toAffine.Point} (basis : MordellWeilBasisFact points)
    (height : CanonicalHeightFact points) (reported error : ℚ) :
    Except String (RegulatorFact W) := by
  let lower := height.reported 0 - height.error 0
  let upper := height.reported 0 + height.error 0
  refine verifyRegulator basis (fun i j => ⟨(lower, upper), ?_⟩) reported error
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hi, hj, neronTatePairing_self]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (height.within_error 0)
  change (lower : ℝ) ≤ (points 0).canonicalHeight ∧ (points 0).canonicalHeight ≤ (upper : ℝ)
  simp only [lower, upper, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith, by linarith⟩

/-- Replay a saved saturation witness and a height doubling trace on the same indexed generator,
then check the rank-one regulator report. The returned Fact is suitable for `with_proofs`. -/
noncomputable def verifyRankOneRegulatorFromWitnesses {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] {points : Fin 1 → (curve.baseChange ℚ).toAffine.Point}
    (saturation : MordellWeilSaturationWitness points) (trace : CanonicalHeightDoublingWitness)
    (heightReported heightError reported error : ℚ) :
    Except String (RegulatorFact (curve.baseChange ℚ)) := do
  let basis ← verifyMordellWeilSaturation saturation
  let height ← verifyCanonicalHeightDoubling points trace (fun _ => heightReported)
    (fun _ => heightError)
  verifyRankOneRegulator basis height reported error

/-- Check that a regulator report with a nonnegative radius encloses one. -/
def rankZeroRegulatorValid (reported error : ℚ) : Bool :=
  decide (0 ≤ error ∧ |(1 : ℚ) - reported| ≤ error)

/-- A zero rank of the rational point module gives regulator one. -/
theorem regulator_eq_one_of_finrank_eq_zero (W : WeierstrassCurve ℚ)
    [W.toAffine.IsElliptic] (h : Module.finrank ℤ W.toAffine.Point = 0) :
    W.toAffine.regulator = 1 := by
  have hquot : Module.finrank ℤ
      (WeierstrassCurve.Affine.PointModTorsion W.toAffine) = 0 := by
    rw [finrank_quotient_eq_of_le_torsion le_rfl]
    exact h
  exact WeierstrassCurve.Affine.regulator_eq_one_of_finrank_eq_zero
    (W := W.toAffine) hquot

/-- A rational report check gives an enclosure of the actual regulator. -/
theorem regulator_within_error_of_valid (W : WeierstrassCurve ℚ)
    [W.toAffine.IsElliptic] (reported error : Rat)
    (hreg : W.toAffine.regulator = 1)
    (h : decide (0 ≤ error ∧ |(1 : Rat) - reported| ≤ error) = true) :
    |W.toAffine.regulator - (reported : ℝ)| ≤ (error : ℝ) := by
  rw [hreg]
  have h' : |(1 : Rat) - reported| ≤ error := (of_decide_eq_true h).2
  exact_mod_cast h'

/-- Construct regulator facts when the checked algebraic rank is zero. -/
def rankZeroRegulatorFacts (W : WeierstrassCurve ℚ) [W.toAffine.IsElliptic]
    (reported error : ℚ) (hzero : Module.finrank ℤ W.toAffine.Point = 0)
    (hvalid : rankZeroRegulatorValid reported error = true) : RegulatorFacts W := by
  have hreg := regulator_eq_one_of_finrank_eq_zero W hzero
  exact ⟨reported, error, (of_decide_eq_true hvalid).1,
    regulator_within_error_of_valid W reported error hreg hvalid, some ⟨1, hreg⟩⟩

end VerifiedLmfdb.Certification
