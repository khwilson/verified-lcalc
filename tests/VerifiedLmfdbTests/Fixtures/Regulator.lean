/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdbTests.Fixtures.MordellWeilSaturation
public import VerifiedLmfdb.Verification.Regulator
import VerifiedLmfdb.Verification.CanonicalHeight

/-! # A regulator enclosure on the proved rank-one TauCeti equation

The saturation fixture gives a basis abstractly. The explicit point `(1, 1)`
is a nonzero integral multiple of its generator. A checked height upper bound
on that point therefore gives one on the generator as well.
-/

@[expose] public section

namespace VerifiedLmfdbTests.Regulator

open VerifiedLmfdb WeierstrassCurve.Affine
open VerifiedLmfdbTests.MordellWeilSaturation

open scoped Matrix

/-- The previously checked generator list, in its certificate order. -/
noncomputable def family : MwGeneratorsFact Checked.curve :=
  (Checked.certificate.mwGenerators.bind MordellWeilGeneratorsFact.free).get (by rfl)

/-- The certified basis used for the regulator, reusing the saturation result. -/
noncomputable def basis : MordellWeilBasisFact family.family.2 :=
  family.basis.get (by rfl)

private abbrev boundedPoint : E.toAffine.Point :=
  TauCeti.WorkedExamples.curveX3SubXAddOnePoint

private def gapWitness : CanonicalHeightGapWitness where
  xIdentity := ⟨[84, -76, -4, 92], [-21, 166, -27, 1], 92⟩
  zIdentity := ⟨[-16, 0, 12, 0], [27, -5, 0, -3], 92⟩

private theorem boundedPoint_height : boundedPoint.canonicalHeight ≤ 10 := by
  let gap := (verifyCanonicalHeightGap curve gapWitness).toOption.get (by rfl)
  have gap_le : gap.val ≤ 10 := by decide +kernel
  have hgap : (gap.val : ℝ) ≤ 10 := by exact_mod_cast gap_le
  have h := gap.property boundedPoint
  have hzero : boundedPoint.naiveHeight = 0 := by
    simp [boundedPoint, Point.naiveHeight_eq_logHeight₁, Point.xRep_some]
  rw [hzero, sub_zero] at h
  exact (le_abs_self _).trans (h.trans hgap)

private theorem generator_height : (point 1).canonicalHeight ≤ 10 := by
  let k := rationalCoordinate boundedPoint
  have hk : k ≠ 0 := by
    intro h
    have hp : boundedPoint ≠ 0 := by
      simp only [boundedPoint, TauCeti.WorkedExamples.curveX3SubXAddOnePoint_def]
      exact Point.some_ne_zero _
    exact hp (rationalCoordinate.injective (h.trans rationalCoordinate.map_zero.symm))
  have hm : boundedPoint = k • point 1 := by
    apply rationalCoordinate.injective
    simp [point, k]
  have hmul := congrArg Point.canonicalHeight hm
  rw [Point.canonicalHeight_zsmul] at hmul
  have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hsq : 1 ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  calc
    (point 1).canonicalHeight ≤ (k : ℝ) ^ 2 * (point 1).canonicalHeight :=
      le_mul_of_one_le_left (Point.canonicalHeight_nonneg _) hsq
    _ = boundedPoint.canonicalHeight := hmul.symm
    _ ≤ 10 := boundedPoint_height

/-- The certified Gram entry enclosure for the rank-one basis. -/
def gram (i j : Fin family.family.1) : { bounds : Numerics.RealInterval //
    bounds.Contains (E.toAffine.neronTatePairing (family.family.2 i) (family.family.2 j)) } :=
  ⟨(0, 10), by
    have hi : family.family.2 i = point 1 := rfl
    have hj : family.family.2 j = point 1 := rfl
    simpa [hi, hj, Numerics.RealInterval.Contains, neronTatePairing_self] using
      And.intro (Point.canonicalHeight_nonneg (point 1)) generator_height⟩

/-- Use the checked regulator result as the proof attachment on the same equation. -/
noncomputable def attachment : IntegralCurveProofs curve :=
  { oneAttachment with
    regulator := some ((Certification.verifyRegulator basis gram 5 5).toOption.get
      (by decide +kernel)) }

noncomputable section

certify_ec CheckedRegulator from {
    equation := curve
    discriminant := some (-368)
    generatorCount := some 1
    regulator := some { reported := 5, error := some 5 }
  } with_proofs attachment

end

end VerifiedLmfdbTests.Regulator
