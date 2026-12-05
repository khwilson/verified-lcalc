/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Rank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-! # Rank-one saturation on the pinned TauCeti equation

The worked example proves that the rational point group of `y² = x³ - x + 1`
is isomorphic to `ℤ` and has no torsion. We take the inverse image of `1` as a
generator and use the coordinate of this same isomorphism modulo two to exercise
the finite verifier. The inverse image of `2` spans a proper sublattice
with the same rank and is detected by the same observation.
-/

@[expose] public section

noncomputable section

namespace VerifiedLmfdbTests.MordellWeilSaturation

open VerifiedLmfdb WeierstrassCurve TauCeti.WorkedExamples
open scoped Matrix

/-- The nonsingular integral equation of TauCeti's rank-one example. -/
abbrev curve := curveX3SubXAddOne

/-- The same equation over the rational numbers. -/
abbrev E : WeierstrassCurve ℚ := curve.baseChange ℚ

/-- An additive coordinate from the proved rank-one, torsion-free structure. -/
def rationalCoordinate : E.toAffine.Point ≃+ ℤ :=
  Classical.choice nonempty_addEquiv_int_point_curveX3SubXAddOne

/-- The quotient by torsion has trivial denominator submodule in this example. -/
theorem torsionBot : Submodule.torsion ℤ E.toAffine.Point = ⊥ := by
  apply Submodule.toAddSubgroup_injective
  rw [Submodule.torsion_int, torsion_curveX3SubXAddOne_eq_bot]
  rfl

/-- A coordinate on the rank-one quotient by torsion. -/
def quotientCoordinate : E.toAffine.PointModTorsion ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEqBot _ torsionBot).trans rationalCoordinate.toIntLinearEquiv

/-- The point with the specified integer coordinate in the proved rank-one group. -/
def point (k : ℤ) : E.toAffine.Point := rationalCoordinate.symm k

@[simp] private theorem pointCoordinate (k : ℤ) :
    quotientCoordinate (Submodule.Quotient.mk (point k)) = k := by
  simp [quotientCoordinate, point]

private theorem point_ne_zero {k : ℤ} (hk : k ≠ 0) : point k ≠ 0 := by
  intro h
  apply hk
  have := congrArg rationalCoordinate h
  simpa [point] using this

/-- One submitted rational point, with its affine coordinates. -/
def generators (k : ℤ) (hk : k ≠ 0) : MwGeneratorsFact curve where
  family := ⟨1, fun _ => point k⟩
  coordinates := fun _ => ((point k).xCoord, (point k).yCoord)
  correct _ := by
    obtain ⟨x, y, h, hp⟩ := Affine.Point.exists_eq_some_of_ne_zero (point_ne_zero hk)
    simp only [hp, Affine.Point.xCoord_some, Affine.Point.yCoord_some]
    exact ⟨h.1, rfl⟩

/-- Reduction modulo the chosen saturation prime in the proved integer coordinate. -/
def observation (p : ℕ) : E.toAffine.PointModTorsion →+ (Fin 1 → ZMod p) where
  toFun x _ := quotientCoordinate x
  map_zero' := by
    funext i
    change (quotientCoordinate 0 : ZMod p) = 0
    simp
  map_add' x y := by
    funext i
    change (quotientCoordinate (x + y) : ZMod p) =
      (quotientCoordinate x : ZMod p) + (quotientCoordinate y : ZMod p)
    simp

/-- A rank-one certificate with index multiple two and an explicit observed column. -/
def evidence (k : ℤ) (hk : k ≠ 0) (hk₂ : k ∣ 2) :
    MordellWeilSaturationWitness (generators k hk).family.2 where
  indexMultiple := 2
  annihilates x := by
    obtain ⟨a, ha⟩ := hk₂
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨fun _ =>
      a * quotientCoordinate x, ?_⟩
    change (∑ _ : Fin 1, (a * quotientCoordinate x) •
      (Submodule.Quotient.mk (point k) : E.toAffine.PointModTorsion)) = (2 : ℕ) • x
    rw [Fin.sum_univ_one]
    apply quotientCoordinate.injective
    simp only [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, pointCoordinate]
    change (a * quotientCoordinate x) * k = (2 : ℤ) * quotientCoordinate x
    rw [ha]
    ring
  independent := by
    change LinearIndependent ℤ
      (fun _ : Fin 1 => (Submodule.Quotient.mk (point k) : E.toAffine.PointModTorsion))
    refine linearIndependent_unique_iff.mpr fun h => hk ?_
    have h' := congrArg quotientCoordinate h
    simpa [generators] using h'
  prime p :=
    { dimension := 1
      observe := observation p.val
      images := fun _ _ => k
      images_correct := fun _ _ => by simp [generators, observation]
      leftInverse := fun _ _ => 1 }

/-- The fixture's saturation attachment uses the generator of the proved rank-one group. -/
def oneAttachment : IntegralCurveProofs curve where
  algebraicRank := some (.ofFinrankEq 1 finrank_point_curveX3SubXAddOne)
  mordellWeilSaturation := some ⟨generators 1 one_ne_zero,
    evidence 1 one_ne_zero (one_dvd _)⟩

example : (evidence 1 one_ne_zero (one_dvd _)).valid = true := by decide +kernel

certify_ec Checked from { equation := curve, generatorCount := some 1 }
  with_proofs oneAttachment

/-- The doubled point has full rank and a proved index multiple, yet fails saturation. -/
def twiceAttachment : IntegralCurveProofs curve where
  algebraicRank := some (.ofFinrankEq 1 finrank_point_curveX3SubXAddOne)
  mordellWeilSaturation := some ⟨generators 2 two_ne_zero, evidence 2 two_ne_zero dvd_rfl⟩

end VerifiedLmfdbTests.MordellWeilSaturation
