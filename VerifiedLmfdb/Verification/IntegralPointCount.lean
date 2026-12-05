/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.Algebraic
public import VerifiedLmfdb.Verification.CurveData
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.ZMod.Basic

/-! # Complete integral-point counts from supplied abscissa support -/

public section

namespace VerifiedLmfdb

open EllipticWitness WeierstrassCurve

/-- Construct empty integral abscissa support from an affine reduction obstruction. -/
@[expose] def IntegralXSupport.ofNoAffinePointsMod {curve : WeierstrassCurve ℤ} {m : ℕ}
    (h : ∀ x y : ZMod m, ¬ (curve.baseChange (ZMod m)).toAffine.Equation x y) :
    IntegralXSupport curve where
  xs := []
  covers _ _ hy := False.elim (h _ _ (hy.map (Int.castRingHom (ZMod m))))

/-- All candidate pairs in the fibers of the supplied seeds, with duplicates removed. -/
@[expose] def integralFiberSolutions (curve : WeierstrassCurve ℤ) (seeds : List (ℤ × ℤ)) :
    Finset (ℤ × ℤ) :=
  seeds.toFinset.biUnion fun p => (integralYFiber curve p.1 p.2).image (p.1, ·)

/-- Checked seeds and exhaustive abscissa support characterize the set of all integral solutions. -/
theorem mem_integralFiberSolutions_iff {curve : WeierstrassCurve ℤ} {seeds : List (ℤ × ℤ)}
    (valid : affineCoordinatesValid curve seeds = true) (support : IntegralXSupport curve)
    (hs : support.xs ⊆ seeds.map Prod.fst) (p : ℤ × ℤ) :
    p ∈ integralFiberSolutions curve seeds ↔ curve.toAffine.Equation p.1 p.2 := by
  simp only [integralFiberSolutions, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, y, hy, rfl⟩
    exact (mem_integralYFiber_iff (affineCoordinatesValid_sound curve seeds valid _ _ hq) _).mp hy
  · intro hp
    obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (hs (support.covers _ _ hp))
    refine ⟨q, hq, p.2, ?_, Prod.ext hqx rfl⟩
    rw [← hqx] at hp
    exact (mem_integralYFiber_iff (affineCoordinatesValid_sound curve seeds valid _ _ hq) _).mpr hp

/-- The checked complete union of fibers counts the curve's affine integral points. -/
theorem integralPoints_finite_and_natCard_eq_fiber_count {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] {seeds : List (ℤ × ℤ)}
    (valid : affineCoordinatesValid curve seeds = true) (support : IntegralXSupport curve)
    (hs : support.xs ⊆ seeds.map Prod.fst) :
    Finite curve.integralPoints ∧
      Nat.card curve.integralPoints = (integralFiberSolutions curve seeds).card := by
  let mem := mem_integralFiberSolutions_iff valid support hs
  let point (p : integralFiberSolutions curve seeds) : curve.integralPoints :=
    ⟨curve.pointOfIntegralSolution p.val.1 p.val.2 ((mem _).mp p.property),
      curve.pointOfIntegralSolution_mem _ _ _⟩
  have injective : Function.Injective point := by
    intro p q hpq
    have h := congrArg Subtype.val hpq
    simp only [point, pointOfIntegralSolution_eq_some, Affine.Point.some.injEq] at h
    exact Subtype.ext (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
  have surjective : Function.Surjective point := by
    rintro ⟨P, hP⟩
    obtain ⟨x, y, h, rfl⟩ := (curve.mem_integralPoints_iff P).mp hP
    exact ⟨⟨(x, y), (mem _).mpr h⟩, rfl⟩
  let e := Equiv.ofBijective point ⟨injective, surjective⟩
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e.symm

/-- Check every affine pair in the finite residue ring and return empty support on success. -/
@[expose] def emptyIntegralSupportAt (curve : WeierstrassCurve ℤ) (m : ℕ) [NeZero m] :
    Option { support : IntegralXSupport curve // support.xs = [] } := by
  let W := (curve.baseChange (ZMod m)).toAffine
  letI (x y : ZMod m) : Decidable (¬ W.Equation x y) :=
    decidable_of_iff _ (not_congr (W.equation_iff x y)).symm
  exact if h : ∀ x y : ZMod m, ¬ W.Equation x y then
    some ⟨IntegralXSupport.ofNoAffinePointsMod h, rfl⟩
  else none

/-- Certify that the affine integral-point set is empty by ruling out every affine solution at
one of the supported moduli 2, 3 or 4. The reported count must be zero. -/
@[expose] def verifyEmptyIntegralPointsFromCongruenceObstruction {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (modulus : ℕ) (reportedCount : ℕ) :
    Except String (CompleteIntegralPointFacts curve) := do
  let candidate ← match modulus with
    | 2 => pure (emptyIntegralSupportAt curve 2)
    | 3 => pure (emptyIntegralSupportAt curve 3)
    | 4 => pure (emptyIntegralSupportAt curve 4)
    | _ => throw "Unsupported integral-point obstruction modulus"
  let some support := candidate | throw "The residue ring has an affine solution"
  if hcount : reportedCount = 0 then
    have valid : affineCoordinatesValid curve [] = true := rfl
    have covers : support.val.xs ⊆ ([] : List (ℤ × ℤ)).map Prod.fst := by
      rw [support.property]
      exact List.nil_subset _
    have hcard : (integralFiberSolutions curve []).card = reportedCount := hcount.symm
    let exactCard := integralPoints_finite_and_natCard_eq_fiber_count valid support.val covers
    return ⟨support.val, integralFiberSolutions curve [], mem_integralFiberSolutions_iff
      valid support.val covers, reportedCount, hcard, exactCard.1, exactCard.2.trans hcard⟩
  else throw "An affine congruence obstruction requires reported count zero"

end VerifiedLmfdb
