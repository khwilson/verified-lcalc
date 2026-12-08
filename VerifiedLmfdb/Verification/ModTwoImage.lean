/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Certificate.Witnesses.EllipticWitness
public import VerifiedLmfdb.Verification.Support.ModTwoCubic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.FieldTheory.GaloisGroups.Cubic
import VerifiedLmfdb.Verification.Support.ModTwoReference

/-!
# Certifying the full residual image at two

The submitted finite arithmetic identifies the factorization type. The faithful coordinate action
on the four points over the cubic's splitting field identifies the exact matrix image.
-/

open Polynomial
open scoped Matrix WeierstrassCurve

namespace VerifiedLmfdb

namespace ModTwoImage

noncomputable section

variable (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]

private abbrev E := curve.baseChange ℚ
private abbrev K := (E curve).Ψ₂Sq.SplittingField

local instance : DecidableEq (K curve) := Classical.decEq _

private abbrev T := TwoTorsionRoots.Torsion (K := K curve) (E curve)

local instance : Module (ZMod 2) (T curve) := AddSubgroup.torsionBy.zmodModule

private abbrev Basis := Module.Basis (Fin 2) (ZMod 2) (T curve)

private theorem card_torsion : Nat.card (T curve) = 4 := TwoTorsionRoots.card_torsion (E curve)

private theorem basisFrom (P : T curve) (hP : P ≠ 0) :
    ∃ b : Basis curve, b 0 = P := by
  have : Finite (T curve) := Nat.finite_of_card_ne_zero (by rw [card_torsion]; decide)
  have : Fintype (T curve) := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod 2) (T curve) = 2 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := T curve)
    rw [← Nat.card_eq_fintype_card (α := T curve), card_torsion, ZMod.card] at h
    exact h.symm
  have hdim' : 1 < Module.finrank (ZMod 2) (T curve) := by rw [hdim]; decide
  obtain ⟨Q, hQ⟩ := exists_linearIndependent_pair_of_one_lt_finrank hdim' hP
  let b := basisOfLinearIndependentOfCardEqFinrank hQ (by simpa using hdim.symm)
  exact ⟨b, by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]⟩

private theorem someBasis : Nonempty (Basis curve) := by
  have : Finite (T curve) := Nat.finite_of_card_ne_zero (by rw [card_torsion]; decide)
  have : Nontrivial (T curve) := (Finite.one_lt_card_iff_nontrivial).mp (by
    rw [card_torsion]
    decide)
  obtain ⟨P, hP⟩ := exists_ne (0 : T curve)
  obtain ⟨b, _⟩ := basisFrom curve P hP
  exact ⟨b⟩

private def linearAction : (K curve ≃ₐ[ℚ] K curve) →* (T curve ≃ₗ[ZMod 2] T curve) where
  toFun σ :=
    let f := Multiplicative.toAdd ((E curve).torsionGaloisAction 2 σ)
    f.toLinearEquiv (ZMod.map_smul f)
  map_one' := by
    apply LinearEquiv.ext
    intro P
    change Multiplicative.toAdd ((E curve).torsionGaloisAction 2 1) P = P
    rw [map_one, toAdd_one, AddAut.zero_apply]
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro P
    change Multiplicative.toAdd ((E curve).torsionGaloisAction 2 (σ * τ)) P =
      Multiplicative.toAdd ((E curve).torsionGaloisAction 2 σ)
        (Multiplicative.toAdd ((E curve).torsionGaloisAction 2 τ) P)
    rw [map_mul, toAdd_mul, AddAut.add_apply]

private noncomputable def representation (b : Basis curve) :
    (K curve ≃ₐ[ℚ] K curve) →* ModTwoReference.GL₂ :=
  (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (T curve)).symm.toMonoidHom.comp
      (linearAction curve))

omit [(curve.baseChange ℚ).IsElliptic] in
private theorem representation_action (b : Basis curve) (σ : K curve ≃ₐ[ℚ] K curve)
    (P : T curve) :
    b.equivFun (Multiplicative.toAdd ((E curve).torsionGaloisAction 2 σ) P) =
      (representation curve b σ : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ b.equivFun P := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact (LinearMap.toMatrix_mulVec_repr b b ((linearAction curve σ).toLinearMap) P).symm

private theorem representation_injective (b : Basis curve) :
    Function.Injective (representation curve b) := by
  intro σ τ h
  apply TwoTorsionRoots.faithful (E curve)
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro P
  apply b.equivFun.injective
  rw [representation_action, representation_action, h]

private theorem card_range (b : Basis curve) :
    Nat.card (representation curve b).range = Nat.card (E curve).Ψ₂Sq.Gal :=
  Nat.card_range_of_injective (representation_injective curve b)

private theorem spec_of_range (label : String) (rows : List (ℕ × ℕ × ℕ × ℕ))
    (hl : residualImageLabelGenerators label = some (2, rows)) (b : Basis curve)
    (hr : (representation curve b).range = residualImageReferenceGroup 2 rows) :
    ModTwoImageSpec curve label := by
  refine ⟨card_torsion curve, rows, hl, b, fun g => ?_⟩
  rw [← hr]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, representation_action curve b σ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, Units.ext ?_⟩
    ext i j
    have h := (representation_action curve b σ (b j)).symm.trans (hσ (b j))
    have hj : b.equivFun (b j) = Pi.single j 1 := by
      funext k
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    rw [hj, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i

private theorem fixed_torsion_of_root {r : ℚ} (hr : (E curve).Ψ₂Sq.IsRoot r) :
    ∃ P : T curve, P ≠ 0 ∧ ∀ σ : K curve ≃ₐ[ℚ] K curve,
      Multiplicative.toAdd ((E curve).torsionGaloisAction 2 σ) P = P := by
  let x : (E curve).Ψ₂Sq.rootSet (K curve) := ⟨algebraMap ℚ (K curve) r, by
    apply (Polynomial.mem_rootSet_of_ne ((E curve).separable_Ψ₂Sq (by norm_num)).ne_zero).mpr
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hr, map_zero]⟩
  let e := TwoTorsionRoots.equivRoots (K := K curve) (E curve)
  let P := e.symm x
  refine ⟨P.val, P.property, fun σ => ?_⟩
  let f := Multiplicative.toAdd ((E curve).torsionGaloisAction 2 σ)
  have hf : f P.val ≠ 0 := fun hn => P.property (f.injective (hn.trans (map_zero f).symm))
  have hp : P.val.val.xCoord = x.val := (TwoTorsionRoots.equivRoots_val _ P).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply x))
  have hq : (⟨f P.val, hf⟩ : TwoTorsionRoots.Nonzero (K := K curve) (E curve)) = P := by
    apply e.injective
    apply Subtype.ext
    rw [TwoTorsionRoots.equivRoots_val, TwoTorsionRoots.equivRoots_val]
    change (↑(f P.val) : ((E curve)⁄(K curve)).toAffine.Point).xCoord = P.val.val.xCoord
    rw [TwoTorsionRoots.action_xCoord, hp]
    exact σ.commutes r
  exact congrArg Subtype.val hq

omit [(curve.baseChange ℚ).IsElliptic] in
private theorem fixed_first (b : Basis curve) (h : ∀ σ : K curve ≃ₐ[ℚ] K curve,
    Multiplicative.toAdd ((E curve).torsionGaloisAction 2 σ) (b 0) = b 0) :
    ∀ g ∈ (representation curve b).range, (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![1, 0] =
      ![1, 0] := by
  rintro _ ⟨σ, rfl⟩
  have he : b.equivFun (b 0) = ![1, 0] := by
    funext i
    fin_cases i <;> simp [Module.Basis.equivFun_self]
  simpa only [h, he] using (representation_action curve b σ (b 0)).symm

private theorem trivial_spec (h : (E curve).Ψ₂Sq.Splits) : ModTwoImageSpec curve "2Cs" := by
  obtain ⟨b⟩ := someBasis curve
  let : Unique (E curve).Ψ₂Sq.Gal := Gal.uniqueGalOfSplits _ h
  exact spec_of_range curve _ _ rfl b (ModTwoReference.trivial _ (by
    rw [card_range, Nat.card_of_subsingleton (1 : (E curve).Ψ₂Sq.Gal)]))

private theorem quadratic_spec {r : ℚ} (h : ModTwoCubic.linearQuadraticChecks curve r = true) :
    ModTwoImageSpec curve "2B" := by
  obtain ⟨hr, hc⟩ := ModTwoCubic.linearQuadratic_card curve h
  obtain ⟨P, hP, hfix⟩ := fixed_torsion_of_root curve hr
  obtain ⟨b, hb⟩ := basisFrom curve P hP
  exact spec_of_range curve _ _ rfl b (ModTwoReference.fixedFirst _ (by rwa [card_range])
    (fixed_first curve b (by simpa only [hb] using hfix)))

private theorem cyclic_spec (hi : Irreducible (E curve).Ψ₂Sq)
    (hs : IsSquare (16 * (E curve).Δ)) : ModTwoImageSpec curve "2Cn" := by
  have hchar : ringChar ℚ ≠ 2 := by simp
  have hl := (TauCeti.hasGaloisLabel_three_zero_iff (f := (E curve).Ψ₂Sq) hchar).mpr
    ⟨(E curve).separable_Ψ₂Sq (by norm_num), hi, (E curve).natDegree_Ψ₂Sq (by norm_num),
      (TwoTorsionRoots.discr (E curve)) ▸ hs⟩
  obtain ⟨b⟩ := someBasis curve
  exact spec_of_range curve _ _ rfl b (ModTwoReference.cyclicThree _ (by
    rw [card_range, hl.natCard_gal, TauCeti.natCard_referenceSubgroup_three_zero]))

private theorem full_spec (hi : Irreducible (E curve).Ψ₂Sq)
    (hs : ¬ IsSquare (16 * (E curve).Δ)) : ModTwoImageSpec curve "2G" := by
  have hchar : ringChar ℚ ≠ 2 := by simp
  have hl := (TauCeti.hasGaloisLabel_three_one_iff (f := (E curve).Ψ₂Sq) hchar).mpr
    ⟨hi, (E curve).natDegree_Ψ₂Sq (by norm_num), (TwoTorsionRoots.discr (E curve)) ▸ hs⟩
  obtain ⟨b⟩ := someBasis curve
  exact spec_of_range curve _ _ rfl b (ModTwoReference.full _ (by
    rw [card_range, hl.natCard_gal, TauCeti.natCard_referenceSubgroup_three_one]))

end

end ModTwoImage

/-- Check the finite cubic evidence and compare the derived subgroup with the supplied label. -/
@[expose] public def verifyModTwoImage {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (witness : ModTwoImageWitness) :
    Except String (ModTwoImageFact curve) := do
  let fact : ModTwoImageFact curve ← match witness.cubic with
    | .split r s t =>
      if h : ModTwoCubic.splitChecks curve r s t = true then
        pure ⟨"2Cs", by
          exact ModTwoImage.trivial_spec curve (ModTwoCubic.splits_of_checks curve h)⟩
      else throw "the proposed roots do not give a distinct split factorization"
    | .linearQuadratic r =>
      if h : ModTwoCubic.linearQuadraticChecks curve r = true then
        pure ⟨"2B", by exact ModTwoImage.quadratic_spec curve h⟩
      else throw "the proposed linear and irreducible quadratic factors failed"
    | .irreducible p =>
      if h : p.elim (ModTwoCubic.noRationalRoot curve) (ModTwoCubic.noRootMod curve) = true then
        let hi := ModTwoCubic.irreducible_of_noRoot curve p h
        if hs : IsSquare (16 * (curve.baseChange ℚ).Δ) then
          pure ⟨"2Cn", by exact ModTwoImage.cyclic_spec curve hi hs⟩
        else pure ⟨"2G", by exact ModTwoImage.full_spec curve hi hs⟩
      else throw "the proposed irreducibility check failed"
  if fact.label = witness.label then return fact
  else throw s!"the proposed mod-two label disagrees with the checked label {fact.label}"

end VerifiedLmfdb
