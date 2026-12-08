/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-! # Roots of the two-division polynomial and nonzero two-torsion -/

public section

open Polynomial
open scoped WeierstrassCurve

namespace VerifiedLmfdb.TwoTorsionRoots

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  [twoF : NeZero (2 : F)] [twoK : NeZero (2 : K)] (E : WeierstrassCurve F) [elliptic : E.IsElliptic]

/-- The points over `K` killed by two. -/
abbrev Torsion := AddSubgroup.torsionBy (E⁄K).toAffine.Point (2 : ℤ)

/-- The nonidentity points over `K` killed by two. -/
abbrev Nonzero := {P : Torsion (K := K) E // P ≠ 0}

omit [DecidableEq K] twoF elliptic in
private theorem root_iff (x : K) :
    x ∈ E.Ψ₂Sq.rootSet K ↔ (E⁄K).twoTorsionPolynomial.toPoly.IsRoot x := by
  rw [Polynomial.mem_rootSet', ← Polynomial.eval_map_algebraMap, ← IsRoot.def,
    ← WeierstrassCurve.map_Ψ₂Sq, WeierstrassCurve.Ψ₂Sq_eq]
  apply and_iff_right
  have h := Cubic.natDegree_of_a_ne_zero (P := (E⁄K).twoTorsionPolynomial)
    (by
      change (4 : K) ≠ 0
      rw [show (4 : K) = 2 ^ 2 by ring]
      exact pow_ne_zero 2 (NeZero.out (n := (2 : K))))
  intro he
  change (E⁄K).twoTorsionPolynomial.toPoly = 0 at he
  rw [he, Polynomial.natDegree_zero] at h
  exact (by decide : (0 : ℕ) ≠ 3) h

omit twoF elliptic in
private theorem xCoord_mem (P : Nonzero (K := K) E) :
    P.val.val.xCoord ∈ E.Ψ₂Sq.rootSet K := by
  obtain ⟨⟨P, htwo⟩, hne⟩ := P
  change (2 : ℤ) • P = 0 at htwo
  rw [two_zsmul] at htwo
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    simpa only [Subtype.coe_mk, WeierstrassCurve.Affine.Point.xCoord_some] using
      (root_iff E x).mpr
        (WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h htwo)

omit twoF twoK elliptic in
private theorem xCoord_injective :
    Function.Injective (fun P : Nonzero (K := K) E => P.val.val.xCoord) := by
  rintro ⟨⟨P, hP⟩, hP₀⟩ ⟨⟨Q, hQ⟩, hQ₀⟩ h
  change (2 : ℤ) • P = 0 at hP
  change (2 : ℤ) • Q = 0 at hQ
  rw [two_zsmul] at hP hQ
  cases P with
  | zero => exact (hP₀ rfl).elim
  | some x y hy =>
    cases Q with
    | zero => exact (hQ₀ rfl).elim
    | some u v hv =>
      simp only [WeierstrassCurve.Affine.Point.xCoord_some] at h
      subst u
      have hψ := (WeierstrassCurve.Affine.Point.some_add_self_eq_zero_iff hy).mp hP
      have hyv := WeierstrassCurve.Affine.Y_eq_of_evalEval_polynomialY_eq_zero hy.left hψ hv.left
      subst v
      rfl

/-- A nonidentity two-torsion point is determined by its abscissa, and every root is attained. -/
noncomputable def equivRoots : Nonzero (K := K) E ≃ E.Ψ₂Sq.rootSet K :=
  Equiv.ofBijective (fun P : Nonzero (K := K) E =>
    (⟨P.val.val.xCoord, xCoord_mem E P⟩ : E.Ψ₂Sq.rootSet K)) <| by
    refine ⟨fun _ _ h => xCoord_injective E (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨y, h, htwo⟩ := (WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_iff
      (W := (E⁄K).toAffine) twoK ((E⁄K).isUnit_Δ.ne_zero) (x.val : K)).mp
        ((root_iff (K := K) E x.val).mp x.property)
    let P := WeierstrassCurve.Affine.Point.some x.val y h
    refine ⟨⟨⟨P, ?_⟩, ?_⟩, ?_⟩
    · change (2 : ℤ) • P = 0
      rwa [two_zsmul]
    · intro h₀
      exact WeierstrassCurve.Affine.Point.some_ne_zero h (congrArg Subtype.val h₀)
    · exact Subtype.ext (WeierstrassCurve.Affine.Point.xCoord_some h)

omit twoF in
/-- The equivalence to roots reads the abscissa. -/
@[simp]
theorem equivRoots_val (P : Nonzero (K := K) E) :
    (equivRoots E P).val = P.val.val.xCoord := by
  simp [equivRoots, Equiv.ofBijective]

omit elliptic in
/-- The two-torsion cubic has degree three in characteristic different from two. -/
theorem natDegree : E.Ψ₂Sq.natDegree = 3 := by
  rw [WeierstrassCurve.Ψ₂Sq_eq, Cubic.natDegree_of_a_ne_zero]
  change (4 : F) ≠ 0
  rw [show (4 : F) = 2 ^ 2 by ring]
  exact pow_ne_zero 2 (NeZero.out (n := (2 : F)))

omit elliptic in
/-- The two-division polynomial discriminant is sixteen times the curve discriminant. -/
theorem discr : E.Ψ₂Sq.discr = 16 * E.Δ := by
  rw [WeierstrassCurve.Ψ₂Sq_eq, Cubic.toPoly_discr, E.twoTorsionPolynomial_discr]
  change (4 : F) ≠ 0
  rw [show (4 : F) = 2 ^ 2 by ring]
  exact pow_ne_zero 2 (NeZero.out (n := (2 : F)))

/-- The two-division polynomial of a nonsingular curve is separable. -/
theorem separable : E.Ψ₂Sq.Separable := by
  have hp : E.Ψ₂Sq ≠ 0 := by
    intro h
    simpa [h] using natDegree E
  apply (Polynomial.discr_ne_zero_iff hp).mp
  rw [discr]
  rw [show (16 : F) = 2 ^ 4 by ring]
  exact mul_ne_zero (pow_ne_zero 4 (NeZero.out (n := (2 : F)))) E.isUnit_Δ.ne_zero

omit twoF twoK elliptic in
/-- The abscissa of an affine torsion point is transported by the same field automorphism. -/
theorem action_xCoord (σ : K ≃ₐ[F] K) (P : Torsion (K := K) E) :
    (↑(Multiplicative.toAdd (E.torsionGaloisAction 2 σ) P) : (E⁄K).toAffine.Point).xCoord =
      σ P.val.xCoord := by
  rw [WeierstrassCurve.torsionGaloisAction_apply_coe, WeierstrassCurve.pointGaloisAction_apply]
  cases P.val with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
  | some x y h => simp [WeierstrassCurve.Affine.Point.map_some]

/-- All four points killed by two lie over the splitting field of the two-division cubic. -/
theorem card_torsion [DecidableEq E.Ψ₂Sq.SplittingField] :
    Nat.card (Torsion (K := E.Ψ₂Sq.SplittingField) E) = 4 := by
  let D := E.Ψ₂Sq.SplittingField
  let : NeZero (2 : D) :=
    ⟨fun h => twoF.out ((algebraMap F D).injective (by rwa [map_ofNat, map_zero]))⟩
  let e := equivRoots (K := D) E
  have hn : Nat.card (E.Ψ₂Sq.rootSet D) = 3 := by
    classical
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree (separable E)
      (SplittingField.splits E.Ψ₂Sq), natDegree E]
  let : Finite (Nonzero (K := D) E) := Finite.of_injective e e.injective
  rw [← Nat.card_congr (Equiv.optionSubtypeNe (0 : Torsion (K := D) E)), Finite.card_option,
    Nat.card_congr e, hn]

/-- The Galois action on the four points is faithful because their abscissas generate the field. -/
theorem faithful [DecidableEq E.Ψ₂Sq.SplittingField] :
    Function.Injective (E.torsionGaloisAction (K := E.Ψ₂Sq.SplittingField) 2) := by
  let D := E.Ψ₂Sq.SplittingField
  let : NeZero (2 : D) :=
    ⟨fun h => twoF.out ((algebraMap F D).injective (by rwa [map_ofNat, map_zero]))⟩
  intro σ τ h
  apply Polynomial.Gal.ext
  intro x hx
  obtain ⟨P, hP⟩ := (equivRoots (K := D) E).surjective ⟨x, hx⟩
  have hr : P.val.val.xCoord = x := congrArg Subtype.val hP
  have hσ := action_xCoord E σ P.val
  have hτ := action_xCoord E τ P.val
  rw [h, hr] at hσ
  rw [hr] at hτ
  exact hσ.symm.trans hτ

end VerifiedLmfdb.TwoTorsionRoots
