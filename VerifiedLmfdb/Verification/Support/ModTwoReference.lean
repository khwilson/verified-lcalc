/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.ResidualImageLabels

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import VerifiedLmfdb.Verification.Support.GaloisImage

/-! # The four mod-two reference subgroups -/

@[expose] public section

open scoped Matrix

namespace VerifiedLmfdb.ModTwoReference

/-- Matrices acting on two-dimensional binary column vectors. -/
abbrev GL₂ := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)

private abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def upper : GL₂ :=
  ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩

private def lower : GL₂ :=
  ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩

private def cycle : GL₂ :=
  ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩

private theorem eq_closure_of_card {H : Subgroup GL₂} {s : Set GL₂}
    (h : H ≤ Subgroup.closure s) (hc : Nat.card (Subgroup.closure s) ≤ Nat.card H) :
    H = Subgroup.closure s := by
  apply SetLike.coe_injective
  exact Set.eq_of_subset_of_ncard_le h hc (Set.toFinite _)

/-- A subgroup of order one is the reference group for `2Cs`. -/
theorem trivial (H : Subgroup GL₂) (h : Nat.card H = 1) :
    H = residualImageReferenceGroup 2 [(1, 0, 0, 1)] := by
  unfold residualImageReferenceGroup
  have hset : {g : GL₂ | galoisMatrixRow g ∈ [(1, 0, 0, 1)]} = {1} := by
    ext g
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff]
    exact ⟨fun e => galoisMatrixRow_injective e, fun e => e ▸ rfl⟩
  rw [hset, Subgroup.closure_singleton_one, Subgroup.eq_bot_iff_forall]
  intro g hg
  have hp := pow_card_eq_one' (x := (⟨g, hg⟩ : H))
  rw [h, pow_one] at hp
  exact congrArg Subtype.val hp

private theorem card_closure_singleton_le (g : GL₂) (n : ℕ) (hn : 0 < n) (h : g ^ n = 1) :
    Nat.card (Subgroup.closure {g}) ≤ n := by
  rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
  exact Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one h)

/-- A subgroup of order two fixing the first coordinate vector is the reference group for `2B`. -/
theorem fixedFirst (H : Subgroup GL₂) (h : Nat.card H = 2)
    (hf : ∀ g ∈ H, (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![1, 0] = ![1, 0]) :
    H = residualImageReferenceGroup 2 [(1, 1, 0, 1)] := by
  unfold residualImageReferenceGroup
  have hs : {g : GL₂ | galoisMatrixRow g ∈ [(1, 1, 0, 1)]} = {upper} := by
    ext g
    exact ⟨fun e => galoisMatrixRow_injective (List.mem_singleton.mp e),
      fun e => e ▸ by decide⟩
  rw [hs]
  have hc := card_closure_singleton_le upper 2 (by decide) (by decide)
  refine eq_closure_of_card ?_ (by rwa [h])
  intro g hg
  have hm : ∀ m : Mat, m.det ≠ 0 → m *ᵥ ![1, 0] = ![1, 0] →
      m = 1 ∨ m = !![1, 1; 0, 1] := by decide
  rcases hm (g : Mat) (Matrix.GeneralLinearGroup.det g).ne_zero (hf g hg) with h₁ | h₂
  · rw [show g = 1 from Units.ext h₁]
    exact (Subgroup.closure {upper}).one_mem
  · rw [show g = upper from Units.ext h₂]
    exact Subgroup.subset_closure (by simp)

/-- A subgroup of order three is the reference group for `2Cn`. -/
theorem cyclicThree (H : Subgroup GL₂) (h : Nat.card H = 3) :
    H = residualImageReferenceGroup 2 [(0, 1, 1, 1)] := by
  unfold residualImageReferenceGroup
  have hs : {g : GL₂ | galoisMatrixRow g ∈ [(0, 1, 1, 1)]} = {cycle} := by
    ext g
    exact ⟨fun e => galoisMatrixRow_injective (List.mem_singleton.mp e),
      fun e => e ▸ by decide⟩
  rw [hs]
  have hc := card_closure_singleton_le cycle 3 (by decide) (by decide)
  refine eq_closure_of_card ?_ (by rwa [h])
  intro g hg
  have hm : ∀ m : Mat, m.det ≠ 0 → m ^ 3 = 1 →
      m = 1 ∨ m = !![0, 1; 1, 1] ∨ m = !![1, 1; 1, 0] := by decide
  have hp : (g : Mat) ^ 3 = 1 := by
    have he := pow_card_eq_one' (x := (⟨g, hg⟩ : H))
    rw [h] at he
    exact congrArg (fun a : H => (a.val : Mat)) he
  rcases hm (g : Mat) (Matrix.GeneralLinearGroup.det g).ne_zero hp with h₁ | h₂ | h₃
  · rw [show g = 1 from Units.ext h₁]
    exact (Subgroup.closure {cycle}).one_mem
  · rw [show g = cycle from Units.ext h₂]
    exact Subgroup.subset_closure (by simp)
  · have hi : cycle⁻¹ ∈ Subgroup.closure ({cycle} : Set GL₂) :=
      Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    rw [show g = cycle⁻¹ from Units.ext h₃]
    exact hi

/-- A subgroup of order six is the reference group for `2G`. -/
theorem full (H : Subgroup GL₂) (h : Nat.card H = 6) :
    H = residualImageReferenceGroup 2 [(1, 1, 0, 1), (1, 0, 1, 1)] := by
  unfold residualImageReferenceGroup
  apply eq_closure_of_card
  · intro g _
    let S := residualImageReferenceGroup 2 [(1, 1, 0, 1), (1, 0, 1, 1)]
    change g ∈ S
    have hu : upper ∈ S := Subgroup.subset_closure (by decide)
    have hl : lower ∈ S := Subgroup.subset_closure (by decide)
    have hm : ∀ m : Mat, m.det ≠ 0 → m = 1 ∨ m = !![1, 1; 0, 1] ∨ m = !![1, 0; 1, 1] ∨
        m = !![0, 1; 1, 1] ∨ m = !![1, 1; 1, 0] ∨ m = !![0, 1; 1, 0] := by decide
    rcases hm (g : Mat) (Matrix.GeneralLinearGroup.det g).ne_zero with
      h₁ | h₂ | h₃ | h₄ | h₅ | h₆
    · rw [show g = 1 from Units.ext h₁]
      exact S.one_mem
    · rw [show g = upper from Units.ext h₂]
      exact hu
    · rw [show g = lower from Units.ext h₃]
      exact hl
    · rw [show g = upper * lower from Units.ext (h₄.trans (by decide))]
      exact S.mul_mem hu hl
    · rw [show g = lower * upper from Units.ext (h₅.trans (by decide))]
      exact S.mul_mem hl hu
    · rw [show g = upper * lower * upper from Units.ext (h₆.trans (by decide))]
      exact S.mul_mem (S.mul_mem hu hl) hu
  · rw [h]
    have hGL : Nat.card GL₂ = 6 := by
      rw [Matrix.card_GL_field, ZMod.card]
      decide
    rw [← hGL]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end VerifiedLmfdb.ModTwoReference
