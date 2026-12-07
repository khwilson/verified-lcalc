/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.RealIntervalCore
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import VerifiedLmfdb.Numerics.RealInterval

/-! # Exact interval evaluation of the Leibniz determinant -/

@[expose] public section

namespace VerifiedLmfdb.Numerics

/-- Enclose the signed product in one term of the Leibniz determinant formula. -/
def intervalDeterminantTerm {n : ℕ} (bounds : Fin n → Fin n → RealInterval)
    (p : Equiv.Perm (Fin n)) : RealInterval :=
  let sign := ((Equiv.Perm.sign p : ℤˣ) : ℤ)
  intervalMul (sign, sign) ((List.ofFn fun i => bounds (p i) i).foldr intervalMul (1, 1))

/-- Enclose a determinant by summing the exact rational endpoints of its signed Leibniz terms. -/
def intervalDeterminant {n : ℕ} (bounds : Fin n → Fin n → RealInterval) : RealInterval :=
  (∑ p, (intervalDeterminantTerm bounds p).1, ∑ p, (intervalDeterminantTerm bounds p).2)

private theorem intervalProduct_sound {ι : Type*} (xs : List ι) (bounds : ι → RealInterval)
    (values : ι → ℝ) (h : ∀ i, (bounds i).Contains (values i)) :
    ((xs.map bounds).foldr intervalMul (1, 1)).Contains (xs.map values).prod := by
  induction xs with
  | nil => simp [RealInterval.Contains]
  | cons i xs ih => exact intervalMul_sound _ _ _ _ (h i) ih

/-- Entrywise enclosures imply containment of the determinant of the real matrix. -/
theorem intervalDeterminant_sound {n : ℕ} (bounds : Fin n → Fin n → RealInterval)
    (M : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, (bounds i j).Contains (M i j)) :
    (intervalDeterminant bounds).Contains M.det := by
  rw [Matrix.det_apply']
  let term (p : Equiv.Perm (Fin n)) : ℝ :=
    ((Equiv.Perm.sign p : ℤˣ) : ℤ) * ∏ i, M (p i) i
  have ht (p : Equiv.Perm (Fin n)) : (intervalDeterminantTerm bounds p).Contains (term p) := by
    change (intervalMul _ _).Contains (_ * _)
    apply intervalMul_sound
    · simp [RealInterval.Contains]
    · rw [← List.prod_ofFn (f := fun i => M (p i) i)]
      simpa only [List.map_ofFn, Function.comp_id] using intervalProduct_sound (List.ofFn id)
        (fun i => bounds (p i) i) (fun i => M (p i) i) (fun i => h (p i) i)
  simp only [intervalDeterminant, RealInterval.Contains, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun p _ => (ht p).1), Finset.sum_le_sum (fun p _ => (ht p).2)⟩

/-- Enclose the absolute value of a real number by reflecting the negative part of the interval. -/
def intervalAbs (bounds : RealInterval) : RealInterval :=
  (max 0 (max bounds.1 (-bounds.2)), max |bounds.1| |bounds.2|)

/-- The absolute-value interval contains the absolute value of each enclosed real argument. -/
theorem intervalAbs_sound (bounds : RealInterval) (x : ℝ) (h : bounds.Contains x) :
    (intervalAbs bounds).Contains |x| := by
  obtain ⟨hl, hu⟩ := h
  simp only [intervalAbs, RealInterval.Contains, Rat.cast_max, Rat.cast_zero,
    Rat.cast_neg, Rat.cast_abs]
  exact ⟨max_le (abs_nonneg x) (max_le (hl.trans (le_abs_self x))
    ((neg_le_neg hu).trans (neg_le_abs x))), abs_le.mpr ⟨
      (neg_le_neg ((neg_le_abs (bounds.1 : ℝ)).trans (le_max_left _ _))).trans (by simpa using hl),
      hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩

end VerifiedLmfdb.Numerics
