/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.Basic.Real.Basic
public import VerifiedLmfdb.Verification.EllipticCurve.RankboundQuartic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The real local condition for rankbound's quartic -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open WeierstrassCurve

/-- At the real place, positive classes are represented at infinity. A
negative class is soluble if the origin represents it or the quadratic
`x²+a*x+b` takes a nonpositive value at a negative abscissa. -/
theorem rankboundQuarticSoluble_real_iff (a b d : ℝ) (hd : d ≠ 0) :
    RankboundQuarticSoluble a b d ↔ 0 < d ∨ b ≤ 0 ∨ (0 < a ∧ 4 * b ≤ a ^ 2) := by
  rw [rankboundQuarticSoluble_iff_coordinates a b d hd, Real.isSquare_iff,
    Real.isSquare_iff]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [or_iff_right hd.not_ge, le_div_iff_of_neg hd, zero_mul,
      or_iff_right (not_lt_of_ge hd.le)]
    constructor
    · rintro (hb | ⟨x, y, z, hx, hxy, hxd⟩)
      · exact Or.inl hb
      by_cases hb : b ≤ 0
      · exact Or.inl hb
      have hxneg : x < 0 := lt_of_le_of_ne (by
        rw [hxd]
        exact mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg z)) hx
      have heq : y ^ 2 = x * (x ^ 2 + a * x + b) := by
        rw [Affine.equation_iff] at hxy
        simp only [zero_mul, add_zero] at hxy
        calc
          y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := hxy
          _ = x * (x ^ 2 + a * x + b) := by ring
      have hq : x ^ 2 + a * x + b ≤ 0 :=
        nonpos_of_mul_nonneg_right (heq ▸ sq_nonneg y) hxneg
      refine Or.inr ⟨?_, by nlinarith only [hq, sq_nonneg (2 * x + a)]⟩
      by_contra! ha
      linarith only [hq, lt_of_not_ge hb, sq_nonneg x, mul_nonneg_of_nonpos_of_nonpos ha
        hxneg.le]
    · rintro (hb | ⟨ha, hab⟩)
      · exact Or.inl hb
      let x := -a / 2
      have hx : x < 0 := by dsimp [x]; linarith
      have hq : x ^ 2 + a * x + b ≤ 0 := by dsimp [x]; nlinarith
      obtain ⟨z, hz⟩ := ((Real.isSquare_iff).mpr
        (div_nonneg_of_nonpos hx.le hd.le)).exists_sq
      have hprod : 0 ≤ x * (x ^ 2 + a * x + b) :=
        mul_nonneg_of_nonpos_of_nonpos hx.le hq
      refine Or.inr ⟨x, Real.sqrt (x * (x ^ 2 + a * x + b)), z, hx.ne, ?_, ?_⟩
      · rw [Affine.equation_iff]
        simp only [zero_mul, add_zero, Real.sq_sqrt hprod]
        ring
      · simpa only [mul_comm] using (div_eq_iff hd.ne).mp hz
  · simp [hd, hd.le]

/-- Decide the real local condition using the integer coefficients of a
rankbound witness. A zero class representative is rejected. -/
def checkRankboundQuarticReal (a b d : ℤ) : Bool :=
  decide (d ≠ 0 ∧ (0 < d ∨ b ≤ 0 ∨ (0 < a ∧ 4 * b ≤ a ^ 2)))

/-- For every nonzero class representative the integer check decides
solubility over the real completion. -/
theorem checkRankboundQuarticReal_eq_true (a b d : ℤ) (hd : d ≠ 0) :
    checkRankboundQuarticReal a b d = true ↔
      RankboundQuarticSoluble (a : ℝ) (b : ℝ) (d : ℝ) := by
  rw [rankboundQuarticSoluble_real_iff _ _ _ (by exact_mod_cast hd)]
  have hab : 4 * (b : ℝ) ≤ (a : ℝ) ^ 2 ↔ 4 * b ≤ a ^ 2 := by norm_cast
  simp [checkRankboundQuarticReal, hd, hab]

end VerifiedLmfdb.EllipticCurve
