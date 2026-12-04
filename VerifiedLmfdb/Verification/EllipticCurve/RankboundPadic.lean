/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import VerifiedLmfdb.Verification.EllipticCurve.RankboundQuartic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two p-adic charts for rankbound's quartic -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

/-- Rankbound clears the denominator of the descent quartic by multiplying
by `d²`. The resulting binary quartic has integral coefficients. -/
def rankboundClearedQuartic {R : Type*} [CommRing R] (a b d u v : R) : R :=
  d ^ 3 * u ^ 4 + a * d ^ 2 * u ^ 2 * v ^ 2 + b * d * v ^ 4

private theorem isSquare_rankboundClearedQuartic_iff {K : Type*} [Field K]
    (a b d u v : K) (hd : d ≠ 0) :
    IsSquare (rankboundClearedQuartic a b d u v) ↔ IsSquare (rankboundQuartic a b d u v) := by
  have hpoly : rankboundClearedQuartic a b d u v = d ^ 2 * rankboundQuartic a b d u v := by
    unfold rankboundClearedQuartic rankboundQuartic
    field_simp
  rw [hpoly, isSquare_iff_exists_sq, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w / d, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ hd)]
    simpa only [mul_comm] using hw
  · rintro ⟨w, hw⟩
    exact ⟨d * w, by rw [mul_pow, hw]⟩

private theorem isSquare_rankboundQuartic_scale {K : Type*} [Field K]
    (a b d u v s : K) (h : IsSquare (rankboundQuartic a b d u v)) :
    IsSquare (rankboundQuartic a b d (s * u) (s * v)) := by
  obtain ⟨w, hw⟩ := h.exists_sq
  refine (isSquare_iff_exists_sq _).mpr ⟨s ^ 2 * w, ?_⟩
  rw [mul_pow, ← hw]
  unfold rankboundQuartic
  ring

/-- The quartic is locally soluble precisely when one of rankbound's two
integral charts takes a square value. In the first chart `v` is normalized
to one, and in the second `u` is normalized to one and `v` is divisible by
`p`. The result includes the dyadic place and square value zero. -/
theorem rankboundQuarticSoluble_padic_iff_charts (p : ℕ) [Fact p.Prime]
    (a b d : ℚ_[p]) (hd : d ≠ 0) :
    RankboundQuarticSoluble a b d ↔
      (∃ t : ℤ_[p], IsSquare (rankboundClearedQuartic a b d (t : ℚ_[p]) 1)) ∨
      (∃ t : ℤ_[p], IsSquare (rankboundClearedQuartic a b d 1
        ((p : ℚ_[p]) * (t : ℚ_[p])))) := by
  constructor
  · rintro ⟨u, v, w, huv, hw⟩
    have hs : IsSquare (rankboundQuartic a b d u v) :=
      (isSquare_iff_exists_sq _).mpr ⟨w, hw.symm⟩
    by_cases hnorm : ‖u‖ ≤ ‖v‖
    · have hv : v ≠ 0 := by
        intro hv
        have hu : u = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hv] using hnorm)
          (norm_nonneg u))
        exact huv.elim (fun h ↦ h hu) (fun h ↦ h hv)
      have hratio : ‖u / v‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr hv)]
        exact hnorm
      refine Or.inl ⟨Padic.lift (u / v) hratio, (isSquare_rankboundClearedQuartic_iff
        a b d _ _ hd).mpr ?_⟩
      simpa [div_eq_inv_mul, inv_mul_cancel₀ hv] using
        isSquare_rankboundQuartic_scale a b d u v v⁻¹ hs
    · have hlt : ‖v‖ < ‖u‖ := lt_of_not_ge hnorm
      have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg v).trans_lt hlt)
      have hratio : ‖v / u‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hu)]
        exact hlt
      let t := Padic.lift (v / u) hratio.le
      obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd t).mp hratio
      have hz' : v / u = (p : ℚ_[p]) * (z : ℚ_[p]) := by
        simpa [t] using congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) hz
      refine Or.inr ⟨z, (isSquare_rankboundClearedQuartic_iff a b d _ _ hd).mpr ?_⟩
      rw [← hz']
      simpa [div_eq_inv_mul, inv_mul_cancel₀ hu] using
        isSquare_rankboundQuartic_scale a b d u v u⁻¹ hs
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · obtain ⟨w, hw⟩ := ((isSquare_rankboundClearedQuartic_iff a b d _ _ hd).mp ht).exists_sq
      exact ⟨t, 1, w, Or.inr one_ne_zero, hw.symm⟩
    · obtain ⟨w, hw⟩ := ((isSquare_rankboundClearedQuartic_iff a b d _ _ hd).mp ht).exists_sq
      exact ⟨1, (p : ℚ_[p]) * (t : ℚ_[p]), w, Or.inl one_ne_zero, hw.symm⟩

end VerifiedLmfdb.EllipticCurve
