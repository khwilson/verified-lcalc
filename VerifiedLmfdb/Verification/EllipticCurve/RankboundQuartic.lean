/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The quartic in rational 2-isogeny descent

Rankbound uses the homogeneous equation `w² = d*u⁴ + a*u²*v² + (b/d)*v⁴`.
These lemmas convert its points into the square classes of abscissas on the
Weierstrass model, with the two exceptional classes at infinity and `(0,0)`.
-/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open WeierstrassCurve

variable {K : Type*} [Field K]

/-- The short equation with its specified point of order two at the origin
when the curve is nonsingular. -/
abbrev rankboundIsogenyCurve (a b : K) : WeierstrassCurve K :=
  ⟨0, a, 0, b, 0⟩

/-- The homogeneous quartic evaluated at submitted coordinates. -/
def rankboundQuartic (a b d u v : K) : K :=
  d * u ^ 4 + a * u ^ 2 * v ^ 2 + b / d * v ^ 4

/-- Solubility of the descent quartic at a nonzero pair of homogeneous coordinates. -/
def RankboundQuarticSoluble (a b d : K) : Prop :=
  ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ w ^ 2 = rankboundQuartic a b d u v

/-- A soluble quartic represents either the class of one, the class of `b`,
or the class of a nonzero abscissa on the input curve, and each of these
classes has a quartic representative. The exceptional cases correspond to
the points at infinity and at the origin. -/
theorem rankboundQuarticSoluble_iff_coordinates (a b d : K) (hd : d ≠ 0) :
    RankboundQuarticSoluble a b d ↔ IsSquare d ∨ IsSquare (b / d) ∨
      ∃ x y z : K, x ≠ 0 ∧ (rankboundIsogenyCurve a b).toAffine.Equation x y ∧
        x = d * z ^ 2 := by
  constructor
  · rintro ⟨u, v, w, huv, hw⟩
    by_cases hv : v = 0
    · have hu := huv.resolve_right (not_not.mpr hv)
      have hw' : w ^ 2 = d * u ^ 4 := by simpa [rankboundQuartic, hv] using hw
      refine Or.inl ((isSquare_iff_exists_sq _).mpr ⟨w / u ^ 2, ?_⟩)
      rw [div_pow, hw', ← pow_mul]
      field_simp
    by_cases hu : u = 0
    · have hw' : w ^ 2 = b / d * v ^ 4 := by simpa [rankboundQuartic, hu] using hw
      refine Or.inr (Or.inl ((isSquare_iff_exists_sq _).mpr ⟨w / v ^ 2, ?_⟩))
      rw [div_pow, hw', ← pow_mul]
      field_simp
    let z := u / v
    let t := w / v ^ 2
    have ht : t ^ 2 = rankboundQuartic a b d z 1 := by
      dsimp [t, z]
      rw [div_pow, hw]
      unfold rankboundQuartic
      field_simp
    refine Or.inr (Or.inr ⟨d * z ^ 2, d * z * t, z,
      mul_ne_zero hd (pow_ne_zero _ (div_ne_zero hu hv)), ?_, rfl⟩)
    rw [Affine.equation_iff]
    change (d * z * t) ^ 2 + 0 * _ * _ + 0 * _ =
      (d * z ^ 2) ^ 3 + a * (d * z ^ 2) ^ 2 + b * (d * z ^ 2) + 0
    rw [mul_pow, ht]
    unfold rankboundQuartic
    field_simp
    ring
  · rintro (h | h | ⟨x, y, z, hx, hxy, rfl⟩)
    · obtain ⟨w, hw⟩ := h.exists_sq
      exact ⟨1, 0, w, Or.inl one_ne_zero, by simp [rankboundQuartic, hw]⟩
    · obtain ⟨w, hw⟩ := h.exists_sq
      exact ⟨0, 1, w, Or.inr one_ne_zero, by simp [rankboundQuartic, hw]⟩
    · have hz : z ≠ 0 := by
        intro hz
        simp [hz] at hx
      rw [Affine.equation_iff] at hxy
      change y ^ 2 + 0 * _ * y + 0 * y =
        (d * z ^ 2) ^ 3 + a * (d * z ^ 2) ^ 2 + b * (d * z ^ 2) + 0 at hxy
      simp only [zero_mul, add_zero] at hxy
      refine ⟨z, 1, y / (d * z), Or.inr one_ne_zero, ?_⟩
      rw [div_pow, hxy]
      unfold rankboundQuartic
      field_simp

end VerifiedLmfdb.EllipticCurve
