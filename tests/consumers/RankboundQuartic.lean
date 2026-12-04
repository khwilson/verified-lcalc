/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.EllipticCurve.RankboundKummer
import VerifiedLmfdb.Verification.EllipticCurve.RankboundPadic
import VerifiedLmfdb.Verification.EllipticCurve.RankboundReal
import Mathlib.Tactic.NormNum
import Lean

/-! Imported Kummer and local solubility proofs for the rankbound n113 fixture. -/

open Lean WeierstrassCurve TauCeti VerifiedLmfdb.EllipticCurve

-- The central descent model of the pinned rankbound n113 fixture.
private instance : (rankboundIsogenyCurve (0 : ℚ) (-204304)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [rankboundIsogenyCurve, Δ, b₂, b₄, b₆, b₈])⟩

private theorem twoUnit : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)

private theorem n113_infinity_quartic : RankboundQuarticSoluble (0 : ℚ) (-204304) 1 :=
  ⟨1, 0, 1, Or.inl one_ne_zero, by norm_num [rankboundQuartic]⟩

private theorem n113_origin_quartic : RankboundQuarticSoluble (0 : ℚ) (-204304) (-204304) :=
  ⟨0, 1, 1, Or.inr one_ne_zero, by norm_num [rankboundQuartic]⟩

private def n113_affine_class : ℚˣ := Units.mk0 113 (by norm_num)

-- The nonzero affine point has x = 452 and y = 0.
private theorem n113_affine_kummer :
    ∃ P, rankboundProjectedKummer (0 : ℚ) (-204304) twoUnit P =
      TauCeti.kummerMap ℚ 2 twoUnit n113_affine_class :=
  (rankboundQuarticSoluble_iff_projectedKummer _ _ twoUnit n113_affine_class).mp
    ⟨2, 1, 0, Or.inr one_ne_zero, by norm_num [n113_affine_class, rankboundQuartic]⟩

-- The negative real class survives on the positive shift, and is excluded on
-- the negative shift. Both shifts appear in the pinned n113 witness.
private theorem n113_real_positive_shift :
    RankboundQuarticSoluble ((1356 : ℤ) : ℝ) ((408608 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) :=
  (checkRankboundQuarticReal_eq_true 1356 408608 (-1) (by decide)).mp
    (by decide +kernel)

private theorem n113_real_negative_shift :
    ¬RankboundQuarticSoluble ((-1356 : ℤ) : ℝ) ((408608 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) := by
  intro h
  have hchecked := (checkRankboundQuarticReal_eq_true (-1356) 408608 (-1) (by decide)).mpr h
  exact (by decide +kernel : checkRankboundQuarticReal (-1356) 408608 (-1) ≠ true) hchecked

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem n113_dyadic_chart : RankboundQuarticSoluble (0 : ℚ_[2]) (-204304) 113 :=
  (rankboundQuarticSoluble_padic_iff_charts 2 0 (-204304) 113 (by norm_num)).mpr
    (Or.inl ⟨((2 : ℕ) : ℤ_[2]), 0, by
      rw [PadicInt.coe_natCast]
      norm_num [rankboundClearedQuartic]⟩)

run_cmd do
  for name in [``rankboundQuarticSoluble_iff_projectedKummer, ``n113_infinity_quartic,
      ``n113_origin_quartic, ``n113_affine_kummer, ``checkRankboundQuarticReal_eq_true,
      ``n113_real_negative_shift, ``n113_real_positive_shift,
      ``rankboundQuarticSoluble_padic_iff_charts, ``n113_dyadic_chart] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"
