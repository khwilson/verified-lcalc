/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.AnalyticSha
public import VerifiedLmfdb.Verification.Modularity.LSeriesContinuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
import VerifiedLmfdb.Assumptions.LowRankFullBSD

/-! # Exact analytic Sha from the opt-in low-rank BSD assumption -/

public section

namespace VerifiedLmfdb

open Modularity

/-- Use a proved BSD statement and finite Sha to identify the analytic quotient. -/
theorem AnalyticShaFact.eq_card_of_bsd {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (fact : AnalyticShaFact curve)
    (m : ArithmeticModularRealization curve) [Finite (curve.baseChange ℚ).sha]
    (bsd : (curve.baseChange ℚ).BirchSwinnertonDyer) :
    let E := curve.baseChange ℚ
    (iteratedDeriv fact.order m.formL 1).re / (fact.order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) =
      (Nat.card E.sha : ℝ) := by
  let E := curve.baseChange ℚ
  have h := bsd.leadingCoeff_eq_bsdQuotient m.toModularRealization.formL_isContinuationOn
    (Set.mem_univ 1)
  have ho : analyticOrderNatAt m.formL 1 = fact.order := by
    rw [analyticOrderNatAt, fact.order_correct m, ENat.toNat_natCast]
  rw [ho] at h
  have hre := congrArg Complex.re h
  have hlead : (iteratedDeriv fact.order m.formL 1).re / (fact.order.factorial : ℝ) =
      E.bsdQuotient := by
    simpa [← Complex.ofReal_natCast, Complex.div_ofReal_re] using hre
  have := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
  have ht : (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := AddCommGroup.torsion E.toAffine.Point)).ne'
  have hd : (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) ≠ 0 :=
    fact.denominator_pos.ne'
  change (iteratedDeriv fact.order m.formL 1).re / (fact.order.factorial : ℝ) *
    (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
    (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) = _
  rw [hlead, E.bsdQuotient_def, div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
  apply (div_eq_iff hd).2
  ring

/-- Use the authorized low-rank BSD assumption to fill the optional analytic Sha equality. -/
theorem AnalyticShaFact.eq_card_of_lowRankBSD {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (fact : AnalyticShaFact curve) (hr : fact.order ≤ 1)
    (m : ArithmeticModularRealization curve) :
    let E := curve.baseChange ℚ
    (iteratedDeriv fact.order m.formL 1).re / (fact.order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) =
      (Nat.card E.sha : ℝ) := by
  have hr' : analyticOrderAt m.formL 1 ≤ (1 : ℕ∞) := by
    rw [fact.order_correct m]
    exact_mod_cast hr
  obtain ⟨bsd, finite⟩ := Assumptions.birchSwinnertonDyer_of_analyticOrder_le_one
    (curve.baseChange ℚ) m.toModularRealization.formL_isContinuationOn (Set.mem_univ 1) hr'
  let := finite
  exact fact.eq_card_of_bsd m bsd

end VerifiedLmfdb
