import VerifiedLmfdb
import Lean

/-! # Default import isolation check -/

open Lean Elab Command

-- Default imports keep both temporary BSD assumption families opt-in.
run_cmd do
  for name in [
      `VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank,
      `VerifiedLmfdb.Certification.algebraic_finrank_of_conditional_analytic_rank,
      `VerifiedLmfdb.Certification.algebraic_finrank_eq_zero_of_analytic_rank_zero,
      `VerifiedLmfdb.Certification.algebraic_finrank_eq_one_of_analytic_rank_one,
      `VerifiedLmfdb.Assumptions.birchSwinnertonDyer_of_analyticOrder_le_one,
      `VerifiedLmfdb.AnalyticShaFact.eq_card_of_lowRankBSD] do
    if (← getEnv).contains name then
      throwError "Opt-in low-rank BSD declaration leaked into the default imports: {name}"
