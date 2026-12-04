/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.LowRankBSD
import VerifiedLmfdb.Verification.EllipticCurve.AlgebraicRank

/-! # Opt-in low-rank BSD axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

-- These conclusions depend on the one isolated forward implication assumption.
/-- info: 'VerifiedLmfdb.Certification.algebraic_finrank_of_conditional_analytic_rank' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.algebraic_finrank_of_conditional_analytic_rank
/-- info: 'VerifiedLmfdb.Certification.algebraic_finrank_eq_zero_of_analytic_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.algebraic_finrank_eq_zero_of_analytic_rank_zero
/-- info: 'VerifiedLmfdb.Certification.algebraic_finrank_eq_one_of_analytic_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.algebraic_finrank_eq_one_of_analytic_rank_one

-- Independent finite rank proofs retain their standard-only audit.
/-- info: 'VerifiedLmfdb.EllipticCurve.algebraic_finrank_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.algebraic_finrank_lower_bound
