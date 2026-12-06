/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Assumptions.LowRankFullBSD
import VerifiedLmfdb.Verification.AnalyticShaLowRank
import VerifiedLmfdbTests.Fixtures.AnalyticSha

/-! # Imported Sha certificate specialized using the opt-in low-rank BSD theorem -/

open Lean Elab Command VerifiedLmfdb Modularity Curve17a4Sha

namespace LowRankFullBSDConsumer

variable (m : ArithmeticModularRealization Inputs.curve)

include m in
private theorem rankZero : GivenRankZero 0 := by
  let leading := Inputs.certificate.specialValue.get (by rfl)
  have ho := (leading.correct m).1
  change analyticOrderAt m.formL 1 = 0 at ho
  have hc := m.toModularRealization.formL_isContinuationOn
  have h₁ : (1 : ℂ) ∈ Set.univ := Set.mem_univ _
  obtain ⟨bsd, _⟩ := Assumptions.birchSwinnertonDyer_of_analyticOrder_le_one
    (Inputs.curve.baseChange ℚ) hc h₁ (by simp [ho])
  have hr := bsd.analyticOrderAt_eq_finrank hc h₁
  rw [ho] at hr
  exact ⟨rfl, by exact_mod_cast hr.symm⟩

/-- Read the checked Fact through the imported proof-attachment certificate. -/
def exactSha : AnalyticShaFact Inputs.curve :=
  letI : GivenRankZero 0 := rankZero m
  letI : GivenShaEquality 0 :=
    ⟨enclosed.eq_card_of_lowRankBSD (by exact of_decide_eq_true rfl)⟩
  ExactSha.certificate.analyticSha.get (by rfl)

private theorem exactShaTight : (exactSha m).error.val < 1 := by
  change (1 / 10 : ℚ) + |1001 / 1000 - 1| < 1
  decide +kernel

include m in
/-- The exact rational curve has Sha cardinality one. -/
theorem shaCardinality : Nat.card (Inputs.curve.baseChange ℚ).sha = 1 :=
  (exactSha m).card_eq m rfl (exactShaTight m)

/-- The actual analytic BSD quotient equals one. -/
theorem analyticValue :
    let E := Inputs.curve.baseChange ℚ
    (iteratedDeriv 0 m.formL 1).re / ((0 : ℕ).factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) = 1 :=
  (exactSha m).quotient_eq m rfl (exactShaTight m)

include m in
/-- The positive exact cardinality proves finiteness. -/
theorem finiteSha : Finite (Inputs.curve.baseChange ℚ).sha :=
  (exactSha m).finiteSha m rfl (exactShaTight m) (by change 0 < (1 : ℕ); decide)

include m in
/-- The empty submitted list is the complete prime support of this Sha. -/
theorem shaPrimeSupport :
    (∅ : Finset ℕ) = (Nat.card (Inputs.curve.baseChange ℚ).sha).primeFactors :=
  (exactSha m).primes_eq m rfl (exactShaTight m) rfl

run_cmd do
  let assumption := ``Assumptions.birchSwinnertonDyer_of_analyticOrder_le_one
  for name in [``shaCardinality, ``analyticValue, ``finiteSha, ``shaPrimeSupport] do
    let axioms ← liftTermElabM (Lean.collectAxioms name)
    unless axioms.contains assumption do
      throwError "Expected the opt-in full low-rank BSD axiom in {name}"
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound, assumption].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"

end LowRankFullBSDConsumer
