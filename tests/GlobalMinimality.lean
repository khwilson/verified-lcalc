/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.EllipticCurve.GlobalMinimality
import VerifiedLmfdbTests.Arithmetic.ReductionExamples
import VerifiedLmfdbTests.Fixtures.PrattMinimality
import Lean

/-! # Exact global and local minimality checks and their axiom dependencies -/

open Lean Elab Command NumberField WeierstrassCurve
open VerifiedLmfdb.EllipticCurve VerifiedLmfdb.EllipticCurve.ReductionExamples

-- This example requires the special c4-at-two criterion: its discriminant
-- valuation is twelve, so the small-discriminant criterion is insufficient.
local instance : (C32_a4.equation.baseChange ℚ).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

example : IsGlobalMinimal (𝓞 ℚ) (C32_a4.equation.baseChange ℚ) :=
  globalMinimal_of_witness _ C32_a4.witness C32_a4.witness_valid

-- A prime outside the witness's discriminant support is also minimal.
example : IsMinimal (Localization.AtPrime (rationalPlace 3).asIdeal)
    (C32_a4.equation.baseChange ℚ) :=
  localization_minimal_of_witness _ C32_a4.witness C32_a4.witness_valid 3

open VerifiedLmfdbTests.PrattMinimality

theorem importedPrattMinimality : IsGlobalMinimal (𝓞 ℚ) (Curve.curve.baseChange ℚ) :=
  (Curve.certificate.minimalWeierstrassEquation.get rfl).correct

theorem importedPrattDiscriminantPrime : Nat.Prime 18446744073709551557 := by
  let transcript := Curve.certificate.minimalityTranscript.get rfl
  exact ((VerifiedLmfdb.Certification.minimal_prime_mem_iff Curve.curve transcript.m
    transcript.correct.1 18446744073709551557).mp (by decide +kernel)).1

-- The canonical valuation theorem and the witness proofs must use only standard
-- Lean axioms, independently of modularity and localization/completion comparisons.
run_cmd do
  for name in [``WeierstrassCurve.isGlobalMinimal_iff,
      ``WeierstrassCurve.IsGlobalMinimal.isMinimal,
      ``WeierstrassCurve.IsGlobalMinimal.of_forall_isMinimal,
      ``IsDedekindDomain.HeightOneSpectrum.integers_valuation_of_isLocalizationAtPrime,
      ``MinimalityWitness.minimalAt_of_dvd,
      ``minimal_at_of_discriminant_not_dvd,
      ``localization_minimal_of_discriminant_not_dvd,
      ``modelMinimalAt_localization,
      ``localization_minimal_of_witness,
      ``globalMinimal_of_witness,
      ``importedPrattMinimality,
      ``importedPrattDiscriminantPrime] do
    let axioms ← liftTermElabM <| Lean.collectAxioms name
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in global minimality proof {name}: {axiomName}"
