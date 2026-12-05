/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.BSDPeriod
import VerifiedLmfdbTests.Fixtures.BSDSha
import VerifiedLmfdbTests.Fixtures.AnalyticSha
import VerifiedLmfdb.Verification.AnalyticSha

/-! # Check imported period, Tamagawa, and analytic quotient evidence -/

open Lean Elab Command VerifiedLmfdb

theorem imported_minimal_real_period_enclosure :
    let p := Curve17a2.PeriodCertificate.certificate.realPeriod.get (by decide +kernel)
    |(Curve17a2.PeriodCertificate.curve.baseChange ℚ).minimalRealPeriod -
      (p.reported : ℝ)| ≤ (p.error.val : ℝ) :=
  (Curve17a2.PeriodCertificate.certificate.realPeriod.get (by decide +kernel)).correct

theorem imported_intrinsic_tamagawa_product :
    (Curve37a1Tamagawa.TamagawaCertificate.curve.baseChange ℚ).tamagawaProduct (R := ℤ) = 1 :=
  (Curve37a1Tamagawa.TamagawaCertificate.certificate.tamagawaProduct.get
    (by decide +kernel)).correct

section Sha

open Curve37a1Sha

variable {order : ℕ} [h : GivenQuotientEvidence order]

example : (ShaCertificate.certificate.analyticSha.get (by rfl)).value = 1 := rfl
example : (ShaCertificate.certificate.analyticSha.get (by rfl)).error.val = 1 / 100 :=
  rfl
example : (ShaCertificate.certificate.analyticSha.get (by rfl)).exact_eq.isNone = true := rfl
example : (ShaCertificate.certificate.analyticSha.get (by rfl)).primes.isNone = true := rfl

include h in
/-- An explicit realization satisfies the enclosed analytic BSD quotient. -/
theorem imported_sha_enclosure (m : Modularity.ArithmeticModularRealization ShaCertificate.curve) :
    let E := ShaCertificate.curve.baseChange ℚ
    |(iteratedDeriv 1 m.formL 1).re / ((Nat.factorial 1 : ℕ) : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) - 1| ≤
      ((1 / 100 : ℚ) : ℝ) :=
  (ShaCertificate.certificate.analyticSha.get (by rfl)).correct m

end Sha

-- Check the exact JSON decoder and the absence of mathematical evidence.
certify_ec BSDReportsOnly from_json_string
  r#"{"ainvs":[0,0,1,-1,0],"real_period":2.99,"tamagawa_product":1,
      "sha_an":"8.999","sha_an_evidence":{"error":[1,100]},"sha":9,"sha_primes":[3]}"#

example : BSDReportsOnly.supplied.analyticSha = some ⟨8999 / 1000, some (1 / 100)⟩ := by
  decide +kernel
example : BSDReportsOnly.certificate.realPeriod.isNone = true := rfl
example : BSDReportsOnly.certificate.tamagawaProduct.isNone = true := rfl
example : BSDReportsOnly.certificate.analyticSha.isNone = true := rfl

private meta def expectRejected (name : Name) (command : Syntax)
    (label : Option String := none) : CommandElabM Unit := do
  let messages := (← get).messages
  let failed ← try
    elabCommand command
    pure (← get).messages.hasErrors
  catch error =>
    if let some label := label then
      let message ← error.toMessageData.toString
      unless (message.splitOn s!"failed checking {name}.{label}").length > 1 do
        throwError "Expected check {name}.{label} to reject the input, got {message}"
    pure true
  set { (← get) with messages }
  unless failed do throwError "Invalid BSD report accepted: {name}"
  for suffix in [`curve, `integral_proofs, `certificate, `reported_sha,
      `real_period_fact, `tamagawa_product_fact, `analytic_sha_fact,
      `sha_exact, `sha_primes_exact] do
    if (← getEnv).contains (name ++ suffix) then
      throwError "Rejected BSD report leaked {name ++ suffix}"

run_cmd do
  expectRejected `WrongPeriod (← `(certify_ec WrongPeriod from
    { equation := Curve17a2.model, realPeriod := some ⟨3, none⟩ }
    with_proofs { realPeriod := some Curve17a2.period }))
  expectRejected `WrongTamagawa (← `(certify_ec WrongTamagawa from_json_string
    r#"{"ainvs":[0,0,1,-1,0],"tamagawa_product":2}"#
    with_proofs { tamagawaProduct := some Curve37a1Tamagawa.product }))
  expectRejected `UnprovedRadius (← `(certify_ec UnprovedRadius from_json_string
    r#"{"ainvs":[1,-1,1,-6,-4],"real_period":"3.0941595071022403464191580099",
        "real_period_evidence":{"error":"1/100"}}"#
    with_proofs { realPeriod := some Curve17a2.period }))
  expectRejected `ShaRepeatedPrime (← `(certify_ec ShaRepeatedPrime from_json_string
    r#"{"ainvs":[0,0,1,-1,0],"sha":9,"sha_primes":[3,3]}"#))
  expectRejected `ShaWrongPrime (← `(certify_ec ShaWrongPrime from_json_string
    r#"{"ainvs":[0,0,1,-1,0],"sha":9,"sha_primes":[2]}"#))

section ShaMismatch

open Curve37a1Sha

variable {order : ℕ} [h : GivenQuotientEvidence order]

run_cmd do
  expectRejected `WrongShaCenter (← `(certify_ec WrongShaCenter from_json_string
    r#"{"ainvs":[0,0,1,-1,0],"sha_an":"2","sha":1}"#
    with_proofs (proofAttachment h.atOne))) (some "sha_an_report_matches")
  expectRejected `WrongShaOrder (← `(certify_ec WrongShaOrder from_json_string
    r#"{"ainvs":[0,0,1,-1,0],"analytic_rank":2,"sha_an":"1","sha":1}"#
    with_proofs (proofAttachment h.atOne))) (some "sha_an_order_matches")
  expectRejected `WrongShaValue (← `(certify_ec WrongShaValue from_json_string
    r#"{"ainvs":[0,0,1,-1,0],"sha_an":"1","sha_an_evidence":{"error":"1/100"},"sha":2}"#
    with_proofs (proofAttachment h.atOne))) (some "sha_value_matches")

end ShaMismatch

section ComposedSha

open Curve17a4Sha

example : Inputs.supplied.analyticSha = some ⟨1001 / 1000, some (1 / 10)⟩ := by
  decide +kernel
example : Inputs.certificate.analyticSha.isNone = true := rfl

variable {r : ℕ} [rank : GivenRankZero r]

example : ComposedSha.certificate.analyticSha.isSome = true := rfl
example : enclosed.value = 1 := rfl
example : enclosed.exact_eq.isNone = true := rfl

private theorem composedRadius :
    (ComposedSha.certificate.analyticSha.get (by rfl)).error.val = 101 / 1000 := by
  change (1 / 10 : ℚ) + |1001 / 1000 - 1| = 101 / 1000
  decide +kernel

include rank in
/-- The factor route gives an imported bound at the natural center. -/
theorem imported_composed_sha (m : Modularity.ArithmeticModularRealization Inputs.curve) :
    let E := Inputs.curve.baseChange ℚ
    |(iteratedDeriv 0 m.formL 1).re / ((0 : ℕ).factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) - 1| ≤
      ((101 / 1000 : ℚ) : ℝ) := by
  have bound := (ComposedSha.certificate.analyticSha.get (by rfl)).correct m
  dsimp only at bound
  rw [composedRadius] at bound
  exact bound

run_cmd do
  expectRejected `FactorRadiusMismatch (← `(certify_ec FactorRadiusMismatch from
    { Inputs.witness with analyticSha := some ⟨1001 / 1000, some 0⟩ }
    with_proofs rankProof)) (some "sha_an_report_matches")

variable [GivenShaEquality r]

example : ExactSha.supplied.analyticSha = Inputs.supplied.analyticSha := by decide +kernel

run_cmd do
  expectRejected `ExactRadiusMismatch (← `(certify_ec ExactRadiusMismatch from
    { equation := Inputs.curve, analyticSha := some ⟨1001 / 1000, some 0⟩, sha := some 1 }
    with_proofs withEquality)) (some "sha_an_report_matches")

example : (WideSha.certificate.analyticSha.get (by rfl)).error.val = 2 := rfl
example : (WideSha.certificate.analyticSha.get (by rfl)).exact_eq.isSome = true := rfl
example : (WideSha.certificate.analyticSha.get (by rfl)).primes.isNone = true := rfl

run_cmd do
  for name in [`Curve17a4Sha.ComposedSha.sha_exact, `Curve17a4Sha.WideSha.sha_exact,
      `Curve17a4Sha.WideSha.sha_primes_exact] do
    if (← getEnv).contains name then
      throwError "Sha certificate emitted an exact claim without sufficient evidence: {name}"

end ComposedSha

run_cmd do
  for name in [``imported_minimal_real_period_enclosure, ``imported_intrinsic_tamagawa_product,
      ``Curve37a1Sha.ShaCertificate.certificate, ``imported_sha_enclosure,
      ``imported_composed_sha, ``Curve17a4Sha.ComposedSha.certificate,
      ``Curve17a4Sha.ExactSha.certificate, ``Curve17a4Sha.ExactSha.sha_primes_exact] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
