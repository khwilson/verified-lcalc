/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.ThreeRootRealPeriod

/-! Consume the imported period facts and exercise rejection of forged enclosures. -/

open Lean Elab Command VerifiedLmfdb VerifiedLmfdbTests.ThreeRootRealPeriod

/-- The full period of 17.a2 lies within the claimed absolute error. -/
theorem imported_real_period_17a2 :
    |(C17a2.curve.baseChange ℚ).minimalRealPeriod - 3.0941595071022403464191580099| ≤
      (1 / 10^12 : ℝ) := by
  let f := C17a2.certificate.realPeriod.get (by rfl)
  have hdata : f.reported = 3.0941595071022403464191580099 ∧ f.error.val = 1 / 10^12 := by
    decide +kernel
  have h := f.correct
  rw [hdata.1, hdata.2] at h
  norm_num at h ⊢
  exact h

/-- The full period of 37.a1 lies within the claimed absolute error. -/
theorem imported_real_period_37a1 :
    |(C37a1.curve.baseChange ℚ).minimalRealPeriod - 5.9869172924639192596640199589| ≤
      (1 / 10^12 : ℝ) := by
  let f := C37a1.certificate.realPeriod.get (by rfl)
  have hdata : f.reported = 5.9869172924639192596640199589 ∧ f.error.val = 1 / 10^12 := by
    decide +kernel
  have h := f.correct
  rw [hdata.1, hdata.2] at h
  norm_num at h ⊢
  exact h

private def witness37 : ThreeRootRealPeriodWitness :=
  C37a1.witness.realPeriodThreeRoots.get (by decide +kernel)

certify_ec Overlap from
  { C37a1.witness with
    realPeriodThreeRoots := some { witness37 with root₁ := witness37.root₂ } }

certify_ec NoSignChange from
  { C37a1.witness with realPeriodThreeRoots := some { witness37 with root₁ := (1, 2) } }

certify_ec TooNarrow from
  { C37a1.witness with realPeriod := some ⟨5.9869172924639192596640199589, some 0⟩ }

example : Overlap.certificate.realPeriod = none := rfl
example : NoSignChange.certificate.realPeriod = none := rfl
example : TooNarrow.certificate.realPeriod = none := rfl

certify_ec OverlapWithProof from Overlap.witness
  with_proofs { realPeriod := C37a1.certificate.realPeriod }

certify_ec NoMinimalityWithProof from { C37a1.witness with minimality := none }
  with_proofs { realPeriod := C37a1.certificate.realPeriod }

certify_ec NoReportWithProof from { C37a1.witness with realPeriod := none }
  with_proofs { realPeriod := C37a1.certificate.realPeriod }

example : OverlapWithProof.certificate.realPeriod = C37a1.certificate.realPeriod := rfl
example : NoMinimalityWithProof.certificate.realPeriod = C37a1.certificate.realPeriod := rfl
example : NoReportWithProof.certificate.realPeriod = C37a1.certificate.realPeriod := rfl

run_cmd do
  for name in [``imported_real_period_17a2, ``imported_real_period_37a1] do
    let dependencies ← liftTermElabM (Lean.collectAxioms name)
    for axiomName in dependencies do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
