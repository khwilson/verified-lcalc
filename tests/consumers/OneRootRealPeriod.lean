/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.OneRootRealPeriod
import VerifiedLmfdbTests.Fixtures.ThreeRootRealPeriod

/-! # Imported one-root period evidence and inconclusive finite witnesses -/

open Lean Elab Command VerifiedLmfdb
open VerifiedLmfdbTests.OneRootRealPeriod VerifiedLmfdbTests.ThreeRootRealPeriod

/-- A generated witness encloses the full minimal period of 11.a2 at radius `10⁻¹²`. -/
theorem imported_real_period_11a2 :
    |(OneRoot11a2.curve.baseChange ℚ).minimalRealPeriod - 1.2692093042795534216887946168| ≤
      (1 / 10^12 : ℝ) := by
  let f := OneRoot11a2.certificate.realPeriod.get (by rfl)
  have hdata : f.reported = 1.2692093042795534216887946168 ∧ f.error.val = 1 / 10^12 := by
    decide +kernel
  have h := f.correct
  rw [hdata.1, hdata.2] at h
  norm_num at h ⊢
  exact h

private def witness11 : OneRootRealPeriodWitness :=
  OneRoot11a2.witness.realPeriodOneRoot.get (by decide +kernel)

certify_ec NoSignChange from
  { OneRoot11a2.witness with realPeriodOneRoot := some { witness11 with root := (0, 1) } }

private def largest37 := (C37a1.witness.realPeriodThreeRoots.get (by decide +kernel)).root₁

certify_ec ThreeRoots from
  { C37a1.witness with
    realPeriodThreeRoots := none
    realPeriodOneRoot := some { witness11 with root := largest37 } }

certify_ec TwiceThePeriod from
  { OneRoot11a2.witness with realPeriod := some ⟨2.5384186085591068433775892336, some (1 / 10^12)⟩ }

example : NoSignChange.certificate.realPeriod = none := rfl
example : ThreeRoots.certificate.realPeriod = none := rfl
example : TwiceThePeriod.certificate.realPeriod = none := rfl
example : C37a1.certificate.realPeriod.isSome = true := rfl

run_cmd do
  for axiomName in ← liftTermElabM (Lean.collectAxioms ``imported_real_period_11a2) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "Unexpected one-root real-period axiom: {axiomName}"
