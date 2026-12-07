/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.Regulator
import VerifiedLmfdb.Numerics.IntervalDeterminant

/-! # Imported regulator enclosure and exact Leibniz arithmetic -/

noncomputable section

open Lean Elab Command VerifiedLmfdb
open VerifiedLmfdbTests.Regulator

open scoped Matrix

private def output : RegulatorFact (CheckedRegulator.curve.baseChange ℚ) :=
  CheckedRegulator.certificate.regulator.get (by rfl)

private theorem outputCoordinates : output.reported = 5 ∧ output.error = 5 :=
  ⟨CheckedRegulator.regulator_report_matches.1.symm,
    CheckedRegulator.regulator_report_matches.2.symm⟩

/-- The intrinsic regulator satisfies the report in the imported certificate. -/
theorem importedRegulatorEnclosure :
    |(CheckedRegulator.curve.baseChange ℚ).toAffine.regulator - 5| ≤ 5 := by
  simpa only [outputCoordinates.1, outputCoordinates.2, Rat.cast_ofNat] using output.correct.2

example : (CheckedRegulator.certificate.mwGenerators.bind
    MordellWeilGeneratorsFact.free).isSome = true := rfl

example : Numerics.intervalDeterminant (n := 0) (fun i _ => Fin.elim0 i) = (1, 1) := by
  decide +kernel

example : Numerics.intervalDeterminant !![(1, 1), (2, 2); (3, 3), (4, 4)] = (-2, -2) := by
  decide +kernel

example : Numerics.intervalAbs (-2, -2) = (2, 2) := by decide +kernel

example : (Certification.verifyRegulator basis gram 5 4).toOption.isNone = true := by
  decide +kernel

example : (Certification.verifyRegulator basis gram 5 (-1)).toOption.isNone = true := by
  decide +kernel

certify_ec AttachmentOnly from { equation := CheckedRegulator.curve } with_proofs attachment

example : AttachmentOnly.certificate.regulator.isSome = true := rfl

certify_ec MatchingJSON from_json_string
  r#"{"ainvs":[0,0,0,-1,1],"regulator":"5","regulator_evidence":{"error":"5/1"}}"#
  with_proofs attachment

example : MatchingJSON.certificate.regulator.isSome = true := rfl

run_cmd do
  let messages := (← get).messages
  let failed ← try
    elabCommand (← `(certify_ec WrongRadius from_json_string
      r#"{"ainvs":[0,0,0,-1,1],"regulator":"5"}"# with_proofs attachment))
    pure (← get).messages.hasErrors
  catch error =>
    let diagnostic ← error.toMessageData.toString
    pure ((diagnostic.splitOn "WrongRadius.regulator_report_matches").length > 1)
  set { (← get) with messages }
  unless failed do throwError "An omitted radius must match zero"
  for suffix in [`curve, `certificate, `regulator_facts, `regulator_checked_enclosure] do
    if (← getEnv).contains (`WrongRadius ++ suffix) then
      throwError "Rejected regulator input leaked {suffix}"

run_cmd do
  for name in [``Certification.verifyRegulator, ``CheckedRegulator.certificate,
      ``importedRegulatorEnclosure] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
