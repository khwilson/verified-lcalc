import CertifiedCurves
import Lean

/-! # Public certificate commands and imported rank proofs -/

open Lean Elab Command VerifiedLmfdb VerifiedLmfdb.EllipticCurve

set_option maxRecDepth 100000

-- These are new theorems obtained solely from imported .olean declarations.
theorem imported_rank_zero :
    analyticOrderAt (Modularity.modularWitness DirectCurve.curve DirectCurve.nonsingular).formL
      (1 : ℂ) = 0 := DirectCurve.analytic_rank

theorem imported_rank_one :
    analyticOrderAt (Modularity.modularWitness Curve37.curve Curve37.nonsingular).formL
      (1 : ℂ) = 1 := Curve37.analytic_rank

theorem imported_wild_rank_one :
    analyticOrderAt (Modularity.modularWitness Curve112.curve Curve112.nonsingular).formL
      (1 : ℂ) = 1 := Curve112.analytic_rank

-- Failed commands must not leave even their input definitions behind.
meta def expectRejected (name : Name) (command : Syntax) : CommandElabM Unit := do
  let savedMessages := (← get).messages
  let mut failed := false
  try
    elabCommand command
    failed := (← get).messages.hasErrors
  catch _ => failed := true
  let env ← getEnv
  set { (← get) with messages := savedMessages }
  unless failed do throwError "An invalid witness was accepted: {name}"
  for suffix in [`supplied, `witness, `result, `analytic_rank, `certifiedRank] do
    if env.contains (name ++ suffix) then
      throwError "Failed certification leaked {name ++ suffix}"

set_option maxHeartbeats 10000000 in
-- Run the independent rejection cases in one command to check rollback.
run_cmd do
  expectRejected `BadCoefficients (← `(certify_ec BadCoefficients from
    EllipticWitness.central { DirectCurve.result with coefficients := [999] }
      DirectCurve.minimality DirectCurve.localData))
  expectRejected `BadTail (← `(certify_ec BadTail from
    EllipticWitness.central { DirectCurve.result with tail := 0 }
      DirectCurve.minimality DirectCurve.localData))
  expectRejected `WrongConductor (← `(certify_ec WrongConductor from
    EllipticWitness.central { DirectCurve.result with conductor := 37 }
      DirectCurve.minimality DirectCurve.localData))
  expectRejected `BadMinimality (← `(certify_ec BadMinimality from
    EllipticWitness.central DirectCurve.result ⟨[]⟩ DirectCurve.localData))
  expectRejected `BadJSON (← `(certify_ec BadJSON from_json_string "{}"))
  expectRejected `BadSchema (← `(certify_ec BadSchema from_json_string
    "{\"schema\":\"not-supported\"}"))

-- A previous failed command must not poison subsequent command elaboration.
set_option maxHeartbeats 10000000 in
-- Replay the same numerical rank evidence after the rejected commands.
certify_ec AfterFailure from EllipticWitness.central
  DirectCurve.result DirectCurve.minimality DirectCurve.localData

-- Names generated inside a namespace must not repeat that namespace.
namespace RankScoped
set_option maxHeartbeats 10000000 in
-- Check the numerical witness with the declarations scoped to this namespace.
certify_ec Curve from EllipticWitness.central
  DirectCurve.result DirectCurve.minimality DirectCurve.localData
end RankScoped

example : RankScoped.Curve.certifiedRank.val = 0 := rfl

run_cmd do
  for name in [`Curve11, `Curve37, `Curve112, `DirectCurve, `AfterFailure,
      `RankScoped.Curve] do
    for suffix in [`witness_eq, `nonsingular, `minimality_valid, `local_data_valid,
        `conductor_valid, `root_number_valid, `payload_correct, `excludes_zero,
        `analytic_rank, `curve_analytic_rank] do
      let axioms ← liftTermElabM <| Lean.collectAxioms (name ++ suffix)
      for axiomName in axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName ||
            ([`analytic_rank, `curve_analytic_rank].contains suffix &&
              axiomName == ``Assumptions.ellipticModularity) do
          throwError "Unexpected axiom in {name ++ suffix}: {axiomName}"

example : Curve11.certifiedRank.val = 0 := rfl
example : Curve37.certifiedRank.val = 1 := rfl
example : Curve112.certifiedRank.val = 1 := rfl
