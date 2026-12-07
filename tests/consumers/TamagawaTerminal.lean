/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.TamagawaTerminal

/-! Read exact local equalities and exhaustive coverage from imported certificates. -/

open Lean Elab Command VerifiedLmfdb VerifiedLmfdb.EllipticCurve
open VerifiedLmfdbTests.TamagawaTerminal IsDedekindDomain

private def complete24 : TamagawaNumberFact Roster24.curve :=
  Roster24.certificate.tamagawaNumbers.get (by rfl)

private def row2 : LocalTamagawaNumberFact Roster24.curve := complete24.rows[0]'(by decide +kernel)

set_option maxHeartbeats 1200000 in
-- Unfold the imported terminal row to identify its dependent local-prime instance.
/-- The checked 2-adic Tamagawa factor and exact starred Kodaira symbol on 24.a4. -/
theorem imported_tamagawa24 :
    (Roster24.curve.baseChange ℚ).tamagawaNumberAt (rationalPlace 2) = 4 ∧
    (Roster24.curve.baseChange ℚ).reductionSymbol (RationalLocalRing 2) = .IStar 1 :=
  by with_unfolding_all exact ⟨row2.tamagawa_eq, row2.kodaira_eq⟩

/-- The checked local rows cover exactly the primes of bad reduction. -/
theorem imported_tamagawaCoverage (p : ℕ) [Fact p.Prime] :
    p ∈ (complete24.rows.map fun row => row.prime.val) ↔
      ¬ (Roster24.curve.baseChange (ZMod p)).IsElliptic :=
  complete24.correct.2.2.2.1 p

example : (complete24.rows.map fun row => (row.prime.val, row.value)) = [(2, 4), (3, 2)] := by
  decide +kernel

example : (Roster24.certificate.tamagawaProduct.get (by rfl)).value = 8 := by decide +kernel

example : Partial24.certificate.tamagawaNumbers.isNone = true := by decide +kernel
example : (Partial24.certificate.checkedTamagawaRows.map (·.value)) = [4] := by decide +kernel

private def checkedPartial : LocalTamagawaNumberFact Partial24.curve :=
  (Partial24.certificate.localTamagawaRows.get (by decide +kernel)).terminal[0]'(by decide +kernel)

set_option maxHeartbeats 1200000 in
-- The partial route also hides its resolved local-prime instance inside the imported certificate.
/-- The checked symbol and factor remain available on a partial roster. -/
theorem imported_tamagawaPartial :
    (Partial24.curve.baseChange ℚ).reductionSymbol (RationalLocalRing 2) = .IStar 1 ∧
    (Partial24.curve.baseChange ℚ).tamagawaNumberAt (rationalPlace 2) = 4 := by
  with_unfolding_all exact checkedPartial.correct

example : (Roster32.certificate.checkedTamagawaRows.map (·.value)) = [1] := by decide +kernel
example : (CubicRoots5.certificate.checkedTamagawaRows.map (·.value)) = [4] := by decide +kernel
example : (EvenAndNonsplit.certificate.checkedTamagawaRows.map (·.value)) = [2, 2] := by
  decide +kernel

private meta def rejected (name : Name) (check : String) (command : Syntax) :
    CommandElabM Unit := do
  let saved ← get
  let diagnostics ← try
    elabCommand command
    let errors := (← get).messages.toList.filter (·.severity == .error)
    errors.mapM fun error => error.data.toString
  catch error =>
    pure [← error.toMessageData.toString]
  let leaked := (← getEnv).contains (name ++ `witness)
  set saved
  unless diagnostics.any (fun msg => (msg.splitOn check).length > 1) do
    throwError "Expected {check} to reject {name}, received {diagnostics}"
  if leaked then throwError "Rejected command leaked {name}.witness"

set_option maxHeartbeats 1200000 in
-- Audit three imports and elaborate all nine independent malformed inputs in one command.
run_cmd do
  for name in [``imported_tamagawa24, ``imported_tamagawaCoverage, ``imported_tamagawaPartial] do
    CertifyEC.auditAxioms name
  rejected `Duplicate24 "terminal_tamagawa_valid"
    (← `(certify_ec Duplicate24 from_json_string
      r#"{
        "ainvs": [0,-1,0,-4,4], "minimality": [2,2,2,2,2,2,2,2,3,3], "bad_primes": [2,3],
        "terminal_tamagawa": [
          {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -5,
           "u": 1, "r": 0, "s": 1, "t": 2,
           "residue": {"root":0}},
          {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -5,
           "u": 1, "r": 0, "s": 1, "t": 2,
           "residue": {"root":0}}
        ]
      }"#))
  rejected `Missing24 "terminal_tamagawa_complete"
    (← `(certify_ec Missing24 from_json_string
      r#"{
        "ainvs": [0,-1,0,-4,4], "minimality": [2,2,2,2,2,2,2,2,3,3], "bad_primes": [2,3],
        "terminal_tamagawa": [
          {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -5,
           "u": 1, "r": 0, "s": 1, "t": 2,
           "residue": {"root":0}}
        ]
      }"#))
  rejected `Extra24 "terminal_tamagawa_complete"
    (← `(certify_ec Extra24 from_json_string
      r#"{
        "ainvs": [0,-1,0,-4,4], "minimality": [2,2,2,2,2,2,2,2,3,3], "bad_primes": [2,3],
        "terminal_tamagawa": [
          {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -5,
           "u": 1, "r": 0, "s": 1, "t": 2,
           "residue": {"root":0}},
          {"prime": 3, "tamagawa_number": 2, "kodaira_symbol": 6,
           "u": 1, "r": 1, "s": 0, "t": 0},
          {"prime": 5, "tamagawa_number": 1, "kodaira_symbol": 1,
           "u": 1, "r": 0, "s": 0, "t": 0}
        ]
      }"#))
  rejected `WrongSymbol "terminal_tamagawa_valid"
    (← `(certify_ec WrongSymbol from_json_string
      r#"{
        "ainvs": [0,-1,0,-4,4],
        "terminal_tamagawa": [
          {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -2,
           "u": 1, "r": 0, "s": 1, "t": 2,
           "residue": {"root":0}}
        ]
      }"#))
  rejected `WrongRoot "terminal_tamagawa_valid"
    (← `(certify_ec WrongRoot from_json_string
      r#"{
        "ainvs": [0,-1,1,-10,-20],
        "terminal_tamagawa": [
          {"prime": 11, "tamagawa_number": 5, "kodaira_symbol": 9,
           "u": 1, "r": 5, "s": 0, "t": 5,
           "residue": {"root":0}}
        ]
      }"#))
  rejected `WrongFactor "terminal_tamagawa_valid"
    (← `(certify_ec WrongFactor from_json_string
      r#"{
        "ainvs": [0,-1,0,-4,4],
        "terminal_tamagawa": [
          {"prime": 2, "tamagawa_number": 3, "kodaira_symbol": -5,
           "u": 1, "r": 0, "s": 1, "t": 2,
           "residue": {"root":0}}
        ]
      }"#))
  rejected `IncompleteRoots "terminal_tamagawa_valid"
    (← `(certify_ec IncompleteRoots from_json_string
      r#"{
        "ainvs": [0,0,0,-25,0],
        "terminal_tamagawa": [
          {"prime": 5, "tamagawa_number": 4, "kodaira_symbol": -1,
           "u": 1, "r": 0, "s": 0, "t": 0,
           "residue": {"roots":[0,1],"bezout_left":[1],"bezout_right":[]}}
        ]
      }"#))
  rejected `BadBezout "terminal_tamagawa_valid"
    (← `(certify_ec BadBezout from_json_string
      r#"{
        "ainvs": [0,0,0,-11,-14],
        "terminal_tamagawa": [
          {"prime": 2, "tamagawa_number": 1, "kodaira_symbol": -1,
           "u": 1, "r": 1, "s": 1, "t": 0,
           "residue": {"roots":[],"bezout_left":[1],"bezout_right":[0]}}
        ]
      }"#))
  rejected `NotIntegral "terminal_tamagawa_valid"
    (← `(certify_ec NotIntegral from_json_string
      r#"{
        "ainvs": [1,0,1,-11,12],
        "terminal_tamagawa": [
          {"prime": 7, "tamagawa_number": 2, "kodaira_symbol": 6,
           "u": 7, "r": 0, "s": 0, "t": 3}
        ]
      }"#))
