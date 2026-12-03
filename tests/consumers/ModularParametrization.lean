/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.ModularParametrization
import Lean

/-! Reuse the minimum modular map and the exact verified producer values. -/

open VerifiedLmfdb VerifiedLmfdb.Modularity VerifiedLmfdbTests.ModularParametrization11
open TauCeti.WorkedExamples Lean Elab Command

section

variable {level : ℕ} [h : GeometricModel11 level]

private noncomputable def checked11 : ModularParametrizationFacts curve11a2 :=
  Modular11.certificate.modularParametrization.get (by rfl)

example : (Modular11.certificate.modularDegree.get (by rfl)).value = 1 := rfl
example : (Modular11.certificate.maninConstant.get (by rfl)).value = 1 := rfl
example : (Modular11.certificate.optimal.get (by rfl)).value = 1 := rfl

example : letI : NeZero checked11.realization.level :=
      ⟨Nat.ne_of_gt checked11.realization.positiveLevel⟩
    checked11.pullback.degree = 1 :=
  checked11.degree_eq

example : letI : NeZero checked11.realization.level :=
      ⟨Nat.ne_of_gt checked11.realization.positiveLevel⟩
    checked11.pullback.PullsBackDifferential checked11.realization.form 1 :=
  checked11.differential

example : gammaZeroDifferentialPeriods checked11.realization.form 1 =
    ((curve11a2.baseChange ℚ).map (Rat.castHom ℂ)).periodLattice.toAddSubgroup := by
  let status := checked11.optimal.get (by rfl)
  exact status.property.mpr rfl

certify_ec Ambiguous from ({ equation := curve11a2, optimality := some 3 } : EllipticWitness)
  with_proofs (proofs h)

example : Ambiguous.witness.optimality = some 3 := rfl

example : Ambiguous.certificate.optimal = none := rfl

certify_ec MapOnly from ({ equation := curve11a2 } : EllipticWitness)
  with_proofs (proofs h)

example : MapOnly.certificate.modularDegree = none := rfl
example : MapOnly.certificate.maninConstant = none := rfl
example : MapOnly.certificate.optimal = none := rfl

example : let proof := MapOnly.certificate.modularParametrization.get (by rfl)
    letI : NeZero proof.realization.level := ⟨Nat.ne_of_gt proof.realization.positiveLevel⟩
    proof.pullback.degree = 1 :=
  (MapOnly.certificate.modularParametrization.get (by rfl)).degree_eq

certify_ec VerifiedLean from
  ({ equation := curve11a2, optimality := some 1, maninConstant := some 1 } : EllipticWitness)
  with_proofs (proofs h)

example : VerifiedLean.certificate.modularDegree = none := rfl

example : VerifiedLean.certificate.maninConstant.isSome =
    true := rfl

end

-- Actual LMFDB 11.a3 values without a proof of its degree-five modular map.
certify_ec ReportOnly from_json_string
  r#"{"ainvs":[0,-1,1,0,0],"degree":5,"manin_constant":5,"optimality":0}"#

example : ReportOnly.witness.maninConstant = some 5 := rfl

example : ReportOnly.certificate.modularDegree = none := rfl

private meta def rejectClaim (base : Name) (cmd : Syntax) (field : Name) :
    CommandElabM Unit := do
  let messages := (← get).messages
  let mut failed := false
  try
    elabCommand cmd
    failed := (← get).messages.hasErrors
  catch err =>
    let msg ← err.toMessageData.toString
    unless (msg.splitOn s!"failed checking {base}.{field}").length > 1 do
      throwError "Expected {base}.{field} to fail, got {msg}"
    failed := true
  let env ← getEnv
  set { (← get) with messages }
  unless failed do throwError "Bad modular claim accepted for {base}"
  for suffix in [`curve, `witness, `modular_parametrization_evidence, `modular_parametrization_fact,
      `modular_degree, `manin_constant, `optimality, `certificate] do
    if env.contains (base ++ suffix) then
      throwError "Rejected modular claim leaked {base ++ suffix}"

section

variable {level : ℕ} [h : GeometricModel11 level]

run_cmd do
  rejectClaim `BadManin (← `(certify_ec BadManin from_json_string
    r#"{"ainvs":[0,-1,1,-10,-20],"degree":1,"manin_constant":5,"optimality":1}"#
    with_proofs (proofs h))) `manin_constant
  rejectClaim `BadOptimality (← `(certify_ec BadOptimality from
    ({ equation := curve11a2, optimality := some 0, maninConstant := some 1 } : EllipticWitness)
    with_proofs (proofs h))) `optimality
  rejectClaim `BadDegree (← `(certify_ec BadDegree from
    ({ equation := curve11a2, modularDegree := some 5 } : EllipticWitness)
    with_proofs (proofs h))) `modular_degree
  let env ← getEnv
  if env.contains `Ambiguous.optimality then
    throwError "Ambiguous producer metadata emitted an optimality claim"
  for name in [``Modular11.modular_degree, ``Modular11.manin_constant,
      ``Modular11.optimality, ``Modular11.certificate, ``VerifiedLean.certificate] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"

end
