/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.MordellWeilSaturation

/-! # Imported exact basis and full-rank counterexample -/

noncomputable section

open Lean Elab Command VerifiedLmfdb VerifiedLmfdbTests.MordellWeilSaturation

/-- The free family in the imported certificate. -/
def importedSaturatedFamily : MwGeneratorsFact Checked.curve :=
  (Checked.certificate.mwGenerators.bind MordellWeilGeneratorsFact.free).get (by rfl)

/-- The basis certificate uses the same indexed points as the generator knowl. -/
def importedSaturatedBasis : MordellWeilBasisFact importedSaturatedFamily.family.2 :=
  importedSaturatedFamily.basis.get (by rfl)

/-- The imported points span the full Mordell–Weil quotient. -/
theorem importedMordellWeilSpan :
    let E := Checked.curve.baseChange ℚ
    Submodule.span ℤ (Set.range
      (fun i => (Submodule.Quotient.mk (importedSaturatedFamily.family.2 i) :
        E.toAffine.PointModTorsion))) = ⊤ := by
  dsimp only
  rw [show (fun i => Submodule.Quotient.mk (importedSaturatedFamily.family.2 i)) =
    ⇑importedSaturatedBasis.basis from funext importedSaturatedBasis.correct]
  exact importedSaturatedBasis.basis.span_eq

/-- The imported points are independent in the same quotient. -/
theorem importedMordellWeilIndependence :
    let E := Checked.curve.baseChange ℚ
    LinearIndependent ℤ
      (fun i => (Submodule.Quotient.mk (importedSaturatedFamily.family.2 i) :
        E.toAffine.PointModTorsion)) := by
  dsimp only
  rw [show (fun i => Submodule.Quotient.mk (importedSaturatedFamily.family.2 i)) =
    ⇑importedSaturatedBasis.basis from funext importedSaturatedBasis.correct]
  exact importedSaturatedBasis.basis.linearIndependent

example : (evidence 2 two_ne_zero dvd_rfl).valid = false := by decide +kernel

certify_ec MembershipOnly from { equation := curve, generatorCoordinates := some [(1, 1)] }

example : (MembershipOnly.certificate.mwGenerators.bind MordellWeilGeneratorsFact.free).isSome =
    true :=
  rfl

example : ((MembershipOnly.certificate.mwGenerators.bind MordellWeilGeneratorsFact.free).get
    (by rfl)).basis.isNone = true := rfl

private meta def expectRejected (name label : Name) (command : Syntax) : CommandElabM Unit := do
  let saved := (← get).messages
  let diagnostics ← try
    elabCommand command
    let errors := (← get).messages.toList.filter (·.severity == .error)
    errors.mapM fun message => message.data.toString
  catch error =>
    pure [← error.toMessageData.toString]
  set { (← get) with messages := saved }
  unless diagnostics.any (fun message =>
      (message.splitOn s!"failed checking {name}.{label}").length > 1) do
    throwError "Expected {name}.{label} to reject the input: {diagnostics}"
  for suffix in [`curve, `integral_proofs, `mordell_weil_basis_fact, `certificate] do
    if (← getEnv).contains (name ++ suffix) then
      throwError "Rejected saturation request leaked {name ++ suffix}"

run_cmd do
  expectRejected `Doubled `mordell_weil_saturation_valid
    (← `(certify_ec Doubled from { equation := curve } with_proofs twiceAttachment))
  expectRejected `WrongFamily `mordell_weil_basis_coordinates_match
    (← `(certify_ec WrongFamily from { equation := curve, generatorCoordinates := some [] }
      with_proofs oneAttachment))

run_cmd do
  for name in [``MordellWeilSaturationWitness.toFact,
      ``Checked.certificate, ``importedMordellWeilSpan, ``importedMordellWeilIndependence] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
