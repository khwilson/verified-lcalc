/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.MellinMoments

/-! # Imported Mellin enclosure and rejection of invalid numerical evidence -/

open VerifiedLmfdb VerifiedLmfdb.Modularity VerifiedLmfdbTests.MellinMoments
open Lean Elab Command

private def second := Curve389.certificate.mellinMoment.get (by rfl)
private def odd := Curve37.certificate.mellinMoment.get (by rfl)

private theorem second_order : second.fst = 2 := by decide +kernel
example : odd.fst = 1 := by decide +kernel
example : 0 < second.snd.lo ∧ second.snd.lo < second.snd.hi := by decide +kernel
example : 0 < odd.snd.lo ∧ odd.snd.lo < odd.snd.hi := by decide +kernel

/-- The imported certificate gives the interval for any explicit arithmetic realization. -/
theorem importedMellinSecond (m : ArithmeticModularRealization Curve389.curve) :
    let value := (iteratedDeriv 2 (mellin m.toModularRealization.imaginaryFunction) 1).re
    (second.snd.lo : ℝ) ≤ value ∧ value ≤ (second.snd.hi : ℝ) := by
  simpa only [second_order] using second.snd.correct m

private def secondWitness := (Curve389.witness.mellinMoment.get (by rfl)).2
private def oddWitness := (Curve37.witness.mellinMoment.get (by rfl)).2

certify_ec Vanishing from
  { Curve37.witness with mellinMoment := some (2, { oddWitness with tailUpper := 0 }) }

private def vanishing := Vanishing.certificate.mellinMoment.get (by rfl)

/-- A vanishing Fricke factor yields the exact zero interval. -/
theorem exactMellinZero (m : ArithmeticModularRealization Vanishing.curve) :
    (iteratedDeriv 2 (mellin m.toModularRealization.imaginaryFunction) 1).re = 0 := by
  have ⟨lo, hi⟩ := vanishing.snd.correct m
  have hlo : vanishing.snd.lo = 0 := by decide +kernel
  have hhi : vanishing.snd.hi = 0 := by decide +kernel
  have hk : vanishing.fst = 2 := by decide +kernel
  rw [hlo, Rat.cast_zero, hk] at lo
  rw [hhi, Rat.cast_zero, hk] at hi
  exact le_antisymm hi lo

private meta def expectRejected (base field : Name) (command : Syntax) : CommandElabM Unit := do
  let saved := (← get).messages
  let diagnostics ← try
    elabCommand command
    (← get).messages.toList.mapM fun message => message.data.toString
  catch error => pure [← error.toMessageData.toString]
  let env ← getEnv
  set { (← get) with messages := saved }
  let expected := s!"failed checking {base}.{field}"
  unless diagnostics.any (fun diagnostic => (diagnostic.splitOn expected).length > 1) do
    throwError "Expected rejection while checking {base}.{field}, got {diagnostics}"
  for suffix in [`curve, `witness, `mellin_moment_candidate, `mellin_moment_fact, `certificate] do
    if env.contains (base ++ suffix) then
      throwError "Rejected Mellin witness leaked {base ++ suffix}"

run_cmd do
  expectRejected `ShortTail `mellin_moment_valid (← `(certify_ec ShortTail from
    { Curve389.witness with mellinMoment := some (2, { secondWitness with tailUpper := 0 }) }))
  expectRejected `WrongPrefix `dirichlet_coefficients_value_valid (← `(certify_ec WrongPrefix from
    { Curve389.witness with
      dirichletCoefficients :=
        some (2 :: (Curve389.witness.dirichletCoefficients.getD []).drop 1) }))
  for declaration in [``importedMellinSecond, ``exactMellinZero,
      ``Curve389.mellin_moment_fact, ``Curve37.mellin_moment_fact] do
    for axiomName in ← liftTermElabM (Lean.collectAxioms declaration) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected Mellin enclosure axiom: {axiomName}"
