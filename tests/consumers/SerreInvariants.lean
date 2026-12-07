/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.SerreInvariants
import VerifiedLmfdb.Verification.Support.SerreInvariants
import Lean

/-! # Imported semistable Serre invariants and conductor identity -/

open Lean Elab Command
open VerifiedLmfdb VerifiedLmfdbTests.SerreInvariants NumberField WeierstrassCurve

example : (Serre37.certificate.serreInvariants.get (by rfl)).rows = [(37, 38, 1)] := rfl

example : (Serre69.certificate.serreInvariants.get (by rfl)).rows =
    [(2, 2, 3), (3, 4, 23), (23, 24, 3)] := rfl

example : (Serre11.certificate.serreInvariants.get (by rfl)).rows =
    [(5, 2, 1), (11, 12, 1)] := rfl

/-- The checked 645.f1 rows are exactly the mathematical recipe on its discriminant. -/
theorem serre645_exactRows :
    [(2, 2, 43), (3, 4, 5), (5, 6, 129), (7, 2, 215), (43, 44, 15)] =
      semistableSerreInvariants Serre645.curve.Δ.natAbs :=
  (Serre645.certificate.serreInvariants.get (by rfl)).exactRows

theorem serre69_dyadic_complete (w n : ℕ) :
    (2, w, n) ∈ (Serre69.certificate.serreInvariants.get (by rfl)).rows ↔
      (w, n) = (2, 3) := by
  change (2, w, n) ∈ [(2, 2, 3), (3, 4, 23), (23, 24, 3)] ↔ _
  simp

theorem serre69_usual_conductor :
    Ideal.absNorm (algorithmicConductor (𝓞 ℚ) (Serre69.curve.baseChange ℚ)) = 69 :=
  (Serre69.certificate.serreInvariants.get (by rfl)).usualConductor_eq.symm.trans
    (by with_unfolding_all rfl)

run_cmd do
  for name in [``Serre37.certificate, ``Serre37.serre_invariants, ``Serre69.certificate,
      ``Serre69.serre_invariants, ``serre69_dyadic_complete, ``serre69_usual_conductor,
      ``semistableSerreInvariantsFromFactors_eq, ``Serre645.certificate,
      ``Serre645.serre_invariants, ``serre645_exactRows] do
    for axiomName in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"
