/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.Support.Torsion
import Lean

/-! The public torsion data import without the checker or proof adapter. -/

open VerifiedLmfdb Lean Elab Command

example : Type := TorsionBoundWitness
example (curve : WeierstrassCurve ℤ) : Type := TorsionDivisorFacts curve
example (curve : WeierstrassCurve ℤ) : Type := TorsionPrimeSupportFacts curve
example (curve : WeierstrassCurve ℤ) : Type := TorsionOrderFact curve

run_cmd do
  let imported := (← getEnv).allImportedModuleNames
  for backend in [`VerifiedLmfdb.Verification.TorsionBoundFacts,
    `VerifiedLmfdb.Verification.EllipticCurve.TorsionBound] do
    if imported.contains backend then
      throwError m!"torsion contract imported backend module {backend}"
