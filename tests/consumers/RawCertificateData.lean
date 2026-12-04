/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.Intervals
import VerifiedLmfdb.Numerics.Precision
import VerifiedLmfdb.Certificate.Witnesses.InputData
import VerifiedLmfdb.Upstream.WeierstrassInstances
import Lean

/-! Import-only check that raw payload records stay independent of formulas and evaluators. -/

open Lean Elab Command

run_cmd do
  let imported := (← getEnv).allImportedModuleNames
  for implementation in [`VerifiedLmfdb.Numerics.EllipticCurve.CoefficientCore,
    `VerifiedLmfdb.Numerics.EllipticCurve.CentralDefinitions,
    `VerifiedLmfdb.Numerics.EllipticCurve.DerivativeDefinitions,
    `VerifiedLmfdb.Numerics.EllipticCurve.CentralCore,
    `VerifiedLmfdb.Numerics.EllipticCurve.DerivativeCore,
    `VerifiedLmfdb.Verification.CentralEvaluator,
    `VerifiedLmfdb.Verification.DerivativeEvaluator] do
    if imported.contains implementation then
      throwError m!"raw certificate data imported implementation module {implementation}"
