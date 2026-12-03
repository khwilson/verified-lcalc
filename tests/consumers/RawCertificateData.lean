import VerifiedLmfdb.Certificate.Numerical.Intervals
import VerifiedLmfdb.Certificate.Numerical.Precision
import VerifiedLmfdb.Certificate.Support.Transcripts
import VerifiedLmfdb.Certificate.Numerical.Outputs
import Lean

/-! Import-only check that raw payload records stay independent of formulas and evaluators. -/

open Lean Elab Command

run_cmd do
  let imported := (← getEnv).allImportedModuleNames
  for implementation in [`VerifiedLmfdb.EllipticCurve.CoefficientCore,
    `VerifiedLmfdb.EllipticCurve.CentralDefinitions,
    `VerifiedLmfdb.EllipticCurve.DerivativeDefinitions,
    `VerifiedLmfdb.EllipticCurve.CentralCore,
    `VerifiedLmfdb.EllipticCurve.DerivativeCore,
    `VerifiedLmfdb.Verification.CentralEvaluator,
    `VerifiedLmfdb.Verification.DerivativeEvaluator] do
    if imported.contains implementation then
      throwError m!"raw certificate data imported implementation module {implementation}"
