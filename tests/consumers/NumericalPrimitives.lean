/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.BoxSound
import VerifiedLmfdb.Numerics.Precision
import VerifiedLmfdb.Numerics.CoefficientDefinitions
import VerifiedLmfdb.Numerics.DerivativeQuadrature
import VerifiedLmfdb.Numerics.MellinSplit
import Lean

/-! Numerical primitives keep their public interfaces without importing certificates. -/

open VerifiedLmfdb Lean Elab Command

#synth Repr Box
#synth DecidableEq Box
#synth Repr PrecisionPolicy
#synth DecidableEq PrecisionPolicy

example {b : Box} {z : ℂ} (h : b.excludesZero = true) (hz : b.Contains z) : z ≠ 0 :=
  Box.excludesZero_sound h hz

example (p : PrecisionPolicy) : p.cutoff = 2 / (2 ^ (p.precisionBits / 2) : Nat) :=
  PrecisionPolicy.cutoff_correct p

run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if (`VerifiedLmfdb.Certificate).isPrefixOf mod then
      throwError "numerical primitives imported certificate module {mod}"
  for (decl, source) in [(``Box, `VerifiedLmfdb.Numerics.InputData),
      (``PrecisionPolicy, `VerifiedLmfdb.Numerics.InputData),
      (``Box.Contains, `VerifiedLmfdb.Numerics.BoxPredicates),
      (``Box.isZero_sound, `VerifiedLmfdb.Numerics.BoxSound),
      (``Box.excludesZero_sound, `VerifiedLmfdb.Numerics.BoxSound)] do
    let some idx := env.getModuleIdxFor? decl | throwError "missing numerical primitive {decl}"
    unless env.allImportedModuleNames[idx.toNat]! == source do
      throwError "{decl} belongs in {source}"
    for axiomName in ← liftTermElabM (Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected numerical primitive axiom {axiomName} in {decl}"
