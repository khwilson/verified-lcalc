/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.ArtifactData
public import VerifiedLmfdb.Certificate.Numerical.Intervals

/-! Mathematical cutoff acceptance predicate for numerical observations. -/

@[expose] public section

namespace VerifiedLmfdb.NumericalRanks

/-- Mathematical acceptance conditions for one numerical observation. -/
def CutoffAccepts (expected : Request) (artifact : Artifact) : Prop :=
  artifact.request = expected ∧
  expected.computation.formatVersion = 1 ∧
  2 ≤ expected.policy.precisionBits ∧
  expected.computation.settings.precisionBits = expected.policy.precisionBits ∧
  artifact.numericalLowerBound ≤ expected.computation.settings.maxDerivative + 1 ∧
  artifact.derivativeBoxes.length = artifact.numericalLowerBound ∧
  ∀ b ∈ artifact.derivativeBoxes, b.WithinCutoff expected.policy.cutoff

end VerifiedLmfdb.NumericalRanks
