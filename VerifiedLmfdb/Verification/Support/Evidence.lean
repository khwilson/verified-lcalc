/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Analytic.EvidencePredicates

/-! Proof companion for `VerifiedLmfdb.Certificate.Analytic.EvidencePredicates` (#130 G3). -/

@[expose] public section

namespace VerifiedLmfdb.Artifacts

/-- Data checks alone cannot supply an elliptic-curve interpretation. -/
theorem ellipticCurve_not_denotes (e : (WeierstrassCurve ℤ))
    (n : Normalization) (f : ℂ → ℂ) :
    ¬ (Subject.ellipticCurve e n).Denotes f := by
  simp [Subject.Denotes]

end VerifiedLmfdb.Artifacts
