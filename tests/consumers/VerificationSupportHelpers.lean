/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.Support.AlgebraicRank
import VerifiedLmfdb.Verification.Support.ExtensionData

/-! This consumer uses the fact helpers that `VerifiedLmfdb.Certificate.Contracts` no longer re-exports.

`CertificateContracts` checks that the umbrella imports none of the `Verification.Support`
helpers, so the examples that need them live here. -/

open VerifiedLmfdb

#check StoredTorsionGrowthFact.equivalence

section MordellWeilInstance
variable {W : WeierstrassCurve ℚ} [W.toAffine.IsElliptic]

example : Module.Finite ℤ W.toAffine.Point := by infer_instance

example (n : ℕ) (h : Module.rank ℤ W.toAffine.Point = (n : Cardinal)) :
    EllipticCurve.AlgebraicRankBounds W :=
  .ofRankEq n h
end MordellWeilInstance
