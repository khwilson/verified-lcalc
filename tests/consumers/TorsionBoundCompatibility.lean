/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.Support.CheckedElliptic

/-! The backend compatibility theorem reconstructs the historical Boolean check. -/

example {curve : WeierstrassCurve ℤ} (facts : VerifiedLmfdb.TorsionDivisorFacts curve) :
    VerifiedLmfdb.EllipticCurve.checkTorsionBound curve facts.evidence.firstPrime
      facts.evidence.secondPrime facts.evidence.bound = true :=
  facts.checked
