import VerifiedLmfdb.Certificate.CheckedElliptic

/-! The backend compatibility theorem reconstructs the historical Boolean check. -/

example {curve : WeierstrassCurve ℤ} (facts : VerifiedLmfdb.TorsionDivisorFacts curve) :
    VerifiedLmfdb.EllipticCurve.checkTorsionBound curve facts.evidence.firstPrime
      facts.evidence.secondPrime facts.evidence.bound = true :=
  facts.checked
