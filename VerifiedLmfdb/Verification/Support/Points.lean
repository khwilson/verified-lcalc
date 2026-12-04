/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: verified-lcalc contributors
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.EllipticCertificate

/-! # Point-family views and counts -/

@[expose] public section

namespace VerifiedLmfdb

/-- The actual rational points selected by the verified source indices. -/
def IndependentPointFacts.points {curve : WeierstrassCurve ℚ} [curve.IsElliptic]
    {n : Nat} {source : Fin n → curve.toAffine.Point} (facts : IndependentPointFacts source)
    (i : Fin facts.rank) : curve.toAffine.Point :=
  source (facts.indices i)

/-- The number of submitted generator coordinates, derived from their checked membership. -/
def EllipticCertificate.generatorCount {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (facts : EllipticCertificate curve) : Option Nat :=
  (facts.mwGenerators.bind MordellWeilGeneratorsFact.free).map (·.family.1)

end VerifiedLmfdb
