/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.DegreeTwoIsogeny
public import VerifiedLmfdb.Certificate.Witnesses.EllipticCertificate
public import VerifiedLmfdb.Verification.CurveData
public import VerifiedLmfdb.Verification.IntegralPointCount
public import VerifiedLmfdb.Verification.TorsionBoundFacts
public import VerifiedLmfdb.Verification.Support.Arithmetic
public import VerifiedLmfdb.Certificate.Witnesses.Invariants
public import VerifiedLmfdb.Verification.Support.Points
public import VerifiedLmfdb.Verification.Support.Torsion
public import VerifiedLmfdb.Verification.AbcQuality
public import VerifiedLmfdb.Verification.Support.Analytic
public import VerifiedLmfdb.Certificate.Witnesses.Algebraic
public import VerifiedLmfdb.Verification.Support.AlgebraicRank
public import VerifiedLmfdb.Verification.EllipticCurve.PointIndependence
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Nat.Factors

/-!
# Checked data for one integral Weierstrass equation

An optional field is present when its corresponding evidence has been checked.
A membership certificate attests the supplied points. An algebraic rank bound
and a proof of independence carry their stated lower-bound conclusions.
-/

@[expose] public section

namespace VerifiedLmfdb
open EllipticCurve

/-- The integral Weierstrass equation indexing the whole certificate. -/
def EllipticCertificate.equation {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (_ : EllipticCertificate curve) : WeierstrassCurve ℤ :=
  curve

end VerifiedLmfdb
