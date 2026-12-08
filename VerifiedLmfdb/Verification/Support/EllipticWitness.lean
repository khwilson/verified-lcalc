/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.EllipticCertificate
public import VerifiedLmfdb.Verification.Support.CurveProofs
public import VerifiedLmfdb.Certificate.Witnesses.Analytic
public import VerifiedLmfdb.Certificate.Witnesses.EllipticWitness
public import VerifiedLmfdb.Verification.Support.Torsion
public import VerifiedLmfdb.Verification.Support.AlgebraicRank
public import VerifiedLmfdb.Certificate.Witnesses.Algebraic
public import VerifiedLmfdb.Verification.EllipticCurve.AlgebraicRank
public import VerifiedLmfdb.Numerics.EllipticCurve.DerivativeCore
public import VerifiedLmfdb.Numerics.Tate.WildRootCore

/-! # Input for elliptic-curve certification

Optional claims and arithmetic witnesses for the `certify_ec` command.
-/

@[expose] public section

namespace VerifiedLmfdb
open EllipticCurve

namespace EllipticWitness

/-- The requested conductor exponents, keyed by their rational primes. -/
def conductorValuations (w : EllipticWitness) : Option (List (Nat × Nat)) :=
  let claims := (w.localInvariants.getD []).filterMap fun row =>
    row.conductorValuation.map fun exponent => (row.prime, exponent)
  if claims.isEmpty then none else some claims

/-- Convenience constructor for a complete rank-zero candidate. -/
def central (r : CentralResult) (m : MinimalityWitness) (d : WildData) : EllipticWitness :=
  { equation := r.equation, centralResult := some r, minimality := some m, localData := some d }

/-- Convenience constructor for a complete rank-one candidate. -/
def derivative (r : DerivativeResult) (m : MinimalityWitness) (d : WildData) : EllipticWitness :=
  { equation := r.equation, derivativeResult := some r, minimality := some m, localData := some d }

end EllipticWitness
end VerifiedLmfdb
