/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.EllipticCurve.CoefficientCore

/-! # Executable eligibility checks for coefficient prefixes -/

@[expose] public section
namespace VerifiedLmfdb.EllipticCurve

/-- A sufficient, decidable prefix criterion. Prime powers beyond the prefix
need no local-factor identification. Repeated primes within it require a trace
whose magnitude rules out all bad local factors in the actual curve. -/
def prefixSupported (e : (WeierstrassCurve ℤ)) (limit : Nat) : Bool :=
  ((List.range (limit + 1)).filter isPrime).all fun p =>
    goodReduction e p && decide (limit < p ^ 2 ∨ 1 < (computeFrobeniusTrace e p).natAbs)

end VerifiedLmfdb.EllipticCurve
