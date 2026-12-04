/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.EllipticCurve.ReductionCore

/-! # Finite root tests and Frobenius traces for singular reductions -/

@[expose] public section
namespace VerifiedLmfdb.EllipticCurve

/-- Evaluation of the tangent quadratic defining split multiplicative reduction. -/
def nodeValue (e : (WeierstrassCurve ℤ)) (x : Int) : Int :=
  e.c₄ * x ^ 2 + e.a₁ * e.c₄ * x -
    (54 * e.b₆ - 3 * e.b₂ * e.b₄ + e.a₂ * e.c₄)

/-- Linear search for a root, rather than quadratic enumeration of equation points. -/
def hasNodeRoot (e : (WeierstrassCurve ℤ)) (p : Nat) : Bool :=
  (List.range p).any (fun x => decide (nodeValue e x % (p : Int) = 0))

/-- Trace at a bad prime of the supplied equation. Correctness is proved for
prime p and vanishing discriminant in BadPrime.lean. -/
def singularTrace (e : (WeierstrassCurve ℤ)) (p : Nat) : Int :=
  if e.c₄ % (p : Int) = 0 then 0 else if hasNodeRoot e p then 1 else -1

end VerifiedLmfdb.EllipticCurve
