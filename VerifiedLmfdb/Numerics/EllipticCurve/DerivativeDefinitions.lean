/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.InputData
public import VerifiedLmfdb.Numerics.Intervals
public import VerifiedLmfdb.Numerics.Precision
public import VerifiedLmfdb.Upstream.WeierstrassInstances
public import VerifiedLmfdb.Numerics.RealIntervalCore
public import VerifiedLmfdb.Numerics.RationalExpCore

/-! Exact quadrature and tail formulas used by derivative payload specifications.
Evaluator search and correctness theorems live in `DerivativeCore`. -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve
open Numerics

-- Retain the exact first-moment endpoints for existing derivative payloads.
/-- Enclose a power of a nonnegative logarithm using bounds at its two endpoints. -/
def logMomentBounds (order : ℕ) (left right : ℚ) (bits : ℕ) : RealInterval :=
  let lo := (logBounds left 8 bits).1
  let hi := (logBounds right 8 bits).2
  if order = 1 then (lo, hi) else ((max 0 lo) ^ order, (max 0 hi) ^ order)

/-- Enclose the integral of the logarithmic moment over one rational interval. -/
def mellinMomentCellBounds (order : ℕ) (cs : List Int) (al ah left right : Rat) (bits : Nat) :
    Option RealInterval := do
  let dyadic := rationalExpDyadicBounds (-ah * right) (-al * left) bits
  let q := Prod.map Dyadic.toRat Dyadic.toRat dyadic
  let rem ← polynomialTailBound q.2 3 cs.length
  let bounds := dyadicPolynomialBounds bits dyadic cs
  let poly := Prod.map Dyadic.toRat Dyadic.toRat bounds
  let partialSum := intervalMul q poly
  let f := (partialSum.1 - rem, partialSum.2 + rem)
  let logs := logMomentBounds order left right bits
  return roundInterval bits (intervalMul (right - left, right - left) (intervalMul logs f))

/-- First-moment cell bounds used by the existing derivative payload. -/
def derivativeCellBounds := mellinMomentCellBounds 1

/-- Enclose the logarithmic moment on the finite interval `[1, cutoff]`. -/
def mellinMomentFiniteBounds (order : ℕ) (cs : List Int) (al ah : Rat) (bits steps cutoff : Nat) :
    Option RealInterval := do
  let cells ← (List.range (steps * (cutoff - 1))).mapM fun (j : Nat) =>
    mellinMomentCellBounds order cs al ah (1 + (j : Rat) / steps)
      (1 + ((j + 1 : Nat) : Rat) / steps) bits
  return sumIntervalBounds bits cells

/-- First-moment finite quadrature used by the existing derivative payload. -/
def derivativeFiniteBounds := mellinMomentFiniteBounds 1

/-- The bound uses log(t)<=t and monotonicity of t*exp(-alpha*t/2)
for alpha*t>=2; the Fourier coefficient bound supplies 1/(1-8 * q). -/
def derivativeInfiniteTail (al : Rat) (bits cutoff : Nat) : Option Rat :=
  let q := (rationalExpBounds (-al * cutoff) (-al * cutoff) bits).2
  if 0 < al ∧ 1 ≤ cutoff ∧ 2 ≤ al * cutoff ∧ 0 ≤ q ∧ 8 * q < 1 then
    some (2 * cutoff / al * q / (1 - 8 * q))
  else none

/-- Outward bounds for the real first derivative, obtained from the normalized
integral enclosure and the enclosing positive Mellin scale. -/
def DerivativeResult.realDerivativeBounds (r : DerivativeResult) : RealInterval :=
  intervalMul (2 * r.alphaLo, 2 * r.alphaHi) (r.box.reLo, r.box.reHi)

end VerifiedLmfdb.EllipticCurve
