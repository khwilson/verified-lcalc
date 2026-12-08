/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.EllipticCurve.DerivativeCore
import VerifiedLmfdb.Numerics.RealInterval

/-! # Exact interval multiplication and derivative bounds -/

open VerifiedLmfdb VerifiedLmfdb.EllipticCurve VerifiedLmfdb.Numerics

-- Exhaustively compare with the four-corner formula on ordered integer intervals
-- across every sign pattern, including zero and singleton endpoints.
private def endpoints : List Rat := [-2, -1, 0, 1, 2]

example : (endpoints.all fun a => endpoints.all fun b =>
    endpoints.all fun c => endpoints.all fun d =>
      if a ≤ b ∧ c ≤ d then
        decide (intervalMul (a, b) (c, d) =
          (min (min (a*c) (a*d)) (min (b*c) (b*d)),
           max (max (a*c) (a*d)) (max (b*c) (b*d))))
      else true) = true := by decide +kernel

-- The reusable real enclosure theorem covers every rational input, including
-- intervals whose endpoints are not integral.
example (i j : RealInterval) (x y : ℝ)
    (hx : i.Contains x) (hy : j.Contains y) :
    (intervalMul i j).Contains (x*y) := intervalMul_sound i j x y hx hy

-- Invalid derivative inputs produce no evidence.
example : evaluateDerivative ⟨0, 0, 1, -1, 0⟩ 0 8 1 8 = none := by decide +kernel
example : evaluateDerivative ⟨0, 0, 1, -1, 0⟩ 37 8 0 8 = none := by decide +kernel
example : evaluateDerivative ⟨0, 0, 1, -1, 0⟩ 37 8 1 1 = none := by decide +kernel

-- Signed prefixes and the logarithm at one have exact interval bounds.
example : intervalMul (-3, 2) (-5, 7) = (-21, 15) := by decide +kernel
example : polynomialBounds 16 (0, 1) [-2, 1] = (-2, -1) := by decide +kernel
example : logBounds 1 8 53 = (0, 0) := by decide +kernel

-- Divergent majorants cannot be used as tail bounds.
example : polynomialTailBound 1 3 8 = none := by decide +kernel
example : derivativeInfiniteTail 0 53 8 = none := by decide +kernel
example : derivativeInfiniteTail (1 / 100) 53 8 = none := by decide +kernel
