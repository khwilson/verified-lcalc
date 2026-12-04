/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.EllipticCurve.CoefficientCore
import VerifiedLmfdb.Numerics.Tate.TameCore

/-! # Kernel checks for reused arithmetic interfaces -/

-- Retain the former valuation routine's zero, unit, and composite-base behavior.
example : padicValNat 0 72 = 0 ∧ padicValNat 1 72 = 0 ∧ padicValNat 2 0 = 0 := by
  decide +kernel
example : padicValNat 4 64 = 3 ∧ padicValNat 2 72 = 3 ∧ padicValNat 3 72 = 2 := by
  decide +kernel

example : padicValNat 0 72 = 0 ∧ padicValNat 1 72 = 0 ∧ padicValNat 2 0 = 0 := by
  decide +kernel

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Direct use of Mathlib's finite square predicate and Legendre symbol.
example : IsSquare (-1 : ZMod 2) := by decide +kernel
example : IsSquare (1 : ZMod 4) ∧ ¬ IsSquare (2 : ZMod 4) := by decide +kernel
example : legendreSym 3 (-1) = -1 ∧ legendreSym 5 (-1) = 1 := by decide +kernel

-- The shared evaluator preserves sentinel and small singular-model counts.
private def cusp : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, 0⟩
open VerifiedLmfdb.EllipticCurve
example : computePointCount cusp 0 = 1 ∧ computeFrobeniusTrace cusp 0 = 0 := by decide +kernel
example : computePointCount cusp 1 = 2 ∧ computeFrobeniusTrace cusp 1 = 0 := by decide +kernel
example : computePointCount cusp 2 = 3 ∧ computeFrobeniusTrace cusp 2 = 0 := by decide +kernel
example : computePointCount cusp 3 = 4 ∧ computeFrobeniusTrace cusp 3 = 0 := by decide +kernel
