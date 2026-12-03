/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.EllipticCurve.SemistableArithmetic

/-! # Finite arithmetic examples for curves of conductors 14 and 17 -/

@[expose] public section
namespace VerifiedLmfdb.EllipticCurve.ArithmeticExamples

def curve14 : (WeierstrassCurve ℤ) := ⟨1, 0, 1, -11, 12⟩
def curve17 : (WeierstrassCurve ℤ) := ⟨1, -1, 1, -6, -4⟩

/-- A bad prime in characteristic two: the actual linear Euler factor gives
coefficient a_4=1. This uses no modularity assumption. -/
theorem curve14_bad_two : goodReduction curve14 2 = false := by decide +kernel

theorem curve14_coefficient_four : (WeierstrassCurve.baseChange curve14 ℚ).LFunction 4 = 1 := by
  have h := semistable_primePower curve14 (by decide +kernel) (by decide +kernel)
    2 (by decide) 2
  have hc : computePrimePowerCoefficient curve14 2 2 = 1 := by
    decide +kernel
  simpa only [show 2 ^ 2 = (4 : ℕ) by decide, hc] using h

/-- A good prime with trace -1: the actual quadratic Euler factor gives
coefficient a_4=-1. The previous trace-size shortcut could not prove this. -/
theorem curve17_good_two : goodReduction curve17 2 = true := by decide +kernel

theorem curve17_coefficient_four : (WeierstrassCurve.baseChange curve17 ℚ).LFunction 4 = -1 := by
  have h := semistable_primePower curve17 (by decide +kernel) (by decide +kernel)
    2 (by decide) 2
  have hc : computePrimePowerCoefficient curve17 2 2 = -1 := by
    decide +kernel
  simpa only [show 2 ^ 2 = (4 : ℕ) by decide, hc] using h

end VerifiedLmfdb.EllipticCurve.ArithmeticExamples
