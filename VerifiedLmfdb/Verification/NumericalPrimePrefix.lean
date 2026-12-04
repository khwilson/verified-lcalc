/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.PrimeCoefficientRows
public import VerifiedLmfdb.Verification.CurveData

/-! Reuse a witness's checked prime coefficients in the numerical evaluator. -/

@[expose] public section

namespace VerifiedLmfdb
open EllipticCurve

/-- The checked prime rows may replace point counting in the numerical prefix.
The coverage test matches the exact prime indices of the original table. -/
theorem EllipticWitness.modelCoefficientsFromPrimeRows_eq (w : EllipticWitness) (limit : Nat)
    (h : w.primeCoefficientsValid = true) :
    modelCoefficientsFromPrimeRows w.equation limit (w.primeCoefficients.getD []) =
      modelCoefficients w.equation limit := by
  unfold modelCoefficientsFromPrimeRows
  dsimp only
  split
  next hindices =>
    unfold modelCoefficients primePowerTable
    rw [← hindices, List.map_map]
    congr 1
    funext j
    congr 1
    apply List.map_congr_left
    intro row hr
    have hrow := List.all_eq_true.mp h row (List.mem_filter.mp hr).1
    have htrace := of_decide_eq_true (Bool.and_eq_true_iff.mp hrow).2
    simp [computePrimePowerCoefficient, htrace]
  next => rfl

end VerifiedLmfdb
