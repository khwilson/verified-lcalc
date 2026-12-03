/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.EllipticCurve.BadPrime

/-! # Computed traces at the bad primes of curves 389.a1 and 5077.a1 -/

@[expose] public section
namespace VerifiedLmfdb.EllipticCurve.BadPrimeExamples
set_option maxRecDepth 100000

def curve389 : (WeierstrassCurve ℤ) := ⟨0, 1, 1, -2, 0⟩
def curve5077 : (WeierstrassCurve ℤ) := ⟨0, 0, 1, -7, 6⟩

set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the exact tangent count at all 389 residues.
/-- Kernel computation of the old resource-limit case, without p^2 point counting. -/
theorem curve389_trace : computeFrobeniusTrace curve389 389 = 1 := by
  let : Fact (Nat.Prime 389) := ⟨by decide +kernel⟩
  rw [← singularTrace_correct curve389 389 (by decide +kernel)]
  decide +kernel

set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the exact tangent count at all 5077 residues.
/-- The other old resource-limit case, using only 5077 tangent evaluations. -/
theorem curve5077_trace : computeFrobeniusTrace curve5077 5077 = -1 := by
  let : Fact (Nat.Prime 5077) := ⟨by decide +kernel⟩
  rw [← singularTrace_correct curve5077 5077 (by decide +kernel)]
  decide +kernel

end VerifiedLmfdb.EllipticCurve.BadPrimeExamples
