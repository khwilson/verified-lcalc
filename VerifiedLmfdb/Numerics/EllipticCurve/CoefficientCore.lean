/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.CoefficientDefinitions

/-!
# Arithmetic coefficient tables and finite prefix eligibility

Correctness lemmas for the finite prime-power coefficient table.

## Executable eligibility checks for coefficient prefixes
-/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

theorem primePowerTable_correct (e : WeierstrassCurve ℤ) (limit : Nat)
    (f : Nat × (Nat → Int)) :
    f ∈ primePowerTable e limit ↔
      ∃ p, p ≤ limit ∧ isPrime p = true ∧ f = (p, computePrimePowerCoefficient e p) := by
  simp only [primePowerTable, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨p, ⟨hp, hi⟩, hf⟩
    exact ⟨p, by omega, hi, hf.symm⟩
  · rintro ⟨p, hp, hi, hf⟩
    exact ⟨p, ⟨by omega, hi⟩, hf.symm⟩

end VerifiedLmfdb.EllipticCurve

end

@[expose] public section
namespace VerifiedLmfdb.EllipticCurve

/-- A sufficient, decidable prefix criterion. Prime powers beyond the prefix
need no local-factor identification. Repeated primes within it require a trace
whose magnitude rules out all bad local factors in the actual curve. -/
def prefixSupported (e : (WeierstrassCurve ℤ)) (limit : Nat) : Bool :=
  ((List.range (limit + 1)).filter isPrime).all fun p =>
    goodReduction e p && decide (limit < p ^ 2 ∨ 1 < (computeFrobeniusTrace e p).natAbs)

end VerifiedLmfdb.EllipticCurve

end
