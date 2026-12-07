import VerifiedLmfdbTests.Fixtures.NegativeSigns

/-! # Imported analytic rank bound at a wild prime -/

open VerifiedLmfdb VerifiedLmfdb.EllipticCurve VerifiedLmfdb.Modularity

-- This separate subtype carries only a lower-bound proof, never an exact rank.
def negativeBound : {n : ℕ // n ≤ analyticOrderAt
    (modularWitness VerifiedLmfdbTests.Fixtures.NegativeSigns.C112_a1.equation
      VerifiedLmfdbTests.Fixtures.NegativeSigns.C112_a1.nonsingular).formL (1 : ℂ)} :=
  ⟨1, VerifiedLmfdbTests.Fixtures.NegativeSigns.C112_a1.analytic_rank_at_least_one⟩
#reduce negativeBound.val
