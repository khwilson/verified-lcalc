/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.CoefficientDefinitions

/-! Build a Dirichlet coefficient prefix from already checked prime rows. -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

/-- Assemble the prefix from a complete increasing list of prime traces through
`limit`, allowing additional rows above `limit`. Partial or differently ordered
rows use the ordinary point-counting evaluator. -/
def modelCoefficientsFromPrimeRows (e : WeierstrassCurve ℤ) (limit : Nat)
    (rows : List (Nat × Int)) : List Int :=
  let boundedRows := rows.filter fun row => decide (row.1 ≤ limit)
  if boundedRows.map Prod.fst = (List.range (limit + 1)).filter isPrime then
    let table := boundedRows.map fun (p, a) =>
      (p, localCoefficient a (if goodReduction e p then (p : Int) else 0))
    (List.range limit).map fun j => coefficientFromPrimePowers table (j + 1)
  else modelCoefficients e limit

end VerifiedLmfdb.EllipticCurve
