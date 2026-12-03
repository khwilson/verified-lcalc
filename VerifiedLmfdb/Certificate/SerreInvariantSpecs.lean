/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.Sort

/-!
# The semistable Serre recipe

For a globally minimal semistable model with good reduction at two, Serre's local
rules compute the weight and prime-to-ℓ conductor of the residual representation
from the valuations of the absolute minimal discriminant. See Serre,
*Sur les représentations modulaires de degré 2*, Proposition 5
and §§4.1.11–12, DOI 10.1215/S0012-7094-87-05413-5.

This module defines the finite enumeration for those formulas.
Its completeness proofs live in `Verification.Support.SerreRecipe`.
The general comparison with intrinsic Galois-theoretic invariants is external.
-/

@[expose] public section

namespace VerifiedLmfdb

/-- The usual pair of weight and conductor for the semistable recipe. -/
def usualSerrePair (d : ℕ) : ℕ × ℕ :=
  (2, d.primeFactors.prod id)

/-- Serre's semistable formulas in terms of the absolute minimal discriminant. -/
def semistableSerrePair (d p : ℕ) : ℕ × ℕ :=
  (if p ∣ d.factorization p then 2 else p + 1,
    (d.primeFactors.filter fun q => q ≠ p ∧ ¬ p ∣ d.factorization q).prod id)

/-- Primes of bad reduction and prime divisors of their discriminant valuations. -/
def serreCandidatePrimes (d : ℕ) : List ℕ :=
  (d.primeFactorsList ++ d.primeFactorsList.flatMap fun q =>
    (d.factorization q).primeFactorsList).eraseDups

/-- The entire list of exceptional triples in increasing order of prime. -/
def semistableSerreInvariants (d : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((serreCandidatePrimes d).filter fun p =>
    decide (semistableSerrePair d p ≠ usualSerrePair d)).insertionSort (· ≤ ·) |>.map
      fun p => (p, semistableSerrePair d p)

end VerifiedLmfdb
