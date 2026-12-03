/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.SerreInvariantSpecs

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.Sort

/-! Proof companion for `VerifiedLmfdb.Certificate.SerreInvariantSpecs` (#130 G3). -/

@[expose] public section

namespace VerifiedLmfdb

private theorem mem_serreCandidatePrimes {d p : ℕ} :
    p ∈ serreCandidatePrimes d ↔
      p ∈ d.primeFactors ∨ ∃ q ∈ d.primeFactors,
        p ∈ (d.factorization q).primeFactors := by
  simp [serreCandidatePrimes]

/-- Outside the finite candidate set the semistable recipe returns the usual pair. -/
theorem semistableSerrePair_eq_usual_of_notMem (d : ℕ) {p : ℕ} (hp : p.Prime)
    (h : p ∉ serreCandidatePrimes d) : semistableSerrePair d p = usualSerrePair d := by
  have hp' : p ∉ d.primeFactors := fun hm =>
    h (mem_serreCandidatePrimes.mpr (Or.inl hm))
  have hval : d.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hp'
  have hfilter :
      (d.primeFactors.filter fun q => q ≠ p ∧ ¬ p ∣ d.factorization q) =
        d.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hqval : d.factorization q ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa using hq
    refine ⟨fun he => hp' (he ▸ hq), fun hd => h ?_⟩
    exact mem_serreCandidatePrimes.mpr
      (Or.inr ⟨q, hq, Nat.mem_primeFactors.mpr ⟨hp, hd, hqval⟩⟩)
  simp [semistableSerrePair, usualSerrePair, hval, hfilter]

/-- The enumeration contains precisely every prime and its exceptional pair. -/
theorem mem_semistableSerreInvariants_iff (d p k n : ℕ) :
    (p, k, n) ∈ semistableSerreInvariants d ↔
      p.Prime ∧ (k, n) = semistableSerrePair d p ∧ (k, n) ≠ usualSerrePair d := by
  unfold semistableSerreInvariants
  simp only [List.mem_map, List.mem_insertionSort, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨hq, he⟩, h⟩
    have hprime : q.Prime := by
      rcases mem_serreCandidatePrimes.mp hq with hq | ⟨_, _, hq⟩
      · exact Nat.prime_of_mem_primeFactors hq
      · exact Nat.prime_of_mem_primeFactors hq
    obtain ⟨rfl, hpair⟩ := Prod.mk.inj h
    exact ⟨hprime, hpair.symm, hpair ▸ he⟩
  · rintro ⟨hp, hpair, he⟩
    have hne : semistableSerrePair d p ≠ usualSerrePair d := hpair ▸ he
    refine ⟨p, ⟨?_, hne⟩, congrArg (fun pair => (p, pair)) hpair.symm⟩
    by_contra hn
    exact hne (semistableSerrePair_eq_usual_of_notMem d hp hn)

end VerifiedLmfdb
