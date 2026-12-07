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

private theorem nodup_eraseDups (values : List ℕ) : values.eraseDups.Nodup := by
  match values with
  | [] => simp
  | p :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, nodup_eraseDups _⟩
termination_by values.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Evaluate the semistable recipe using a supplied factor list with multiplicity.
Only the valuations are factored when enumerating exceptional primes. -/
def semistableSerreInvariantsFromFactors (factors : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let support := factors.eraseDups
  let valuationPrimes (n : ℕ) := (List.range (n + 1)).filter fun p =>
    decide (p.Prime ∧ p ∣ n ∧ n ≠ 0)
  let candidates :=
    (support ++ support.flatMap fun q => valuationPrimes (factors.count q)).eraseDups
  let keep (p q : ℕ) := decide (q ≠ p ∧ ¬ p ∣ factors.count q)
  let pair (p : ℕ) := (if p ∣ factors.count p then 2 else p + 1,
    (support.filter (keep p)).prod)
  ((candidates.filter fun p => decide (pair p ≠ (2, support.prod))).insertionSort (· ≤ ·)).map
    fun p => (p, pair p)

/-- A prime list whose product is `d` gives the same ordered Serre rows as the recipe on `d`. -/
theorem semistableSerreInvariantsFromFactors_eq {d : ℕ} (factors : List ℕ)
    (product_eq : factors.prod = d) (factors_prime : ∀ p ∈ factors, p.Prime) :
    semistableSerreInvariantsFromFactors factors = semistableSerreInvariants d := by
  have perm := Nat.primeFactorsList_unique product_eq factors_prime
  have count_eq (p : ℕ) : factors.count p = d.factorization p :=
    (perm.count_eq p).trans Nat.primeFactorsList_count_eq
  have support_eq : factors.toFinset = d.primeFactors := List.toFinset_eq_of_perm _ _ perm
  let support := factors.eraseDups
  have support_set_eq : support.toFinset = d.primeFactors :=
    (List.toFinset.ext fun _ => List.mem_eraseDups).trans support_eq
  have usual_eq : support.prod = d.primeFactors.prod id := by
    rw [← support_set_eq]
    simpa only [List.map_id] using (List.prod_toFinset id (nodup_eraseDups factors)).symm
  let valuationPrimes (n : ℕ) := (List.range (n + 1)).filter fun p =>
    decide (p.Prime ∧ p ∣ n ∧ n ≠ 0)
  have valuation_mem (n p : ℕ) : p ∈ valuationPrimes n ↔ p ∈ n.primeFactors := by
    simp only [valuationPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.mem_primeFactors]
    exact ⟨And.right, fun h =>
      ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1), h⟩⟩
  let candidates :=
    (support ++ support.flatMap fun q => valuationPrimes (factors.count q)).eraseDups
  let keep (p q : ℕ) := decide (q ≠ p ∧ ¬ p ∣ factors.count q)
  let pair (p : ℕ) := (if p ∣ factors.count p then 2 else p + 1,
    (support.filter (keep p)).prod)
  have pair_eq (p : ℕ) : pair p = semistableSerrePair d p := by
    have hprod := (List.prod_toFinset id ((nodup_eraseDups factors).filter (keep p))).symm
    simp only [List.map_id, List.toFinset_filter] at hprod
    change (support.filter (keep p)).prod =
      (support.toFinset.filter fun q => keep p q = true).prod id at hprod
    simp only [pair, semistableSerrePair]
    rw [hprod, support_set_eq]
    simp only [count_eq, keep, decide_eq_true_eq]
  have candidate_mem (p : ℕ) : p ∈ candidates ↔ p ∈ serreCandidatePrimes d := by
    rw [mem_serreCandidatePrimes]
    simp only [candidates, support, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      valuation_mem, count_eq, ← support_eq, List.mem_toFinset]
  have candidates_perm : List.Perm candidates (serreCandidatePrimes d) :=
    (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).2 candidate_mem
  change ((candidates.filter fun p =>
    decide (pair p ≠ (2, support.prod))).insertionSort (· ≤ ·)).map (fun p => (p, pair p)) = _
  unfold semistableSerreInvariants
  simp only [pair_eq, usual_eq, usualSerrePair]
  congr 1
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _)
  exact (List.perm_insertionSort _ _).trans
    ((candidates_perm.filter _).trans (List.perm_insertionSort _ _).symm)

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
