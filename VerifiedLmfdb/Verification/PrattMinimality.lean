/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

-- Kernel reduction of the exported checker uses the upstream Lucas evaluator.
public import Mathlib.Tactic.Primality.Lucas
public import VerifiedLmfdb.Numerics.EllipticCurve.ReductionCore

import VerifiedLmfdb.Verification.EllipticCurve.Correctness

/-! # Replay of Lucas certificates for discriminant factorizations -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open Mathlib.Tactic.Primality

/-- A factor is available from an earlier node or the small-prime decision procedure. -/
def PrattNode.factorAvailable (proven : List Nat) (p : Nat) : Bool :=
  proven.contains p || (decide (p ≤ 4096) && isPrime p)

private theorem prime_of_available {proven : List Nat}
    (hproven : ∀ p ∈ proven, p.Prime) {p : Nat}
    (h : PrattNode.factorAvailable proven p = true) : p.Prime := by
  rcases Bool.or_eq_true_iff.mp h with hm | hs
  · exact hproven p (List.contains_iff_mem.mp hm)
  · exact (isPrime_correct p).mp (Bool.and_eq_true_iff.mp hs).2

/-- The Mathlib witness contained in a node, with the exponents supplied separately. -/
def PrattNode.lucasWitness (node : PrattNode) : LucasWitness :=
  ⟨node.root, node.factors.map Prod.fst⟩

/-- Check the candidate primitive root and the complete factorization of the predecessor. -/
def PrattNode.lucasValid (node : PrattNode) : Bool :=
  node.factors.all (fun f => f.2 != 0 && decide (f.2 ≤ node.prime.log2)) &&
    lucasCheck node.prime node.lucasWitness.root node.factors

/-- Check all nodes in order, then check that the requested factors are covered. -/
def PrattNode.checkList (proven : List Nat) (nodes : List PrattNode) (factors : List Nat) : Bool :=
  match nodes with
  | [] => factors.all (PrattNode.factorAvailable proven)
  | node :: rest =>
    node.lucasWitness.primeFactors.all (PrattNode.factorAvailable proven) && node.lucasValid &&
      PrattNode.checkList (node.prime :: proven) rest factors

private theorem prime_of_lucasValid (node : PrattNode)
    (hprimes : ∀ q ∈ node.lucasWitness.primeFactors, q.Prime) (h : node.lucasValid = true) :
    node.prime.Prime := by
  have hcheck := (Bool.and_eq_true_iff.mp h).2
  apply prime_of_lucasCheck _ hcheck
  intro factor hfactor
  exact hprimes factor.1 (List.mem_map.mpr ⟨factor, hfactor, rfl⟩)

private theorem primes_of_prattCheck (nodes : List PrattNode)
    (proven factors : List Nat) (hproven : ∀ p ∈ proven, p.Prime)
    (h : PrattNode.checkList proven nodes factors = true) : ∀ p ∈ factors, p.Prime := by
  induction nodes generalizing proven with
  | nil =>
    intro p hp
    exact prime_of_available hproven (List.all_eq_true.mp h p hp)
  | cons node rest ih =>
    have h' := Bool.and_eq_true_iff.mp h
    have hnode := Bool.and_eq_true_iff.mp h'.1
    have hprime := prime_of_lucasValid node
      (fun p hp => prime_of_available hproven (List.all_eq_true.mp hnode.1 p hp)) hnode.2
    apply ih (node.prime :: proven) _ h'.2
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hprime
    · exact hproven p hp

/-- Check the factor primality using supplied Lucas nodes or the ordinary decision procedure. -/
def MinimalityWitness.primesCheck (w : MinimalityWitness)
    (pratt : Option (List PrattNode)) : Bool :=
  match pratt with
  | none => w.primes.all isPrime
  | some nodes => PrattNode.checkList [] nodes w.primes

/-- The executable check used for a submitted minimality witness. -/
def MinimalityWitness.Checked (w : MinimalityWitness) (e : WeierstrassCurve ℤ)
    (pratt : Option (List PrattNode)) : Prop :=
  w.primesCheck pratt = true ∧
    w.primes.all (modelMinimalAt e) = true ∧ w.primes.prod = e.Δ.natAbs

instance (w : MinimalityWitness) (e : WeierstrassCurve ℤ) (pratt : Option (List PrattNode)) :
    Decidable (w.Checked e pratt) := by
  unfold MinimalityWitness.Checked
  infer_instance

/-- The optional faster primality check proves the existing minimality contract. -/
theorem MinimalityWitness.valid_of_checked (w : MinimalityWitness) (e : WeierstrassCurve ℤ)
    (pratt : Option (List PrattNode)) (h : w.Checked e pratt) : w.Valid e := by
  have hprime : ∀ p ∈ w.primes, p.Prime := by
    have hp := h.1
    unfold MinimalityWitness.primesCheck at hp
    split at hp
    · exact fun p hp' => (isPrime_correct p).mp (List.all_eq_true.mp hp p hp')
    · exact primes_of_prattCheck _ [] w.primes (by simp) hp
  refine ⟨List.all_eq_true.mpr fun p hp => ?_, h.2.2⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨(isPrime_correct p).mpr (hprime p hp), List.all_eq_true.mp h.2.1 p hp⟩

end VerifiedLmfdb.EllipticCurve
