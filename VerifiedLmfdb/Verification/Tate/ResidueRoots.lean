/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.Tamagawa
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.BinaryRec
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card
public import TauCeti.Algebra.Polynomial.Coeff.List

/-! # Finite certification of residue-polynomial roots

The verifier uses TauCeti's checked coefficient-list multiplication and synthetic division.
In the root-free test the exponentiation reduces modulo the remaining monic factor after
each binary step. Its degree therefore stays bounded independently of the residue prime.
-/

@[expose] public section

namespace VerifiedLmfdb.TateResidue

open Polynomial
open TauCeti.Polynomial (divModByMonicList modByMonicList mulCoeffList
  ofCoeffList_reverse_concat ofCoeffList_reverse_cons ofCoeffList_reverse_divModByMonicList
  ofCoeffList_reverse_modByMonicList ofCoeffList_reverse_mulCoeffList)

variable {R : Type*} [CommRing R]

/-- Interpret the descending tail of a monic polynomial, omitting its leading one. -/
noncomputable def monicPolynomial (tail : List R) : R[X] :=
  X ^ tail.length + ofCoeffList tail.reverse

theorem monicPolynomial_eq (tail : List R) :
    monicPolynomial tail = ofCoeffList (1 :: tail).reverse := by
  rw [ofCoeffList_reverse_cons, C_1, one_mul]
  rfl

/-- Evaluate a descending coefficient list by Horner’s rule. -/
def evalList (l : List R) (x : R) : R := l.foldl (fun a c => a * x + c) 0

/-- The coefficient-list evaluation agrees with evaluation of the associated polynomial. -/
theorem evalList_eq (l : List R) (x : R) :
    evalList l x = (ofCoeffList l.reverse).eval x := by
  simpa only [evalList, eval₂_id, RingHom.id_apply] using
    (TauCeti.Polynomial.eval₂_ofCoeffList_reverse (RingHom.id R) x l).symm

private theorem eval_remainder (tail l : List R) {x : R}
    (h : (monicPolynomial tail).eval x = 0) :
    (ofCoeffList (modByMonicList tail l).reverse).eval x = (ofCoeffList l.reverse).eval x := by
  rw [ofCoeffList_reverse_modByMonicList, modByMonic_eq_sub_mul_div]
  simp only [eval_sub, eval_mul]
  rw [show (X ^ tail.length + ofCoeffList tail.reverse : R[X]) = monicPolynomial tail from rfl,
    h, zero_mul, sub_zero]

/-- Reduce after each binary step when computing the remainder of a power of `X`. -/
def xPowRemainder (tail : List R) (n : ℕ) : List R :=
  Nat.binaryRec (modByMonicList tail [1])
    (fun bit _ prev =>
      let square := mulCoeffList prev prev
      modByMonicList tail (if bit then square ++ [0] else square)) n

private theorem eval_xPowRemainder (tail : List R) {x : R}
    (h : (monicPolynomial tail).eval x = 0) (n : ℕ) :
    (ofCoeffList (xPowRemainder tail n).reverse).eval x = x ^ n := by
  induction n using Nat.binaryRec' with
  | zero =>
    rw [xPowRemainder, Nat.binaryRec_zero, eval_remainder _ _ h]
    simp [ofCoeffList_cons]
  | bit bit n hn ih =>
    rw [xPowRemainder, Nat.binaryRec_eq bit n (Or.inr hn)]
    change (ofCoeffList (modByMonicList tail
      (if bit then mulCoeffList (xPowRemainder tail n) (xPowRemainder tail n) ++ [0]
       else mulCoeffList (xPowRemainder tail n) (xPowRemainder tail n))).reverse).eval x = _
    rw [eval_remainder _ _ h]
    cases bit
    · simp [ofCoeffList_reverse_mulCoeffList, ih, Nat.bit, two_mul, pow_add]
    · simp [ofCoeffList_reverse_mulCoeffList, ih, Nat.bit,
        two_mul, pow_add]
      ac_rfl

/-- Subtract the linear monomial `X` from a descending coefficient list. -/
def subtractX (l : List R) : List R :=
  ((List.range (max 2 l.length)).map fun n =>
    l.reverse.getD n 0 - if n = 1 then 1 else 0).reverse

private theorem ofCoeffList_subtractX (l : List R) :
    ofCoeffList (subtractX l).reverse = ofCoeffList l.reverse - X := by
  let b := (List.range (max 2 l.length)).map fun n =>
    l.reverse.getD n 0 - if n = 1 then 1 else 0
  have hb : b.length = max 2 l.length := by simp [b]
  ext n
  rw [coeff_sub, coeff_X, coeff_ofCoeffList, coeff_ofCoeffList]
  rw [subtractX, List.reverse_reverse]
  change b.getD n 0 = _
  by_cases hn : n < b.length
  · rw [List.getD_eq_getElem b (0 : R) hn]
    simp [b, eq_comm]
  · have hn1 : 1 ≠ n := by omega
    have hn' : l.reverse.length ≤ n := by simp only [List.length_reverse]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hn), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hn', Option.getD_none, ite_eq_right hn1]
    simp

/-- Check that the sum of two coefficient lists represents the constant polynomial one. -/
def sumIsOne [DecidableEq R] (l r : List R) : Bool :=
  (List.range (max 1 (max l.length r.length))).all fun n =>
    decide (l.reverse.getD n 0 + r.reverse.getD n 0 = if n = 0 then 1 else 0)

private theorem sumIsOne_correct [DecidableEq R] {l r : List R} (h : sumIsOne l r) :
    ofCoeffList l.reverse + ofCoeffList r.reverse = 1 := by
  ext n
  simp only [coeff_add, coeff_ofCoeffList, coeff_one]
  by_cases hn : n < max 1 (max l.length r.length)
  · apply of_decide_eq_true
    apply List.all_eq_true.mp h
    simpa using hn
  · have hl : l.reverse.length ≤ n := by simp only [List.length_reverse]; omega
    have hr : r.reverse.length ≤ n := by simp only [List.length_reverse]; omega
    have hn0 : n ≠ 0 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, List.getElem?_eq_none hr, hn0]

/-- Check that `left * g + right * ((X^p - X) mod g) = 1`, where `g` is the remaining
monic factor and the supplied Bézout coefficients are listed in increasing degree order. -/
def checkRootFree (p : ℕ) (tail : List (ZMod p)) (left right : List ℕ) : Bool :=
  let remainder := modByMonicList tail (subtractX (xPowRemainder tail p))
  sumIsOne (mulCoeffList (left.reverse.map (fun n : ℕ => (n : ZMod p))) (1 :: tail))
    (mulCoeffList (right.reverse.map (fun n : ℕ => (n : ZMod p))) remainder)

/-- A checked Bézout identity excludes any root in `ZMod p`, since every element satisfies
`x ^ p = x`. -/
theorem checkRootFree_correct {p : ℕ} [Fact p.Prime] {tail : List (ZMod p)}
    {left right : List ℕ} (h : checkRootFree p tail left right) (x : ZMod p) :
    (monicPolynomial tail).eval x ≠ 0 := by
  intro hx
  unfold checkRootFree at h
  have hBezout := sumIsOne_correct h
  simp only [ofCoeffList_reverse_mulCoeffList, ← monicPolynomial_eq] at hBezout
  have hEval := congrArg (Polynomial.eval x) hBezout
  simp only [eval_add, eval_mul, eval_one, hx, mul_zero, zero_add] at hEval
  rw [eval_remainder _ _ hx, ofCoeffList_subtractX, eval_sub, eval_X,
    eval_xPowRemainder _ hx, ZMod.pow_card, sub_self, mul_zero] at hEval
  exact zero_ne_one hEval

/-- Divide a monic coefficient list by `X - x` and check that the remainder is zero. -/
def stripRoot [DecidableEq R] (tail : List R) (x : R) : Option (List R) := do
  let (quotient, remainder) := divModByMonicList [-x] (1 :: tail)
  let first :: second :: rest := quotient | none
  if first = 0 ∧ second = 1 ∧ remainder.all (fun c => c == 0) then some rest else none

private theorem eval_zero_coeffList [DecidableEq R] {l : List R} (h : l.all (fun c => c == 0)) :
    ofCoeffList l.reverse = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, TauCeti.Polynomial.ofCoeffList_reverse_zero_cons, ih h.2]

private theorem stripRoot_correct [DecidableEq R] {tail rest : List R} {x : R}
    (h : stripRoot tail x = some rest) :
    monicPolynomial tail = (X - C x) * monicPolynomial rest := by
  have hDivision := ofCoeffList_reverse_divModByMonicList [-x] (1 :: tail)
  cases hd : divModByMonicList [-x] (1 :: tail) with
  | mk quotient remainder =>
    simp only [stripRoot, hd] at h
    rw [hd] at hDivision
    rcases quotient with _ | ⟨first, _ | ⟨second, qs⟩⟩
    · simp at h
    · simp at h
    change (if first = 0 ∧ second = 1 ∧ remainder.all (fun c => c == 0) then some qs
      else none) = some rest at h
    split at h
    · next hcheck =>
        have hqs : qs = rest := Option.some.inj h
        rcases hcheck with ⟨rfl, rfl, hrem⟩
        change ofCoeffList (1 :: tail).reverse =
          (X ^ [-x].length + ofCoeffList [-x].reverse) * ofCoeffList (0 :: 1 :: qs).reverse +
            ofCoeffList remainder.reverse at hDivision
        rw [← monicPolynomial_eq, TauCeti.Polynomial.ofCoeffList_reverse_zero_cons,
          hqs, ← monicPolynomial_eq, eval_zero_coeffList hrem, add_zero] at hDivision
        simpa [sub_eq_add_neg, ofCoeffList_cons] using hDivision
    · simp at h

/-- Divide out the supplied distinct linear factors in order. -/
def stripRoots [DecidableEq R] : List R → List R → Option (List R)
  | tail, [] => some tail
  | tail, x :: roots => do
    stripRoots (← stripRoot tail x) roots

private theorem stripRoots_correct [DecidableEq R] [IsDomain R] {tail roots rest : List R}
    (h : stripRoots tail roots = some rest) (x : R) : (monicPolynomial tail).eval x = 0 ↔
      x ∈ roots ∨ (monicPolynomial rest).eval x = 0 := by
  induction roots generalizing tail with
  | nil =>
    simp [stripRoots] at h
    simp [h]
  | cons root roots ih =>
    simp only [stripRoots] at h
    cases hs : stripRoot tail root with
    | none => simp [hs] at h
    | some next =>
      simp only [hs] at h
      rw [stripRoot_correct hs, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero,
        ih h, List.mem_cons, or_assoc]

/-- Check a complete list of distinct residue roots for the monic polynomial. -/
def checkAllRoots (p : ℕ) (tail : List (ZMod p)) (roots left right : List ℕ) : Bool :=
  roots.all (fun root => decide (root < p)) && decide roots.Nodup &&
    ((stripRoots tail (roots.map (fun n : ℕ => (n : ZMod p)))).any fun rest =>
      checkRootFree p rest left right)

/-- The checked list gives all and only the residue roots. -/
theorem checkAllRoots_correct {p : ℕ} [Fact p.Prime] {tail : List (ZMod p)}
    {roots left right : List ℕ} (h : checkAllRoots p tail roots left right)
    (x : ZMod p) :
    (monicPolynomial tail).eval x = 0 ↔ x ∈ roots.map (fun n : ℕ => (n : ZMod p)) := by
  simp only [checkAllRoots, Bool.and_eq_true] at h
  rcases h with ⟨_, h⟩
  cases hs : stripRoots tail (roots.map (fun n : ℕ => (n : ZMod p))) with
  | none => simp [hs] at h
  | some rest =>
    simp only [hs, Option.any_some] at h
    rw [stripRoots_correct hs, or_iff_left (checkRootFree_correct h x)]

/-- Check that a supplied canonical residue representative evaluates to zero. -/
def checkRoot (p : ℕ) (tail : List (ZMod p)) (x : ℕ) : Bool :=
  decide (x < p ∧ evalList (1 :: tail) (x : ZMod p) = 0)

/-- A checked representative gives a root in the residue field. -/
theorem checkRoot_correct {p : ℕ} {tail : List (ZMod p)} {x : ℕ}
    (h : checkRoot p tail x) : (monicPolynomial tail).eval (x : ZMod p) = 0 := by
  rw [monicPolynomial_eq, ← evalList_eq]
  exact (of_decide_eq_true h).2

/-- The length of a checked complete root list equals the cardinality of the residue root set. -/
theorem checkAllRoots_card {p : ℕ} [Fact p.Prime] {tail : List (ZMod p)}
    {roots left right : List ℕ} (h : checkAllRoots p tail roots left right) :
    Nat.card {x : ZMod p | (monicPolynomial tail).eval x = 0} = roots.length := by
  have hComplete := checkAllRoots_correct h
  simp only [checkAllRoots, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hBound, hNodup⟩, _⟩ := h
  let images := roots.map (fun n : ℕ => (n : ZMod p))
  have hImages : images.Nodup := hNodup.map_on fun a ha b hb e => by
    have hlt (x : ℕ) (hx : x ∈ roots) : x < p :=
      of_decide_eq_true (List.all_eq_true.mp hBound x hx)
    simpa only [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] using
      congrArg ZMod.val e
  have hSet : {x : ZMod p | (monicPolynomial tail).eval x = 0} =
      (images.toFinset : Set (ZMod p)) := by
    ext x
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, images] using hComplete x
  rw [Nat.card_coe_set_eq, hSet, Set.ncard_coe_finset, List.toFinset_card_of_nodup hImages]
  exact List.length_map _

/-- A single checked root gives `some true`, and a checked empty root list gives `some false`. -/
def checkQuadraticRoot (p : ℕ) (tail : List (ZMod p)) : Option TamagawaResidueWitness → Option Bool
  | some (.root x) => if checkRoot p tail x then some true else none
  | some (.allRoots [] left right) =>
      if checkAllRoots p tail [] left right then some false else none
  | _ => none

/-- An accepted quadratic check decides precisely whether a residue root exists. -/
theorem checkQuadraticRoot_correct {p : ℕ} [Fact p.Prime] {tail : List (ZMod p)}
    {evidence : Option TamagawaResidueWitness} {split : Bool}
    (h : checkQuadraticRoot p tail evidence = some split) :
    (∃ x : ZMod p, (monicPolynomial tail).eval x = 0) ↔ split = true := by
  rcases evidence with _ | (x | ⟨_ | ⟨root, roots⟩, left, right⟩)
  · simp [checkQuadraticRoot] at h
  · by_cases hx : checkRoot p tail x
    · simp only [checkQuadraticRoot, ite_eq_left hx, Option.some.injEq] at h
      subst split
      simp only [iff_true]
      exact ⟨x, checkRoot_correct hx⟩
    · simp [checkQuadraticRoot, hx] at h
  · by_cases hx : checkAllRoots p tail [] left right
    · simp only [checkQuadraticRoot, ite_eq_left hx, Option.some.injEq] at h
      subst split
      simp only [Bool.false_eq_true, iff_false, not_exists]
      intro x he
      simpa using (checkAllRoots_correct hx x).mp he
    · simp [checkQuadraticRoot, hx] at h
  · simp [checkQuadraticRoot] at h

end VerifiedLmfdb.TateResidue
