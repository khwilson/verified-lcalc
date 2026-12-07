/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Tate.TamagawaResidue

/-! # Check the local index from finite residue evidence -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open TauCeti WeierstrassCurve TateResidue IsDedekindDomain

/-- Accept a constant local index when no residue information was supplied. -/
def constantTateIndex (value : ℕ) (evidence : Option TamagawaResidueWitness) : Option ℕ :=
  if evidence.isNone then some value else none

/-- A complete cubic root list contributes one plus its length. -/
def checkCubicIndex (p : ℕ) (tail : List (ZMod p)) : Option TamagawaResidueWitness → Option ℕ
  | some (.allRoots roots left right) =>
      if checkAllRoots p tail roots left right then some (1 + roots.length) else none
  | _ => none

/-- Check the residue evidence required by the supplied terminal symbol and return its local index.
The terminal conditions themselves are checked separately on the same equation. -/
def checkTateLocalIndex (p : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ)
    (symbol : ReductionSymbol) (evidence : Option TamagawaResidueWitness) : Option ℕ :=
  match symbol with
  | .I 0 | .I 1 | .II | .IIStar => constantTateIndex 1 evidence
  | .I 2 | .III | .IIIStar => constantTateIndex 2 evidence
  | .I (n + 3) => (checkQuadraticRoot p (tangentTail p w) evidence).map fun split =>
      if split then n + 3 else Nat.gcd 2 (n + 3)
  | .IV => (checkQuadraticRoot p (ordinateTail p 1 w) evidence).map fun split =>
      if split then 3 else 1
  | .IStar 0 => checkCubicIndex p (cubicTail p w) evidence
  | .IStar (n + 1) =>
      let m := n / 2 + 2
      let tail := if n % 2 = 0 then ordinateTail p m w else abscissaTail p m w
      (checkQuadraticRoot p tail evidence).map fun split => if split then 4 else 2
  | .IVStar => (checkQuadraticRoot p (ordinateTail p 2 w) evidence).map fun split =>
      if split then 3 else 1

private theorem constantTateIndex_eq {evidence : Option TamagawaResidueWitness} {index n value : ℕ}
    (h : constantTateIndex n evidence = some value) (hi : index = n) : index = value := by
  unfold constantTateIndex at h
  split at h
  · exact hi.trans (Option.some.inj h)
  · contradiction

private theorem quadraticTateIndex_eq {p : ℕ} [Fact p.Prime] {tail : List (ZMod p)}
    {evidence : Option TamagawaResidueWitness} {value index yes no : ℕ} {Root : Prop}
    (h : (checkQuadraticRoot p tail evidence).map (fun split => if split then yes else no) =
      some value)
    (hRoot : Root ↔ ∃ x : ZMod p, (monicPolynomial tail).eval x = 0)
    (hy : Root → index = yes) (hn : ¬ Root → index = no) : index = value := by
  obtain ⟨split, hcheck, hvalue⟩ := Option.map_eq_some_iff.mp h
  have hsplit := hRoot.trans (checkQuadraticRoot_correct hcheck)
  cases split
  · exact (hn fun ht => Bool.false_ne_true (hsplit.mp ht)).trans (by simpa using hvalue)
  · exact (hy (hsplit.mpr rfl)).trans (by simpa using hvalue)

private theorem checkCubicIndex_eq {p : ℕ} [Fact p.Prime] {tail : List (ZMod p)}
    {evidence : Option TamagawaResidueWitness} {value : ℕ}
    (h : checkCubicIndex p tail evidence = some value) :
    1 + Nat.card {x : ZMod p | (monicPolynomial tail).eval x = 0} = value := by
  rcases evidence with _ | (x | ⟨roots, left, right⟩)
  · simp [checkCubicIndex] at h
  · simp [checkCubicIndex] at h
  · by_cases hc : checkAllRoots p tail roots left right
    · rw [checkAllRoots_card hc]
      simpa [checkCubicIndex, hc] using h
    · simp [checkCubicIndex, hc] at h

private theorem checkTateLocalIndex_IStar_succ_correct (p : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p)) (n : ℕ)
    (terminal : model.IsTateTerminal (p : RationalLocalRing p) (.IStar (n + 1)))
    {evidence : Option TamagawaResidueWitness} {value : ℕ}
    (h : checkTateLocalIndex p (model.baseChange ℚ) (.IStar (n + 1)) evidence = some value) :
    (completedModel p model).tateLocalIndex (p : (rationalPlace p).adicCompletionIntegers ℚ)
      (.IStar (n + 1)) = value := by
  classical
  let k := n / 2
  by_cases parity : n % 2 = 0
  · have hn : n + 1 = 2 * k + 1 := by dsimp [k]; omega
    rw [hn] at terminal ⊢
    obtain ⟨_, _, _, h₃, _, h₆⟩ := isTateOddStage_iff.mp
      terminal.isTateOddStage_of_IStar_two_mul_add_one.1
    have hr := ordinateRoot_iff p (k + 2) model h₃
      (by simpa only [show 2 * (k + 2) = 2 * k + 4 by omega] using h₆)
    have hcheck : (checkQuadraticRoot p (ordinateTail p (k + 2) (model.baseChange ℚ)) evidence).map
        (fun split => if split then 4 else 2) = some value := by
      simpa only [checkTateLocalIndex, parity, ↓reduceIte, k] using h
    exact quadraticTateIndex_eq hcheck hr
      (fun ht => by rw [tateLocalIndex_IStar_odd k, ite_eq_left ht])
      (fun ht => by rw [tateLocalIndex_IStar_odd k, ite_eq_right ht])
  · have hn : n + 1 = 2 * k + 2 := by dsimp [k]; omega
    rw [hn] at terminal ⊢
    obtain ⟨_, h₂, h₂unit, _, h₄, h₆⟩ := isTateEvenStage_iff.mp
      terminal.isTateEvenStage_of_IStar_two_mul_add_two.1
    have hr := abscissaRoot_iff p (k + 2) model h₂ h₂unit h₄
      (by simpa only [show 2 * (k + 2) + 1 = 2 * k + 5 by omega] using h₆)
    have hcheck : (checkQuadraticRoot p (abscissaTail p (k + 2) (model.baseChange ℚ)) evidence).map
        (fun split => if split then 4 else 2) = some value := by
      simpa only [checkTateLocalIndex, parity, ↓reduceIte, k] using h
    exact quadraticTateIndex_eq hcheck hr
      (fun ht => by rw [tateLocalIndex_IStar_even k, ite_eq_left ht])
      (fun ht => by rw [tateLocalIndex_IStar_even k, ite_eq_right ht])

/-- Each accepted index agrees with TauCeti's local index on the terminal equation in the
completion. The polynomial used for the residue test is determined by this equation. -/
theorem checkTateLocalIndex_correct (p : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p)) {symbol : ReductionSymbol}
    (terminal : model.IsTateTerminal (p : RationalLocalRing p) symbol)
    {evidence : Option TamagawaResidueWitness} {value : ℕ}
    (h : checkTateLocalIndex p (model.baseChange ℚ) symbol evidence = some value) :
    (completedModel p model).tateLocalIndex (p : (rationalPlace p).adicCompletionIntegers ℚ)
      symbol = value := by
  classical
  rcases symbol with (_ | (_ | (_ | n))) | _ | _ | _ | (_ | n) | _ | _ | _
  · exact constantTateIndex_eq h tateLocalIndex_I_zero
  · exact constantTateIndex_eq h tateLocalIndex_I_one
  · apply constantTateIndex_eq h
    by_cases hp : (completedModel p model).HasTateTangentRoot
        (p : (rationalPlace p).adicCompletionIntegers ℚ)
    · exact tateLocalIndex_I_add_one_of_hasTateTangentRoot hp 1
    · exact tateLocalIndex_I_add_one_of_not_hasTateTangentRoot hp 1
  · exact quadraticTateIndex_eq h (tangentRoot_iff p model)
      (fun hp => tateLocalIndex_I_add_one_of_hasTateTangentRoot hp (n + 2))
      (fun hp => tateLocalIndex_I_add_one_of_not_hasTateTangentRoot hp (n + 2))
  · exact constantTateIndex_eq h tateLocalIndex_II
  · exact constantTateIndex_eq h tateLocalIndex_III
  · obtain ⟨_, h₃, _, h₆, _, _⟩ := isTateTerminal_IV.mp terminal
    exact quadraticTateIndex_eq h (ordinateRoot_iff p 1 model (by simpa only [pow_one] using h₃) h₆)
      tateLocalIndex_IV_of_hasTateYRoot tateLocalIndex_IV_of_not_hasTateYRoot
  · obtain ⟨_, h₂, _, h₄, h₆, _⟩ := isTateTerminal_IStar_zero.mp terminal
    rw [tateLocalIndex_IStar_zero, cubicRoot_card p model h₂ h₄ h₆]
    exact checkCubicIndex_eq h
  · exact checkTateLocalIndex_IStar_succ_correct p model n terminal h
  · obtain ⟨_, _, h₃, _, h₆, _⟩ := isTateTerminal_IVStar.mp terminal
    exact quadraticTateIndex_eq h (ordinateRoot_iff p 2 model h₃ h₆)
      tateLocalIndex_IVStar_of_hasTateYRoot tateLocalIndex_IVStar_of_not_hasTateYRoot
  · exact constantTateIndex_eq h tateLocalIndex_IIIStar
  · exact constantTateIndex_eq h tateLocalIndex_IIStar

end VerifiedLmfdb.EllipticCurve
