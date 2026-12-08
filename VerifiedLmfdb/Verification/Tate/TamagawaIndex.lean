/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Tate.ResidueRoots
public import VerifiedLmfdb.Verification.Tate.TamagawaTerminal
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import Mathlib.Tactic.Ring

/-!
# Residue evidence and local Tamagawa indices

## Residue polynomial comparison for rational Tate witnesses

## Check the local index from finite residue evidence
-/

@[expose] public section

namespace VerifiedLmfdb.TateResidue

open NumberField WeierstrassCurve IsDedekindDomain EllipticCurve Polynomial

/-- The rational local equation mapped to the completed local integers. -/
noncomputable abbrev completedModel (p : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p)) :=
  model.map ((rationalPlace p).localizationToCompletionIntegers (K := ℚ))

/-- Integer ring of the completion at the rational prime. -/
noncomputable abbrev CompletionIntegers (p : ℕ) [Fact p.Prime] :=
  (rationalPlace p).adicCompletionIntegers ℚ

private theorem completedUniformizer (p : ℕ) [Fact p.Prime] :
    Irreducible (p : CompletionIntegers p) := by
  simpa only [map_natCast] using
    ((rationalPlace p).irreducible_localizationToCompletionIntegers_iff (K := ℚ)).mpr
      (rationalLocalRing_irreducible_natCast p)

private theorem completedMaximalIdeal (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (CompletionIntegers p) = Ideal.span {(p : CompletionIntegers p)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (completedUniformizer p)

private theorem exists_root_iff_of_equiv {K F : Type*} [Field K] [Field F]
    (e : K ≃+* F) (f : K → K) (g : F → F) (map_eq : ∀ x, e (f x) = g (e x)) :
    (∃ x, f x = 0) ↔ ∃ y, g y = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, by rw [← map_eq, hx, map_zero]⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_eq, RingEquiv.apply_symm_apply, hy, map_zero]

private theorem eval_monic_two {R : Type*} [CommRing R] (a b t : R) :
    (monicPolynomial [a, b]).eval t = t ^ 2 + a * t + b := by
  simp [monicPolynomial, ofCoeffList_cons]
  ring

private theorem eval_monic_three {R : Type*} [CommRing R] (a b c t : R) :
    (monicPolynomial [a, b, c]).eval t = t ^ 3 + a * t ^ 2 + b * t + c := by
  simp [monicPolynomial, ofCoeffList_cons]
  ring

/-- The descending tail of the monic tangent polynomial. -/
def tangentTail (p : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ) : List (ZMod p) :=
  [reduceRational p w.a₁, -reduceRational p w.a₂]

/-- The descending tail of the monic ordinate polynomial at the supplied level. -/
def ordinateTail (p m : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ) : List (ZMod p) :=
  [reduceRational p (w.a₃ / (p : ℚ) ^ m), -reduceRational p (w.a₆ / (p : ℚ) ^ (2 * m))]

/-- The descending tail of the even-starred abscissa polynomial after scaling it to be monic. -/
def abscissaTail (p m : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ) : List (ZMod p) :=
  let leading := reduceRational p (w.a₂ / p)
  [reduceRational p (w.a₄ / (p : ℚ) ^ (m + 1)) / leading,
    reduceRational p (w.a₆ / (p : ℚ) ^ (2 * m + 1)) / leading]

/-- The descending tail of the monic cubic at the zero-starred terminal symbol. -/
def cubicTail (p : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ) : List (ZMod p) :=
  [reduceRational p (w.a₂ / p), reduceRational p (w.a₄ / (p : ℚ) ^ 2),
    reduceRational p (w.a₆ / (p : ℚ) ^ 3)]

/-- TauCeti's tangent root test on the completion is the computed root test in `ZMod p`. -/
theorem tangentRoot_iff (p : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p)) :
    (completedModel p model).HasTateTangentRoot (p : CompletionIntegers p) ↔
      ∃ x : ZMod p, (monicPolynomial (tangentTail p (model.baseChange ℚ))).eval x = 0 := by
  rw [hasTateTangentRoot_iff_exists_residue_root (completedMaximalIdeal p)]
  refine exists_root_iff_of_equiv (rationalCompletionResidueEquiv p) _ _ fun x => ?_
  simp only [map_add, map_mul, map_pow, map_neg, completedModel, map_a₁, map_a₂,
    rationalCompletionResidueEquiv_map_local, tangentTail, baseChange, eval_monic_two,
    sub_eq_add_neg]

/-- TauCeti's ordinate root test on the completion is the computed monic root test in `ZMod p`. -/
theorem ordinateRoot_iff (p m : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p))
    (h₃ : (p : RationalLocalRing p) ^ m ∣ model.a₃)
    (h₆ : (p : RationalLocalRing p) ^ (2 * m) ∣ model.a₆) :
    (completedModel p model).HasTateYRoot (p : CompletionIntegers p) m ↔
      ∃ x : ZMod p, (monicPolynomial (ordinateTail p m (model.baseChange ℚ))).eval x = 0 := by
  obtain ⟨b₃, hb₃, hr₃⟩ := rationalCompletionResidueEquiv_div_pow p m model.a₃ h₃
  obtain ⟨b₆, hb₆, hr₆⟩ := rationalCompletionResidueEquiv_div_pow p (2 * m) model.a₆ h₆
  rw [hasTateYRoot_iff_exists_residue_root (completedMaximalIdeal p)
    (completedUniformizer p).ne_zero (m := m) (by exact hb₃) (by exact hb₆)]
  refine exists_root_iff_of_equiv (rationalCompletionResidueEquiv p) _ _ fun x => ?_
  simp only [map_add, map_mul, map_pow, map_neg, hr₃, hr₆, ordinateTail, baseChange,
    map_a₃, map_a₆, eval_monic_two, sub_eq_add_neg]

/-- TauCeti's even-starred abscissa test agrees with the computed monic polynomial. The
exact valuation one of `a₂` makes its scaled residue a unit. -/
theorem abscissaRoot_iff (p m : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p))
    (h₂ : (p : RationalLocalRing p) ∣ model.a₂)
    (h₂unit : ¬ (p : RationalLocalRing p) ^ 2 ∣ model.a₂)
    (h₄ : (p : RationalLocalRing p) ^ (m + 1) ∣ model.a₄)
    (h₆ : (p : RationalLocalRing p) ^ (2 * m + 1) ∣ model.a₆) :
    (completedModel p model).HasTateXRoot (p : CompletionIntegers p) m ↔
      ∃ x : ZMod p, (monicPolynomial (abscissaTail p m (model.baseChange ℚ))).eval x = 0 := by
  let v := rationalPlace p
  let f := v.localizationToCompletionIntegers (K := ℚ)
  let e := rationalCompletionResidueEquiv p
  obtain ⟨b₂, hb₂, hr₂⟩ := rationalCompletionResidueEquiv_div_pow p 1 model.a₂
    (by simpa only [pow_one] using h₂)
  obtain ⟨b₄, hb₄, hr₄⟩ := rationalCompletionResidueEquiv_div_pow p (m + 1) model.a₄ h₄
  obtain ⟨b₆, hb₆, hr₆⟩ := rationalCompletionResidueEquiv_div_pow p (2 * m + 1) model.a₆ h₆
  rw [pow_one] at hb₂ hr₂
  have hb₂_neq : e (IsLocalRing.residue (CompletionIntegers p) b₂) ≠ 0 := by
    intro hz
    have hz' : IsLocalRing.residue (CompletionIntegers p) b₂ = 0 :=
      e.injective (by simpa only [map_zero] using hz)
    have hmem := (IsLocalRing.residue_eq_zero_iff b₂).mp hz'
    rw [completedMaximalIdeal p, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hmap : f ((p : RationalLocalRing p) ^ 2) ∣ f model.a₂ := ⟨c, by
      rw [map_pow, map_natCast, show f model.a₂ = (p : CompletionIntegers p) * b₂ from hb₂, hc]
      ring⟩
    exact h₂unit (v.localizationToCompletionIntegers_dvd_iff.mp hmap)
  rw [hasTateXRoot_iff_exists_residue_root (completedMaximalIdeal p)
    (completedUniformizer p).ne_zero (m := m) (by exact hb₂) (by exact hb₄) (by exact hb₆)]
  let lead := e (IsLocalRing.residue (CompletionIntegers p) b₂)
  have heq : ∀ t : IsLocalRing.ResidueField (CompletionIntegers p),
      e (IsLocalRing.residue (CompletionIntegers p) b₂ * t ^ 2 +
        IsLocalRing.residue (CompletionIntegers p) b₄ * t +
        IsLocalRing.residue (CompletionIntegers p) b₆) =
        lead * (monicPolynomial (abscissaTail p m (model.baseChange ℚ))).eval (e t) := by
    intro t
    dsimp only [e, lead]
    simp only [map_add, map_mul, map_pow, hr₂, hr₄, hr₆, abscissaTail, baseChange,
      map_a₂, map_a₄, map_a₆, eval_monic_two]
    have hlead : reduceRational p (algebraMap (RationalLocalRing p) ℚ model.a₂ / p) ≠ 0 :=
      hr₂ ▸ hb₂_neq
    field_simp
  rw [exists_root_iff_of_equiv e _ (fun y =>
    lead * (monicPolynomial (abscissaTail p m (model.baseChange ℚ))).eval y) heq]
  simp only [mul_eq_zero, show lead ≠ 0 from hb₂_neq, false_or]

/-- TauCeti's zero-starred local cubic has the computed number of residue roots. -/
theorem cubicRoot_card (p : ℕ) [Fact p.Prime] (model : WeierstrassCurve (RationalLocalRing p))
    (h₂ : (p : RationalLocalRing p) ∣ model.a₂)
    (h₄ : (p : RationalLocalRing p) ^ 2 ∣ model.a₄)
    (h₆ : (p : RationalLocalRing p) ^ 3 ∣ model.a₆) :
    Nat.card ((completedModel p model).tateCubicRoots (p : CompletionIntegers p)) =
      Nat.card {x : ZMod p | (monicPolynomial (cubicTail p (model.baseChange ℚ))).eval x = 0} := by
  obtain ⟨b₂, hb₂, hr₂⟩ := rationalCompletionResidueEquiv_div_pow p 1 model.a₂
    (by simpa only [pow_one] using h₂)
  obtain ⟨b₄, hb₄, hr₄⟩ := rationalCompletionResidueEquiv_div_pow p 2 model.a₄ h₄
  obtain ⟨b₆, hb₆, hr₆⟩ := rationalCompletionResidueEquiv_div_pow p 3 model.a₆ h₆
  rw [pow_one] at hb₂ hr₂
  rw [natCard_tateCubicRoots_eq (completedMaximalIdeal p) (completedUniformizer p).ne_zero
    (by exact hb₂) (by exact hb₄) (by exact hb₆)]
  refine Nat.card_congr ((rationalCompletionResidueEquiv p).toEquiv.subtypeEquiv fun t => ?_)
  change _ = 0 ↔ (monicPolynomial (cubicTail p (model.baseChange ℚ))).eval
    (rationalCompletionResidueEquiv p t) = 0
  simp only [cubicTail, baseChange, map_a₂, map_a₄, map_a₆, eval_monic_three,
    ← hr₂, ← hr₄, ← hr₆, ← map_pow, ← map_mul, ← map_add]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply (rationalCompletionResidueEquiv p).injective
    rw [map_zero]
    exact h

end VerifiedLmfdb.TateResidue

end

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

end
