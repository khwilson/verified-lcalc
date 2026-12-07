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

/-! # Residue polynomial comparison for rational Tate witnesses -/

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
