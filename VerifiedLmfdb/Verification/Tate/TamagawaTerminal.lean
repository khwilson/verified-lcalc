/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Tate.Tamagawa
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.FieldTheory.Finite.Basic

/-! # Exact rational checks of Tate terminal models -/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open NumberField WeierstrassCurve IsDedekindDomain

private theorem rationalLocalRing_natCast_pow_dvd_intCast_iff (p : ℕ) [Fact p.Prime]
    (n : ℕ) (x : ℤ) : (p : RationalLocalRing p) ^ n ∣ (x : RationalLocalRing p) ↔
      (p : ℤ) ^ n ∣ x := by
  have hp := rationalLocalRing_irreducible_natCast p
  exact (Fact.out : p.Prime).pow_dvd_intCast_iff (.of_ne_zero hp.ne_zero) hp.not_isUnit n x

private theorem rationalLocalRing_natCast_dvd_iff (p : ℕ) [Fact p.Prime]
    (a : ℕ) : (p : RationalLocalRing p) ∣ (a : RationalLocalRing p) ↔ p ∣ a := by
  simpa only [pow_one, Int.cast_natCast, Int.natCast_dvd_natCast] using
    rationalLocalRing_natCast_pow_dvd_intCast_iff p 1 (a : ℤ)

/-- An integer prime to the localization prime is a unit of the rational local ring. -/
theorem rationalLocalRing_isUnit_natCast_of_not_dvd (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : ¬ p ∣ a) :
    IsUnit (a : RationalLocalRing p) := by
  have hp := rationalLocalRing_irreducible_natCast p
  rw [← IsLocalRing.notMem_maximalIdeal,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp,
    Ideal.mem_span_singleton, rationalLocalRing_natCast_dvd_iff]
  exact ha

/-- A rational with denominator prime to `p` as an element of the rational local ring. -/
noncomputable def inRationalLocalRing (p : ℕ) [Fact p.Prime] (q : ℚ) (h : ¬ p ∣ q.den) :
    RationalLocalRing p :=
  (q.num : RationalLocalRing p) * ↑(rationalLocalRing_isUnit_natCast_of_not_dvd p q.den h).unit⁻¹

@[simp] private theorem algebraMap_inRationalLocalRing (p : ℕ) [Fact p.Prime] (q : ℚ)
    (h : ¬ p ∣ q.den) : algebraMap (RationalLocalRing p) ℚ (inRationalLocalRing p q h) = q := by
  let A := RationalLocalRing p
  let f := algebraMap A ℚ
  let u := (rationalLocalRing_isUnit_natCast_of_not_dvd p q.den h).unit
  have hu : (u : A) = q.den := (rationalLocalRing_isUnit_natCast_of_not_dvd p q.den h).unit_spec
  change f ((q.num : A) * (↑u⁻¹ : A)) = q
  have hmul : ((↑u⁻¹ : A) * (q.den : A)) = 1 := by rw [← hu]; exact u.inv_mul
  have hrat : f ((↑u⁻¹ : A) * (q.den : A)) = 1 := by rw [hmul, map_one]
  rw [map_mul, map_natCast] at hrat
  calc
    f ((q.num : A) * (↑u⁻¹ : A)) =
        (q.num : ℚ) * f (↑u⁻¹ : A) := by rw [map_mul, map_intCast]
    _ = q := by
      rw [← q.mul_den_eq_num, mul_assoc, mul_comm (q.den : ℚ), hrat, mul_one]

private theorem local_mul_den (p : ℕ) [Fact p.Prime] (x : RationalLocalRing p) :
    let q := algebraMap (RationalLocalRing p) ℚ x
    x * (q.den : RationalLocalRing p) = (q.num : RationalLocalRing p) := by
  dsimp only
  apply IsFractionRing.injective (RationalLocalRing p) ℚ
  rw [map_mul, map_natCast, map_intCast, Rat.mul_den_eq_num]

/-- The reduced denominator of a rational-local element is prime to the localization prime. -/
theorem rationalLocalRing_not_dvd_den (p : ℕ) [Fact p.Prime] (x : RationalLocalRing p) :
    ¬ p ∣ (algebraMap (RationalLocalRing p) ℚ x).den := by
  let q := algebraMap (RationalLocalRing p) ℚ x
  intro hden
  have hden' : (p : RationalLocalRing p) ∣ (q.den : RationalLocalRing p) :=
    (rationalLocalRing_natCast_dvd_iff p q.den).mpr hden
  have hnum' : (p : RationalLocalRing p) ∣ (q.num : RationalLocalRing p) := by
    rw [← local_mul_den p x]
    exact dvd_mul_of_dvd_right hden' x
  have hnum : p ∣ q.num.natAbs := by
    simpa only [pow_one, Int.natCast_dvd] using
      (rationalLocalRing_natCast_pow_dvd_intCast_iff p 1 q.num).mp (by simpa using hnum')
  have h := Nat.dvd_gcd hnum hden
  rw [q.reduced.gcd_eq_one] at h
  exact (Fact.out : p.Prime).not_dvd_one h

/-- Divisibility in the rational local ring can be checked on the reduced numerator. -/
theorem rationalLocalRing_pow_dvd_num_iff (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : RationalLocalRing p) :
    (p : ℤ) ^ n ∣ (algebraMap (RationalLocalRing p) ℚ x).num ↔
      (p : RationalLocalRing p) ^ n ∣ x := by
  let q := algebraMap (RationalLocalRing p) ℚ x
  have hunit := rationalLocalRing_isUnit_natCast_of_not_dvd p q.den
    (rationalLocalRing_not_dvd_den p x)
  rw [← rationalLocalRing_natCast_pow_dvd_intCast_iff p,
    ← local_mul_den p x, hunit.dvd_mul_right]

/-- Each rational coefficient has denominator prime to `p`. -/
def rationalCoefficientsIntegralAt (p : ℕ) (w : WeierstrassCurve ℚ) : Prop :=
  ¬ p ∣ w.a₁.den ∧ ¬ p ∣ w.a₂.den ∧ ¬ p ∣ w.a₃.den ∧ ¬ p ∣ w.a₄.den ∧ ¬ p ∣ w.a₆.den

instance (p : ℕ) (w : WeierstrassCurve ℚ) : Decidable (rationalCoefficientsIntegralAt p w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The rational-local equation determined by the integral coefficients. -/
noncomputable def rationalLocalModel (p : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ)
    (h : rationalCoefficientsIntegralAt p w) : WeierstrassCurve (RationalLocalRing p) :=
  ⟨inRationalLocalRing p w.a₁ h.1, inRationalLocalRing p w.a₂ h.2.1,
    inRationalLocalRing p w.a₃ h.2.2.1, inRationalLocalRing p w.a₄ h.2.2.2.1,
    inRationalLocalRing p w.a₆ h.2.2.2.2⟩

/-- The rational-local model has exactly the prescribed rational coefficients. -/
theorem rationalLocalModel_baseChange (p : ℕ) [Fact p.Prime] (w : WeierstrassCurve ℚ)
    (h : rationalCoefficientsIntegralAt p w) : (rationalLocalModel p w h).baseChange ℚ = w := by
  ext <;> simp [WeierstrassCurve.baseChange, rationalLocalModel]

/-- Executable `p`-divisibility at a rational local coefficient, including zero. The reduced
numerator's finite valuation is used even for a large proposed Kodaira index. -/
def rationalNumeratorDivisible (p n : ℕ) (q : ℚ) : Prop :=
  q.num = 0 ∨ n ≤ padicValNat p q.num.natAbs

instance (p n : ℕ) (q : ℚ) : Decidable (rationalNumeratorDivisible p n q) :=
  inferInstanceAs (Decidable (_ ∨ _))

@[simp] theorem rationalNumeratorDivisible_algebraMap_iff (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : RationalLocalRing p) :
    rationalNumeratorDivisible p n (algebraMap (RationalLocalRing p) ℚ x) ↔
      (p : RationalLocalRing p) ^ n ∣ x := by
  rw [← rationalLocalRing_pow_dvd_num_iff, padicValInt_dvd_iff]
  simp only [rationalNumeratorDivisible, padicValInt, Nat.padicValNat_def]

open TauCeti in
/-- The Tate stopping test on a rational equation. Every divisibility concerns a coefficient or
an invariant of the same supplied equation. The starred index selects its own stage. -/
def rationalTateTerminal (p : ℕ) (w : WeierstrassCurve ℚ) (symbol : ReductionSymbol) : Prop :=
  let d := rationalNumeratorDivisible p
  match symbol with
  | .I 0 => ¬ d 1 w.Δ
  | .I (n + 1) => d 1 w.a₃ ∧ d 1 w.a₄ ∧ d 1 w.a₆ ∧ ¬ d 1 w.b₂ ∧
      d (n + 1) w.Δ ∧ ¬ d (n + 2) w.Δ
  | .II => d 1 w.b₂ ∧ d 1 w.a₃ ∧ d 1 w.a₄ ∧ d 1 w.a₆ ∧ ¬ d 2 w.a₆
  | .III => d 1 w.b₂ ∧ d 1 w.a₃ ∧ d 1 w.a₄ ∧ d 2 w.a₆ ∧ ¬ d 3 w.b₈
  | .IV => d 1 w.b₂ ∧ d 1 w.a₃ ∧ d 1 w.a₄ ∧ d 2 w.a₆ ∧ d 3 w.b₈ ∧ ¬ d 3 w.b₆
  | .IStar 0 => d 1 w.a₁ ∧ d 1 w.a₂ ∧ d 2 w.a₃ ∧ d 2 w.a₄ ∧ d 3 w.a₆ ∧
      ¬ d 7 (Cubic.mk 1 w.a₂ w.a₄ w.a₆).discr
  | .IStar (n + 1) =>
      let k := n / 2
      d 1 w.a₁ ∧ d 1 w.a₂ ∧ ¬ d 2 w.a₂ ∧
        if n % 2 = 0 then
          d (k + 2) w.a₃ ∧ d (k + 3) w.a₄ ∧ d (2 * k + 4) w.a₆ ∧ ¬ d (2 * k + 5) w.b₆
        else
          d (k + 3) w.a₃ ∧ d (k + 3) w.a₄ ∧ d (2 * k + 5) w.a₆ ∧
            ¬ d (2 * k + 7) (discrim w.a₂ w.a₄ w.a₆)
  | .IVStar => d 1 w.a₁ ∧ d 2 w.a₂ ∧ d 2 w.a₃ ∧ d 3 w.a₄ ∧ d 4 w.a₆ ∧ ¬ d 5 w.b₆
  | .IIIStar => d 1 w.a₁ ∧ d 2 w.a₂ ∧ d 3 w.a₃ ∧ d 3 w.a₄ ∧ d 5 w.a₆ ∧ ¬ d 4 w.a₄
  | .IIStar => d 1 w.a₁ ∧ d 2 w.a₂ ∧ d 3 w.a₃ ∧ d 4 w.a₄ ∧ d 5 w.a₆ ∧ ¬ d 6 w.a₆

instance (p : ℕ) (w : WeierstrassCurve ℚ) (symbol : TauCeti.ReductionSymbol) :
    Decidable (rationalTateTerminal p w symbol) := by
  rcases symbol with (_ | n) | _ | _ | _ | (_ | n) | _ | _ | _
  all_goals unfold rationalTateTerminal
  case IStar.succ =>
    by_cases h : n % 2 = 0 <;> simp only [h, ↓reduceIte] <;> infer_instance
  all_goals infer_instance

/-- The finite rational terminal test is exactly the Tate stopping predicate on the integral
local model whose coefficients have those rational images. -/
theorem rationalTateTerminal_baseChange_iff (p : ℕ) [Fact p.Prime]
    (w : WeierstrassCurve (RationalLocalRing p)) (symbol : TauCeti.ReductionSymbol) :
    rationalTateTerminal p (w.baseChange ℚ) symbol ↔
      w.IsTateTerminal (p : RationalLocalRing p) symbol := by
  let f := algebraMap (RationalLocalRing p) ℚ
  have hcubic : (Cubic.mk 1 (f w.a₂) (f w.a₄) (f w.a₆)).discr =
      f (Cubic.mk 1 w.a₂ w.a₄ w.a₆).discr := by
    simp [Cubic.discr, map_ofNat]
  have hdiscr : discrim (f w.a₂) (f w.a₄) (f w.a₆) = f (discrim w.a₂ w.a₄ w.a₆) := by
    simp [discrim, map_ofNat]
  dsimp only [f] at hcubic hdiscr
  rcases symbol with (_ | n) | _ | _ | _ | (_ | n) | _ | _ | _ <;>
    simp only [rationalTateTerminal, isTateTerminal_I_zero, isTateTerminal_I_add_one,
      isTateTerminal_II, isTateTerminal_III, isTateTerminal_IV, isTateTerminal_IStar_zero,
      isTateTerminal_IStar_add_one, isTateTerminal_IVStar, isTateTerminal_IIIStar,
      isTateTerminal_IIStar, WeierstrassCurve.baseChange, map_Δ,
      map_b₂, map_b₆, map_b₈, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, hcubic,
      hdiscr, rationalNumeratorDivisible_algebraMap_iff, pow_one,
      isTateOddStage_iff, isTateEvenStage_iff]
  case IStar.succ =>
    by_cases hparity : n % 2 = 0
    · have hn : n = 2 * (n / 2) := by omega
      rw [ite_eq_left hparity]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact Or.inl ⟨n / 2, hn, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
      · rintro (⟨k, hk, h, h7⟩ | ⟨k, hk, _, _⟩)
        · have heq : k = n / 2 := by omega
          subst k
          rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
        · omega
    · have hn : n = 2 * (n / 2) + 1 := by omega
      rw [ite_eq_right hparity]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact Or.inr ⟨n / 2, hn, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
      · rintro (⟨k, hk, _, _⟩ | ⟨k, hk, h, h7⟩)
        · omega
        · have heq : k = n / 2 := by omega
          subst k
          rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Reduce a rational by inverting its denominator in the residue field. In the soundness theorem
below, a local-ring lift witnesses that the denominator is a unit. -/
def reduceRational (p : ℕ) [Fact p.Prime] (q : ℚ) : ZMod p := (q.num : ZMod p) / q.den

/-- Identify the completed local residue field with `ZMod p` via the rational place. -/
noncomputable def rationalCompletionResidueEquiv (p : ℕ) [Fact p.Prime] :
    IsLocalRing.ResidueField ((rationalPlace p).adicCompletionIntegers ℚ) ≃+* ZMod p := by
  let v := rationalPlace p
  have hres : (𝓞 ℚ ⧸ v.asIdeal) ≃+* ZMod p := by
    let h := idealQuotientEquivZMod v
    change (𝓞 ℚ ⧸ v.asIdeal) ≃+* ZMod (rationalPlace p).asIdeal.absNorm at h
    rw [rationalPlace_norm p] at h
    exact h
  exact (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).symm.trans hres

/-- The residue of a rational-local coefficient is computed by reducing its numerator and
inverting its reduced denominator. -/
theorem rationalCompletionResidueEquiv_map_local (p : ℕ) [Fact p.Prime]
    (x : RationalLocalRing p) :
    rationalCompletionResidueEquiv p
      (IsLocalRing.residue ((rationalPlace p).adicCompletionIntegers ℚ)
        ((rationalPlace p).localizationToCompletionIntegers (K := ℚ) x)) =
      reduceRational p (algebraMap (RationalLocalRing p) ℚ x) := by
  let v := rationalPlace p
  let f := (rationalCompletionResidueEquiv p).toRingHom.comp
    ((IsLocalRing.residue (v.adicCompletionIntegers ℚ)).comp
      (v.localizationToCompletionIntegers (K := ℚ)))
  let q := algebraMap (RationalLocalRing p) ℚ x
  change f x = (q.num : ZMod p) / (q.den : ZMod p)
  have hn : (q.den : ZMod p) ≠ 0 :=
    fun h => rationalLocalRing_not_dvd_den p x ((ZMod.natCast_eq_zero_iff q.den p).mp h)
  apply (eq_div_iff hn).mpr
  simpa only [map_mul, map_natCast, map_intCast] using congrArg f (local_mul_den p x)

/-- If a local coefficient is divisible by `p^n`, division by that power and reduction
in the completed residue field agree with the rational computation. -/
theorem rationalCompletionResidueEquiv_div_pow (p n : ℕ) [Fact p.Prime]
    (x : RationalLocalRing p) (h : (p : RationalLocalRing p) ^ n ∣ x) :
    let v := rationalPlace p
    let S := v.adicCompletionIntegers ℚ
    ∃ y : S,
      v.localizationToCompletionIntegers x = (p : S) ^ n * y ∧
        rationalCompletionResidueEquiv p (IsLocalRing.residue S y) =
          reduceRational p (algebraMap (RationalLocalRing p) ℚ x / (p : ℚ) ^ n) := by
  obtain ⟨q, hq⟩ := h
  let v := rationalPlace p
  let f := v.localizationToCompletionIntegers (K := ℚ)
  refine ⟨f q, ?_, ?_⟩
  · simp only [f, hq, map_mul, map_pow, map_natCast]
    rfl
  have hq' : algebraMap (RationalLocalRing p) ℚ q =
      algebraMap (RationalLocalRing p) ℚ x / (p : ℚ) ^ n := by
    apply (eq_div_iff (pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).mpr
    rw [hq, map_mul, map_pow, map_natCast, mul_comm]
  rw [← hq']
  exact rationalCompletionResidueEquiv_map_local p q

end VerifiedLmfdb.EllipticCurve
