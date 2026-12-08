/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Certificate.Witnesses.EllipticWitness
public import VerifiedLmfdb.Numerics.AGM
public import VerifiedLmfdb.Numerics.RealInterval
import VerifiedLmfdb.Numerics.EllipticCurve.CentralFinite
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.RealPeriod
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Real-period certification for integral Weierstrass equations

Finite certification of the full minimal real period using three separated root brackets.

## Finite certification of the minimal real period in the one-real-root case
-/

@[expose] public section

namespace VerifiedLmfdb

open Polynomial Set Numerics
open scoped NumberField

/-- Evaluate the doubled-ordinate cubic by its four coefficients. -/
def twoDivisionValue {R : Type*} [CommRing R]
    (E : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆

private theorem twoDivisionValue_baseChange (E : WeierstrassCurve ℚ) (x : ℚ) :
    twoDivisionValue (E.baseChange ℝ) (x : ℝ) = ((twoDivisionValue E x : ℚ) : ℝ) := by
  simp [twoDivisionValue, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆]

/-- A strict sign change locates a real two-division root inside the bracket. -/
theorem existsTwoDivisionRoot (E : WeierstrassCurve ℚ) (a b : ℚ) (hab : a < b)
    (h : twoDivisionValue E a * twoDivisionValue E b < 0) :
    ∃ x ∈ Ioo (a : ℝ) (b : ℝ), ((E.baseChange ℝ).Ψ₂Sq).eval x = 0 := by
  let f := (E.baseChange ℝ).Ψ₂Sq
  have ha : f.eval (a : ℝ) = ((twoDivisionValue E a : ℚ) : ℝ) := by
    rw [show f = (E.baseChange ℝ).Ψ₂Sq from rfl, WeierstrassCurve.Ψ₂Sq_eq,
      WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
    exact twoDivisionValue_baseChange E a
  have hb : f.eval (b : ℝ) = ((twoDivisionValue E b : ℚ) : ℝ) := by
    rw [show f = (E.baseChange ℝ).Ψ₂Sq from rfl, WeierstrassCurve.Ψ₂Sq_eq,
      WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
    exact twoDivisionValue_baseChange E b
  have hsign : f.eval (a : ℝ) * f.eval (b : ℝ) < 0 := by
    rw [ha, hb]
    exact_mod_cast h
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
  rcases mul_neg_iff.mp hsign with hsign | hsign
  · exact intermediate_value_Ioo' hab' f.continuous.continuousOn ⟨hsign.2, hsign.1⟩
  · exact intermediate_value_Ioo hab' f.continuous.continuousOn ⟨hsign.1, hsign.2⟩

private theorem factor_three_roots (E : WeierstrassCurve ℝ) {a b c : ℝ}
    (hcb : c < b) (hba : b < a)
    (ha : E.Ψ₂Sq.eval a = 0) (hb : E.Ψ₂Sq.eval b = 0) (hc : E.Ψ₂Sq.eval c = 0) :
    ∀ x, E.Ψ₂Sq.eval x = 4 * (x - a) * (x - b) * (x - c) := by
  classical
  let p := E.twoTorsionPolynomial
  have hlead : p.a = 4 := rfl
  have hp : p.a ≠ 0 := by rw [hlead]; norm_num
  have hnonzero := Cubic.ne_zero_of_a_ne_zero hp
  have ha' : a ∈ p.roots := (Polynomial.mem_roots hnonzero).mpr ha
  have hb' : b ∈ p.roots := (Polynomial.mem_roots hnonzero).mpr hb
  have hc' : c ∈ p.roots := (Polynomial.mem_roots hnonzero).mpr hc
  have nodup : ({a,b,c} : Multiset ℝ).Nodup := by
    simp [hba.ne', hcb.ne', (hcb.trans hba).ne']
  have hle : ({a,b,c} : Multiset ℝ) ≤ p.roots :=
    (Multiset.le_iff_subset nodup).mpr (by simpa using And.intro ha' (And.intro hb' hc'))
  have hdegree : p.toPoly.natDegree = 3 := by
    exact (Polynomial.degree_eq_iff_natDegree_eq hnonzero).mp (Cubic.degree_of_a_ne_zero hp)
  have hroots : p.roots = {a,b,c} := by
    symm
    apply Multiset.eq_of_le_of_card_le hle
    simpa [Cubic.roots, hdegree] using Polynomial.card_roots' p.toPoly
  have hid : p.map (RingHom.id ℝ) = p := by cases p; rfl
  have hfact := Cubic.eq_prod_three_roots (φ := RingHom.id ℝ) hp (by simpa [hid] using hroots)
  rw [hid] at hfact
  intro x
  change p.toPoly.eval x = _
  rw [hfact, RingHom.id_apply, hlead]
  simp

/-- Bound the difference between values in two rational brackets. -/
def realRootGapBounds (a b : ℚ × ℚ) : RealInterval :=
  (a.1 - b.2, a.2 - b.1)

private theorem gap_contains {a b : ℚ × ℚ} {x y : ℝ}
    (ha : x ∈ Ioo (a.1 : ℝ) (a.2 : ℝ)) (hb : y ∈ Ioo (b.1 : ℝ) (b.2 : ℝ)) :
    (realRootGapBounds a b).Contains (x - y) := by
  simpa [realRootGapBounds, RealInterval.Contains] using
    And.intro (sub_le_sub ha.1.le hb.2.le) (sub_le_sub ha.2.le hb.1.le)

/-- Convert positive AGM bounds into bounds for twice pi divided by the AGM. -/
def periodBoundsFromAgm (i : RealInterval) : RealInterval :=
  (2 * EllipticCurve.piLower / i.2, 2 * EllipticCurve.piUpper / i.1)

/-- Positive AGM bounds give a sound enclosure of twice pi divided by the AGM. -/
theorem periodBounds_contains {i : RealInterval} {m : ℝ}
    (hm : i.Contains m) (hlo : 0 < i.1) : (periodBoundsFromAgm i).Contains (2 * Real.pi / m) := by
  have hl : (0 : ℝ) < i.1 := by exact_mod_cast hlo
  have hm0 := hl.trans_le hm.1
  have hh := hm0.trans_le hm.2
  have hp := EllipticCurve.piBounds_correct
  have hp0 : (0 : ℝ) ≤ 2 * (EllipticCurve.piLower : ℝ) := by
    norm_num [EllipticCurve.piLower]
  unfold periodBoundsFromAgm RealInterval.Contains
  push_cast
  constructor
  · exact (div_le_div_of_nonneg_left hp0 hm0 hm.2).trans
      (div_le_div_of_nonneg_right (by linarith [hp.1]) hm0.le)
  · exact (div_le_div_of_nonneg_right (by linarith [hp.2]) hm0.le).trans
      (div_le_div_of_nonneg_left (by linarith [Real.pi_pos, hp.2]) hl hm.1)

private theorem integral_of_same_valuation {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A ℚ] [Algebra B ℚ] {v w : Valuation ℚ (WithZero (Multiplicative ℤ))}
    (hA : v.Integers A) (hB : w.Integers B) (hv : ∀ q, v q = w q)
    {W : WeierstrassCurve ℚ} (h : W.IsIntegral A) : W.IsIntegral B := by
  obtain ⟨V, rfl⟩ := h
  apply WeierstrassCurve.isIntegral_of_exists_lift B
  all_goals
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆]
    apply hB.exists_of_le_one
    rw [← hv]
    exact hA.map_le_one _

/-- Transport global minimality over the integers of `ℚ` to the ring `ℤ`. -/
theorem globalMinimal_int {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : E.IsGlobalMinimal (𝓞 ℚ)) : E.IsGlobalMinimal ℤ := by
  open IsDedekindDomain in
  refine WeierstrassCurve.IsGlobalMinimal.of_forall_isMinimal fun v => ?_
  let w := (HeightOneSpectrum.equivOfRingEquiv Rat.ringOfIntegersEquiv).symm v
  have hmap : v.asIdeal = Ideal.map Rat.ringOfIntegersEquiv w.asIdeal := by
    rw [← HeightOneSpectrum.asIdeal_equivOfRingEquiv Rat.ringOfIntegersEquiv w]
    exact congrArg HeightOneSpectrum.asIdeal (Equiv.apply_symm_apply _ v).symm
  have hval (q : ℚ) : v.valuation ℚ q = w.valuation ℚ q := by
    have hid : IsFractionRing.ringEquivOfRingEquiv Rat.ringOfIntegersEquiv q = q :=
      RingHom.congr_fun (Subsingleton.elim
        (IsFractionRing.ringEquivOfRingEquiv Rat.ringOfIntegersEquiv).toRingHom
        (RingHom.id ℚ)) q
    simpa only [hid] using
      HeightOneSpectrum.valuation_ringEquivOfRingEquiv (K := ℚ) (K' := ℚ)
        Rat.ringOfIntegersEquiv hmap q
  let A := Localization.AtPrime v.asIdeal
  let B := Localization.AtPrime w.asIdeal
  have hA := v.integers_valuation_of_isLocalizationAtPrime (K := ℚ) A
  have hB := w.integers_valuation_of_isLocalizationAtPrime (K := ℚ) B
  have integral (W : WeierstrassCurve ℚ) : W.IsIntegral A ↔ W.IsIntegral B :=
    ⟨integral_of_same_valuation hA hB hval, integral_of_same_valuation hB hA
      (fun q => (hval q).symm)⟩
  have haux (W : WeierstrassCurve ℚ) :
      W.valuation_Δ_aux A = W.valuation_Δ_aux B := by
    by_cases hW : W.IsIntegral A
    · let _ : W.IsIntegral B := (integral W).mp hW
      apply Subtype.ext
      simp only [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        HeightOneSpectrum.valuation_maximalIdeal_localizationAtPrime, A, B, hval]
    · have hW' := mt (integral W).mpr hW
      simp [WeierstrassCurve.valuation_Δ_aux, hW, hW']
  have hmin : E.IsMinimal B := h.isMinimal w
  rw [WeierstrassCurve.isMinimal_iff] at hmin ⊢
  refine ⟨(integral _).mpr hmin.1, fun j hj hj' => ?_⟩
  change (1 • E).valuation_Δ_aux A ≤ (j • E).valuation_Δ_aux A at hj'
  change (j • E).valuation_Δ_aux A ≤ (1 • E).valuation_Δ_aux A
  rw [haux, haux] at hj' ⊢
  exact hmin.2 ((integral _).mp hj) hj'

private theorem verify_sound {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (w : ThreeRootRealPeriodWitness)
    (horder : w.root₃.2 < w.root₂.1 ∧ w.root₂.2 < w.root₁.1)
    (hwidth : w.root₁.1 < w.root₁.2 ∧ w.root₂.1 < w.root₂.2 ∧ w.root₃.1 < w.root₃.2)
    (hsigns : let f := twoDivisionValue (curve.baseChange ℚ)
      f w.root₁.1 * f w.root₁.2 < 0 ∧ f w.root₂.1 * f w.root₂.2 < 0 ∧
        f w.root₃.1 * f w.root₃.2 < 0)
    {i : RealInterval}
    (hi : sqrtAgmBounds w.precisionBits w.steps (realRootGapBounds w.root₁ w.root₃)
      (realRootGapBounds w.root₁ w.root₂) = some i)
    (hlo : 0 < i.1) :
    (periodBoundsFromAgm i).Contains (curve.baseChange ℚ).minimalRealPeriod := by
  let E := curve.baseChange ℚ
  obtain ⟨a, ha, hfa⟩ := existsTwoDivisionRoot E _ _ hwidth.1 hsigns.1
  obtain ⟨b, hb, hfb⟩ := existsTwoDivisionRoot E _ _ hwidth.2.1 hsigns.2.1
  obtain ⟨c, hc, hfc⟩ := existsTwoDivisionRoot E _ _ hwidth.2.2 hsigns.2.2
  have h₃₂ : (w.root₃.2 : ℝ) < w.root₂.1 := by exact_mod_cast horder.1
  have h₂₁ : (w.root₂.2 : ℝ) < w.root₁.1 := by exact_mod_cast horder.2
  have hcb := hc.2.trans (h₃₂.trans hb.1)
  have hba := hb.2.trans (h₂₁.trans ha.1)
  have hf := factor_three_roots (E.baseChange ℝ) hcb hba hfa hfb hfc
  rw [(globalMinimal_int minimality.correct).minimalRealPeriod_eq,
    (E.baseChange ℝ).realPeriod_eq_two_mul_pi_div_agm_of_three_real_roots hcb hba hf]
  exact periodBounds_contains (sqrtAgmBounds_sound _ _ (gap_contains ha hc) (gap_contains ha hb) hi)
    hlo

/-- Build the real period Fact when a verified interval fits within the reported error. -/
def RealPeriodFact.ofBounds {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (bounds : RealInterval) (reported error : ℚ)
    (h : bounds.Contains (curve.baseChange ℚ).minimalRealPeriod) :
    Except String (RealPeriodFact curve) :=
  if he : 0 ≤ error ∧ reported - error ≤ bounds.1 ∧ bounds.2 ≤ reported + error then
    .ok ⟨reported, ⟨error, he.1⟩, by
      have hl : (reported : ℝ) - (error : ℝ) ≤ (bounds.1 : ℝ) := by exact_mod_cast he.2.1
      have hh : (bounds.2 : ℝ) ≤ (reported : ℝ) + (error : ℝ) := by exact_mod_cast he.2.2
      exact abs_le.mpr ⟨by linarith [hl.trans h.1], by linarith [h.2.trans hh]⟩⟩
  else .error "computed real-period interval exceeds requested error"

/-- Verify a full minimal real period with three sign-changing, disjoint root brackets.
The computed AGM interval must be positive and fit inside the supplied absolute error. -/
def verifyRealPeriodThreeRoots {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (w : ThreeRootRealPeriodWitness)
    (reported error : ℚ) : Except String (RealPeriodFact curve) := do
  if ho : w.root₃.2 < w.root₂.1 ∧ w.root₂.2 < w.root₁.1 then
    if hw : w.root₁.1 < w.root₁.2 ∧ w.root₂.1 < w.root₂.2 ∧
        w.root₃.1 < w.root₃.2 then
      let f := twoDivisionValue (curve.baseChange ℚ)
      if hs : f w.root₁.1 * f w.root₁.2 < 0 ∧ f w.root₂.1 * f w.root₂.2 < 0 ∧
          f w.root₃.1 * f w.root₃.2 < 0 then
        match hi : sqrtAgmBounds w.precisionBits w.steps (realRootGapBounds w.root₁ w.root₃)
            (realRootGapBounds w.root₁ w.root₂) with
        | none => throw "AGM bounds are not finite"
        | some interval =>
          if hp : 0 < interval.1 then
            RealPeriodFact.ofBounds (periodBoundsFromAgm interval) reported error
              (by exact verify_sound minimality w ho hw hs hi hp)
          else throw "AGM lower bound is not positive"
      else throw "each root bracket must have a strict sign change"
    else throw "each root bracket must have positive width"
  else throw "root brackets must be disjoint and in descending order"

end VerifiedLmfdb

end

@[expose] public section

namespace VerifiedLmfdb

open Polynomial Set Numerics

/-- Enclose the signed root displacement from the quadratic center and the squared
imaginary part. -/
def oneRootQuadraticBounds (E : WeierstrassCurve ℚ) (root : RealInterval) :
    RealInterval × RealInterval :=
  let c₂ := E.b₂ / 4
  let c₁ := E.b₄ / 2
  let q := intervalAdd (c₂, c₂) root
  let a := intervalMul (-1 / 2, -1 / 2) q
  let bSq := intervalAdd (c₁, c₁)
    (intervalAdd (intervalMul root q) (intervalMul (-1, -1) (intervalMul a a)))
  (intervalAdd root (intervalMul (-1, -1) a), bSq)

private theorem oneRootQuadraticBounds_sound (E : WeierstrassCurve ℚ)
    (root : RealInterval) (r : ℝ) (hr : root.Contains r) :
    let c₂ : ℝ := ((E.b₂ / 4 : ℚ) : ℝ)
    let c₁ : ℝ := ((E.b₄ / 2 : ℚ) : ℝ)
    let a := (-1 / 2 : ℝ) * (c₂ + r)
    (oneRootQuadraticBounds E root).1.Contains (r + (-1) * a) ∧
      (oneRootQuadraticBounds E root).2.Contains (c₁ + (r * (c₂ + r) + (-1) * (a * a))) := by
  have hc₂ : RealInterval.Contains (E.b₂ / 4, E.b₂ / 4) ((E.b₂ / 4 : ℚ) : ℝ) :=
    ⟨le_rfl, le_rfl⟩
  have hc₁ : RealInterval.Contains (E.b₄ / 2, E.b₄ / 2) ((E.b₄ / 2 : ℚ) : ℝ) :=
    ⟨le_rfl, le_rfl⟩
  have hneg : RealInterval.Contains (-1, -1) (-1) := by
    norm_num [RealInterval.Contains]
  have hhalf : RealInterval.Contains (-1 / 2, -1 / 2) (-1 / 2) := by
    norm_num [RealInterval.Contains]
  have hq := intervalAdd_sound _ _ _ _ hc₂ hr
  have ha := intervalMul_sound _ _ _ _ hhalf hq
  exact ⟨intervalAdd_sound _ _ _ _ hr (intervalMul_sound _ _ _ _ hneg ha),
    intervalAdd_sound _ _ _ _ hc₁ (intervalAdd_sound _ _ _ _
      (intervalMul_sound _ _ _ _ hr hq)
      (intervalMul_sound _ _ _ _ hneg (intervalMul_sound _ _ _ _ ha ha)))⟩

private theorem factor_one_root (E : WeierstrassCurve ℚ) (r : ℝ)
    (hr : (E.baseChange ℝ).Ψ₂Sq.eval r = 0) :
    let c₂ : ℝ := ((E.b₂ / 4 : ℚ) : ℝ)
    let c₁ : ℝ := ((E.b₄ / 2 : ℚ) : ℝ)
    let a := (-1 / 2 : ℝ) * (c₂ + r)
    let bSq := c₁ + (r * (c₂ + r) + (-1) * (a * a))
    ∀ x, (E.baseChange ℝ).Ψ₂Sq.eval x = 4 * (x - r) * ((x - a) ^ 2 + bSq) := by
  dsimp only
  intro x
  have hmap (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  simp only [WeierstrassCurve.Ψ₂Sq_eq, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, hmap] at hr ⊢
  push_cast
  linear_combination hr

private theorem agm_sound {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (w : OneRootRealPeriodWitness)
    (hw : w.root.1 < w.root.2)
    (hs : let f := twoDivisionValue (curve.baseChange ℚ); f w.root.1 * f w.root.2 < 0)
    (hB : 0 < (oneRootQuadraticBounds (curve.baseChange ℚ) w.root).2.1)
    {A i : RealInterval}
    (hA : let (d, bSq) := oneRootQuadraticBounds (curve.baseChange ℚ) w.root
      rationalSqrtBounds w.precisionBits (intervalAdd (intervalMul d d) bSq) = some A)
    (hi : sqrtAgmBounds w.precisionBits w.steps (intervalMul (4, 4) A)
      (intervalMul (2, 2) (intervalAdd A (oneRootQuadraticBounds (curve.baseChange ℚ) w.root).1)) =
        some i)
    (hlo : 0 < i.1) :
    (periodBoundsFromAgm i).Contains (curve.baseChange ℚ).minimalRealPeriod := by
  let E := curve.baseChange ℚ
  obtain ⟨r, hr, hfr⟩ := existsTwoDivisionRoot E _ _ hw hs
  have hr' : RealInterval.Contains w.root r := ⟨hr.1.le, hr.2.le⟩
  let c₂ : ℝ := ((E.b₂ / 4 : ℚ) : ℝ)
  let c₁ : ℝ := ((E.b₄ / 2 : ℚ) : ℝ)
  let a : ℝ := (-1 / 2) * (c₂ + r)
  let bSq : ℝ := c₁ + (r * (c₂ + r) + (-1) * (a * a))
  obtain ⟨hd, hb⟩ := oneRootQuadraticBounds_sound E w.root r hr'
  change (oneRootQuadraticBounds E w.root).1.Contains (r + (-1) * a) at hd
  change (oneRootQuadraticBounds E w.root).2.Contains bSq at hb
  have hd' : (oneRootQuadraticBounds E w.root).1.Contains (r - a) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using hd
  have hb0 : 0 < bSq := lt_of_lt_of_le (by exact_mod_cast hB) hb.1
  have hD := intervalMul_sound _ _ _ _ hd' hd'
  have hArg : (intervalAdd (intervalMul (oneRootQuadraticBounds E w.root).1
      (oneRootQuadraticBounds E w.root).1) (oneRootQuadraticBounds E w.root).2).Contains
        ((r - a) ^ 2 + bSq) := by
    simpa only [pow_two] using intervalAdd_sound _ _ _ _ hD hb
  have hAr := rationalSqrtBounds_sound _ hArg hA
  have hFour : RealInterval.Contains (4, 4) 4 := by norm_num [RealInterval.Contains]
  have hTwo : RealInterval.Contains (2, 2) 2 := by norm_num [RealInterval.Contains]
  have hFirst := intervalMul_sound _ _ _ _ hFour hAr
  have hSecond := intervalMul_sound _ _ _ _ hTwo (intervalAdd_sound _ _ _ _ hAr hd')
  have hAgm := sqrtAgmBounds_sound _ _ hFirst hSecond hi
  have hFactor (x : ℝ) :
      (E.baseChange ℝ).Ψ₂Sq.eval x = 4 * (x - r) * ((x - a) ^ 2 + Real.sqrt bSq ^ 2) := by
    rw [Real.sq_sqrt hb0.le]
    exact factor_one_root E r hfr x
  have hSqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [(globalMinimal_int minimality.correct).minimalRealPeriod_eq,
    (E.baseChange ℝ).realPeriod_eq_two_mul_pi_div_agm_of_one_real_root
      (Real.sqrt_pos.2 hb0).ne' hFactor]
  have h := periodBounds_contains hAgm hlo
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hSqrt4, mul_add] at h
  rw [Real.sq_sqrt hb0.le]
  exact h

/-- Verify a one-root bracket, the positive quadratic factor, and the reported period interval. -/
def verifyRealPeriodOneRoot {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (w : OneRootRealPeriodWitness)
    (reported error : ℚ) : Except String (RealPeriodFact curve) := do
  let f := twoDivisionValue (curve.baseChange ℚ)
  if h : w.root.1 < w.root.2 ∧ f w.root.1 * f w.root.2 < 0 then
    let args := oneRootQuadraticBounds (curve.baseChange ℚ) w.root
    if hb : 0 < args.2.1 then
      match hA : rationalSqrtBounds w.precisionBits
          (intervalAdd (intervalMul args.1 args.1) args.2) with
      | none => throw "distance to the complex roots has no finite bound"
      | some A =>
        let first := intervalMul (4, 4) A
        let second := intervalMul (2, 2) (intervalAdd A args.1)
        unless 0 < first.1 ∧ 0 < second.1 do throw "AGM arguments lack positive lower bounds"
        match hi : sqrtAgmBounds w.precisionBits w.steps first second with
        | none => throw "AGM bounds are not finite"
        | some interval =>
          if hp : 0 < interval.1 then
            RealPeriodFact.ofBounds (periodBoundsFromAgm interval) reported error
              (by exact agm_sound minimality w h.1 h.2 hb hA hi hp)
          else throw "AGM lower bound is not positive"
    else throw "the quadratic factor lacks a strictly positive lower bound"
  else throw "the root bracket must have a strict sign change"

end VerifiedLmfdb

end
