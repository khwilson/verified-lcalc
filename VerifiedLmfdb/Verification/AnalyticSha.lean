/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Numerics.RealIntervalCore
import VerifiedLmfdb.Numerics.RealInterval

/-! Compose proved input enclosures for the analytic BSD quotient over ℚ. -/

@[expose] public section

namespace VerifiedLmfdb
open Numerics

private theorem centered_contains_iff {center radius : ℚ} {x : ℝ} :
    RealInterval.Contains (center - radius, center + radius) x ↔
      |x - (center : ℝ)| ≤ (radius : ℝ) := by
  simp only [RealInterval.Contains, Rat.cast_sub, Rat.cast_add, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem reciprocal_contains (bounds : RealInterval) (x : ℝ)
    (hx : bounds.Contains x) (hpos : 0 < bounds.1) :
    RealInterval.Contains (bounds.2⁻¹, bounds.1⁻¹) x⁻¹ := by
  have hlo : 0 < (bounds.1 : ℝ) := by exact_mod_cast hpos
  have hxpos := hlo.trans_le hx.1
  exact ⟨by simpa [one_div] using one_div_le_one_div_of_le hxpos hx.2,
    by simpa [one_div] using one_div_le_one_div_of_le hlo hx.1⟩

variable {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]

/-- Rational interval for the product of the period, regulator and Tamagawa factors. -/
def AnalyticShaFact.denominatorBounds (period : RealPeriodFact curve)
    (regulator : RegulatorFact (curve.baseChange ℚ)) (tamagawa : TamagawaProductFact curve) :
    RealInterval :=
  intervalMul (intervalMul
    (period.reported - period.error.val, period.reported + period.error.val)
    (regulator.reported - regulator.error, regulator.reported + regulator.error))
    (tamagawa.value, tamagawa.value)

/-- Compose the leading coefficient, torsion, period, regulator and Tamagawa intervals.
The enclosure is sound when the lower endpoint of `denominatorBounds` is strictly positive. -/
def AnalyticShaFact.quotientBounds (leading : SpecialLValueFacts curve)
    (torsion : TorsionOrderFact curve)
    (period : RealPeriodFact curve) (regulator : RegulatorFact (curve.baseChange ℚ))
    (tamagawa : TamagawaProductFact curve) : RealInterval :=
  let numerator := intervalMul
    (leading.claim.reported - leading.claim.error, leading.claim.reported + leading.claim.error)
    ((torsion.n : ℚ) ^ 2, (torsion.n : ℚ) ^ 2)
  let den := denominatorBounds period regulator tamagawa
  intervalMul numerator (den.2⁻¹, den.1⁻¹)

/-- The intrinsic product lies in the computed denominator interval. -/
theorem AnalyticShaFact.denominatorBounds_contains (period : RealPeriodFact curve)
    (regulator : RegulatorFact (curve.baseChange ℚ)) (tamagawa : TamagawaProductFact curve) :
    let E := curve.baseChange ℚ
    (AnalyticShaFact.denominatorBounds period regulator tamagawa).Contains
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) := by
  dsimp only
  have ht : RealInterval.Contains (tamagawa.value, tamagawa.value)
      ((curve.baseChange ℚ).tamagawaProduct (R := ℤ) : ℝ) := by
    simp [RealInterval.Contains, tamagawa.correct]
  exact intervalMul_sound _ _ _ _ (intervalMul_sound _ _ _ _
      (centered_contains_iff.mpr period.correct)
      (centered_contains_iff.mpr regulator.within_error)) ht

/-- Every explicit realization has analytic BSD quotient within the computed interval. -/
theorem AnalyticShaFact.quotientBounds_contains (leading : SpecialLValueFacts curve)
    (torsion : TorsionOrderFact curve)
    (period : RealPeriodFact curve) (regulator : RegulatorFact (curve.baseChange ℚ))
    (tamagawa : TamagawaProductFact curve)
    (positive : 0 < (denominatorBounds period regulator tamagawa).1)
    (m : Modularity.ArithmeticModularRealization curve) :
    let E := curve.baseChange ℚ
    (quotientBounds leading torsion period regulator tamagawa).Contains
      ((iteratedDeriv leading.order m.formL 1).re / (leading.order.factorial : ℝ) *
        (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
        (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ))) := by
  let E := curve.baseChange ℚ
  have hden := denominatorBounds_contains period regulator tamagawa
  have ht :
      RealInterval.Contains ((torsion.n : ℚ) ^ 2, (torsion.n : ℚ) ^ 2)
        ((Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2) := by
    simp [RealInterval.Contains, E, torsion.correct]
  have hq := intervalMul_sound _ _ _ _
    (intervalMul_sound _ _ _ _ (centered_contains_iff.mpr (leading.correct m).2) ht)
    (reciprocal_contains _ _ hden positive)
  change (quotientBounds leading torsion period regulator tamagawa).Contains _ at hq
  rw [div_eq_mul_inv]
  exact hq

/-- Build an analytic BSD quotient fact from proved factors and finite rational comparisons.
The submitted error interval must contain the interval computed for the quotient. -/
def AnalyticShaFact.ofFactors (leading : SpecialLValueFacts curve)
    (torsion : TorsionOrderFact curve)
    (period : RealPeriodFact curve) (regulator : RegulatorFact (curve.baseChange ℚ))
    (tamagawa : TamagawaProductFact curve) (value : ℕ) (reported : ℚ)
    (error : { ε : ℚ // 0 ≤ ε })
    (positive : 0 < (denominatorBounds period regulator tamagawa).1)
    (lower : reported - error.val ≤
      (quotientBounds leading torsion period regulator tamagawa).1)
    (upper : (quotientBounds leading torsion period regulator tamagawa).2 ≤
      reported + error.val) :
    AnalyticShaFact curve where
  order := leading.order
  value := value
  error := ⟨error.val + |reported - (value : ℚ)|,
    add_nonneg error.property (abs_nonneg _)⟩
  order_correct m := (leading.correct m).1
  denominator_pos := by
    have hpos : (0 : ℝ) < ((denominatorBounds period regulator tamagawa).1 : ℝ) := by
      exact_mod_cast positive
    exact hpos.trans_le (denominatorBounds_contains period regulator tamagawa).1
  correct m := by
    dsimp only
    let E := curve.baseChange ℚ
    let quotient : ℝ := (iteratedDeriv leading.order m.formL 1).re /
      (leading.order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ))
    let bounds := quotientBounds leading torsion period regulator tamagawa
    have hq : bounds.Contains quotient :=
      quotientBounds_contains leading torsion period regulator tamagawa positive m
    have hlo : (reported : ℝ) - (error.val : ℝ) ≤ (bounds.1 : ℝ) := by
      exact_mod_cast lower
    have hhi : (bounds.2 : ℝ) ≤ (reported : ℝ) + (error.val : ℝ) := by
      exact_mod_cast upper
    have hraw : |quotient - (reported : ℝ)| ≤ (error.val : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith only [hq.2.trans hhi],
      by linarith only [hlo.trans hq.1]⟩
    have hshift : ((|reported - (value : ℚ)| : ℚ) : ℝ) = |(reported : ℝ) - value| := by
      simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast]
    rw [Rat.cast_add, hshift]
    exact (abs_sub_le _ (reported : ℝ) _).trans (add_le_add hraw le_rfl)

/-- Finite comparisons certifying that the submitted decimal interval contains the quotient. -/
abbrev AnalyticShaFact.Valid (leading : SpecialLValueFacts curve) (torsion : TorsionOrderFact curve)
    (period : RealPeriodFact curve) (regulator : RegulatorFact (curve.baseChange ℚ))
    (tamagawa : TamagawaProductFact curve) (reported error : ℚ) : Prop :=
  let bounds := AnalyticShaFact.quotientBounds leading torsion period regulator tamagawa
  0 ≤ error ∧ 0 < (AnalyticShaFact.denominatorBounds period regulator tamagawa).1 ∧
    reported - error ≤ bounds.1 ∧ bounds.2 ≤ reported + error

/-- Recenter the enclosure at the natural value after the finite comparisons have checked. -/
def AnalyticShaFact.ofValid (leading : SpecialLValueFacts curve) (torsion : TorsionOrderFact curve)
    (period : RealPeriodFact curve) (regulator : RegulatorFact (curve.baseChange ℚ))
    (tamagawa : TamagawaProductFact curve) (value : ℕ) (reported error : ℚ)
    (valid : AnalyticShaFact.Valid leading torsion period regulator tamagawa reported error) :
    AnalyticShaFact curve :=
  AnalyticShaFact.ofFactors leading torsion period regulator tamagawa value reported
    ⟨error, valid.1⟩ valid.2.1 valid.2.2.1 valid.2.2.2

/-- Check the enclosure at the submitted decimal center, then recenter it at the natural value. -/
def verifyAnalyticSha (leading : SpecialLValueFacts curve) (torsion : TorsionOrderFact curve)
    (period : RealPeriodFact curve) (regulator : RegulatorFact (curve.baseChange ℚ))
    (tamagawa : TamagawaProductFact curve) (value : ℕ) (reported error : ℚ) :
    Except String (AnalyticShaFact curve) :=
  if valid : AnalyticShaFact.Valid leading torsion period regulator tamagawa reported error then
    .ok (AnalyticShaFact.ofValid leading torsion period regulator tamagawa
      value reported error valid)
  else .error "Analytic Sha interval does not certify the submitted decimal and radius"

/-- An enclosure of radius strictly less than one identifies the exact Sha cardinality
when the analytic quotient is already proved equal to that cardinality. -/
theorem AnalyticShaFact.card_eq (fact : AnalyticShaFact curve)
    (m : Modularity.ArithmeticModularRealization curve)
    (exactProof : fact.exact_eq.isSome = true) (tight : fact.error.val < 1) :
    Nat.card (curve.baseChange ℚ).sha = fact.value := by
  have h := fact.correct m
  dsimp only at h
  rw [(fact.exact_eq.get exactProof).down m] at h
  have htight : (fact.error.val : ℝ) < 1 := by exact_mod_cast tight
  have hd := abs_lt.mp (h.trans_lt htight)
  rcases lt_trichotomy (Nat.card (curve.baseChange ℚ).sha) fact.value with hlt | heq | hgt
  · have h' : (Nat.card (curve.baseChange ℚ).sha : ℝ) + 1 ≤ (fact.value : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [h', hd.1]
  · exact heq
  · have h' : (fact.value : ℝ) + 1 ≤ (Nat.card (curve.baseChange ℚ).sha : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith only [h', hd.2]

/-- Identify the analytic quotient with the checked natural value using the exact Sha proof. -/
theorem AnalyticShaFact.quotient_eq (fact : AnalyticShaFact curve)
    (m : Modularity.ArithmeticModularRealization curve)
    (exactProof : fact.exact_eq.isSome = true) (tight : fact.error.val < 1) :
    let E := curve.baseChange ℚ
    (iteratedDeriv fact.order m.formL 1).re / (fact.order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) =
      (fact.value : ℝ) := by
  dsimp only
  rw [(fact.exact_eq.get exactProof).down m, fact.card_eq m exactProof tight]

/-- A positive exact Sha cardinality proves finiteness of the group. -/
theorem AnalyticShaFact.finiteSha (fact : AnalyticShaFact curve)
    (m : Modularity.ArithmeticModularRealization curve)
    (exactProof : fact.exact_eq.isSome = true) (tight : fact.error.val < 1)
    (positive : 0 < fact.value) : Finite (curve.baseChange ℚ).sha :=
  Nat.finite_of_card_ne_zero (by rw [fact.card_eq m exactProof tight]; exact positive.ne')

/-- Interpret the supplied prime support as that of the algebraic Sha cardinality. -/
theorem AnalyticShaFact.primes_eq (fact : AnalyticShaFact curve)
    (m : Modularity.ArithmeticModularRealization curve)
    (exactProof : fact.exact_eq.isSome = true) (tight : fact.error.val < 1)
    (supplied : fact.primes.isSome = true) :
    (fact.primes.get supplied).val = (Nat.card (curve.baseChange ℚ).sha).primeFactors :=
  (fact.primes.get supplied).property.trans (congrArg Nat.primeFactors
    (fact.card_eq m exactProof tight).symm)

end VerifiedLmfdb
