/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.RealPeriodThreeRoots
public import VerifiedLmfdb.Numerics.RealInterval
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.RealPeriod

/-! # Finite certification of the minimal real period in the one-real-root case -/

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
