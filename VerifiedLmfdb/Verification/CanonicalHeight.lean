/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Numerics.RealIntervalCore
public import VerifiedLmfdb.Verification.CanonicalHeightGap
public import VerifiedLmfdb.Verification.Support.ExtensionData
import VerifiedLmfdb.Numerics.RealInterval
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecificLimits.Basic

/-! Check canonical-height reports using the naïve heights of exact doubles. -/

@[expose] public section

namespace VerifiedLmfdb

open WeierstrassCurve

/-- Sum the geometric errors of exact doubling to turn a uniform naïve-height duplication
bound into a uniform bound for the distance from the canonical height. The limit and its
normalization are those of TauCeti's `Point.canonicalHeight`. -/
theorem canonicalHeight_gap_of_doubling_bound {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {B : ℝ} (hB : ∀ P : W.toAffine.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ B)
    (P : W.toAffine.Point) : |P.canonicalHeight - P.naiveHeight| ≤ B / 3 := by
  let f : ℕ → ℝ := fun n ↦ ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n
  have step (n : ℕ) : dist (f n) (f (n + 1)) ≤ B / 4 * (1 / 4) ^ n := by
    let Q := (2 ^ n : ℕ) • P
    have hmul : ((2 ^ (n + 1) : ℕ) • P) = 2 • Q := by
      dsimp [Q]
      rw [smul_smul, pow_succ']
    have hdiff : f n - f (n + 1) = (4 * Q.naiveHeight - (2 • Q).naiveHeight) / 4 ^ (n + 1) := by
      dsimp [f]
      rw [hmul, pow_succ]
      dsimp [Q]
      field_simp
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1)),
      abs_sub_comm, div_le_iff₀ (by positivity)]
    apply (hB Q).trans_eq
    rw [pow_succ, ← mul_assoc, mul_right_comm (B / 4), mul_assoc (B / 4), ← mul_pow]
    norm_num
  have h := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (B / 4) (by norm_num) step
    P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow
  have hscale : B / 4 / (1 - 1 / 4) = B / 3 := by ring
  rw [hscale, Real.dist_eq, abs_sub_comm] at h
  simpa [f] using h

/-- Enclose the logarithm of a positive integer after scaling by a power of two. -/
def logPositiveNatBounds (value terms bits : ℕ) : Numerics.RealInterval :=
  let exponent := value.log2
  Numerics.intervalAdd (Numerics.logBounds (value / (2 : ℚ) ^ exponent) terms bits)
    (Numerics.intervalMul (exponent, exponent) (Numerics.logBounds 2 terms bits))

theorem logPositiveNatBounds_sound (value terms bits : ℕ) (hv : 0 < value) :
    (logPositiveNatBounds value terms bits).Contains (Real.log value) := by
  let k := value.log2
  have hnat : 2 ^ k ≤ value := (Nat.le_log2 hv.ne').mp le_rfl
  have hq : (1 : ℚ) ≤ value / (2 : ℚ) ^ k := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hnat
  have hr : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hv' : (0 : ℝ) < value := by exact_mod_cast hv
  have he : Real.log (value / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 = Real.log value := by
    rw [Real.log_div hv'.ne' hr.ne', Real.log_pow]
    ring
  apply he ▸ Numerics.intervalAdd_sound _ _ _ _ ?_ ?_
  · convert Numerics.logBounds_sound _ terms bits hq using 1
    push_cast
    rfl
  · exact Numerics.intervalMul_sound _ _ _ _ ⟨le_rfl, le_rfl⟩
      (Numerics.logBounds_sound 2 terms bits (by norm_num))

private theorem heightDuplication_num_den (W : WeierstrassCurve ℤ) (x : ℚ) :
    let Q := W.baseChange ℚ
    (heightForm (heightDuplicationNumerator W) x.num x.den : ℚ) = (x.den : ℚ) ^ 4 *
      (x ^ 4 - Q.b₄ * x ^ 2 - 2 * Q.b₆ * x - Q.b₈) ∧
    (heightForm (heightDuplicationDenominator W) x.num x.den : ℚ) = (x.den : ℚ) ^ 4 *
      (4 * x ^ 3 + Q.b₂ * x ^ 2 + 2 * Q.b₄ * x + Q.b₆) := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hn : (x.num : ℚ) = x * x.den := (div_eq_iff hd).mp x.num_div_den
  simp only [WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, map_b₈,
    algebraMap_int_eq, eq_intCast]
  constructor <;>
    norm_num [heightForm, heightDuplicationNumerator, heightDuplicationDenominator,
      Fin.sum_univ_succ]
  all_goals rw [hn]; ring

/-- The naïve height of the double is the log height of the homogeneous duplication pair. -/
theorem naiveHeight_add_self_eq_log_heightForm (W : WeierstrassCurve ℤ)
    {x y : ℚ} (h : (W.baseChange ℚ).toAffine.Nonsingular x y) :
    let P : (W.baseChange ℚ).toAffine.Point := .some x y h
    (P + P).naiveHeight = Real.log (Height.mulHeight
      ![(heightForm (heightDuplicationNumerator W) x.num x.den : ℚ),
        (heightForm (heightDuplicationDenominator W) x.num x.den : ℚ)]) := by
  let Q := W.baseChange ℚ
  let P : Q.toAffine.Point := .some x y h
  let d := (x.den : ℚ) ^ 4
  let N := x ^ 4 - Q.b₄ * x ^ 2 - 2 * Q.b₆ * x - Q.b₈
  let D := 4 * x ^ 3 + Q.b₂ * x ^ 2 + 2 * Q.b₄ * x + Q.b₆
  have hd : d ≠ 0 := pow_ne_zero _ (by exact_mod_cast x.den_nz)
  obtain ⟨hu, hv⟩ := heightDuplication_num_den W x
  have hu' : (heightForm (heightDuplicationNumerator W) x.num x.den : ℚ) = d * N := hu
  have hv' : (heightForm (heightDuplicationDenominator W) x.num x.den : ℚ) = d * D := hv
  change (P + P).naiveHeight = _
  rw [Affine.Point.naiveHeight_eq_logHeight, Height.logHeight_eq_log_mulHeight, hu', hv']
  congr 1
  by_cases heq : y = Q.toAffine.negY x y
  · have hD : D = 0 := (Q.toAffine.den_duplication_eq_zero_iff h.1).mpr heq
    have hN : N ≠ 0 :=
      (Q.toAffine.den_duplication_ne_zero_or_num_duplication_ne_zero h).resolve_left
        (not_ne_iff.mpr hD)
    rw [Affine.Point.xRep_add_self_of_Y_eq h heq, hD, mul_zero]
    have he : ![d * N, (0 : ℚ)] = (d * N) • ![(1 : ℚ), 0] := by
      ext i
      fin_cases i <;> simp
    rw [he, Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero hd hN)]
  · have hD : D ≠ 0 := (Q.toAffine.den_duplication_eq_zero_iff h.1).not.mpr heq
    rw [Affine.Point.xRep_add_self_of_Y_ne h heq]
    change Height.mulHeight ![N / D, 1] = Height.mulHeight ![d * N, d * D]
    have he : ![d * N, d * D] = (d * D) • ![N / D, 1] := by
      ext i
      fin_cases i
      · change d * N = (d * D) * (N / D)
        field_simp
      · simp
    rw [he, Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero hd hD)]

/-- Check the two duplication identities and obtain a rational uniform height gap for the
rational points of the given integral equation. -/
def verifyCanonicalHeightGap (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (gap : CanonicalHeightGapWitness) : Except String { bound : ℚ //
      ∀ P : (W.baseChange ℚ).toAffine.Point,
        |P.canonicalHeight - P.naiveHeight| ≤ (bound : ℝ) } := by
  if hx : heightDuplicationIdentityValid W gap.xIdentity 7 = true then
    if hz : heightDuplicationIdentityValid W gap.zIdentity 0 = true then
      let upper := heightDuplicationUpper W
      let lower := heightMultiplierBound gap * gap.xIdentity.constant * gap.zIdentity.constant
      let outer := max upper lower
      let B := (logPositiveNatBounds outer 12 32).2
      have hup : 0 < upper := zero_lt_one.trans_le (le_max_left ..)
      have hlo : 0 < lower :=
        Nat.mul_pos (Nat.mul_pos (zero_lt_one.trans_le (le_max_left ..))
          (of_decide_eq_true hx).2.2.1) (of_decide_eq_true hz).2.2.1
      have hB := (logPositiveNatBounds_sound outer 12 32 (hup.trans_le (le_max_left ..))).2
      refine .ok ⟨B / 3, fun P ↦ ?_⟩
      have step (S : (W.baseChange ℚ).toAffine.Point) :
          |(2 • S).naiveHeight - 4 * S.naiveHeight| ≤ (B : ℝ) := by
        have hB' : Real.log (outer : ℝ) ≤ (B : ℝ) := hB
        have hnonneg := (Real.log_natCast_nonneg outer).trans hB'
        cases S with
        | zero =>
          change |(2 • (0 : (W.baseChange ℚ).toAffine.Point)).naiveHeight -
            4 * (0 : (W.baseChange ℚ).toAffine.Point).naiveHeight| ≤ (B : ℝ)
          simpa using hnonneg
        | some x y h =>
          have hc : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
          have hd : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_nz
          obtain ⟨hupper, hlower⟩ := heightDuplication_bounds W gap hx hz hc
          let before := max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)|
          let H := Height.mulHeight ![(heightForm (heightDuplicationNumerator W) x.num x.den : ℚ),
            (heightForm (heightDuplicationDenominator W) x.num x.den : ℚ)]
          change H ≤ (upper : ℝ) * before ^ 4 at hupper
          change before ^ 4 ≤ (lower : ℝ) * H at hlower
          have hbefore : 0 < before :=
            (abs_pos.mpr (by exact_mod_cast hd)).trans_le (le_max_right ..)
          have hu : (0 : ℝ) < upper := by exact_mod_cast hup
          have hl : (0 : ℝ) < lower := by exact_mod_cast hlo
          have hu' := Real.log_le_log (Height.mulHeight_pos _) hupper
          have hl' := Real.log_le_log (pow_pos hbefore 4) hlower
          rw [Real.log_mul hu.ne' (pow_ne_zero _ hbefore.ne'), Real.log_pow] at hu'
          rw [Real.log_pow, Real.log_mul hl.ne' (Height.mulHeight_pos _).ne'] at hl'
          change Real.log H ≤ Real.log (upper : ℝ) + 4 * Real.log before at hu'
          change 4 * Real.log before ≤ Real.log (lower : ℝ) + Real.log H at hl'
          have huB := (Real.log_le_log hu (by exact_mod_cast le_max_left upper lower)).trans hB'
          have hlB := (Real.log_le_log hl (by exact_mod_cast le_max_right upper lower)).trans hB'
          rw [two_nsmul, naiveHeight_add_self_eq_log_heightForm W h,
            Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
          simp only [Matrix.cons_val_zero, Height.logHeight₁_eq_log_mulHeight₁,
            Rat.mulHeight₁_eq_max]
          have hb : ((max x.num.natAbs x.den : ℕ) : ℝ) = before := by
            simp [before, Nat.cast_natAbs, abs_of_nonneg (by positivity : 0 ≤ (x.den : ℝ))]
          rw [hb]
          change |Real.log H - 4 * Real.log before| ≤ (B : ℝ)
          exact abs_le.mpr ⟨by linarith only [hl', hlB], by linarith only [hu', huB]⟩
      exact_mod_cast canonicalHeight_gap_of_doubling_bound step P
    else
      exact .error "Invalid canonical-height duplication identity for Z"
  else
    exact .error "Invalid canonical-height duplication identity for X"

/-- Enclose a point's naïve height from its reduced rational abscissa.
At infinity the projective abscissa has height zero. -/
def naiveHeightBounds {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) (terms bits : ℕ) :
    {bounds : Numerics.RealInterval // bounds.Contains P.naiveHeight} := by
  cases P with
  | zero =>
    refine ⟨(0, 0), ?_⟩
    change ((0 : ℚ) : ℝ) ≤ (Affine.Point.zero : W.toAffine.Point).naiveHeight ∧
      (Affine.Point.zero : W.toAffine.Point).naiveHeight ≤ ((0 : ℚ) : ℝ)
    rw [← Affine.Point.zero_def, Affine.Point.naiveHeight_zero]
    norm_num
  | some x y h =>
    let value := max x.num.natAbs x.den
    refine ⟨logPositiveNatBounds value terms bits, ?_⟩
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero, Height.logHeight₁_eq_log_mulHeight₁,
      Rat.mulHeight₁_eq_max]
    exact logPositiveNatBounds_sound value terms bits
      (x.pos.trans_le (le_max_right x.num.natAbs x.den))

/-- Replay the affine or infinity coordinate of each successive double using Mathlib's point
addition. The returned point comes with its exact equality to the required multiple. -/
def replayHeightDoublings {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (start : W.toAffine.Point) (trace : List (Option (ℚ × ℚ))) :
    Except String {last : W.toAffine.Point // last = ((2 ^ trace.length : ℕ) • start)} := by
  cases trace with
  | nil => exact .ok ⟨start, by simp⟩
  | cons coordinate rest =>
    let doubled := start + start
    if CanonicalHeightFacts.pointCoordinates doubled = coordinate then
      match replayHeightDoublings doubled rest with
      | .error err => exact .error err
      | .ok last =>
        refine .ok ⟨last, last.property.trans ?_⟩
        simp only [doubled, ← two_nsmul, smul_smul, List.length_cons, pow_succ]
    else
      exact .error "Canonical-height trace contains an incorrect double"
termination_by trace.length

/-- Check rational canonical-height reports by scaling each report by `4^k` and comparing it
with the naïve-height enclosure of the `k`th double, widened by the proved uniform gap. -/
def verifyCanonicalHeight {W : WeierstrassCurve ℚ} [W.IsElliptic] {n : ℕ}
    (points : Fin n → W.toAffine.Point)
    (heightGap : ℚ)
    (gap_correct : ∀ P : W.toAffine.Point,
      |P.canonicalHeight - P.naiveHeight| ≤ (heightGap : ℝ))
    (doublings : Fin n → ℕ)
    (naive : (i : Fin n) → {bounds : Numerics.RealInterval //
      bounds.Contains (((2 ^ (doublings i) : ℕ) • points i).naiveHeight)})
    (reported error : Fin n → ℚ) : Except String (CanonicalHeightFact points) := by
  if h : ∀ i, 0 ≤ error i ∧
      (reported i - error i) * 4 ^ (doublings i) ≤ (naive i).val.1 - heightGap ∧
      (naive i).val.2 + heightGap ≤ (reported i + error i) * 4 ^ (doublings i) then
    have within (i : Fin n) :
        |(points i).canonicalHeight - (reported i : ℝ)| ≤ (error i : ℝ) := by
      let P := (2 ^ (doublings i) : ℕ) • points i
      have hmul : P.canonicalHeight = 4 ^ (doublings i) * (points i).canonicalHeight := by
        simp only [P, Affine.Point.canonicalHeight_nsmul, Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
      obtain ⟨hlo, hhi⟩ := (naive i).property
      obtain ⟨hgap₁, hgap₂⟩ := abs_le.mp (gap_correct P)
      change ((naive i).val.1 : ℝ) ≤ P.naiveHeight at hlo
      change P.naiveHeight ≤ ((naive i).val.2 : ℝ) at hhi
      have lower := (h i).2.1
      have upper := (h i).2.2
      have lower' : ((reported i : ℝ) - error i) * 4 ^ (doublings i) ≤
          ((naive i).val.1 : ℝ) - heightGap := by exact_mod_cast lower
      have upper' : ((naive i).val.2 : ℝ) + heightGap ≤
          ((reported i : ℝ) + error i) * 4 ^ (doublings i) := by exact_mod_cast upper
      apply abs_le.mpr
      have hpow : (0 : ℝ) < 4 ^ (doublings i) := by positivity
      constructor
      · have hb : ((reported i : ℝ) - error i) * 4 ^ (doublings i) ≤
            (points i).canonicalHeight * 4 ^ (doublings i) := by
          linarith only [lower', hlo, hgap₁, hmul]
        linarith only [(mul_le_mul_iff_left₀ hpow).mp hb]
      · have hb : (points i).canonicalHeight * 4 ^ (doublings i) ≤
            ((reported i : ℝ) + error i) * 4 ^ (doublings i) := by
          linarith only [upper', hhi, hgap₂, hmul]
        linarith only [(mul_le_mul_iff_left₀ hpow).mp hb]
    exact .ok ⟨⟨reported, error, fun i ↦ (h i).1, within⟩,
      fun i ↦ ⟨(h i).1, within i⟩⟩
  else
    exact .error "The canonical-height enclosure exceeds the reported interval"

/-- Replay the shared gap and every indexed doubling trace before checking the height reports. -/
def verifyCanonicalHeightDoubling {W : WeierstrassCurve ℤ}
    [(W.baseChange ℚ).IsElliptic] {n : ℕ} (points : Fin n → (W.baseChange ℚ).toAffine.Point)
    (witness : CanonicalHeightDoublingWitness)
    (reported error : Fin n → ℚ) : Except String (CanonicalHeightFact points) := by
  if hsize : witness.points.length = n then
    let row (i : Fin n) := witness.points.get (i.cast hsize.symm)
    if halign : ∀ i : Fin n,
        CanonicalHeightFacts.pointCoordinates (points i) = some (row i).start ∧
        (row i).doubles.length = (row i).doublings then
      let result (i : Fin n) := (replayHeightDoublings (points i) (row i).doubles).toOption
      if htrace : ∀ i : Fin n, (result i).isSome then
        refine (verifyCanonicalHeightGap W witness.gap).bind fun gap ↦ ?_
        let naive (i : Fin n) := naiveHeightBounds ((result i).get (htrace i)).val
          (row i).terms (row i).precisionBits
        refine verifyCanonicalHeight points gap.val gap.property (fun i ↦ (row i).doublings)
          (fun i ↦ ⟨(naive i).val, ?_⟩) reported error
        have equal := ((result i).get (htrace i)).property.trans
          (congrArg (fun k ↦ (2 ^ k : ℕ) • points i) (halign i).2)
        exact (congrArg (fun Q ↦ (naive i).val.Contains Q.naiveHeight) equal).mp
          (naive i).property
      else
        exact .error "An exact canonical-height doubling trace failed"
    else
      exact .error "Canonical-height trace inputs do not match the submitted generators"
  else
    exact .error "Expected one canonical-height trace per submitted generator"

end VerifiedLmfdb
