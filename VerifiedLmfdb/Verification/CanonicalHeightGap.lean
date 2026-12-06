/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.InputData
public import Mathlib.NumberTheory.Height.NumberField

/-! Check the proposed Bézout identities for the x-coordinate duplication map. -/

@[expose] public section

namespace VerifiedLmfdb

/-- The coefficients of the degree-four numerator in increasing powers of `X`. -/
def heightDuplicationNumerator (W : WeierstrassCurve ℤ) : Fin 5 → ℤ :=
  ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]

/-- The denominator homogenizes to degree four, including its trailing factor `Z`. -/
def heightDuplicationDenominator (W : WeierstrassCurve ℤ) : Fin 5 → ℤ :=
  ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]

/-- Evaluate the binary form with degree `n` specified by its ordered coefficients. -/
def heightForm {n : ℕ} (c : Fin (n + 1) → ℤ) (x z : ℤ) : ℤ :=
  ∑ i, c i * x ^ i.val * z ^ (n - i.val)

/-- The coefficient of degree `k` in a cubic times a quartic. -/
def heightProductCoefficient (a : Fin 4 → ℤ) (b : Fin 5 → ℤ) (k : Fin 8) : ℤ :=
  ∑ i : Fin 4, ∑ j : Fin 5, if i.val + j.val = k.val then a i * b j else 0

/-- The raw multiplier interpreted as a cubic, padded on the higher powers. -/
def heightMultiplier (coefficients : List ℤ) (i : Fin 4) : ℤ :=
  coefficients[i.val]?.getD 0

/-- Compare all eight coefficients against the designated pure power. -/
def heightDuplicationIdentityValid (W : WeierstrassCurve ℤ) (data : HeightDuplicationIdentity)
    (exponent : Fin 8) : Bool :=
  decide (data.numeratorMultiplier.length = 4 ∧ data.denominatorMultiplier.length = 4 ∧
    0 < data.constant ∧ ∀ k : Fin 8,
    heightProductCoefficient (heightMultiplier data.numeratorMultiplier)
        (heightDuplicationNumerator W) k +
      heightProductCoefficient (heightMultiplier data.denominatorMultiplier)
        (heightDuplicationDenominator W) k =
      if k = exponent then (data.constant : ℤ) else 0)

private theorem heightForm_mul (a : Fin 4 → ℤ) (b : Fin 5 → ℤ) (x z : ℤ) :
    heightForm (heightProductCoefficient a b) x z = heightForm a x z * heightForm b x z := by
  simp [heightForm, heightProductCoefficient, Fin.sum_univ_succ]
  ring

/-- The checked coefficients give the polynomial identity on every integer pair. -/
theorem heightDuplicationIdentity_eval (W : WeierstrassCurve ℤ) (data : HeightDuplicationIdentity)
    (exponent : Fin 8) (h : heightDuplicationIdentityValid W data exponent = true) (x z : ℤ) :
    heightForm (heightMultiplier data.numeratorMultiplier) x z *
        heightForm (heightDuplicationNumerator W) x z +
      heightForm (heightMultiplier data.denominatorMultiplier) x z *
        heightForm (heightDuplicationDenominator W) x z =
      (data.constant : ℤ) * x ^ exponent.val * z ^ (7 - exponent.val) := by
  have hidentity := (of_decide_eq_true h).2.2.2
  rw [← heightForm_mul, ← heightForm_mul, heightForm, heightForm, ← Finset.sum_add_distrib]
  simp only [← add_mul, hidentity, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- Sum of absolute values of the coefficients of a binary form. -/
def heightFormNorm {n : ℕ} (c : Fin (n + 1) → ℤ) : ℕ := ∑ i, (c i).natAbs

private theorem abs_heightForm_le {n : ℕ} (c : Fin (n + 1) → ℤ) (x z : ℤ) :
    |heightForm c x z| ≤ (heightFormNorm c : ℤ) * max |x| |z| ^ n := by
  let m := max |x| |z|
  have hm : 0 ≤ m := (abs_nonneg x).trans (le_max_left ..)
  rw [heightForm, heightFormNorm, Nat.cast_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_mul, abs_pow, abs_pow, Int.natCast_natAbs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |x| ^ i.val * |z| ^ (n - i.val) ≤ m ^ i.val * m ^ (n - i.val) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left ..) _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _) (by positivity) (by positivity)
    _ = m ^ n := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

private theorem abs_heightForm_le_of_bound {n : ℕ} (c : Fin (n + 1) → ℤ) (x z : ℤ)
    (bound : ℕ) (hbound : heightFormNorm c ≤ bound) :
    |heightForm c x z| ≤ (bound : ℤ) * max |x| |z| ^ n :=
  (abs_heightForm_le c x z).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) (by positivity))

private theorem heightTuple_mul_gcd (u v : ℤ) (hd : 0 < u.gcd v) :
    Height.mulHeight ![(u : ℚ), (v : ℚ)] * (u.gcd v : ℝ) = max |(u : ℝ)| |(v : ℝ)| := by
  obtain ⟨a, b, hab, hu, hv⟩ := Int.exists_gcd_one hd
  let d := u.gcd v
  have hvec : ![(u : ℚ), (v : ℚ)] = (d : ℚ) • ![(a : ℚ), (b : ℚ)] := by
    ext i
    fin_cases i
    · have h : (u : ℚ) = (a : ℚ) * d := by exact_mod_cast hu
      simpa [mul_comm] using h
    · have h : (v : ℚ) = (b : ℚ) * d := by exact_mod_cast hv
      simpa [mul_comm] using h
  have htuple : Height.mulHeight ![(a : ℚ), (b : ℚ)] = max |(a : ℝ)| |(b : ℝ)| := by
    have hpair : ![(a : ℚ), (b : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![a, b] := by
      ext i
      fin_cases i <;> simp
    have hg : Finset.univ.gcd ![a, b] = 1 := by
      have h' : IsCoprime a (normalize b) := by
        rw [normalize_apply]
        exact (isCoprime_mul_unit_right_right (Units.isUnit _) a b).mpr
          (Int.isCoprime_iff_gcd_eq_one.mpr hab)
      simp only [Fin.univ_succ, Finset.univ_unique]
      simp [← Int.coe_gcd, Int.isCoprime_iff_gcd_eq_one.mp h']
    rw [hpair, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg]
    rw [← Int.cast_abs, ← Int.cast_abs, ← Int.cast_max]
    congr 1
    exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (le_ciSup (f := fun i ↦ |![a, b] i|) (Finite.bddAbove_range _) 0)
        (le_ciSup (f := fun i ↦ |![a, b] i|) (Finite.bddAbove_range _) 1))
  rw [hvec, Height.mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hd.ne'), htuple]
  have hu' : (u : ℝ) = (a : ℝ) * d := by exact_mod_cast hu
  have hv' : (v : ℝ) = (b : ℝ) * d := by exact_mod_cast hv
  have hd' : 0 ≤ (d : ℝ) := by positivity
  calc
    max |(a : ℝ)| |(b : ℝ)| * (d : ℝ) = max (|(a : ℝ)| * d) (|(b : ℝ)| * d) :=
      max_mul_of_nonneg _ _ hd'
    _ = max |(a : ℝ) * d| |(b : ℝ) * d| := by simp only [abs_mul, abs_of_nonneg hd']
    _ = max |(u : ℝ)| |(v : ℝ)| :=
      congrArg₂ max (congrArg abs hu'.symm) (congrArg abs hv'.symm)

/-- A coefficient bound for the growth of the unreduced duplication coordinates. -/
def heightDuplicationUpper (W : WeierstrassCurve ℤ) : ℕ :=
  max 1 (max (heightFormNorm (heightDuplicationNumerator W))
    (heightFormNorm (heightDuplicationDenominator W)))

/-- A common bound for the sums of the two multipliers' coefficient norms. -/
def heightMultiplierBound (gap : CanonicalHeightGapWitness) : ℕ :=
  max 1 (max
    (heightFormNorm (heightMultiplier gap.xIdentity.numeratorMultiplier) +
      heightFormNorm (heightMultiplier gap.xIdentity.denominatorMultiplier))
    (heightFormNorm (heightMultiplier gap.zIdentity.numeratorMultiplier) +
      heightFormNorm (heightMultiplier gap.zIdentity.denominatorMultiplier)))

private theorem cancellation_dvd_of_identities {x z u v : ℤ} (hc : IsCoprime x z)
    {cx cz ax bx az bz : ℤ} (hx : ax * u + bx * v = cx * x ^ 7)
    (hz : az * u + bz * v = cz * z ^ 7) : ((u.gcd v : ℕ) : ℤ) ∣ cx * cz := by
  let d : ℤ := u.gcd v
  have hu : d ∣ u := Int.gcd_dvd_left _ _
  have hv : d ∣ v := Int.gcd_dvd_right _ _
  have hdx : d ∣ cx * x ^ 7 :=
    hx ▸ dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  have hdz : d ∣ cz * z ^ 7 :=
    hz ▸ dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  obtain ⟨a, b, hab⟩ := hc.pow (m := 7) (n := 7)
  rw [← mul_one (cx * cz), ← hab]
  have eq : cx * cz * (a * x ^ 7 + b * z ^ 7) =
      (cz * a) * (cx * x ^ 7) + (cx * b) * (cz * z ^ 7) := by ring
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right hdx _) (dvd_mul_of_dvd_right hdz _)

private theorem power_seven_le_of_identity {x z u v t : ℤ} {d : Fin 4 → ℤ}
    (e : Fin 4 → ℤ) {c : ℕ} (hc : 0 < c) (identity :
      heightForm d x z * u + heightForm e x z * v = (c : ℤ) * t ^ 7) :
    |t| ^ 7 ≤ ((heightFormNorm d + heightFormNorm e : ℕ) : ℤ) *
      max |x| |z| ^ 3 * max |u| |v| := by
  let m := max |x| |z|
  let after := max |u| |v|
  have hm : 0 ≤ m := (abs_nonneg x).trans (le_max_left ..)
  calc
    |t| ^ 7 ≤ (c : ℤ) * |t| ^ 7 := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hc)
    _ = |heightForm d x z * u + heightForm e x z * v| := by
      rw [identity, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (c : ℤ))]
    _ ≤ |heightForm d x z| * |u| + |heightForm e x z| * |v| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le ..
    _ ≤ ((heightFormNorm d : ℤ) * m ^ 3) * after +
        ((heightFormNorm e : ℤ) * m ^ 3) * after := by
      gcongr
      · exact abs_heightForm_le d x z
      · exact le_max_left ..
      · exact abs_heightForm_le e x z
      · exact le_max_right ..
    _ = _ := by push_cast; ring

/-- The finite coefficient and Bézout checks bound the height of a primitive duplication pair
above and below in terms of its original integer coordinates. -/
theorem heightDuplication_bounds (W : WeierstrassCurve ℤ) (gap : CanonicalHeightGapWitness)
    (hx : heightDuplicationIdentityValid W gap.xIdentity 7 = true)
    (hz : heightDuplicationIdentityValid W gap.zIdentity 0 = true)
    {x z : ℤ} (hc : IsCoprime x z) :
    let u := heightForm (heightDuplicationNumerator W) x z
    let v := heightForm (heightDuplicationDenominator W) x z
    let H := Height.mulHeight ![(u : ℚ), (v : ℚ)]
    let before := max |(x : ℝ)| |(z : ℝ)|
    let lower := heightMultiplierBound gap * gap.xIdentity.constant * gap.zIdentity.constant
    H ≤ heightDuplicationUpper W * before ^ 4 ∧
      before ^ 4 ≤ (lower : ℝ) * H := by
  let u := heightForm (heightDuplicationNumerator W) x z
  let v := heightForm (heightDuplicationDenominator W) x z
  let ax := heightMultiplier gap.xIdentity.numeratorMultiplier
  let bx := heightMultiplier gap.xIdentity.denominatorMultiplier
  let az := heightMultiplier gap.zIdentity.numeratorMultiplier
  let bz := heightMultiplier gap.zIdentity.denominatorMultiplier
  let H := Height.mulHeight ![(u : ℚ), (v : ℚ)]
  let N := heightMultiplierBound gap
  let Cx := gap.xIdentity.constant
  let Cz := gap.zIdentity.constant
  let before := max |x| |z|
  let after := max |u| |v|
  have hCx : 0 < Cx := (of_decide_eq_true hx).2.2.1
  have hCz : 0 < Cz := (of_decide_eq_true hz).2.2.1
  have hx' : heightForm ax x z * u + heightForm bx x z * v = (Cx : ℤ) * x ^ 7 := by
    simpa [ax, bx, u, v, Cx] using heightDuplicationIdentity_eval W gap.xIdentity 7 hx x z
  have hz' : heightForm az x z * u + heightForm bz x z * v = (Cz : ℤ) * z ^ 7 := by
    simpa [az, bz, u, v, Cz] using heightDuplicationIdentity_eval W gap.zIdentity 0 hz x z
  have hcoordinates : x ≠ 0 ∨ z ≠ 0 := by
    by_contra! h
    have hgcd := Int.isCoprime_iff_gcd_eq_one.mp hc
    simp [h.1, h.2] at hgcd
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, mul_zero, mul_zero, zero_add] at hx'
    rw [h.1, h.2, mul_zero, mul_zero, zero_add] at hz'
    rcases hcoordinates with hx₀ | hz₀
    · exact mul_ne_zero (by exact_mod_cast hCx.ne') (pow_ne_zero _ hx₀) hx'.symm
    · exact mul_ne_zero (by exact_mod_cast hCz.ne') (pow_ne_zero _ hz₀) hz'.symm
  have hd : 0 < u.gcd v := huv.elim (Int.gcd_pos_of_ne_zero_left _) (Int.gcd_pos_of_ne_zero_right _)
  have hD : u.gcd v ≤ Cx * Cz := by
    apply Nat.le_of_dvd (Nat.mul_pos hCx hCz)
    exact_mod_cast cancellation_dvd_of_identities hc hx' hz'
  have htuple : H * (u.gcd v : ℝ) = (after : ℝ) := by
    simpa [H, after] using heightTuple_mul_gcd u v hd
  have hbefore : 0 < before := hcoordinates.elim
    (fun h ↦ (abs_pos.mpr h).trans_le (le_max_left ..))
    (fun h ↦ (abs_pos.mpr h).trans_le (le_max_right ..))
  have hafter : 0 ≤ after := (abs_nonneg u).trans (le_max_left ..)
  have hxN : heightFormNorm ax + heightFormNorm bx ≤ N :=
    (le_max_left ..).trans (le_max_right ..)
  have hzN : heightFormNorm az + heightFormNorm bz ≤ N :=
    (le_max_right ..).trans (le_max_right ..)
  have hxl : |x| ^ 7 ≤ (N : ℤ) * before ^ 3 * after :=
    (power_seven_le_of_identity bx hCx hx').trans (by gcongr)
  have hzl : |z| ^ 7 ≤ (N : ℤ) * before ^ 3 * after :=
    (power_seven_le_of_identity bz hCz hz').trans (by gcongr)
  have hl : before ^ 4 ≤ (N : ℤ) * after := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hbefore 3)).mp
    rw [← pow_add, mul_right_comm (N : ℤ)]
    rcases le_total |x| |z| with hle | hle
    · simpa only [before, max_eq_right hle] using hzl
    · simpa only [before, max_eq_left hle] using hxl
  have hu : |u| ≤ (heightDuplicationUpper W : ℤ) * before ^ 4 :=
    abs_heightForm_le_of_bound _ _ _ _ ((le_max_left ..).trans (le_max_right ..))
  have hv : |v| ≤ (heightDuplicationUpper W : ℤ) * before ^ 4 :=
    abs_heightForm_le_of_bound _ _ _ _ ((le_max_right ..).trans (le_max_right ..))
  have hup : after ≤ (heightDuplicationUpper W : ℤ) * before ^ 4 := max_le hu hv
  have hH : 0 ≤ H := (Height.mulHeight_pos _).le
  change H ≤ heightDuplicationUpper W * max |(x : ℝ)| |(z : ℝ)| ^ 4 ∧
    max |(x : ℝ)| |(z : ℝ)| ^ 4 ≤ ((N * Cx * Cz : ℕ) : ℝ) * H
  have hb : (before : ℝ) = max |(x : ℝ)| |(z : ℝ)| := by simp [before]
  rw [← hb]
  constructor
  · calc
      H ≤ H * (u.gcd v : ℝ) := le_mul_of_one_le_right hH (by exact_mod_cast hd)
      _ = (after : ℝ) := htuple
      _ ≤ _ := by exact_mod_cast hup
  · calc
      (before : ℝ) ^ 4 ≤ (N : ℝ) * (after : ℝ) := by exact_mod_cast hl
      _ = (N : ℝ) * (u.gcd v : ℝ) * H := by rw [← htuple]; ring
      _ ≤ _ := by
        have hD' : (u.gcd v : ℝ) ≤ (Cx : ℝ) * (Cz : ℝ) := by exact_mod_cast hD
        push_cast
        rw [mul_assoc (N : ℝ) (Cx : ℝ) (Cz : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg N)) hH

end VerifiedLmfdb
