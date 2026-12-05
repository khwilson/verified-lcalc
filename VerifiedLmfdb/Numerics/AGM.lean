/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.RealIntervalCore
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt

/-! Dyadic enclosures for the arithmetic-geometric mean of two square roots. -/

@[expose] public section

namespace VerifiedLmfdb.Numerics

open scoped NNReal

open Inclusion
open IntervalDyadicReal
open IntervalDyadicReal.Dyadic

/-- Outward dyadic rounding of a rational interval. -/
def roundRationalInterval (bits : ℕ) (i : RealInterval) : Interval Dyadic :=
  ⟨(i.1.toDyadic bits : Dyadic), (-(-i.2).toDyadic bits : Dyadic)⟩

private theorem rounded_mem (bits : ℕ) {i : RealInterval} {x : ℝ} (hx : i.Contains x) :
    x ∈ roundRationalInterval bits i := by
  rw [roundRationalInterval, mem_mk_coe]
  unfold Dyadic.toReal
  have hl := Rat.toRat_toDyadic_le (x := i.1) (prec := bits)
  have hu := Rat.toRat_toDyadic_le (x := -i.2) (prec := bits)
  constructor
  · exact (by exact_mod_cast hl : (((i.1.toDyadic bits).toRat : ℚ) : ℝ) ≤ i.1).trans hx.1
  · have : (i.2 : ℝ) ≤ (((-(-i.2).toDyadic bits).toRat : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using neg_le_neg hu : i.2 ≤ (-(-i.2).toDyadic bits).toRat)
    exact hx.2.trans this

/-- The exact dyadic value of one half. -/
def dyadicHalf : Dyadic := Dyadic.ofIntWithPrec 1 1

private theorem half_mem : (1 / 2 : ℝ) ∈ Interval.singleton dyadicHalf := by
  change (1 / 2 : ℝ) ∈ (⟨dyadicHalf, dyadicHalf⟩ : Interval Dyadic)
  rw [mem_mk_coe]
  norm_num [dyadicHalf, Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]

/-- Propagate two enclosures through a finite number of AGM steps. -/
def agmIntervalIterates (bits : ℕ) (a b : Interval Dyadic) :
    ℕ → Interval Dyadic × Interval Dyadic
  | 0 => (a, b)
  | n + 1 =>
    let (g, m) := agmIntervalIterates bits a b n
    (sqrt (g.mul m) bits, roundOut ((g.add m).mul (Interval.singleton dyadicHalf)) bits)

private theorem iterate_sound (bits n : ℕ) {a b : Interval Dyadic} {x y : ℝ≥0}
    (hx : (x : ℝ) ∈ a) (hy : (y : ℝ) ∈ b) :
    (↑(NNReal.agmSequences x y n).1 : ℝ) ∈ (agmIntervalIterates bits a b (n + 1)).1 ∧
      (↑(NNReal.agmSequences x y n).2 : ℝ) ∈ (agmIntervalIterates bits a b (n + 1)).2 := by
  have step {g m : Interval Dyadic} {z w : ℝ≥0}
      (hz : (z : ℝ) ∈ g) (hw : (w : ℝ) ∈ m) :
      (↑(NNReal.sqrt (z * w)) : ℝ) ∈ sqrt (g.mul m) bits ∧
        (↑((z + w) / 2) : ℝ) ∈
          roundOut ((g.add m).mul (Interval.singleton dyadicHalf)) bits := by
    constructor
    · simpa using sqrt_mem bits (mul_mem hz hw)
    · have h := roundOut_mem (mul_mem (add_mem hz hw) half_mem) bits
      simpa [div_eq_mul_inv] using h
  induction n with
  | zero => simpa only [NNReal.agmSequences_zero, agmIntervalIterates] using step hx hy
  | succ n ih =>
    simpa only [NNReal.agmSequences_succ', agmIntervalIterates, Prod.eta] using
      step ih.1 ih.2

/-- Read the AGM lower and upper endpoints from the two interval iterates. -/
def agmIntervalEndpoints (a b : Interval Dyadic) (steps : ℕ) (bits : ℕ) :
    WithBot Dyadic × WithTop Dyadic :=
  match steps with
  | 0 => (min a.lb b.lb, max a.ub b.ub)
  | n + 1 =>
    let (g, m) := agmIntervalIterates bits a b (n + 1)
    (g.lb, m.ub)

/-- Enclose the AGM after the given number of steps, using the extrema at step zero. -/
def sqrtAgmBounds (bits steps : ℕ) (a b : RealInterval) : Option RealInterval :=
  match agmIntervalEndpoints
      (sqrt (roundRationalInterval bits a) bits) (sqrt (roundRationalInterval bits b) bits)
      steps bits with
  | (some lo, some hi) => some (lo.toRat, hi.toRat)
  | _ => none

private theorem lower_le {a : Interval Dyadic} {x : ℝ} {lo : Dyadic}
    (hx : x ∈ a) (hl : a.lb = lo) : lo.toReal ≤ x := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  exact hx.1 lo hl

private theorem le_upper {a : Interval Dyadic} {x : ℝ} {hi : Dyadic}
    (hx : x ∈ a) (hh : a.ub = hi) : x ≤ hi.toReal := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  exact hx.2 hi hh

/-- Enclose the real square root by finite dyadic endpoints when both are available. -/
def rationalSqrtBounds (bits : ℕ) (i : RealInterval) : Option RealInterval :=
  let j := sqrt (roundRationalInterval bits i) bits
  match j.lb, j.ub with
  | some lo, some hi => some (lo.toRat, hi.toRat)
  | _, _ => none

/-- The dyadic square-root bounds contain the square root of every enclosed real. -/
theorem rationalSqrtBounds_sound (bits : ℕ) {i result : RealInterval} {x : ℝ}
    (hx : i.Contains x) (h : rationalSqrtBounds bits i = some result) :
    result.Contains (Real.sqrt x) := by
  have hs := sqrt_mem bits (rounded_mem bits hx)
  unfold rationalSqrtBounds at h
  generalize hj : sqrt (roundRationalInterval bits i) bits = j at h hs
  rcases j with ⟨_ | lo, _ | hi⟩ <;> simp at h
  subst result
  exact ⟨lower_le hs rfl, le_upper hs rfl⟩

private theorem lower_le_of_le {a : Interval Dyadic} {x : ℝ} {lo : Dyadic}
    (hx : x ∈ a) (hl : (lo : WithBot Dyadic) ≤ a.lb) : lo.toReal ≤ x := by
  rcases a with ⟨_ | l, u⟩
  · change (↑lo : WithBot Dyadic) ≤ ⊥ at hl
    simp at hl
  · change (↑lo : WithBot Dyadic) ≤ ↑l at hl
    exact (Dyadic.toReal_le_toReal.mpr (WithBot.coe_le_coe.mp hl)).trans (lower_le hx rfl)

private theorem le_upper_of_le {a : Interval Dyadic} {x : ℝ} {hi : Dyadic}
    (hx : x ∈ a) (hh : a.ub ≤ (hi : WithTop Dyadic)) : x ≤ hi.toReal := by
  rcases a with ⟨l, _ | u⟩
  · change (⊤ : WithTop Dyadic) ≤ ↑hi at hh
    simp at hh
  · change (↑u : WithTop Dyadic) ≤ ↑hi at hh
    exact (le_upper hx rfl).trans (Dyadic.toReal_le_toReal.mpr (WithTop.coe_le_coe.mp hh))

/-- Every returned finite interval contains the AGM of the exact nonnegative square roots. -/
theorem sqrtAgmBounds_sound (bits steps : ℕ) {a b i : RealInterval} {u v : ℝ}
    (hu : a.Contains u) (hv : b.Contains v) (h : sqrtAgmBounds bits steps a b = some i) :
    i.Contains (NNReal.agm (√u).toNNReal (√v).toNNReal : ℝ) := by
  let x := (√u).toNNReal
  let y := (√v).toNNReal
  let g := sqrt (roundRationalInterval bits a) bits
  let m := sqrt (roundRationalInterval bits b) bits
  have hx : (x : ℝ) ∈ g := by simpa [x, g] using sqrt_mem bits (rounded_mem bits hu)
  have hy : (y : ℝ) ∈ m := by simpa [y, m] using sqrt_mem bits (rounded_mem bits hv)
  change i.Contains (NNReal.agm x y : ℝ)
  change (match agmIntervalEndpoints g m steps bits with
    | (some lo, some hi) => some (lo.toRat, hi.toRat)
    | _ => none) = some i at h
  cases hb : agmIntervalEndpoints g m steps bits with
  | mk lb ub =>
    cases lb with
    | bot => simp [hb] at h
    | coe lo =>
      cases ub with
      | top => simp [hb] at h
      | coe hi =>
        simp only [hb, Option.some.injEq] at h
        subst i
        change lo.toReal ≤ (NNReal.agm x y : ℝ) ∧ (NNReal.agm x y : ℝ) ≤ hi.toReal
        cases steps with
        | zero =>
          have hl : min g.lb m.lb = ↑lo := congrArg Prod.fst hb
          have hh : max g.ub m.ub = ↑hi := congrArg Prod.snd hb
          have low : lo.toReal ≤ min (x : ℝ) (y : ℝ) := le_min
            (lower_le_of_le hx (hl.symm ▸ min_le_left _ _))
            (lower_le_of_le hy (hl.symm ▸ min_le_right _ _))
          have high : max (x : ℝ) (y : ℝ) ≤ hi.toReal := max_le
            (le_upper_of_le hx (hh.symm ▸ le_max_left _ _))
            (le_upper_of_le hy (hh.symm ▸ le_max_right _ _))
          have hlow : (min (x : ℝ) (y : ℝ)) ≤ (NNReal.agm x y : ℝ) := by
            exact_mod_cast (NNReal.min_le_agm (x := x) (y := y))
          have hhigh : (NNReal.agm x y : ℝ) ≤ max (x : ℝ) (y : ℝ) := by
            exact_mod_cast (NNReal.agm_le_max (x := x) (y := y))
          exact ⟨low.trans hlow, hhigh.trans high⟩
        | succ n =>
          obtain ⟨hg, hm⟩ := iterate_sound bits n hx hy
          have hlow : ((NNReal.agmSequences x y n).1 : ℝ) ≤ (NNReal.agm x y : ℝ) := by
            exact_mod_cast (NNReal.agmSequences_fst_le_agm (x := x) (y := y) n)
          have hhigh : (NNReal.agm x y : ℝ) ≤ (NNReal.agmSequences x y n).2 := by
            exact_mod_cast (NNReal.agm_le_agmSequences_snd (x := x) (y := y) n)
          exact ⟨(lower_le hg (congrArg Prod.fst hb)).trans hlow,
            hhigh.trans (le_upper hm (congrArg Prod.snd hb))⟩

end VerifiedLmfdb.Numerics
