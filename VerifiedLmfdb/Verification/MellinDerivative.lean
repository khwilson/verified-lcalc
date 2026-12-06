/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Certificate.Witnesses.EllipticWitness
public import VerifiedLmfdb.Numerics.DerivativeQuadrature
public import VerifiedLmfdb.Numerics.EllipticCurve.CentralDefinitions
import VerifiedLmfdb.Verification.EllipticCurve.GlobalBounds
import VerifiedLmfdb.Numerics.EllipticCurve.CentralFinite
import VerifiedLmfdb.Verification.Modularity.MellinMoments

/-! # Verified central Mellin derivative enclosures from finite numerical evidence -/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve Numerics Modularity MeasureTheory Set

/-- Express the real derivative by its Fricke factor and real upper moment. -/
theorem mellinDerivative_re_eq {curve : WeierstrassCurve ℤ} (m : ModularRealization curve)
    (order : ℕ) :
    (iteratedDeriv order (mellin m.imaginaryFunction) 1).re =
      (1 + (-1 : ℝ) ^ order * (m.rootNumber : ℝ)) *
        ∫ t : ℝ in Ioi 1, Real.log t ^ order * (m.imaginaryFunction t).re := by
  have hi : IntegrableOn (fun t => Real.log t ^ order • m.imaginaryFunction t) (Ioi 0) := by
    simpa [MellinConvergent] using (m.mellin_moment order).1
  have hre : (∫ t : ℝ in Ioi 1, Real.log t ^ order • m.imaginaryFunction t).re =
      ∫ t : ℝ in Ioi 1, Real.log t ^ order * (m.imaginaryFunction t).re := by
    trans (∫ t : ℝ in Ioi 1, RCLike.re (Real.log t ^ order • m.imaginaryFunction t))
    · exact (integral_re (hi.mono_set (Ioi_subset_Ioi zero_le_one))).symm
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => RCLike.smul_re _ _)
  rw [m.mellin_moment_upper order]
  have factor : (1 + (-1 : ℂ) ^ order * (m.rootNumber : ℂ)) =
      ((1 + (-1 : ℝ) ^ order * (m.rootNumber : ℝ) : ℝ) : ℂ) := by norm_cast
  rw [factor, Complex.re_ofReal_mul, hre]

/-- The outward upper bound on the exponential at the tail cutoff. -/
def mellinTailArgument (al : ℚ) (w : MellinMomentWitness) : ℚ :=
  (rationalExpBounds (-al * w.cutoff) (-al * w.cutoff) w.policy.precisionBits).2

/-- The majorant of the full upper-tail moment before applying the Fricke factor. -/
def mellinTailMajorant (order : ℕ) (al : ℚ) (w : MellinMomentWitness) : ℚ :=
  let q := mellinTailArgument al w
  2 * (w.cutoff : ℚ) ^ order / al * q / (1 - 8 * q)

/-- Add the verified finite quadrature and upper tail for a realizing cusp form. -/
theorem mellinMoment_integral_contains {curve : WeierstrassCurve ℤ}
    (m : ModularRealization curve) (order : ℕ) (coefficients : DirichletCoefficientsFact curve)
    (w : MellinMomentWitness) (N : ℕ) (hn : 0 < N) (hN : m.level = N)
    (hs : 0 < w.stepsPerUnit) (hc : 1 < w.cutoff)
    (al ah : ℚ) (hscale : alphaBounds N w.policy.precisionBits = (al, ah))
    (hab : 0 < al ∧ 2 * (order : ℚ) ≤ al * w.cutoff ∧ 8 * mellinTailArgument al w < 1)
    (ht : mellinTailMajorant order al w ≤ w.tailUpper)
    (finite : RealInterval)
    (hfinit : mellinMomentFiniteBounds order coefficients.values al ah
      w.policy.precisionBits w.stepsPerUnit w.cutoff = some finite) :
    RealInterval.Contains (finite.1 - w.tailUpper, finite.2 + w.tailUpper)
      (∫ t : ℝ in Ioi 1, Real.log t ^ order * (m.imaginaryFunction t).re) := by
  let α : ℝ := 2 * Real.pi / Real.sqrt N
  let a := (curve.baseChange ℚ).LFunction
  let f := fun t : ℝ => (m.imaginaryFunction t).re
  have ha : (al : ℝ) ≤ α ∧ α ≤ (ah : ℝ) := by
    simpa only [α, hscale] using alphaBounds_correct N w.policy.precisionBits hn
  have ha0 : 0 < α := div_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hf (t : ℝ) (hp : 0 < t) :
      HasSum (fun j => (a (j + 1) : ℝ) * Real.exp (-α * t) ^ (j + 1)) (f t) := by
    convert m.imaginaryFunction_re_hasSum t hp using 1
    funext j
    rw [← Real.exp_natCast_mul, hN]
    dsimp only [α]
    congr 1
    push_cast
    ring_nf
  have hb (j : ℕ) : |(a (j + 1) : ℝ)| ≤ ((j + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast LFunction_abs_le_cube (curve.baseChange ℚ) (j + 1)
  have hi : IntegrableOn (fun t => Real.log t ^ order • m.imaginaryFunction t) (Ioi 0) := by
    simpa [MellinConvergent] using (m.mellin_moment order).1
  have hir : IntegrableOn (fun t => Real.log t ^ order * f t) (Ioi 0) := by
    simpa only [RCLike.smul_re, RCLike.re_to_complex] using hi.re
  have hfinite := mellinMomentFiniteBounds_sound order a coefficients.values al ah _ _ _
    finite α f hs ha ha0 coefficients.correct.symm hb hf hir hc.le hfinit
  let Q := mellinTailArgument al w
  have hQ : Real.exp (-α * w.cutoff) ≤ (Q : ℝ) := by
    apply le_trans (b := Real.exp (-(al : ℝ) * w.cutoff))
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg ha.1) (by positivity))
    · exact (rationalExpBounds_correct (-al * w.cutoff) (-al * w.cutoff)
        w.policy.precisionBits (-(al : ℝ) * w.cutoff) (by simp) (by simp)).2
  have hcut : (1 : ℝ) ≤ w.cutoff := by exact_mod_cast hc.le
  have htail := mellin_moment_tail_error order a f α al w.cutoff Q
    (by exact_mod_cast hab.1) ha.1 hcut (by exact_mod_cast hab.2.1) hQ
    (by exact_mod_cast hab.2.2) hf hb
    (hir.mono_set (Ioi_subset_Ioi (zero_le_one.trans hcut)))
  have herror : |∫ t : ℝ in Ioi (w.cutoff : ℝ), Real.log t ^ order * f t| ≤
      (w.tailUpper : ℝ) := by
    apply htail.trans
    have hcast : (mellinTailMajorant order al w : ℝ) ≤ (w.tailUpper : ℝ) :=
      by exact_mod_cast ht
    simpa only [mellinTailMajorant, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hcast
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
    (hir.mono_set (Ioi_subset_Ioi zero_le_one)) hcut
  obtain ⟨hl, hh⟩ := hfinite
  obtain ⟨hlo, hhi⟩ := abs_le.mp herror
  change (((finite.1 - w.tailUpper : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((finite.2 + w.tailUpper : ℚ) : ℝ))
  push_cast
  constructor <;> linarith

/-- Replay the finite Mellin quadrature using a checked prefix, level, and sign. -/
def verifyMellinDerivative {curve : WeierstrassCurve ℤ} (order : ℕ)
    (conductor : ConductorFact curve) (rootNumber : RootNumberFact curve)
    (coefficients : DirichletCoefficientsFact curve) (w : MellinMomentWitness) :
    Except String (MellinMomentFact curve order) := do
  unless rootNumber.w = -1 ∨ rootNumber.w = 1 do throw "Invalid Mellin root number"
  unless 0 < w.policy.precisionBits do throw "Mellin quadrature requires positive precision"
  if hgrid : 0 < conductor.n ∧ 0 < w.stepsPerUnit ∧ 1 < w.cutoff then
    let factor : ℚ := 1 + (-1) ^ order * rootNumber.w
    if hz : factor = 0 then
      return ⟨0, 0, fun m => by
        dsimp only
        rw [mellinDerivative_re_eq, rootNumber.correct m]
        have hzero : (factor : ℝ) = 0 := by exact_mod_cast hz
        have h : (1 + (-1 : ℝ) ^ order * (rootNumber.w : ℝ)) = 0 := by
          simpa [factor] using hzero
        simp [h]⟩
    let scale := alphaBounds conductor.n w.policy.precisionBits
    if htail : (0 < scale.1 ∧ 2 * (order : ℚ) ≤ scale.1 * w.cutoff ∧
        8 * mellinTailArgument scale.1 w < 1) ∧
        mellinTailMajorant order scale.1 w ≤ w.tailUpper then
      match hf : mellinMomentFiniteBounds order coefficients.values scale.1 scale.2
          w.policy.precisionBits w.stepsPerUnit w.cutoff with
      | none => throw "Could not bound the Fourier prefix on the Mellin grid"
      | some finite =>
        let bounds :=
          intervalMul (factor, factor) (finite.1 - w.tailUpper, finite.2 + w.tailUpper)
        return ⟨bounds.1, bounds.2, fun m => by
          dsimp only
          rw [mellinDerivative_re_eq, rootNumber.correct m]
          have hmoment := mellinMoment_integral_contains m.toModularRealization order
            coefficients w conductor.n hgrid.1 (conductor.correct m) hgrid.2.1 hgrid.2.2
            scale.1 scale.2 rfl htail.1 htail.2 finite hf
          have hfactor : RealInterval.Contains (factor, factor)
              (1 + (-1 : ℝ) ^ order * (rootNumber.w : ℝ)) := by
            change (factor : ℝ) ≤ _ ∧ _ ≤ (factor : ℝ)
            simp [factor]
          exact intervalMul_sound _ _ _ _ hfactor hmoment⟩
    else throw "Insufficient Mellin cutoff, precision, or tail bound"
  else throw "Mellin quadrature requires positive level and a nonempty grid beyond one"

end VerifiedLmfdb
