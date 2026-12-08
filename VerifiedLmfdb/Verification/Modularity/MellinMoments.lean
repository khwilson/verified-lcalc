/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Modularity.FirstDerivative
public import VerifiedLmfdb.Numerics.MellinLogMoments

/-!
# Mellin moments and derivatives of the scaled transform

## Scaled central Mellin derivatives of arbitrary natural order

## The second derivative of the scaled central Mellin transform

For a supplied weight-two modular realization, write
`M(s) = mellin m.imaginaryFunction s`, with kernel `f(i t / √N)`.
The second derivative inserts `(log t)²`, which preserves the Fricke sign.

The ordinary `m.formL` is the product of this transform with the normalization
in `ModularRealization.formL_scaled_mellin`. Its second derivative reduces to
`(2π/√N) * M''(1)` when both `M(1)` and `M'(1)` vanish exactly.
-/

public section

namespace VerifiedLmfdb.Modularity

open MeasureTheory Set

/-- A central derivative of the scaled transform is its logarithmic moment. -/
theorem ModularRealization.mellin_moment {e : WeierstrassCurve ℤ}
    (m : ModularRealization e) (order : ℕ) :
    MellinConvergent (fun t => Real.log t ^ order • m.imaginaryFunction t) 1 ∧
      iteratedDeriv order (mellin m.imaginaryFunction) 1 =
        mellin (fun t => Real.log t ^ order • m.imaginaryFunction t) 1 := by
  obtain ⟨ht, hz⟩ := m.imaginaryFunction_decay
  have hi : IntegrableOn m.imaginaryFunction (Ioi 0) := by
    simpa [MellinConvergent] using m.central_mellin_convergent
  exact Numerics.mellin_iteratedDeriv_of_isBigO_rpow order hi.locallyIntegrableOn ht (by norm_num)
    hz (by norm_num)

/-- Split a central Mellin derivative at one, retaining the Fricke factor. -/
theorem ModularRealization.mellin_moment_upper {e : WeierstrassCurve ℤ}
    (m : ModularRealization e) (order : ℕ) :
    iteratedDeriv order (mellin m.imaginaryFunction) 1 =
      (1 + (-1 : ℂ) ^ order * (m.rootNumber : ℂ)) *
        ∫ t : ℝ in Ioi 1, Real.log t ^ order • m.imaginaryFunction t := by
  let g : ℝ → ℂ := fun t => Real.log t ^ order • m.imaginaryFunction t
  let sign : ℂ := (-1 : ℂ) ^ order * (m.rootNumber : ℂ)
  have hfe (t : ℝ) (ht : 0 < t) : g (1 / t) = sign * (t : ℂ) ^ 2 * g t := by
    have h : m.imaginaryFunction (1 / t) =
        (m.rootNumber : ℂ) * (t : ℂ) ^ 2 * m.imaginaryFunction t := by
      simpa only [ModularRealization.imaginaryFunction, Complex.ofReal_div, Complex.ofReal_one]
        using m.frickeImaginaryAxis t ht
    simp only [g, one_div, Real.log_inv, Complex.real_smul, Complex.ofReal_pow,
      Complex.ofReal_neg, one_div] at *
    rw [h, show -(Real.log t : ℂ) = -1 * (Real.log t : ℂ) by ring, mul_pow]
    dsimp only [sign]
    ring
  have hs := Numerics.mellin_one_split g sign (m.mellin_moment order).1 hfe
  rw [(m.mellin_moment order).2]
  simpa [g, sign, mellin, integral_indicator, Measure.restrict_restrict, measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))] using hs

end VerifiedLmfdb.Modularity

end

public section

namespace VerifiedLmfdb.Modularity

open MeasureTheory Set

/-- The second derivative of the scaled transform is its second logarithmic moment. -/
theorem ModularRealization.mellin_second_derivative {e : WeierstrassCurve ℤ}
    (m : ModularRealization e) :
    MellinConvergent (fun t => Real.log t ^ 2 • m.imaginaryFunction t) 1 ∧
      iteratedDeriv 2 (mellin m.imaginaryFunction) 1 =
        mellin (fun t => Real.log t ^ 2 • m.imaginaryFunction t) 1 := by
  exact m.mellin_moment 2

/-- The second moment has the same Fricke sign as the original kernel. -/
theorem ModularRealization.mellin_second_derivative_upper {e : WeierstrassCurve ℤ}
    (m : ModularRealization e) :
    iteratedDeriv 2 (mellin m.imaginaryFunction) 1 =
      (1 + (m.rootNumber : ℂ)) * ∫ t : ℝ in Ioi 1, Real.log t ^ 2 • m.imaginaryFunction t := by
  simpa only [neg_sq, one_pow, one_mul] using m.mellin_moment_upper 2

end VerifiedLmfdb.Modularity

end
