/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Modularity.FirstDerivative
public import VerifiedLmfdb.Numerics.MellinLogMoments

/-! # Scaled central Mellin derivatives of arbitrary natural order -/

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
