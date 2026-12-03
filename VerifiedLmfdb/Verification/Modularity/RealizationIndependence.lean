/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Modularity.Realization
public import VerifiedLmfdb.Verification.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Independence of the L-function from a supplied modular realization -/

@[expose] public section
namespace VerifiedLmfdb.Modularity

/-- Two genuine realizations of the same curve give the same entire continued
L-function. No semistability or conductor/sign equality is needed. -/
theorem ModularRealization.formL_eq {e : (WeierstrassCurve ℤ)}
    (m n : ModularRealization e) : m.formL = n.formL := by
  have hm : AnalyticOnNhd ℂ m.formL Set.univ :=
    fun z _ => m.formL_differentiable.analyticAt z
  have hn : AnalyticOnNhd ℂ n.formL Set.univ :=
    fun z _ => n.formL_differentiable.analyticAt z
  apply hm.eq_of_eventuallyEq hn (z₀ := (3 : ℂ))
  have hopen : IsOpen {s : ℂ | (2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (3 : ℂ) ∈ {s : ℂ | (2 : ℝ) < s.re})]
    with s hs
  exact (m.formL_eq_curveLSeries s hs).symm.trans (n.formL_eq_curveLSeries s hs)

/-- Analytic rank is independent of which general modular realization was used. -/
theorem ModularRealization.analyticOrder_eq {e : (WeierstrassCurve ℤ)}
    (m n : ModularRealization e) (s : ℂ) :
    analyticOrderAt m.formL s = analyticOrderAt n.formL s := by
  rw [m.formL_eq n]

end VerifiedLmfdb.Modularity
