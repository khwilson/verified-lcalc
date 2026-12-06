/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Modularity.Realization
public import TauCeti.NumberTheory.LSeries.Continuation
import Mathlib.Analysis.Complex.HalfPlane

/-! # An explicit modular realization continues the arithmetic L-series -/

public section

namespace VerifiedLmfdb.Modularity

/-- The entire modular form L-function continues the Euler-product coefficient series on `ℂ`. -/
theorem ModularRealization.formL_isContinuationOn {curve : WeierstrassCurve ℤ}
    (m : ModularRealization curve) :
    LSeries.IsContinuationOn ((↑) ∘ (curve.baseChange ℚ).LFunction) m.formL Set.univ := by
  let a : ℕ → ℂ := (↑) ∘ (curve.baseChange ℚ).LFunction
  change LSeries.IsContinuationOn a m.formL Set.univ
  have hsum (s : ℂ) (hs : 2 < s.re) : LSeriesSummable a s := by
    have hs0 : s ≠ 0 := fun hz => by norm_num [hz] at hs
    have h := m.formL_hasSum s hs
    change HasSum (fun n => a n / (n : ℂ) ^ s) (m.formL s) at h
    rw [← funext (LSeries.term_of_ne_zero' hs0 a)] at h
    exact h.summable
  have hab : LSeries.abscissaOfAbsConv a ≤ ((2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy =>
      hsum (y : ℂ) (by simpa using hy))
  have h3 : LSeries.abscissaOfAbsConv a < (3 : ℂ).re := hab.trans_lt (by norm_num)
  have hseries := LSeries.isContinuationOn_LSeries (h3.trans (EReal.coe_lt_top _))
  have hhol := Complex.analyticOnNhd_univ_iff_differentiable.mpr m.formL_differentiable
  have hagree : m.formL =ᶠ[nhds (3 : ℂ)] LSeries a := by
    apply Filter.eventuallyEq_of_mem ((Complex.isOpen_re_gt_EReal ((2 : ℝ) : EReal)).mem_nhds
      (by norm_num : (3 : ℂ) ∈ {s : ℂ | ((2 : ℝ) : EReal) < s.re}))
    intro s hs
    exact (m.formL_eq_curveLSeries s (by exact_mod_cast hs)).symm
  refine ⟨isOpen_univ, isPreconnected_univ, hhol, ⟨3, Set.mem_univ _, h3⟩, ?_⟩
  exact fun _ _ hs => (hhol.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
    hseries.analyticOnNhd hseries.isPreconnected h3 hagree hs

end VerifiedLmfdb.Modularity
