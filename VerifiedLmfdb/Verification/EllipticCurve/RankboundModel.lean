/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Model normalization for rankbound's rational 2-isogeny witnesses

Section 5 of the rankbound witness specification at revision
`ea50b0b5eef5c3be0e5b820439f96c1daaa1c09f` shifts the cubic
`x³ + b₂ x² + 8 b₄ x + 16 b₆` by a supplied root `e`.
This module checks the resulting integral coefficients and proves the change of variables
over ℚ using Mathlib's existing Weierstrass model.
-/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open WeierstrassCurve

/-- Complete the square and shift the resulting integral cubic by `e`. Its constant
coefficient is zero exactly when `e` is a root of the cubic. -/
def rankboundDescentModel (W : WeierstrassCurve ℤ) (e : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, W.b₂ + 3 * e, 0, 8 * W.b₄ + 2 * W.b₂ * e + 3 * e ^ 2,
    e ^ 3 + W.b₂ * e ^ 2 + 8 * W.b₄ * e + 16 * W.b₆⟩

/-- The variable change from the shifted model back to the coordinates of `W`. -/
def rankboundDescentChange (W : WeierstrassCurve ℤ) (e : ℤ) : VariableChange ℚ :=
  ⟨⟨1 / 2, 2, by norm_num, by norm_num⟩, (e : ℚ) / 4, -(W.a₁ : ℚ) / 2,
    -((W.a₃ : ℚ) + (e : ℚ) / 4 * (W.a₁ : ℚ)) / 2⟩

/-- The shifted integral model represents the same rational Weierstrass curve by the
specified admissible change. -/
theorem rankboundDescentChange_eq (W : WeierstrassCurve ℤ) (e : ℤ) :
    rankboundDescentChange W e • W.baseChange ℚ = (rankboundDescentModel W e).baseChange ℚ := by
  ext <;>
    norm_num [rankboundDescentChange, variableChange_def, rankboundDescentModel, baseChange,
      WeierstrassCurve.map, b₂, b₄, b₆] <;> ring

/-- Check a rankbound descent entry `(e, a, b)` by exact integer arithmetic. -/
def checkRankboundDescentModel (W : WeierstrassCurve ℤ) (e a b : ℤ) : Bool :=
  let model := rankboundDescentModel W e
  model.a₂ == a && model.a₄ == b && model.a₆ == 0

/-- Accepted entries give a rational change of variables to the submitted model
`y² = x(x² + a*x + b)`. -/
theorem checkRankboundDescentModel_correct (W : WeierstrassCurve ℤ) (e a b : ℤ)
    (h : checkRankboundDescentModel W e a b = true) :
    rankboundDescentChange W e • W.baseChange ℚ =
      (⟨0, a, 0, b, 0⟩ : WeierstrassCurve ℤ).baseChange ℚ := by
  simp only [checkRankboundDescentModel, Bool.and_eq_true, beq_iff_eq] at h
  rw [rankboundDescentChange_eq]
  congr 1
  exact WeierstrassCurve.ext rfl h.1.1 rfl h.1.2 h.2

end VerifiedLmfdb.EllipticCurve
