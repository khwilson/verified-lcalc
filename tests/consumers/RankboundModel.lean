/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.EllipticCurve.RankboundModel
import VerifiedLmfdb.Verification.EllipticCurve.RankboundReal
import Lean

/-! Model normalization and the real local condition for the rankbound fixtures. -/

open Lean WeierstrassCurve VerifiedLmfdb.EllipticCurve

-- The right-hand descent entry of the pinned rankbound n113 fixture.
private def n113 : WeierstrassCurve ℤ := ⟨0, 0, 0, -12769, 0⟩

private theorem n113_model :
    rankboundDescentChange n113 452 • n113.baseChange ℚ =
      (⟨0, 1356, 0, 408608, 0⟩ : WeierstrassCurve ℤ).baseChange ℚ :=
  checkRankboundDescentModel_correct n113 452 1356 408608 (by decide +kernel)

example : checkRankboundDescentModel n113 (-452) (-1356) 408608 = true := by decide +kernel

example : checkRankboundDescentModel n113 452 1356 408609 = false := by decide +kernel

example : checkRankboundDescentModel n113 453 1359 411323 = false := by decide +kernel

-- The equation recorded for ICARM 4118 in the pinned rankbound index.
private def icarm4118 : WeierstrassCurve ℤ :=
  ⟨1, 0, 1, -173719528525019397613189688778644156848077689219115646293,
    655283790102850006567977331426970882151340170628667781827093572298216118282111782608⟩

private def icarm4118A : ℤ := 50375148015328986683914471429
private def icarm4118B : ℤ := -1933627277211542379804561931154666453834547621503031240000

private theorem icarm4118_model :
    rankboundDescentChange icarm4118 16791716005109662227971490476 • icarm4118.baseChange ℚ =
      (⟨0, icarm4118A, 0, icarm4118B, 0⟩ : WeierstrassCurve ℤ).baseChange ℚ :=
  checkRankboundDescentModel_correct icarm4118 _ _ _ (by decide +kernel)

-- The negative square class is excluded at the real place on the dual model.
private theorem icarm4118_real_dual :
    ¬RankboundQuarticSoluble (↑(-2 * icarm4118A : ℤ) : ℝ)
      (↑(icarm4118A ^ 2 - 4 * icarm4118B : ℤ) : ℝ) (↑(-1 : ℤ) : ℝ) := by
  intro h
  have hchecked := (checkRankboundQuarticReal_eq_true (-2 * icarm4118A)
    (icarm4118A ^ 2 - 4 * icarm4118B) (-1) (by decide)).mpr h
  exact (by decide +kernel :
    checkRankboundQuarticReal (-2 * icarm4118A) (icarm4118A ^ 2 - 4 * icarm4118B) (-1) ≠ true)
    hchecked

run_cmd do
  for name in [``n113_model, ``icarm4118_model, ``icarm4118_real_dual] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"
