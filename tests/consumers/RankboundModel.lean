/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

import VerifiedLmfdb.Verification.EllipticCurve.RankboundModel
import Lean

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

private theorem icarm4118_model :
    rankboundDescentChange icarm4118 16791716005109662227971490476 • icarm4118.baseChange ℚ =
      (⟨0, 50375148015328986683914471429, 0,
        -1933627277211542379804561931154666453834547621503031240000, 0⟩ :
        WeierstrassCurve ℤ).baseChange ℚ :=
  checkRankboundDescentModel_correct icarm4118 _ _ _ (by decide +kernel)

run_cmd do
  for name in [``n113_model, ``icarm4118_model] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"
