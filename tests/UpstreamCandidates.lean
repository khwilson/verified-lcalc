/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Upstream.TauCeti.Minimality
import VerifiedLmfdb.Upstream.TauCeti.TwoAdicMinimality
import VerifiedLmfdb.Upstream.TauCeti.PointCount
import VerifiedLmfdb.Upstream.TauCeti.PointCountOdd
import VerifiedLmfdb.Upstream.TauCeti.LocalModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import Lean

/-! # Axiom audit for the extracted upstream candidates -/

open Lean Elab Command

-- All extracted results must remain independent of project assumptions.
run_cmd do
  for name in [``WeierstrassCurve.isMinimal_of_exp_neg_twelve_lt_valuation_Δ,
      ``WeierstrassCurve.isMinimal_of_small_c4,
      ``WeierstrassCurve.isMinimal_of_small_c6,
      ``WeierstrassCurve.integral_c4_two_adic_gap,
      ``WeierstrassCurve.isMinimal_of_two_adic_c4_six,
      ``WeierstrassCurve.squareRootCountOdd_correct,
      ``WeierstrassCurve.pointCountOddFinite_correct,
      ``WeierstrassCurve.pointCountFinite_def,
      ``WeierstrassCurve.one_le_pointCountFinite,
      ``WeierstrassCurve.pointCountFinite_le,
      ``WeierstrassCurve.frobeniusTraceFinite_abs_le_square,
      ``WeierstrassCurve.frobeniusTraceFinite_eq_frobeniusTrace,
      ``WeierstrassCurve.isMinimal_of_unit_discriminant,
      ``WeierstrassCurve.isMinimal_of_unit_invariants,
      ``WeierstrassCurve.reduction_eq_variableChange,
      ``WeierstrassCurve.localPolynomial_of_minimal_input,
      ``WeierstrassCurve.pointCountFinite_eq_pointCount,
      ``WeierstrassCurve.pointCount_map_equiv,
      ``WeierstrassCurve.frobeniusTrace_map_equiv] do
    let axioms ← liftTermElabM <| Lean.collectAxioms name
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in upstream candidate {name}: {axiomName}"
