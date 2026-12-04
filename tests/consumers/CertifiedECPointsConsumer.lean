/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import CertifiedCurves.Direct
import VerifiedLmfdbTests.Fixtures.RationalIndependence

/-! # Reuse compiled point and numerical facts -/

open VerifiedLmfdb

theorem imported_infinite_order : ¬ IsOfFinAddOrder DirectPoints.infiniteOrder.point0.point :=
  DirectPoints.infiniteOrder.point0.infinite_order

theorem imported_algebraic_rank_lower_bound :
    1 ≤ Module.finrank ℤ (DirectPoints.curve.baseChange ℚ).toAffine.Point :=
  DirectPoints.algebraic_rank_lower_bound

open Lean Elab Command in
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``imported_infinite_order, ``imported_algebraic_rank_lower_bound] do
    for axiomName in ← liftTermElabM <| Lean.collectAxioms name do
      unless standard.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"

example : DirectPoints.certificate.independentPoints.isSome = true := rfl
example : (DirectPoints.certificate.rank.bind RankFact.lowerBound) = some 1 := rfl

private def importedIndexedInfinite :=
  (DirectPoints.certificate.infiniteOrderPoints.getD []).get ⟨0, by decide +kernel⟩

private def integralFamily :=
  (DirectPoints.certificate.integralPoints.bind IntegralPointsFact.points).getD ⟨0, Fin.elim0⟩

example : ¬ IsOfFinAddOrder (integralFamily.2 importedIndexedInfinite.val).val :=
  importedIndexedInfinite.property

example : (integralFamily.2 ⟨0, by decide +kernel⟩).val ≠ 0 := by decide +kernel

example : (integralFamily.2 ⟨0, by decide +kernel⟩).val ∈ DirectPoints.curve.integralPoints :=
  (integralFamily.2 ⟨0, by decide +kernel⟩).property

private def importedIndexedFamily :=
  DirectPoints.certificate.independentPoints.get (by decide +kernel)

example : LinearIndependent ℤ importedIndexedFamily.points := importedIndexedFamily.independent

example : (DirectNumerics.certificate.centralNumerics.get (by decide +kernel)).enclosure.isNone =
    true := rfl
example : DirectNumerics.certificate.analyticRank.isNone = true := rfl

open VerifiedLmfdbTests.RationalIndependence in
example : (Rank189.certificate.integralPoints.bind IntegralPointsFact.points) = none := rfl

open VerifiedLmfdbTests.RationalIndependence in
example : Rank189.certificate.independentPoints = none := rfl

open VerifiedLmfdbTests.RationalIndependence in
example : (Rank189.certificate.rank.bind RankFact.lowerBound) = some 1 := rfl

open VerifiedLmfdbTests.RationalIndependence in
example : (Rank189Lean.certificate.rank.bind RankFact.lowerBound) = some 1 := rfl

section RationalGenerator

open VerifiedLmfdbTests.RationalIndependence

example : Rank189Lean.certificate.generatorCount = some 1 := rfl

private def rationalFamily :=
  Rank189.certificate.independentGeneratorPoints.get (by decide +kernel)

example : rationalFamily.rank = 1 := rfl
example : (rationalFamily.indices ⟨0, by decide +kernel⟩).val = 0 := rfl

example : (Rank189.certificate.mwGenerators.bind MordellWeilGeneratorsFact.free).map
    (fun family => List.ofFn family.family.2) =
      some [Rank189.generators.point ⟨0, by decide +kernel⟩] :=
  rfl
example : LinearIndependent ℤ rationalFamily.points := rationalFamily.independent
example : rationalFamily.points ⟨0, by decide +kernel⟩ =
    Rank189.generators.point ⟨0, by decide +kernel⟩ := rfl

example : 1 ≤ Module.finrank ℤ (Rank189.curve.baseChange ℚ).toAffine.Point :=
  Rank189.algebraic_rank_lower_bound

example : Rank189.certificate.rank.bind RankFact.exactRank = none := rfl

open Lean Elab Command in
run_cmd do
  for name in [``Rank189.certificate, ``Rank189Lean.certificate,
      ``Rank189.algebraic.points_independent, ``Rank189.algebraic_rank_lower_bound] do
    for assumption in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumption do
        throwError "Unexpected rational independence axiom {assumption} in {name}"

end RationalGenerator
