/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Upstream.AdelicImages
import VerifiedLmfdb.Upstream.WeierstrassInstances
import Lean

/-! General adelic infrastructure is independent of certificate records and verification. -/

open VerifiedLmfdb Lean Elab Command

#synth Repr (WeierstrassCurve ℤ)
#synth DecidableEq (WeierstrassCurve ℤ)

example (N : ℕ+) : Function.Surjective (adelicReduction N) :=
  adelicReduction_surjective N

example {H : Subgroup AdelicGL} {N : ℕ+} (h : (adelicReduction N).ker ≤ H) :
    (H.map (adelicReduction N)).index = H.index := adelicReduction_index_eq h

example {H : Subgroup AdelicGL} {N : ℕ+} (h : (adelicReduction N).ker ≤ H) :
    (H.map (adelicReduction N)).comap (adelicReduction N) = H := adelic_comap_map_eq h

example (H : Subgroup AdelicGL) : DiscreteTopology (adelicProjectiveSubgroup H) :=
  inferInstance

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for mod in modules do
    if (`VerifiedLmfdb.Certificate).isPrefixOf mod ||
        (`VerifiedLmfdb.Verification).isPrefixOf mod || (`VerifiedLmfdb.Tactic).isPrefixOf mod then
      throwError "general adelic infrastructure imported project verification/data module {mod}"
  for decl in [``AdelicGL, ``adelicReduction, ``localImageReduction,
      ``adelicReduction_surjective, ``adelicReduction_index_eq,
      ``adelic_comap_map_eq, ``adelicCongruenceSubgroup_eq_comap] do
    let some idx := env.getModuleIdxFor? decl | throwError "missing adelic interface {decl}"
    unless modules[idx.toNat]! == `VerifiedLmfdb.Upstream.AdelicImages do
      throwError "{decl} belongs in the general adelic module"
    for axiomName in ← liftTermElabM (Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected adelic infrastructure axiom {axiomName} in {decl}"
