/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Certificate.Witnesses
import Lean

/-! Check the public witness import and the source of each witness data type. -/

open Lean Elab Command

-- A direct witness import supplies these instances without proof companions or compatibility shims.
#synth DecidableEq VerifiedLmfdb.EllipticWitness
#synth Repr VerifiedLmfdb.EllipticWitness
#synth DecidableEq VerifiedLmfdb.EllipticCurve.TateWitness
#synth Repr VerifiedLmfdb.EllipticCurve.CentralResult
#synth DecidableEq VerifiedLmfdb.NumericalRanks.Artifact
#synth Repr VerifiedLmfdb.Artifacts.Request

private def isStructureCommand (cmd : Syntax) : Bool :=
  cmd.isOfKind ``Parser.Command.declaration &&
    cmd[1].isOfKind ``Parser.Command.«structure» &&
    cmd[1][0].isOfKind ``Parser.Command.structureTk

private def isInductiveCommand (cmd : Syntax) : Bool :=
  cmd.isOfKind ``Parser.Command.declaration &&
    cmd[1].isOfKind ``Parser.Command.«inductive»

private def isWitnessDataCommand (cmd : Syntax) : Bool :=
  isStructureCommand cmd || isInductiveCommand cmd

private def hasDoc (modifiers : Syntax) : Bool :=
  modifiers[0][0].isOfKind ``Parser.Command.docComment

private partial def forbiddenFieldTerm (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Term.«match» || stx.isOfKind ``Parser.Term.byTactic ||
      stx.isOfKind ``Parser.Term.binderTactic || stx[0].getAtomVal == "if" then
    some stx
  else
    stx.getArgs.findSome? forbiddenFieldTerm

-- Parse examples to exercise the same declaration classifier used by the directory scan.
run_cmd do
  let source := r#"/-- Accepted alternatives. -/
inductive Alternative where
  /-- A submitted natural number. -/
  | value (n : Nat)
theorem rejectedProof : True := by trivial
def rejectedHelper : Nat := 1
"#
  let tree ← Parser.testParseModule (← getEnv) "<witness-layout-regression>" source
  let declarations := tree[1].getArgs.filter (·.isOfKind ``Parser.Command.declaration)
  unless declarations.map isWitnessDataCommand == #[true, false, false] do
    throwError "witness layout must accept data-only inductives and reject proof and helper bodies"

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let root := `VerifiedLmfdb.Certificate.Witnesses
  for mod in modules do
    if (`VerifiedLmfdb.Verification).isPrefixOf mod || (`VerifiedLmfdb.Tactic).isPrefixOf mod then
      throwError "ordinary witness structures imported a checker or command module: {mod}"
  -- The fields use the realization, reduction invariants and series formula themselves.
  -- Their proof companions used to enter through public imports of the checked records.
  for companion in [`VerifiedLmfdb.EllipticCurve.Modularity.Realization,
      `VerifiedLmfdb.EllipticCurve.Modularity.ArithmeticRealization,
      `VerifiedLmfdb.EllipticCurve.Tate.Kodaira, `VerifiedLmfdb.EllipticCurve.Tate.Tamagawa,
      `VerifiedLmfdb.EllipticCurve.CentralFinite, `VerifiedLmfdb.EllipticCurve.CentralTail,
      `VerifiedLmfdb.NumericalRankSeparation] do
    if modules.contains companion then
      throwError "ordinary witness structures imported proof companion {companion}"
  for optIn in [`VerifiedLmfdb.Assumptions.ellipticModularity,
      `VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank] do
    if env.contains optIn then throwError "ordinary witnesses imported the axiom {optIn}"
  for name in [``VerifiedLmfdb.EllipticWitness.mk, ``VerifiedLmfdb.EllipticCertificate.mk,
      ``VerifiedLmfdb.IntegralCurveProofs.mk] do
    for axiomName in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in ordinary aggregate {name}: {axiomName}"
  -- Re-exporting the legacy declarations would leave their source in the old modules.
  for decl in [``VerifiedLmfdb.EllipticWitness, ``VerifiedLmfdb.EquationDiscriminantWitness,
      ``VerifiedLmfdb.EllipticCertificate, ``VerifiedLmfdb.ArithmeticFacts,
      ``VerifiedLmfdb.TypeIVTamagawaResidue,
      ``VerifiedLmfdb.AnalyticFacts, ``VerifiedLmfdb.EllipticCurve.AlgebraicRankBounds] do
    let some idx := env.getModuleIdxFor? decl | throwError "missing witness {decl}"
    let mod := modules[idx.toNat]!
    unless root.isPrefixOf mod do
      throwError "{decl} is defined in {mod}; its witness type belongs in {root}"
  -- Downstream readers can find each family in its mathematical subject module.
  for (decl, subject) in [(``VerifiedLmfdb.LocalTamagawaFact, `FinitePrimes),
      (``VerifiedLmfdb.NonmaxPrimeSupportFact, `FinitePrimes),
      (``VerifiedLmfdb.FiniteGaloisImageFact, `FinitePrimes),
      (``VerifiedLmfdb.SemistableSerreRecipeFact, `FinitePrimes),
      (``VerifiedLmfdb.ModPrimeImageFact, `FinitePrimes),
      (``VerifiedLmfdb.ModPrimeImageCoverage, `FinitePrimes),
      (``VerifiedLmfdb.ModPrimeImageListFact, `FinitePrimes),
      (``VerifiedLmfdb.AdelicImageFact, `FinitePrimes),
      (``VerifiedLmfdb.PadicImageLabelFact, `FinitePrimes),
      (``VerifiedLmfdb.PadicImageListFact, `FinitePrimes),
      (``VerifiedLmfdb.ModulusImageLabelFact, `FinitePrimes),
      (``VerifiedLmfdb.ModulusImageListFact, `FinitePrimes),
      (``VerifiedLmfdb.AdelicGenusFact, `FinitePrimes),
      (``VerifiedLmfdb.AdelicImageCertificate, `FinitePrimes),
      (``VerifiedLmfdb.ConditionalAnalyticRank, `Analytic),
      (``VerifiedLmfdb.TorsionWitness, `Algebraic),
      (``VerifiedLmfdb.PeriodGeometryFacts, `Algebraic),
      (``VerifiedLmfdb.FaltingsRatioFact, `Algebraic),
      (``VerifiedLmfdb.FaltingsIndexFact, `Algebraic),
      (``VerifiedLmfdb.IntrinsicTorsionFact, `Algebraic),
      (``VerifiedLmfdb.EquationDiscriminantWitness, `Invariants)] do
    let some idx := env.getModuleIdxFor? decl | throwError "missing witness {decl}"
    unless modules[idx.toNat]! == (root ++ subject) do
      throwError "{decl} belongs in {root ++ subject}"
  let dir : System.FilePath := "VerifiedLmfdb/Certificate/Witnesses"
  let files ← dir.walkDir
  for path in files.push "VerifiedLmfdb/Numerics/InputData.lean"
      |>.push "VerifiedLmfdb/Certificate/Facts.lean"
      |>.push "VerifiedLmfdb/Certificate/Witnesses.lean" do
    if path.extension != some "lean" then continue
    let mod := (path.withExtension "").components.foldl Name.str Name.anonymous
    let optIn := mod == (root ++ `Assumptions)
    if !optIn && !modules.contains mod then
      throwError "the witness umbrella must import {mod}"
    let source ← IO.FS.readFile path
    let tree ← Parser.testParseModule env path.toString source
    let mut dataTypes := 0
    for cmd in tree[1].getArgs do
      if isStructureCommand cmd then
        let declaration := cmd[1]
        let name := declaration[1][0].getId
        unless hasDoc cmd[0] do
          throwError "{path}: missing documentation for {name}"
        -- The optional structure body contains its opener, constructor and field group.
        let fields := declaration[4][2][0].getArgs
        for field in fields do
          unless hasDoc field[0] do
            let line := source.toFileMap.toPosition (field.getPos?.getD 0)
            throwError "{path}:{line.line}: missing documentation for a field of {name}"
          if let some term := forbiddenFieldTerm field then
            let line := source.toFileMap.toPosition (term.getPos?.getD 0)
            throwError "{path}:{line.line}: move the computation or proof body to a companion"
        dataTypes := dataTypes + 1
      else if isInductiveCommand cmd then
        let declaration := cmd[1]
        let name := declaration[1][0].getId
        unless hasDoc cmd[0] do
          throwError "{path}: missing documentation for {name}"
        if declaration[5].getNumArgs != 0 || declaration[7].getNumArgs != 0 then
          throwError "{path}: move the computation or proof body of {name} to a companion"
        if let some term := forbiddenFieldTerm declaration[2] then
          let line := source.toFileMap.toPosition (term.getPos?.getD 0)
          throwError "{path}:{line.line}: move the computation or proof body to a companion"
        for ctor in declaration[4].getArgs do
          unless ctor[0][0].isOfKind ``Parser.Command.docComment do
            let line := source.toFileMap.toPosition (ctor.getPos?.getD 0)
            throwError "{path}:{line.line}: missing documentation for a constructor of {name}"
          if let some term := forbiddenFieldTerm ctor then
            let line := source.toFileMap.toPosition (term.getPos?.getD 0)
            throwError "{path}:{line.line}: move the computation or proof body to a companion"
        dataTypes := dataTypes + 1
      else if !([``Parser.Command.moduleDoc, ``Parser.Command.«namespace»,
          ``Parser.Command.«section», ``Parser.Command.«end», ``Parser.Command.«open»,
          ``Parser.Command.«variable», ``Parser.Command.«universe», ``Parser.Command.eoi]
          : List Name).contains cmd.getKind then
        let line := source.toFileMap.toPosition (cmd.getPos?.getD 0)
        throwError "{path}:{line.line}: expected a structure or data-only inductive"
    if dataTypes == 0 then throwError "{path} declares no witness data types"
