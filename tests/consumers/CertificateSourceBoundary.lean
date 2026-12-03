/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Certificate.Witnesses
import Lean

/-! Audit the complete Certificate source directory, including opt-in and unimported files.
The D1 exception lists individual specification declarations, never whole modules. -/

open Lean Elab Command

/-- A reviewed specification's source identity and explicit result-type syntax. -/
private structure D1Specification where
  moduleName : Name
  declName : Name
  resultType : String

private def specifications : List D1Specification := [
  ⟨`AdelicImageSpecs, `VerifiedLmfdb.formatPartialAdelicImage, "String"⟩,
  ⟨`AdelicImageSpecs, `VerifiedLmfdb.formatPartialAdelicImageOf, "Option String"⟩,
  ⟨`ImageCatalogue, `VerifiedLmfdb.padicImageReference,
    "String → Option (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))"⟩,
  ⟨`ImageCatalogue, `VerifiedLmfdb.finiteImageReference,
    "String → Option (ℕ × List (ℕ × ℕ × ℕ × ℕ))"⟩,
  ⟨`ResidualImageLabels, `VerifiedLmfdb.galoisMatrixRow, "ℕ × ℕ × ℕ × ℕ"⟩,
  ⟨`ResidualImageLabels, `VerifiedLmfdb.residualImageLabelGenerators,
    "String → Option (ℕ × List (ℕ × ℕ × ℕ × ℕ))"⟩,
  ⟨`ResidualImageLabels, `VerifiedLmfdb.residualImageReferenceGroup,
    "Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))"⟩,
  ⟨`SerreInvariantSpecs, `VerifiedLmfdb.usualSerrePair, "ℕ × ℕ"⟩,
  ⟨`SerreInvariantSpecs, `VerifiedLmfdb.semistableSerrePair, "ℕ × ℕ"⟩,
  ⟨`SerreInvariantSpecs, `VerifiedLmfdb.serreCandidatePrimes, "List ℕ"⟩,
  ⟨`SerreInvariantSpecs, `VerifiedLmfdb.semistableSerreInvariants, "List (ℕ × ℕ × ℕ)"⟩,
  ⟨`PeriodGeometrySpecs, `VerifiedLmfdb.complexPeriodArea, "ℝ"⟩,
  ⟨`PeriodGeometrySpecs, `VerifiedLmfdb.catalogueFaltingsHeight, "ℝ"⟩,
  ⟨`PeriodGeometrySpecs, `VerifiedLmfdb.catalogueStableFaltingsHeight, "ℝ"⟩,
  ⟨`InvariantSpecs, `VerifiedLmfdb.Certification.abcProduct, "ℕ"⟩,
  ⟨`InvariantSpecs, `VerifiedLmfdb.Certification.modifiedSzpiroNumerator, "ℕ"⟩,
  ⟨`Artifacts.Primitives, `VerifiedLmfdb.Artifacts.Subject.center, "Subject → Rat"⟩,
  ⟨`Support.TorsionGrowthField, `VerifiedLmfdb.TorsionGrowthFieldClaim.polynomial, "Polynomial ℚ"⟩,
  ⟨`Numerical.CentralFormula, `VerifiedLmfdb.EllipticCurve.centralFiniteValue, "ℝ"⟩]

private def isSpecification (module name : Name) : Bool :=
  specifications.any fun spec => spec.moduleName == module && spec.declName == name

private partial def syntaxShape (stx : Syntax) : String :=
  if stx.isIdent then s!"ident:{stx.getId}"
  else s!"{stx.getKind}:{stx.getAtomVal}[" ++
    String.intercalate "," (stx.getArgs.toList.map syntaxShape) ++ "]"

private partial def hasKind (stx : Syntax) (kind : Name) : Bool :=
  stx.isOfKind kind || stx.getArgs.any (hasKind · kind)

private partial def hasAtom (stx : Syntax) (atom : String) : Bool :=
  stx.getAtomVal == atom || stx.getArgs.any (hasAtom · atom)

private partial def derivations (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Parser.Command.derivingClass then #[stx[1]]
  else stx.getArgs.flatMap derivations

private def isData (decl : Syntax) : Bool :=
  (decl.isOfKind ``Parser.Command.«structure» &&
    decl[0].isOfKind ``Parser.Command.structureTk) ||
  decl.isOfKind ``Parser.Command.«inductive»

private partial def sortResult (result : Syntax) : Bool :=
  match result with
  | `(term| $_ → $tail) => sortResult tail
  | `(term| ($inner)) => sortResult inner
  | _ =>
    result.isOfKind ``Parser.Term.prop || result.isOfKind ``Parser.Term.type ||
      result.isOfKind ``Parser.Term.sort

private def returnsSort (decl : Syntax) : Bool :=
  sortResult decl[2][1][0][1]

private partial def badDefault (emptyFields : List Name) (stx : Syntax)
    (fieldName : Name := Name.anonymous) : Bool :=
  let fieldName := if stx.isOfKind ``Parser.Command.structSimpleBinder then stx[1].getId
    else fieldName
  if stx.isOfKind ``Parser.Term.binderDefault then
    let value := stx[1]
    let emptyData := match value with
      | `(term| []) => true
      | `(term| {}) => emptyFields.contains fieldName
      | _ => false
    !(emptyData || value.isOfKind `num || (value.isIdent &&
      [`none, `Option.none, `globalPrecision, `globalPrecision.precisionBits].contains value.getId))
  else stx.getArgs.any (fun child => badDefault emptyFields child fieldName)

private def declarationProblem (module namespaceName : Name) (cmd : Syntax) :
    Option String := Id.run do
  let decl := cmd[1]
  let name := namespaceName ++ decl[1][0].getId
  if hasAtom cmd[0] "unsafe" || hasAtom cmd[0] "partial" || hasAtom cmd[0] "meta" then
    return some "unsafe, partial or meta declarations belong outside Certificate"
  if hasKind cmd ``Parser.Term.byTactic || hasKind cmd ``Parser.Term.binderTactic ||
      hasKind cmd ``Parser.Term.whereDecls || hasKind cmd ``Parser.Command.computedFields then
    return some "proof blocks and local helper implementations belong in companions"
  -- These two existing aggregate fields initialize records whose optional evidence is absent.
  let emptyFields := if module == `Witnesses.EllipticCertificate &&
      name == `VerifiedLmfdb.EllipticCertificate then [`lmfdbCatalogue]
    else if module == `Witnesses.FinitePrimes && name == `VerifiedLmfdb.ArithmeticFacts then
      [`modular]
    else []
  if badDefault emptyFields cmd then
    return some "only literal/absent/shared-policy and approved empty data defaults are allowed"
  let derived := derivations decl
  if isData decl then
    unless derived.all (fun item => item.isIdent &&
        [`Repr, `DecidableEq].contains item.getId) do
      return some "only ordinary data derivations are allowed"
    return none
  unless decl.isOfKind ``Parser.Command.definition || decl.isOfKind ``Parser.Command.«abbrev» do
    return some "expected data, a Prop/type definition or an approved specification"
  let spec := isSpecification module name
  unless spec || returnsSort decl do
    return some "term/proof-valued helpers require a companion or an explicit D1 specification"
  if spec && (hasKind decl[3] ``Parser.Term.structInst ||
      hasKind decl[3] ``Parser.Term.anonymousCtor) then
    return some "specifications may not construct records or proof fields"
  unless derived.isEmpty || (module == `Numerical.Payloads &&
      name == `VerifiedLmfdb.EllipticCurve.DerivativePayloadCorrect &&
      derived.size == 1 && derived[0]!.isIdent && derived[0]!.getId == `Decidable) do
    return some "only the existing finite payload predicate derives Decidable"
  return none

private def auditSource (env : Environment) (module : Name) (source : String) :
    CommandElabM (Except String (List (Name × Name))) := do
  let tree ← Parser.testParseModule env module.toString source
  let mut namespaceName := Name.anonymous
  let mut scopes : List Name := []
  let mut seen := []
  for cmd in tree[1].getArgs do
    let position := source.toFileMap.toPosition (cmd.getPos?.getD 0)
    let fail := fun reason => Except.error s!"{module}:{position.line}: {reason}"
    if cmd.isOfKind ``Parser.Command.«namespace» then
      scopes := namespaceName :: scopes
      namespaceName := namespaceName ++ cmd[1].getId
    else if cmd.isOfKind ``Parser.Command.«section» then
      scopes := namespaceName :: scopes
    else if cmd.isOfKind ``Parser.Command.«end» then
      match scopes with
      | previous :: rest => namespaceName := previous; scopes := rest
      | [] => return fail "unmatched end command"
    else if cmd.isOfKind ``Parser.Command.declaration then
      if let some reason := declarationProblem module namespaceName cmd then return fail reason
      let entry := (module, namespaceName ++ cmd[1][1][0].getId)
      if let some spec := specifications.find? (fun row =>
          row.moduleName == entry.1 && row.declName == entry.2) then
        let expected ← match Parser.runParserCategory env `term spec.resultType with
          | .ok result => pure result
          | .error reason => throwError "invalid D1 result type for {entry}: {reason}"
        unless syntaxShape cmd[1][2][1][0][1] == syntaxShape expected do
          return fail s!"D1 result-type syntax changed for {entry.2}"
        seen := entry :: seen
    else unless ([``Parser.Command.moduleDoc, ``Parser.Command.«open»,
        ``Parser.Command.«variable», ``Parser.Command.«universe», ``Parser.Command.eoi]
        : List Name).contains cmd.getKind do
      return fail s!"unrecognized command {cmd.getKind}; executable machinery belongs elsewhere"
  return .ok seen

run_cmd do
  let env ← getEnv
  let cases : List (String × Name × String × Bool) := [
    ("data", `Fixture, "structure Raw where\n  n : Nat := 0\n  correct : n = n\n", true),
    ("inductive", `Fixture, "inductive Choice where | value (n : Nat) deriving Repr\n", true),
    ("Prop", `Fixture, "def Predicate (n : Nat) : Prop := n = 0\n", true),
    ("Prop family", `Fixture, "def Predicate : Nat → Prop := fun n => n = 0\n", true),
    ("type", `Fixture, "abbrev Family : Type := Nat\n", true),
    ("spec", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String := \"x\"\n" ++
        "end VerifiedLmfdb\n", true),
    ("theorem", `Fixture, "theorem forbidden : True := True.intro\n", false),
    ("helper", `Fixture, "def forbidden : Nat := 1\n", false),
    ("proof def", `Fixture, "def forbidden : True := True.intro\n", false),
    ("proof family", `Fixture,
      "def forbidden : Nat → True := fun _ => True.intro\n", false),
    ("allowlisted name with a proof type", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : True := True.intro\n" ++
        "end VerifiedLmfdb\n", false),
    ("instance", `Fixture, "instance : Inhabited Nat := ⟨0⟩\n", false),
    ("metaprogram", `Fixture, "run_cmd pure ()\n", false),
    ("wrong module", `Unimported,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String := \"x\"\n" ++
        "end VerifiedLmfdb\n", false),
    ("hidden proof", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String := by exact \"x\"\n" ++
        "end VerifiedLmfdb\n", false),
    ("proof field", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage := { correct := True.intro }\n" ++
        "end VerifiedLmfdb\n", false),
    ("proof default", `Fixture, "structure Bad where\n  correct : True := True.intro\n", false),
    ("empty proof default", `Fixture,
      "structure Bad where\n  correct : Trivial := {}\n", false),
    ("custom deriving", `Fixture,
      "structure Bad where\n  n : Nat\n  deriving ArbitraryHandler\n", false),
    ("local helper", `Fixture,
      "def P : Prop := True where\n  helper : Nat := 1\n", false),
    ("wrapped command", `Fixture, "set_option pp.universes true in\ndef P : Prop := True\n", false)]
  for (label, module, source, expected) in cases do
    let result ← auditSource env module source
    unless result.isOk == expected do
      throwError "Certificate classifier regression {label}: {repr result}"

run_cmd do
  let env ← getEnv
  let root : System.FilePath := "VerifiedLmfdb/Certificate"
  let mut seen := []
  let mut files : Nat := 0
  let mut checkedUnimported := false
  for path in ← root.walkDir do
    if path.extension != some "lean" then continue
    let relative := path.withExtension "" |>.components.drop root.components.length
    let module := relative.foldl Name.str Name.anonymous
    if !env.allImportedModuleNames.contains (`VerifiedLmfdb.Certificate ++ module) then
      checkedUnimported := true
    let result ← auditSource env module (← IO.FS.readFile path)
    match result with
    | .error reason => throwError "{reason}"
    | .ok found => seen := found ++ seen
    files := files + 1
  if files == 0 then throwError "Certificate source directory is empty"
  unless checkedUnimported do throwError "source audit must cover opt-in or unimported modules too"
  for spec in specifications do
    let entry := (spec.moduleName, spec.declName)
    unless seen.count entry == 1 do
      throwError "stale or repeated D1 specification entry {entry}"
    let fullModule := `VerifiedLmfdb.Certificate ++ entry.1
    let some index := env.getModuleIdxFor? entry.2 | throwError "unimported specification {entry}"
    unless env.allImportedModuleNames[index.toNat]! == fullModule do
      throwError "wrong declaration provenance for specification {entry}"
    let some info := env.find? entry.2 | throwError "missing specification {entry}"
    let proofValued ← liftTermElabM <| Meta.forallTelescopeReducing info.type fun _ result =>
      Meta.isProp result
    if proofValued then throwError "D1 specification exports a proof: {entry}"
  logInfo m!"Checked {files} Certificate source files and {specifications.length} D1 specifications"
