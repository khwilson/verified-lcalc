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

private partial def localFunction (stx : Syntax) : Bool :=
  if stx.isOfKind ``Parser.Term.letIdDecl then
    let view := Term.mkLetIdDeclView stx
    !view.binders.isEmpty || hasKind view.value ``Parser.Term.«fun» ||
      stx.getArgs.any localFunction
  else
    stx.isOfKind ``Parser.Term.letEqnsDecl || stx.isOfKind ``Parser.Term.letRecDecl ||
      stx.getArgs.any localFunction

private def span (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  return (← stx.getPos?, ← stx.getTailPos?)

private partial def letValues (instancesOnly : Bool) (stx : Syntax) :
    Array (String.Pos.Raw × String.Pos.Raw) := Id.run do
  let mut found := #[]
  if instancesOnly then
    if stx.isOfKind ``Parser.Term.letI && stx[2][0].isOfKind ``Parser.Term.letIdDecl then
      if let some range := span (Term.mkLetIdDeclView stx[2][0]).value then
        found := found.push range
  else if stx.isOfKind ``Parser.Term.letIdDecl then
    if let some range := span (Term.mkLetIdDeclView stx).value then found := found.push range
  return found ++ stx.getArgs.flatMap (letValues instancesOnly)

private def inRange (ranges : Array (String.Pos.Raw × String.Pos.Raw)) (stx : Syntax) : Bool :=
  match span stx with
  | some (first, last) => ranges.any fun (left, right) => left ≤ first && last ≤ right
  | none => false

private def atRange (ranges : Array (String.Pos.Raw × String.Pos.Raw)) (stx : Syntax) : Bool :=
  (span stx).any ranges.contains

private partial def inputProjection (expr : Expr) : MetaM Bool := do
  match expr.consumeMData with
  | .fvar _ => return true
  | .proj _ _ value => inputProjection value
  | expression =>
    let head := expression.getAppFn.consumeMData
    if head.isFVar then return true
    if let .const name _ := head then
      if let some projection ← getProjectionFnInfo? name then
        if expression.getAppNumArgs > projection.numParams then
          return ← inputProjection expression.getAppArgs[projection.numParams]!
    return false

private partial def hasValueInfo (tree : InfoTree) : Bool :=
  match tree with
  | .context _ child => hasValueInfo child
  | .hole _ => false
  | .node info children =>
    (match info with
      | .ofTermInfo item => !item.elaborator.isAnonymous && !item.isBinder &&
          (match item.stx.getHeadInfo with | .original .. => true | _ => false)
      | _ => false) || children.toArray.any hasValueInfo

private partial def valueProblem (module name : Name) (values instances :
    Array (String.Pos.Raw × String.Pos.Raw)) (tree : InfoTree) : TermElabM (Option String) := do
  match tree with
  | .context _ child => valueProblem module name values instances child
  | .hole _ => return some "unfinished source elaboration information"
  | .node info children =>
    if let .ofTermInfo item := info then
      let original := match item.stx.getHeadInfo with | .original .. => true | _ => false
      -- Anonymous entries describe display-only constructor/field-name references,
      -- not elaborated values. Their enclosing named elaborator supplies the value.
      if original && !item.isBinder && !item.elaborator.isAnonymous then
        let problem ← Meta.withLCtx item.lctx #[] do
          let expression ← instantiateMVars item.expr
          if expression.hasMVar then
            return some s!"unresolved source {item.stx.reprint.getD "?"} ({item.elaborator})"
          if !(← inputProjection expression) && (← Meta.isProof expression) then
            -- Existing local class plumbing inside the reduction predicate wraps
            -- its supplied prime proof and instantiates the upstream DVR theorem.
            let glue := module == `LocalReductionSpecs &&
              name == `VerifiedLmfdb.LocalReductionClaim.Spec && inRange instances item.stx &&
              ([``Fact.mk,
                ``IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime]
                : List Name).contains expression.consumeMData.getAppFn.consumeMData.constName
            unless glue do
              let sourceTerm := item.stx.reprint.getD "?"
              return some s!"term-mode proof {sourceTerm}: {← Meta.ppExpr expression}"
          if atRange values item.stx then
            let type ← Meta.inferType expression
            let matrixInput := module == `ResidualImageLabels &&
              name == `VerifiedLmfdb.galoisMatrixRow && type.getAppFn.constName == ``Matrix &&
              !expression.isLambda
            if !matrixInput && (expression.isLambda || (← Meta.whnf type).isForall) then
              return some "local function bindings belong in a companion"
          return none
        if problem.isSome then return problem
    for child in children do
      if let some problem ← valueProblem module name values instances child then return some problem
    return none

private def checkValue (module : Name) (scope : Scope) (decl : Syntax) :
    CommandElabM (Option String) :=
  withoutModifyingEnv <| withScope (fun _ => { scope with isNoncomputable := true }) do
    runTermElabM fun _ => Term.elabBinders decl[2][0].getArgs fun _ => do
      let type ← Term.elabType decl[2][1][0][1]
      let term := if decl[3].isOfKind ``Parser.Command.declValSimple then decl[3][1]
        else mkNode ``Parser.Term.«fun» #[mkAtom "fun", decl[3][0][0]]
      let saved ← getInfoState
      setInfoState { enabled := true }
      try
        let value ← Term.elabTerm term (some type)
        Term.synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasSorry || value.hasMVar then return some "incomplete source value"
        let state := (← getInfoState).substituteLazy.get
        let name := scope.currNamespace ++ decl[1][0].getId
        let trees := state.trees.toArray.map (·.substitute state.assignment)
        unless trees.any hasValueInfo do return some "missing source value elaboration information"
        for tree in trees do
          if let some problem ← valueProblem module name (letValues false term)
              (letValues true term) tree then return some problem
        return none
      finally setInfoState saved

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
      hasKind cmd ``Parser.Term.whereDecls || hasKind cmd ``Parser.Command.computedFields ||
      hasKind cmd ``Parser.Term.«sorry» || hasKind cmd ``Parser.Term.«unsafe» ||
      localFunction cmd then
    return some "proof blocks and local helper implementations belong in companions"
  if badDefault [] cmd then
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
    CommandElabM (Except String (List (Name × Name))) := withoutModifyingEnv do
  let tree ← Parser.testParseModule env module.toString source
  let initial ← getScope
  let mut scope := { initial with
    currNamespace := Name.anonymous
    openDecls := []
    varDecls := #[]
    varUIds := #[]
    levelNames := [] }
  let mut scopes : List Scope := []
  let mut seen := []
  for cmd in tree[1].getArgs do
    let position := source.toFileMap.toPosition (cmd.getPos?.getD 0)
    let fail := fun reason => Except.error s!"{module}:{position.line}: {reason}"
    if cmd.isOfKind ``Parser.Command.«namespace» then
      scopes := scope :: scopes
      scope := { scope with currNamespace := scope.currNamespace ++ cmd[1].getId }
    else if cmd.isOfKind ``Parser.Command.«section» then
      scopes := scope :: scopes
    else if cmd.isOfKind ``Parser.Command.«end» then
      match scopes with
      | previous :: rest => scope := previous; scopes := rest
      | [] => return fail "unmatched end command"
    else if cmd.isOfKind ``Parser.Command.declaration then
      if let some reason := declarationProblem module scope.currNamespace cmd then
        return fail reason
      let entry := (module, scope.currNamespace ++ cmd[1][1][0].getId)
      if let some spec := specifications.find? (fun row =>
          row.moduleName == entry.1 && row.declName == entry.2) then
        let expected ← match Parser.runParserCategory env `term spec.resultType with
          | .ok result => pure result
          | .error reason => throwError "invalid D1 result type for {entry}: {reason}"
        unless syntaxShape cmd[1][2][1][0][1] == syntaxShape expected do
          return fail s!"D1 result-type syntax changed for {entry.2}"
        seen := entry :: seen
      if cmd[1].isOfKind ``Parser.Command.definition ||
          cmd[1].isOfKind ``Parser.Command.«abbrev» then
        if let some problem ← checkValue module scope cmd[1] then return fail problem
    else if ([``Parser.Command.«open», ``Parser.Command.«variable»,
        ``Parser.Command.«universe»] : List Name).contains cmd.getKind then
      if hasKind cmd ``Parser.Term.byTactic || hasKind cmd ``Parser.Term.binderTactic ||
          badDefault [] cmd || localFunction cmd then return fail "executable scoped declaration"
      scope ← withScope (fun _ => scope) do
        elabCommand cmd
        getScope
    else unless ([``Parser.Command.moduleDoc, ``Parser.Command.eoi]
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
    ("provided proof", `Fixture, "def P (h : True) : Prop := h = h\n", true),
    ("provided proof field", `Fixture, "def P (h : Fact True) : Prop := h.out = h.out\n", true),
    ("scoped variable", `Fixture,
      "namespace Fixture\nvariable (n : Nat)\ndef P : Prop := n = 0\nend Fixture\n", true),
    ("scoped universe", `Fixture,
      "universe u\nvariable (α : Type u)\ndef P : Prop := Nonempty α\n", true),
    ("type", `Fixture, "abbrev Family : Type := Nat\n", true),
    ("spec", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String := \"x\"\n" ++
        "end VerifiedLmfdb\n", true),
    ("theorem", `Fixture, "theorem forbidden : True := True.intro\n", false),
    ("helper", `Fixture, "def forbidden : Nat := 1\n", false),
    ("proof def", `Fixture, "def forbidden : True := True.intro\n", false),
    ("proof family", `Fixture,
      "def forbidden : Nat → True := fun _ => True.intro\n", false),
    ("term proof argument", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  (fun (_ : True) => \"x\") True.intro\nend VerifiedLmfdb\n", false),
    ("term proof let", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  let h : True := True.intro; \"x\"\nend VerifiedLmfdb\n", false),
    ("Prop local function", `Fixture,
      "def P : Prop := let helper : Nat → Nat := fun n => n + 1; helper 0 = 1\n", false),
    ("local function alias", `Fixture,
      "def P : Prop := let helper := Nat.succ; helper 0 = 1\n", false),
    ("inferred proof lambda", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  (fun (_ : True → True) => \"x\") (fun h => h)\nend VerifiedLmfdb\n", false),
    ("explicit implicit proof argument", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  (fun {h : True} => \"x\") (h := True.intro)\nend VerifiedLmfdb\n", false),
    ("shorthand proof constructor", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  (fun (_ : True) => \"x\") .intro\nend VerifiedLmfdb\n", false),
    ("unapplied proof selector", `AdelicImageSpecs,
      "namespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  (fun (_ : ∀ p : Prop, Fact p → p) => \"x\") @Fact.out\nend VerifiedLmfdb\n", false),
    ("anonymous term proof", `Fixture,
      "def P : Prop := (fun (_ : True) => True) ⟨⟩\n", false),
    ("opened proof constructor", `AdelicImageSpecs,
      "open True\nnamespace VerifiedLmfdb\ndef formatPartialAdelicImage : String :=\n" ++
        "  (fun (_ : True) => \"x\") intro\nend VerifiedLmfdb\n", false),
    ("glue name outside instance initializer", `LocalReductionSpecs,
      "namespace VerifiedLmfdb\ndef LocalReductionClaim.Spec : Prop :=\n" ++
        "  let h : Fact True := ⟨True.intro⟩; True\nend VerifiedLmfdb\n", false),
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
  unless (← getEnv).constants.fold (init := 0) (fun count _ _ => count + 1) ==
      env.constants.fold (init := 0) (fun count _ _ => count + 1) do
    throwError "source auditing leaked elaboration declarations"
  logInfo m!"Checked {cases.length} source-classifier fixtures"

run_cmd do
  let root : System.FilePath := "VerifiedLmfdb"
  let expected := ["Assumptions", "Certificate", "Numerics", "Tactic", "Upstream", "Verification"]
  let mut folders := 0
  for entry in ← root.readDir do
    if ← entry.path.isDir then
      unless expected.contains entry.fileName do
        throwError "Unexpected folder in the production module root: {entry.path}"
      folders := folders + 1
    else if entry.path.extension == some "lean" then
      throwError "Loose production module: {entry.path}"
  unless folders == expected.length do
    throwError "The production module root must contain all six folders"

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
