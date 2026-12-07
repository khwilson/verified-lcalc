/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Tactic.FieldCatalogue
import VerifiedLmfdb.Tactic.CertifyEC
import Lean

/-! Validate the catalogue against the displayed LMFDB schemas and compiled declarations. -/

open Lean Elab Command VerifiedLmfdb.FieldCatalogue

-- From https://www.lmfdb.org/EllipticCurve/Q/data/37.a1, excluding row identifiers.
-- The schema displays columns even when the corresponding example row omits them.
private def displayedSchema : List (String × List String) :=
  [("ec_curvedata",
    ("Ciso Clabel Cnumber abc_quality absD adelic_genus adelic_index adelic_level ainvs " ++
      "analytic_rank bad_primes class_deg class_size cm conductor degree elladic_images " ++
      "faltings_height faltings_index faltings_ratio " ++
      "intrinsic_torsion iso_nlabel isogeny_degrees " ++
      "jinv lmfdb_iso lmfdb_label lmfdb_number manin_constant min_quad_twist_ainvs " ++
      "min_quad_twist_disc modell_images modm_images nonmax_primes nonmax_rad num_bad_primes " ++
      "num_int_pts optimality potential_good_reduction rank " ++
      "regulator semistable serre_invariants " ++
      "sha sha_primes signD squarefree_disc " ++
      "stable_faltings_height szpiro_ratio torsion torsion_primes " ++
      "torsion_structure").splitOn " "),
   ("ec_classdata",
    "anlist aplist class_deg class_size conductor isogeny_matrix lmfdb_iso trace_hash".splitOn " "),
   ("ec_mwbsd", ("area conductor gens heights lmfdb_label ngens rank_bounds real_period sha_an " ++
      "special_value tamagawa_product torsion_generators xcoord_integral_points").splitOn " "),
   ("ec_localdata", ("conductor conductor_valuation " ++
      "discriminant_valuation j_denominator_valuation " ++
      "kodaira_symbol lmfdb_label prime reduction_type root_number tamagawa_number").splitOn " "),
   ("ec_galrep",
    "adelic_gens adelic_image conductor elladic_image lmfdb_label modell_image prime".splitOn " "),
   ("ec_padic", "lmfdb_iso p prec unit val".splitOn " "),
   ("ec_torsion_growth", "degree field lmfdb_label torsion".splitOn " "),
   ("ec_iwasawa", "iwdata iwp0 lmfdb_label".splitOn " ")]

-- These columns keep their table-qualified native names. The pinned renderers
-- have no dedicated displayed knowl for them.
private def nativeNameColumns : List (String × String) :=
  [("ec_curvedata", "faltings_index"), ("ec_curvedata", "faltings_ratio"),
   ("ec_curvedata", "modm_images"), ("ec_curvedata", "potential_good_reduction"),
   ("ec_curvedata", "squarefree_disc"), ("ec_curvedata", "torsion_primes"),
   ("ec_classdata", "anlist"), ("ec_classdata", "aplist"), ("ec_classdata", "trace_hash"),
   ("ec_mwbsd", "area"), ("ec_localdata", "prime"), ("ec_galrep", "prime"),
   ("ec_padic", "p"), ("ec_padic", "prec"), ("ec_padic", "val"), ("ec_padic", "unit")]

run_cmd do
  let expected := displayedSchema.flatMap fun (table, fields) => fields.map (table, ·)
  let actual := columns.map fun col => (col.table, col.field)
  let missing := expected.filter fun entry => !actual.contains entry
  let unexpected := actual.filter fun entry => !expected.contains entry
  unless missing.isEmpty && unexpected.isEmpty && actual.length == 101 &&
      (actual.map Prod.snd).eraseDups.length == 85 do
    throwError (m!"LMFDB schema mismatch ({actual.length} columns), " ++
      m!"missing {repr missing}, unexpected {repr unexpected}")
  let native := columns.filterMap fun col =>
    if col.knowl.isNone then some (col.table, col.field) else none
  let unmapped := native.filter fun key => !nativeNameColumns.contains key
  let newlyMapped := nativeNameColumns.filter fun key => !native.contains key
  unless unmapped.isEmpty && newlyMapped.isEmpty do
    throwError "Knowl mapping changed: missing {repr unmapped}, newly mapped {repr newlyMapped}"
  let expectedKnowls := [
    ("ec_curvedata", "absD", "ec.discriminant"),
    ("ec_curvedata", "signD", "ec.discriminant"),
    ("ec_curvedata", "degree", "ec.q.modular_degree"),
    ("ec_torsion_growth", "degree", "ec.q.torsion_growth"),
    ("ec_mwbsd", "gens", "ec.mw_generators"),
    ("ec_mwbsd", "ngens", "ec.mw_generators"),
    ("ec_mwbsd", "torsion_generators", "ec.mw_generators")]
  for (table, field, knowl) in expectedKnowls do
    unless columns.any (fun col =>
        col.table == table && col.field == field && col.knowl == some knowl) do
      throwError "Expected the displayed knowl {knowl} for {table}.{field}"
  for field in ["gens", "ngens", "torsion_generators"] do
    let some column := columns.find? (fun col => col.table == "ec_mwbsd" && col.field == field)
      | throwError "Missing generator column {field}"
    let expected := ``VerifiedLmfdb.EllipticCertificate.mwGenerators
    unless column.paths.any (fun path => path.output.head? == some expected) &&
        column.paths.all (fun path => path.output.isEmpty || path.output.head? == some expected) do
      throwError "Generator column {field} must route to the shared generator Fact"
  let membership := ``VerifiedLmfdb.EllipticWitness.affineCoordinatesValid_sound
  unless checker `generatorCoordinates == some membership &&
      checker `torsionGeneratorCoordinates == some membership do
    throwError "The primary generator-coordinate checkers must verify curve membership"
  unless columns.any (fun column => column.table == "ec_mwbsd" && column.field == "gens" &&
      column.paths.any (fun path => path.check == some `mordell_weil_saturation_valid &&
        path.verify == some ``VerifiedLmfdb.CertifyEC.certifyMordellWeilBasis)) do
    throwError "The full generator catalogue must include the saturation route"
  let env ← getEnv
  let resolve (location : String) (path : Path) : CommandElabM Unit := do
    if path.scope.isEmpty then throwError "{location} has no documented scope"
    for decl in path.claim ++ path.verify.toList ++ path.output ++ path.prerequisites do
      unless env.contains decl do
        throwError "{location} refers to missing Lean declaration {decl}"
  for path in extensions do
    resolve s!"Project input {path.json}" path
  for column in columns do
    let location := s!"{column.table}.{column.field}"
    if column.paths.isEmpty then throwError "{location} has no path"
    for path in column.paths do
      unless path.json.getLast? == some column.field do
        throwError "{location} routes to a different stored source: {path.json}"
      resolve location path
    unless column.paths.any (fun path => path.verify.isSome && !path.output.isEmpty) do
      throwError "{location} must specify a verifier and its checked output"

-- Each native slot carries an optional checked Fact. The indexed equation
-- itself is represented by the curve parameter and nonsingularity proof.
run_cmd do
  let env ← getEnv
  let mut checked : NameSet := {}
  for column in columns do
    for route in column.paths do
      let some slot := route.output.head? | continue
      if route.check.isNone || checked.contains slot then continue
      checked := checked.insert slot
      if slot == ``VerifiedLmfdb.EllipticCertificate.nonsingular then continue
      let some info := env.find? slot | throwError "Missing native output {slot}"
      liftTermElabM <| Meta.forallTelescopeReducing info.type fun _ result => do
        let result ← Meta.whnf result
        unless result.isAppOfArity ``Option 1 do
          throwError "Native output {slot} must be an optional Fact, found {result}"
        let fact := result.appArg!.getAppFn.constName
        let some idx := env.getModuleIdxFor? fact | throwError "Missing Fact for {slot}"
        unless env.allImportedModuleNames[idx.toNat]! == `VerifiedLmfdb.Certificate.Facts do
          throwError "Native Fact {fact} for {slot} must be defined in Certificate/Facts.lean"
        unless (getStructureFields env fact).contains `correct do
          throwError "Native Fact {fact} for {slot} must expose its checked conclusion as correct"

-- The same database column name can be the input to different mathematical checks.
run_cmd do
  let requirePath (table field : String) (json : List String) : CommandElabM Path := do
    let some column := columns.find? (fun col => col.table == table && col.field == field)
      | throwError "Missing {table}.{field}"
    let some path := column.paths.find? (fun path => path.json == json)
      | throwError "Missing {json} input for {table}.{field}"
    pure path
  let degree ← requirePath "ec_curvedata" "degree" ["degree"]
  let extensionDegree ← requirePath "ec_torsion_growth" "degree" ["torsion_growth", "degree"]
  unless degree.claim.contains ``VerifiedLmfdb.EllipticWitness.modularDegree &&
      degree.output.contains ``VerifiedLmfdb.ModularDegreeFact.correct &&
      degree.check == some `modular_degree do
    throwError "Curve degree must describe the checked minimum modular degree"
  unless extensionDegree.claim.contains ``VerifiedLmfdb.TorsionGrowthFieldClaim.degree &&
      extensionDegree.output.contains ``VerifiedLmfdb.EllipticCertificate.torsionGrowth &&
      extensionDegree.check == some `torsion_growth_degree_matches do
    throwError "Extension degree must describe the checked field of strict torsion growth"
  let torsion ← requirePath "ec_curvedata" "torsion" ["torsion"]
  let extensionTorsion ← requirePath "ec_torsion_growth" "torsion" ["torsion_growth", "torsion"]
  unless extensionTorsion.claim.contains ``VerifiedLmfdb.EllipticWitness.torsionGrowthFactors &&
      extensionTorsion.output.contains ``VerifiedLmfdb.EllipticCertificate.torsionGrowth &&
      extensionTorsion.output.contains ``VerifiedLmfdb.StoredTorsionGrowthFact.equivalence &&
      extensionTorsion.check == some `torsion_growth_factors_match do
    throwError "Extension torsion must describe the full group over the stated field"
  unless torsion.claim.contains ``VerifiedLmfdb.EllipticWitness.torsion &&
      torsion.output.contains ``VerifiedLmfdb.EllipticCertificate.torsionOrder &&
      torsion.check == some `torsion do
    throwError "Curve torsion must describe rational torsion"
  let rank ← requirePath "ec_curvedata" "analytic_rank" ["analytic_rank"]
  unless rank.claim.contains ``VerifiedLmfdb.EllipticWitness.catalogueAnalyticRank &&
      rank.output.contains ``VerifiedLmfdb.ConditionalAnalyticRank.correct &&
      rank.check == some `catalogue_analytic_rank do
    throwError "The stored analytic rank must use the conditional rank comparison"

-- Project JSON aliases are tracked separately from the stored-column count.
run_cmd do
  let aliases : List (String × Name) :=
    [("ap", ``VerifiedLmfdb.EllipticWitness.primeCoefficients),
     ("algebraic_rank", ``VerifiedLmfdb.EllipticWitness.algebraicRank),
     ("global_root_number", ``VerifiedLmfdb.EllipticWitness.rootNumber)]
  for (key, projection) in aliases do
    unless extensions.any (fun path => path.json == [key] && path.claim.contains projection) do
      throwError "Project JSON alias {key} must retain its typed claim"

-- Repeated table routes may share a decoder or an assembly declaration. Every
-- participating route must agree with the lookup, regardless of table order.
run_cmd do
  let native := columns.flatMap (·.paths)
  let witnessField (projection : Name) : Option Name :=
    match projection with
    | .str parent field =>
      if parent == ``VerifiedLmfdb.EllipticWitness then some (.mkSimple field) else none
    | _ => none
  for path in native do
    if let ([projection], [key]) := (path.claim, path.json) then
      if let some field := witnessField projection then
        unless sourceKey field == some key do
          throwError "Conflicting native source for {projection}: {key}"
  for path in native ++ extensions do
    if let some fact := path.fact then
      let some field := path.claim.head?.bind witnessField
        | throwError "Shared assembly fact {fact} has no witness field"
      unless outputFact field == some fact do
        throwError "Conflicting assembly declaration for {field}: {fact}"
  unless sourceKey `modularDegree == some "degree" && (sourceKey `torsionGrowthField).isNone &&
      outputFact `modularDegree == some `modular_parametrization_fact &&
      outputFact `torsionGrowthField == some `torsion_growth_field_fact do
    throwError "Curve degree and extension degree must keep separate decoder and assembly routes"
  unless sourceKey `primeCoefficients == some "aplist" &&
      sourceKey `algebraicRank == some "rank" do
    throwError "Project aliases must not replace the native source keys"
  unless outputFact `sha == some `analytic_sha_fact &&
      outputFact `analyticSha == outputFact `sha &&
      outputFact `shaPrimes == outputFact `sha do
    throwError "The analytic quotient, exact order and prime support share a checked output"

-- These slots construct indexed records from several checked declarations.
-- Every other aggregate slot needs a direct catalogue route to a checked fact.
run_cmd do
  let owner := ``VerifiedLmfdb.EllipticCertificate
  let specialized := #[`nonsingular, `equationFacts, `discriminant, `semistable,
    `jInvariant, `jIntegral, `abcQuality, `integralPoints, `mwGenerators, `canonicalHeight,
    `infiniteOrderPoints,
    `independentPoints, `independentGeneratorPoints, `rank, `regulator, `minimalityTranscript,
    `squarefreeDiscriminant, `badReduction, `localPrimes, `discriminantValuation,
    `jInvariantDenominatorValuation, `reductionType, `kodairaSymbols, `localRootNumbers,
    `tamagawaNumbers, `localTamagawaRows, `localTranscripts, `conductor, `rootNumber,
    `conductorValuation,
    `potentialGoodReduction, `primeCoefficients, `dirichletCoefficients, `centralNumerics,
    `derivativeNumerics, `analyticRank, `specialValue, `padicRegulator, `storedPadicRegulator,
    `torsionGeneration, `torsionSubgroup,
    `torsionDivisor, `torsionOrder, `torsionPrimes, `isogeny, `isogenyClass, `lmfdbCatalogue,
    `modularParametrization, `modularDegree, `maninConstant, `optimal,
    `area, `faltingsHeight, `faltingsRatio,
    `galoisRepAdelicImage, `galoisRepModellImage, `galoisRepElladicImage,
    `torsionGrowth, `isogenyClassDegree, `isogenyMatrix]
  let fields := Lean.getStructureFields (← getEnv) owner
  let mut direct : NameMap Name := {}
  for path in columns.flatMap (·.paths) ++ extensions do
    if let (some (.str parent field), some fact) := (path.output.head?, path.fact) then
      let slot := Name.mkSimple field
      if parent == owner && !specialized.contains slot then
        unless fields.contains slot do
          throwError "Direct certificate slot {slot} is not a record field"
        if let some previous := direct.find? slot then
          unless fact == previous do
            throwError "Conflicting direct facts for {slot}: {previous} and {fact}"
        direct := direct.insert slot fact
  for slot in specialized do
    unless fields.contains slot do
      throwError "Specialized certificate slot {slot} is no longer a field"
  for slot in fields do
    unless specialized.contains slot || (direct.find? slot).isSome do
      throwError "Certificate slot {slot} has no direct or specialized assembly route"
  unless direct.find? `realPeriod == some `real_period_fact &&
      direct.find? `tamagawaProduct == some `tamagawa_product_fact do
    throwError "Real period and Tamagawa product need separate top-level certificate outputs"
