/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.DerivativeCertification
public import VerifiedLmfdb.Verification.NumericalPrimePrefix
public import VerifiedLmfdb.Verification.PrattMinimality
public import VerifiedLmfdb.Tactic.CertifyECData
public import VerifiedLmfdb.Tactic.CertifyECPoints
public import VerifiedLmfdb.Tactic.CertifyECInvariants
public import VerifiedLmfdb.Tactic.CertifyECIsogeny
public import VerifiedLmfdb.Tactic.CertifyECLmfdbCatalogue
public import VerifiedLmfdb.Tactic.CertifyECTraceHash
public import VerifiedLmfdb.Tactic.CertifyECCremona
public import VerifiedLmfdb.Tactic.CertifyECRecord
public import VerifiedLmfdb.Tactic.CertifyECCatalogueRank
public import VerifiedLmfdb.Tactic.CertifyECMordellWeil
public meta import VerifiedLmfdb.Tactic.FieldCatalogue
public meta import Lean

/-!
# Certify optional elliptic-curve facts

Every input method uses one `EllipticWitness` record. The integral
`WeierstrassCurve` equation is required. Prime coefficients, integer coordinates,
central or derivative rank payloads, minimality, and local-reduction data are
`Option` fields defaulting to `none`. `infiniteOrderPoints` requests exact
infinite-order checks at supplied integral-point indices. Select a family for
`with_independence proof` by supplying `independentPoints` for integral
coordinates or `independentGeneratorPoints` for rational generator coordinates.
This clause is available for all three input forms and the programmatic API.
`none` is absence; `some []` is an explicit empty list and makes no completeness
claim. `EllipticWitness.central` and
`.derivative` are convenience functions returning this same record.

* `certify_ec Name from witness` accepts direct Lean records or definitions.
* `certify_ec Name from_json "file.json"` reads relative to the containing source.
* `certify_ec Name from_json_string "..."` accepts inline exact JSON.

All three forms, and `CertifyEC.certify` / `certifyAtomic`, use the same checker.
Optional stored invariants include b/c values, equation discriminant and sign,
j-invariant and its integrality, everywhere potential good reduction, minimal absolute
discriminant, bad-prime set/count, anlist, conductor and global root number.
An `abc_quality_evidence` object supplies a rational error and the factorization
needed to bound the actual abc quality about the reported `abc_quality` decimal.
The native isogeny class fields `class_size`, `class_deg`, `isogeny_degrees` and
`isogeny_matrix` use `IntegralCurveProofs.isogenyClass` supplied with `with_proofs`.
The matrix requires the reduced minimal models in lexicographic order.
The period area, Faltings heights and class-relative area ratio use
`IntegralCurveProofs.periodGeometry` supplied with `with_proofs`. The index uses
`IntegralCurveProofs.faltingsIndex` with exact height comparisons and the native tie-break.
The intrinsic torsion order is checked in the proved trivial rational torsion case.
The Galois fields `nonmax_primes` and `nonmax_rad` use complete non-CM
`IntegralCurveProofs.nonmaxSupport`. The field `adelic_gens` uses
`IntegralCurveProofs.adelicGenerators` at the reported finite modulus. The fields
`adelic_level`, `adelic_index`, `adelic_genus` and partial `adelic_image` labels use the
simultaneous all-prime image in `IntegralCurveProofs.adelicImage`.
A scoped `torsion_growth` row uses `IntegralCurveProofs.torsionGrowth` for its
full additive torsion presentation over the field specified by that row.
The residual fields `modell_image` and `modell_images` use the corresponding
`modPrimeImage` and `modPrimeImages` evidence for exact Sutherland conjugacy classes.
On globally minimal semistable equations with good reduction at two,
`serre_invariants` checks the complete exceptional list in Serre's local formula.
Prerequisite-dependent claims without the required evidence are reported as unverified. See
`docs/LMFDB_INVARIANTS.md` for the exact mathematical outputs and trust boundary.
JSON can supply `ainvs`, `ap` or `aplist`, and `integral_points` or
`xcoord_integral_points`, as well as weighted rational triples in `gens` and
`torsion_generators`. Unrelated metadata carries no claim. The legacy rank
JSON layout is decoded into the same flat record. Bare stored ranks never
become theorems. A caller controls any computation inside a supplied Lean term;
the certifier performs no analytic-witness search or network requests.

## Point and algebraic-rank output

An infinite-order request produces `Name.infinite_order_indices` and
`Name.infiniteOrder.point0`, `.point1`, …, each with an `infinite_order` theorem
about its actual supplied point. A nonempty list also gives
`Name.algebraic_rank_lower_bound` proving rank at least one.

An independence request produces `Name.algebraic.indices`, `.point_indices`, `.points`, and
`.points_independent`. Its supplied proof is checked against
`LinearIndependent ℤ Name.algebraic.points`. The root
`Name.algebraic_rank_lower_bound` then uses this family's size. These facts
need only standard Lean axioms. A failure in any component rolls back the
whole `certify_ec` command. No separate public point/rank command is needed.

## Output

`Name.witness` has type `EllipticWitness`; `Name.supplied` aliases that record
for every input. `Name.curve` and `Name.nonsingular` identify its integral model.
The arithmetic theorems `prime_coefficients_valid`, `ap_correct`,
`integral_coordinates_valid`, and `points_on_curve` quantify over the supplied
lists (`getD []` when absent). `point i` and `point_integral i` construct the
corresponding rational points in TauCeti's `curve.integralPoints`.
The `xcoord_integral_points` JSON list or the Lean `integralFiberRoots` field
also produces `integral_fiber_roots`, `integral_y_fiber i` and
`integral_y_fiber_complete i y`. They enumerate all integral y-coordinates at
each indexed x. A coincident root counts once in the fiber. This certifies no
exhaustivity over x or algebraic rank.

When supplied, minimality and local data produce their named definitions,
`minimality_eq` / `local_data_eq`, and `minimality_valid` / `local_data_valid`.
A numerical payload produces `result`, `witness_eq`, `result_curve_eq`,
`payload_correct`, and `excludes_zero`. Both rank-zero and rank-one candidates
in the same input are rejected. Missing arithmetic witnesses are reported;
the numeric checks alone do not produce an analytic-rank theorem.

With a complete candidate the command additionally checks `conductor_valid`
and `root_number_valid`, then exports `analytic_rank`, `curve_analytic_rank`,
and the proof-carrying `certifiedRank`. They assert exact order zero or one at
`1` for `(Modularity.modularWitness Name.curve Name.nonsingular).formL`.
The same candidate exports `l_function_coefficients`, the exact coefficient
prefix of the curve's arithmetic L-function, with its proof also available in
`certificate.dirichletCoefficients` when there is no explicit checked
coefficient-list claim.
These analytic facts retain the explicit `ellipticModularity` assumption;
arithmetic and numeric checks allow only standard Lean axioms.

With `with_proofs`, the command also accepts typed enclosures for the full
minimal real period and analytic BSD quotient and a proof of the intrinsic
Tamagawa product. Any supplied `real_period`, `tamagawa_product`, and `sha_an`
reports must agree with the evidence. With the five checked BSD factors, the
command can verify the decimal interval and recenter it at `sha`. The
quotient evidence uses explicit arithmetic modular realizations and a
positive denominator. An exact BSD equality and a radius strictly below one
identify the exact cardinality and allow verification of any `sha_primes`.

Finite checks use `decide +kernel`, every theorem's dependencies are audited,
and failures roll back all generated declarations. Compilation stores ordinary
importable theorems in the containing module's `.olean`. Use a `public section`
with Lean's `module` syntax to export them. See `examples/certify_ec/` and the
compiled consumers under `tests/consumers/`.
-/

public meta section
namespace VerifiedLmfdb.CertifyEC
open Lean Elab Command Meta EllipticCurve NumberField

/-- Independently check supplied arithmetic witnesses, even without rank data. -/
def certifyLocalData (base : Name) : CommandElabM Unit := do
  let w := rootIdent (base ++ `witness)
  let curve := rootIdent (base ++ `curve)
  let pratt ← optionalInput (base ++ `witness) `minimalityPratt
  if let some input ← optionalInput (base ++ `witness) `minimality then
    let m := rootIdent (base ++ `minimality)
    emit (← `(def $m : MinimalityWitness := $input))
    checked (base ++ `minimality_eq) (← `(($w).minimality = some $m)) (← `(by rfl))
    let proof ← if pratt.isSome then do
      let hc := rootIdent (base ++ `minimality_checked)
      let checkOptions (opts : Options) := maxRecDepth.set opts (max 2048 (maxRecDepth.get opts))
      withScope (fun scope => { scope with opts := checkOptions scope.opts }) do
        checked (base ++ `minimality_checked) (← `(($m).Checked $curve (($w).minimalityPratt)))
          (← `(by decide +kernel))
      `(MinimalityWitness.valid_of_checked $m $curve (($w).minimalityPratt) $hc)
    else `(by decide +kernel)
    checked (base ++ `minimality_valid) (← `(($m).Valid $curve)) proof
    let hm := rootIdent (base ++ `minimality_valid)
    let fact := rootIdent (base ++ `global_minimality_fact)
    emit (← `(def $fact : GlobalMinimalityFact $curve :=
      GlobalMinimalityFact.ofTranscript $m $hm))
    checked (base ++ `global_minimal)
      (← `(WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
        (($curve).baseChange ℚ))) (← `(($fact).correct))
  else if pratt.isSome then
    throwError "Pratt evidence requires a minimality factorization"
  if let some input ← optionalInput (base ++ `witness) `localData then
    let d := rootIdent (base ++ `localData)
    emit (← `(def $d : WildData := $input))
    checked (base ++ `local_data_eq) (← `(($w).localData = some $d)) (← `(by rfl))
    checked (base ++ `local_data_valid) (← `(($d).Valid $curve)) (← `(by decide +kernel))

/-- Verify the supplied numerical candidate; derive rank only when all of its
arithmetic prerequisites were supplied and checked. -/
def certifyAnalytic (base : Name) (central : Bool) (input : TSyntax `term) : CommandElabM Unit := do
  let w := rootIdent (base ++ `witness)
  let curve := rootIdent (base ++ `curve)
  let hn := rootIdent (base ++ `nonsingular)
  let r := rootIdent (base ++ `result)
  if central then emit (← `(def $r : CentralResult := $input))
  else emit (← `(def $r : DerivativeResult := $input))
  let binding ← if central then `(($w).centralResult = some $r)
    else `(($w).derivativeResult = some $r)
  checked (base ++ `witness_eq) binding (← `(by rfl))
  let heq := rootIdent (base ++ `result_curve_eq)
  checked (base ++ `result_curve_eq) (← `(($r).equation = $curve)) (← `(by rfl))
  let hcoeff := rootIdent (base ++ `numerical_coefficient_prefix)
  checked (base ++ `numerical_coefficient_prefix)
    (← `(($r).coefficients = modelCoefficientsFromPrimeRows ($w).equation
      ($r).termLimit (($w).primeCoefficients.getD [])))
    (← `(by dsimp only [$r:term, $w:term]; decide +kernel))
  let hap := rootIdent (base ++ `prime_coefficients_valid)
  let coefficients ← `(by
    exact ($hcoeff).trans ((EllipticWitness.modelCoefficientsFromPrimeRows_eq
      $w ($r).termLimit $hap).trans (congrArg (fun e => modelCoefficients e ($r).termLimit)
        ($heq).symm)))
  let hp := rootIdent (base ++ `payload_correct)
  let finiteCheck ← `(by dsimp only [$r:term]; decide +kernel)
  if central then
    checked (base ++ `payload_correct) (← `(CentralPayloadCorrect $r)) (← `(by
      unfold CentralPayloadCorrect
      exact ⟨$finiteCheck, $finiteCheck, $coefficients,
        $finiteCheck, $finiteCheck, $finiteCheck,
        (squareTailBound ($r).geometricUpper ($r).termLimit).getD 0,
        $finiteCheck, $finiteCheck, $finiteCheck⟩))
  else
    checked (base ++ `payload_correct) (← `(DerivativePayloadCorrect $r)) (← `(by
      unfold DerivativePayloadCorrect
      exact ⟨$finiteCheck, $finiteCheck, $finiteCheck,
        $coefficients, $finiteCheck, $finiteCheck,
        $finiteCheck, $finiteCheck, $finiteCheck⟩))
  let hz := rootIdent (base ++ `excludes_zero)
  checked (base ++ `excludes_zero) (← `(($r).box.excludesZero = true)) (← `(by decide +kernel))
  let minimality ← optionalInput (base ++ `witness) `minimality
  let localData ← optionalInput (base ++ `witness) `localData
  unless minimality.isSome && localData.isSome do
    logInfo m!"Verified {base}.payload_correct; no analytic rank without minimality and local data"
    return
  let m := rootIdent (base ++ `minimality)
  let hm := rootIdent (base ++ `minimality_valid)
  let coefficients ← if central then `(($hp).2.2.1) else `(($hp).2.2.2.1)
  checked (base ++ `l_function_coefficients)
    (← `((List.range ($r).coefficients.length).map
      (fun n => (($curve).baseChange ℚ).LFunction (n + 1)) = ($r).coefficients))
    (← `(by
      have h := (minimal_prefix $curve $hn (minimal_of_witness $curve $m $hm)
        ($r).termLimit).symm.trans ($coefficients).symm
      have hlength : ($r).termLimit = ($r).coefficients.length := by
        simpa using congrArg List.length h
      simpa only [← hlength] using h))
  let d := rootIdent (base ++ `localData)
  let hd := rootIdent (base ++ `local_data_valid)
  let hN := rootIdent (base ++ `conductor_valid)
  checked (base ++ `conductor_valid) (← `(wildLevelFast $curve $d = ($r).conductor))
    (← `(by decide +kernel))
  let hw := rootIdent (base ++ `root_number_valid)
  let sign ← if central then `(($r).rootNumber) else `((-1 : Int))
  checked (base ++ `root_number_valid) (← `(wildSignFast $curve $d = $sign))
    (← `(by decide +kernel))
  let rank : TSyntax `term ← if central then `(0) else `(1)
  let rankType ← `(analyticOrderAt
    (Modularity.modularWitness $curve $hn).formL (1 : ℂ) = $rank)
  let proof ← if central then
    `(Certification.certifyWildCentralModel $r $hn $m $hm $d $hd $hN $hw $hp $hz)
    else `(Certification.certifyDerivativeModel $r $hn $m $hm $d $hd $hN $hw $hp $hz)
  checked (base ++ `analytic_rank) rankType proof true
  let rankTheorem := rootIdent (base ++ `analytic_rank)
  checked (base ++ `curve_analytic_rank) rankType (← `($rankTheorem)) true
  let certifiedRank := rootIdent (base ++ `certifiedRank)
  emit (← `(def $certifiedRank : {n : Nat // analyticOrderAt
    (Modularity.modularWitness $curve $hn).formL (1 : ℂ) = n} := ⟨$rank, $rankTheorem⟩))
  logInfo m!"Certified {base}.analytic_rank; conditional on ellipticModularity"

/-- Dispatch point facts from the same witness as all other curve data. -/
def certifyPointFields (name : Name) (independence : Option (TSyntax `term)) :
    CommandElabM Unit := do
  let name := name.eraseMacroScopes
  let base := (← getCurrNamespace) ++ name
  let curve := rootIdent (base ++ `curve)
  let witness := rootIdent (base ++ `witness)
  let mut firstInfinite : Option Name := none
  if let some input ← optionalInput (base ++ `witness) `infiniteOrderPoints then
    let ix := rootIdent (base ++ `infinite_order_indices)
    emit (← `(def $ix : List Nat := $input))
    checked (base ++ `infinite_order_points_eq)
      (← `(($witness).infiniteOrderPoints = some $ix)) (← `(by rfl))
    let count ← liftTermElabM do
      let size ← Term.elabTerm (← `(($ix).length)) (some (mkConst ``Nat))
      let some n ← (evalNat (← whnf size)).run
        | throwError "Expected closed infinite-order point indices"
      return n
    let countTerm : TSyntax `term := ⟨Syntax.mkNumLit (toString count)⟩
    checked (base ++ `infinite_order_count_eq) (← `(($ix).length = $countTerm))
      (← `(by decide +kernel))
    for i in [:count] do
      let position : TSyntax `term := ⟨Syntax.mkNumLit (toString i)⟩
      let index ← `(($ix)[$position]'(by decide +kernel))
      let child := name ++ `infiniteOrder ++ Name.mkSimple s!"point{i}"
      certifyInfiniteOrder child (rootIdent base) index
      if firstInfinite.isNone then firstInfinite := some ((← getCurrNamespace) ++ child)
  let integral ← optionalInput (base ++ `witness) `independentPoints
  let generators ← optionalInput (base ++ `witness) `independentGeneratorPoints
  if integral.isSome && generators.isSome then
    throwError "Supply at most one of independentPoints and independentGeneratorPoints"
  if let some indices := integral <|> generators then
    let fromGenerators := generators.isSome
    let field := if fromGenerators then `independentGeneratorPoints else `independentPoints
    let inputEquality := if fromGenerators then `independent_generator_points_eq
      else `independent_points_eq
    let some proof := independence | throwError "{field} requires a with_independence proof"
    if fromGenerators && !(← getEnv).contains (base ++ `generators.point) then
      throwError "independentGeneratorPoints requires the supplied rational generator list"
    certifyRankLowerBound (base ++ `algebraic) base fromGenerators indices proof
    let ix := rootIdent (base ++ `algebraic ++ `indices)
    let projection := rootIdent (``EllipticWitness ++ field)
    checked (base ++ inputEquality)
      (← `($projection $witness = some $ix)) (← `(by rfl))
    let h := rootIdent (base ++ `algebraic ++ `algebraic_rank_lower_bound)
    checked (base ++ `algebraic_rank_lower_bound)
      (← `(($ix).length ≤ Module.finrank ℤ (($curve).baseChange ℚ).toAffine.Point))
      (← `($h))
  else
    if independence.isSome then
      throwError "with_independence requires independentPoints or independentGeneratorPoints"
    if let some child := firstInfinite then
      let h := rootIdent (child ++ `algebraic_rank_lower_bound)
      checked (base ++ `algebraic_rank_lower_bound)
        (← `(1 ≤ Module.finrank ℤ (($curve).baseChange ℚ).toAffine.Point)) (← `($h))

/-- The single verification path for all input methods. -/
def certifyFields (name : Name) (input : TSyntax `term)
    (independence : Option (TSyntax `term) := none)
    (proofs : Option (TSyntax `term) := none)
    (isogeny : Option (TSyntax `term) := none) : CommandElabM Unit := do
  let name := name.eraseMacroScopes
  let base := (← getCurrNamespace) ++ name
  CertifyECData.certify name input false
  let w := rootIdent (base ++ `witness)
  let supplied := rootIdent (base ++ `supplied)
  emit (← `(def $supplied : EllipticWitness := $w))
  let central ← optionalInput (base ++ `witness) `centralResult
  let derivative ← optionalInput (base ++ `witness) `derivativeResult
  if central.isSome && derivative.isSome then
    throwError "Conflicting rank candidates: supply at most one central or derivative result"
  certifyPointFields name independence
  certifyLocalData base
  certifyStoredInvariants base (← certifyProofAttachment base proofs)
  certifyTerminalTamagawa base
  certifyTamagawaProduct base
  certifyIsogenyEdge base isogeny
  certifyIsogenyClass base
  certifyLmfdbCatalogue base
  certifyTraceHash base
  certifyCremona base
  if let some result := central then certifyAnalytic base true result
  if let some result := derivative then certifyAnalytic base false result
  certifyRecord base
  certifyCatalogueRank base
  logInfo m!"Certified {base}.ap_correct and {base}.point_integral for the supplied lists"

/-- Programmatic entry point; failed components leave no declarations behind. -/
def certify (name : Name) (input : TSyntax `term)
    (independence : Option (TSyntax `term) := none)
    (proofs : Option (TSyntax `term) := none)
    (isogeny : Option (TSyntax `term) := none) : CommandElabM Unit :=
  atomic (certifyFields name input independence proofs isogeny)

/-- Run the programmatic certificate check with atomic declaration emission. -/
def certifyAtomic (name : Name) (input : TSyntax `term)
    (independence : Option (TSyntax `term) := none)
    (proofs : Option (TSyntax `term) := none)
    (isogeny : Option (TSyntax `term) := none) : CommandElabM Unit :=
  certify name input independence proofs isogeny

/-- Parse an exact JSON witness into Lean syntax for programmatic certification. -/
def jsonInput (text : String) : CommandElabM (TSyntax `term) :=
  CertifyECData.jsonInput text

/-- JSON supplies the same record as direct Lean input; metadata is not a claim. -/
def certifyJson (name : Name) (text : String)
    (independence : Option (TSyntax `term) := none)
    (proofs : Option (TSyntax `term) := none)
    (isogeny : Option (TSyntax `term) := none) : CommandElabM Unit := atomic do
  let input ← jsonInput text
  certifyFields name input independence proofs isogeny
  if let .ok j := Json.parse text then
    if let .ok object := j.getObj? then
      let base := (← getCurrNamespace) ++ name.eraseMacroScopes
      let checkedCatalogueRank := (← getEnv).contains (base ++ `catalogue_rank)
      let checkedRank := (← getEnv).contains (base ++ `analytic_rank)
      let rankKeys := ["subject", "parameters", "rank", "coefficients", "arithmetic", "enclosure",
        "evaluator", "analytic_witness"]
      let localKeys := CurveDataJson.localReductionFields
      let algebraicKeys := if CurveDataJson.inlineAnalyticRankField j then [] else ["rank"]
      let contextual := ["rank", "analytic_rank", "abc_quality", "cm", "min_quad_twist_ainvs",
        "min_quad_twist_disc", "szpiro_ratio", "special_value", "prime", "p", "prec", "val", "unit"]
      let native := FieldCatalogue.columns.flatMap fun column =>
        column.paths.filterMap fun path =>
          path.json.head?.filter (fun key => !contextual.contains key)
      let extensions := FieldCatalogue.extensions.filterMap fun path =>
        match path.json with
        | [key] => if key == "analytic_witness" then none else some key
        | _ => none
      let known := native ++ extensions ++ ["schema", "local_invariants", "heights_evidence",
        "regulator_evidence", "padic_regulator", "real_period_evidence", "sha_an_evidence",
        "area_evidence", "faltings_height_evidence", "stable_faltings_height_evidence"] ++
        algebraicKeys ++ localKeys ++
        (if CurveDataJson.hasFlatStoredPadicRegulator j then
          ["p", "prec", "val", "unit"] else []) ++
        if localKeys.any (fun key => (CurveDataJson.optionalData j key).isSome) ||
            (CurveDataJson.optionalData j "adelic_gens").isSome ||
            (CurveDataJson.optionalData j "modell_image").isSome ||
            (CurveDataJson.optionalData j "adelic_image").isSome ||
            (CurveDataJson.optionalData j "elladic_image").isSome then ["prime"] else []
      let checkedAbcQuality := (← getEnv).contains (base ++ `abc_quality)
      let checkedCM := (← getEnv).contains (base ++ `cm)
      let checkedTwistEquation := (← getEnv).contains (base ++ `min_quad_twist_ainvs)
      let checkedTwistDiscriminant := (← getEnv).contains (base ++ `min_quad_twist_disc)
      let szpiroName ← catalogueFactName base `modifiedSzpiroRatio
      let checkedSzpiro := (← getEnv).contains szpiroName
      let checkedSpecialValue := (← getEnv).contains (base ++ `special_value_valid)
      let skipped := object.toList.filterMap fun (key, _) =>
        if known.contains key || (checkedRank && rankKeys.contains key) ||
            (checkedCatalogueRank && key == "analytic_rank") ||
            (checkedAbcQuality && ["abc_quality", "abc_quality_evidence"].contains key) ||
            (checkedCM && key == "cm") ||
            (checkedTwistEquation && key == "min_quad_twist_ainvs") ||
            (checkedTwistDiscriminant && key == "min_quad_twist_disc") ||
            (checkedSzpiro && ["szpiro_ratio", "szpiro_ratio_evidence"].contains key) ||
            (checkedSpecialValue && ["special_value", "special_value_evidence"].contains key)
          then none
        else some key
      unless skipped.isEmpty do
        logInfo m!"Unverified metadata (no claim emitted): {skipped}"

private def readJsonWitnessFile (file : TSyntax `str) : CommandElabM String := do
  let source := System.FilePath.mk (← read).fileName
  IO.FS.readFile (source.parent.getD "." / file.getString)

/-- Verify a supplied Lean witness. -/
syntax (name := certifyECTerm) "certify_ec " ident " from " term : command
/-- Read and verify a witness from an exact JSON file. -/
syntax (name := certifyECJson) "certify_ec " ident " from_json " str : command
/-- Read and verify a witness from an exact JSON string. -/
syntax (name := certifyECJsonString) "certify_ec " ident " from_json_string " str : command

/-- Elaborate a certificate from a Lean witness term. -/
@[command_elab certifyECTerm] def elabCertifyECTerm : CommandElab := fun stx => do
  let `(certify_ec $name:ident from $input:term) := stx | throwUnsupportedSyntax
  certify name.getId input

/-- Elaborate a certificate from a JSON witness file. -/
@[command_elab certifyECJson] def elabCertifyECJson : CommandElab := fun stx => do
  let `(certify_ec $name:ident from_json $file:str) := stx | throwUnsupportedSyntax
  certifyJson name.getId (← readJsonWitnessFile file)

/-- Elaborate a certificate from an inline JSON witness. -/
@[command_elab certifyECJsonString] def elabCertifyECJsonString : CommandElab := fun stx => do
  let `(certify_ec $name:ident from_json_string $text:str) := stx | throwUnsupportedSyntax
  certifyJson name.getId text.getString

-- The same optional proof clause is available for every input form.
/-- Verify a Lean witness and a proof of independence of its selected points. -/
syntax (name := certifyECTermIndependent)
  "certify_ec " ident " from " term " with_independence " term : command
/-- Verify a JSON file witness and a proof of independence of its selected points. -/
syntax (name := certifyECJsonIndependent)
  "certify_ec " ident " from_json " str " with_independence " term : command
/-- Verify an inline JSON witness and a proof of independence of its selected points. -/
syntax (name := certifyECJsonStringIndependent)
  "certify_ec " ident " from_json_string " str " with_independence " term : command

/-- Elaborate a Lean witness with an explicit point independence proof. -/
@[command_elab certifyECTermIndependent]
def elabCertifyECTermIndependent : CommandElab := fun stx => do
  let `(certify_ec $name:ident from $input:term with_independence $proof:term) := stx
    | throwUnsupportedSyntax
  certify name.getId input (some proof)

/-- Elaborate a JSON file witness with an explicit point independence proof. -/
@[command_elab certifyECJsonIndependent]
def elabCertifyECJsonIndependent : CommandElab := fun stx => do
  let `(certify_ec $name:ident from_json $file:str with_independence $proof:term) := stx
    | throwUnsupportedSyntax
  certifyJson name.getId (← readJsonWitnessFile file) (some proof)

/-- Elaborate an inline JSON witness with an explicit point independence proof. -/
@[command_elab certifyECJsonStringIndependent]
def elabCertifyECJsonStringIndependent : CommandElab := fun stx => do
  let `(certify_ec $name:ident from_json_string $text:str with_independence $proof:term) := stx
    | throwUnsupportedSyntax
  certifyJson name.getId text.getString (some proof)

/-- Input source for a certificate with a Lean proof attachment. -/
declare_syntax_cat certifyECProofInput
/-- Supply the raw witness as a Lean term. -/
syntax "from " term : certifyECProofInput
/-- Read the raw witness from an exact JSON file. -/
syntax "from_json " str : certifyECProofInput
/-- Supply the raw witness as inline exact JSON. -/
syntax "from_json_string " str : certifyECProofInput

/-- Verify a witness with Lean proofs about its equation and optional point independence. -/
syntax (name := certifyECProofs) "certify_ec " ident certifyECProofInput " with_proofs " term
  (" with_independence " term)? : command

/-- Resolve the selected input and elaborate its proof attachment in the same transaction. -/
@[command_elab certifyECProofs]
def elabCertifyECProofs : CommandElab := fun stx => do
  let `(certify_ec $name:ident $source:certifyECProofInput with_proofs $facts:term
      $[with_independence $independence:term]?) := stx | throwUnsupportedSyntax
  match source with
  | `(certifyECProofInput| from $input:term) =>
    certify name.getId input independence (some facts)
  | `(certifyECProofInput| from_json $file:str) =>
    certifyJson name.getId (← readJsonWitnessFile file) independence (some facts)
  | `(certifyECProofInput| from_json_string $text:str) =>
    certifyJson name.getId text.getString independence (some facts)
  | _ => throwUnsupportedSyntax

/-- Verify the degree-two edge with a supplied typed proof for the decoded target. -/
syntax (name := certifyECIsogeny) "certify_ec " ident certifyECProofInput " with_isogeny " term
  (" with_proofs " term)? (" with_independence " term)? : command

/-- Elaborate a rational isogeny proof in the shared verification transaction. -/
@[command_elab certifyECIsogeny]
def elabCertifyECIsogeny : CommandElab := fun stx => do
  let `(certify_ec $name:ident $source:certifyECProofInput with_isogeny $iso:term
      $[with_proofs $facts:term]? $[with_independence $independence:term]?) := stx
    | throwUnsupportedSyntax
  match source with
  | `(certifyECProofInput| from $input:term) =>
    certify name.getId input independence facts (some iso)
  | `(certifyECProofInput| from_json $file:str) =>
    certifyJson name.getId (← readJsonWitnessFile file) independence facts (some iso)
  | `(certifyECProofInput| from_json_string $text:str) =>
    certifyJson name.getId text.getString independence facts (some iso)
  | _ => throwUnsupportedSyntax

end VerifiedLmfdb.CertifyEC
