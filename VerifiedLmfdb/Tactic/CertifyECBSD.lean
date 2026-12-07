/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyECArithmeticFacts
public import VerifiedLmfdb.Verification.Tate.TamagawaProduct
public import VerifiedLmfdb.Verification.AnalyticSha
public import VerifiedLmfdb.Verification.RealPeriodOneRoot
import VerifiedLmfdb.Verification.StoredInvariants

/-! Check raw period and BSD quotient reports against proofs for the same equation. -/

public meta section

namespace VerifiedLmfdb.CertifyEC
open Lean Elab Command Meta

private def validateEnclosureRadius (base label : Name)
    (report : Option (TSyntax `term)) : CommandElabM Unit := do
  if let some raw := report then
    checked (base ++ label)
      (← `(0 ≤ ($raw : DecimalEnclosureClaim).error.getD 0))
      (← `(by decide +kernel))

private def checkEnclosureReport (base : Name) (label : Name)
    (report : Option (TSyntax `term)) (fact : TSyntax `term) : CommandElabM Unit := do
  if let some raw := report then
    checked (base ++ label)
      (← `(let report : DecimalEnclosureClaim := $raw
        report.reported = ($fact).reported ∧
          report.error.getD ($fact).error.val = ($fact).error.val))
      (← `(by constructor <;> first | rfl | decide +kernel))

private def finiteRealPeriodFact (base : Name) (curve : Ident) (finite : TSyntax `term)
    (verifier : Ident) (enclosureSuffix validSuffix : Name)
    (report : Option (TSyntax `term)) (hasAttachment : Bool) :
    CommandElabM (Option (TSyntax `term)) := do
  let some raw := report |
    if hasAttachment then return none
    else throwError "Finite real-period evidence needs a reported real_period"
  unless (← getEnv).contains (base ++ `global_minimality_fact) do
    if hasAttachment then return none
    else throwError "Finite real-period evidence needs checked global minimality"
  let minimality := rootIdent (base ++ `global_minimality_fact)
  let enclosureName := base ++ enclosureSuffix
  let enclosure := rootIdent enclosureName
  emit (← `(def $enclosure : Option (RealPeriodFact $curve) :=
    let claim : DecimalEnclosureClaim := $raw
    ($verifier $minimality $finite claim.reported
      (claim.error.getD 0)).toOption))
  let result ← liftTermElabM <| withTransparency .all <| whnf
    (mkConst enclosureName)
  unless result.isAppOf ``Option.some do
    unless hasAttachment do
      logInfo m!"Unverified {base} real period: the finite brackets or requested radius failed"
    return none
  let valid := rootIdent (base ++ validSuffix)
  checked (base ++ validSuffix)
    (← `(($enclosure).isSome = true)) (← `(by decide +kernel))
  some <$> `(($enclosure).get $valid)

private def certifyRealPeriod (base : Name) (curve : Ident)
    (attachment : Option Ident) : CommandElabM Unit := do
  -- Normalize the closed rational AGM replay within this command.
  let replayOptions (opts : Options) := maxRecDepth.set opts (max 6000 (maxRecDepth.get opts))
  withScope (fun scope => { scope with opts := replayOptions scope.opts }) do
    let report ← optionalInput (base ++ `witness) `realPeriod
    validateEnclosureRadius base `real_period_error_nonnegative report
    let attached ← attachedFact attachment `realPeriod
    let three ← optionalInput (base ++ `witness) `realPeriodThreeRoots
    let one ← optionalInput (base ++ `witness) `realPeriodOneRoot
    let checkedFinite ← match three, one with
      | some _, some _ => throwError "Supply at most one finite real-period witness"
      | some finite, none =>
        finiteRealPeriodFact base curve finite
          (rootIdent ``verifyRealPeriodThreeRoots) `real_period_three_root_enclosure
          `real_period_three_roots_valid report attached.isSome
      | none, some finite =>
        finiteRealPeriodFact base curve finite
          (rootIdent ``verifyRealPeriodOneRoot) `real_period_one_root_enclosure
          `real_period_one_root_valid report attached.isSome
      | none, none => pure none
    let some fact := checkedFinite <|> attached |
      if report.isSome && three.isNone && one.isNone then
        logInfo m!"Unverified {base} real period: supply a proved enclosure or a finite witness"
      return

    checkEnclosureReport base `real_period_report_matches report fact
    let name := rootIdent (← catalogueFactName base `realPeriod)
    emit (← `(def $name : RealPeriodFact $curve := $fact))

private def tamagawaFromRows (base : Name) (curve : Ident) :
    CommandElabM (Option (TSyntax `term)) := do
  unless (← getEnv).contains (base ++ `bad_reduction_primes) do return none
  let bad ← badReductionFactsTerm base
  let rows ← tamagawaRowsTerm base curve
  let candidate ← `(do
    let bad ← ($bad : Option (BadReductionFact $curve))
    let rows : List (LocalTamagawaFact $curve) := $rows
    (verifyTamagawaProduct bad rows (rows.map LocalTamagawaFact.value).prod).toOption)
  if (← getEnv).contains (base ++ `tamagawa_number_fact) then
    let valid := base ++ `tamagawa_product_terminal_valid
    checked valid (← `(($candidate).isSome = true)) (← `(by decide +kernel))
    some <$> `(($candidate).get $(rootIdent valid))
  else if ← hasOptionalProof candidate `tamagawaProduct then
    some <$> `(($candidate).get (by rfl))
  else return none

private def tamagawaOneFromTranscript (base : Name) (curve : Ident) :
    CommandElabM (Option (TSyntax `term)) := do
  unless (← getEnv).contains (base ++ `minimality_valid) do return none
  let m := rootIdent (base ++ `minimality)
  let hm := rootIdent (base ++ `minimality_valid)
  let support ← `(($m).primes.all (EllipticCurve.supportsTamagawaOne $curve))
  unless ← hasOptionalProof (← `(if $support then some () else none)) `tamagawaProduct do
    return none
  let check := base ++ `tamagawa_product_one_valid
  checked check (← `($support = true)) (← `(by decide +kernel))
  some <$> `((⟨1, EllipticCurve.tamagawaProduct_eq_one_of_supported_primes $curve ($m).primes
    (fun p hp hd => (Certification.minimal_prime_mem_iff $curve $m $hm p).mpr ⟨hp, hd⟩)
    $(rootIdent check)⟩ : TamagawaProductFact $curve))

/-- Check the product after the local factors and bad-prime roster have been verified. -/
def certifyTamagawaProduct (base : Name) : CommandElabM Unit := do
  let curve := rootIdent (base ++ `curve)
  let name := base ++ `integral_proofs
  let attachment := if (← getEnv).contains name then some (rootIdent name) else none
  let report ← optionalInput (base ++ `witness) `tamagawaProduct
  let attached ← attachedFact attachment `tamagawaProduct
  let fact ← if let some fact := attached then pure fact else do
    unless report.isSome do return
    if let some fact ← tamagawaOneFromTranscript base curve then pure fact
    else if let some fact ← tamagawaFromRows base curve then pure fact
    else
      logInfo m!"Unverified {base} Tamagawa product: supply complete checked factors"
      return
  if let some value := report then
    checked (base ++ `tamagawa_product_report_matches)
      (← `((($fact).value : Nat) = $value)) (← `(by first | rfl | decide +kernel))
  let name := rootIdent (← catalogueFactName base `tamagawaProduct)
  emit (← `(def $name : TamagawaProductFact $curve := $fact))
  if attached.isNone then auditAxioms name.getId

/-- Check a finite comparison even when its data projections mention local proof arguments.
The fallback gives the kernel the same decision proof without requiring syntactic closure. -/
private def kernelComparison : CommandElabM (TSyntax `term) :=
  `(by
    first
    | decide +kernel
    | run_tac
        let goal ← Lean.Elab.Tactic.getMainGoal
        goal.withContext do
          goal.assign (← Lean.Meta.mkDecideProof (← goal.getType))
        Lean.Elab.Tactic.replaceMainGoal [])

private def composeAnalyticSha (base : Name) (curve : Ident) (report value : TSyntax `term)
    (facts : Array (Name × TSyntax `term)) : CommandElabM (Option (TSyntax `term)) := do
  let lookup (slot : Name) : CommandElabM (TSyntax `term) :=
    match facts.find? (fun entry => entry.1 == slot) with
    | some entry => pure entry.2
    | none => `(none)
  let hl ← lookup `specialValue
  let ht ← lookup `torsionOrder
  let hp ← lookup `realPeriod
  let hr ← lookup `regulator
  let hc ← lookup `tamagawaProduct
  let inputs ← `(do
    let leading ← ($hl : Option (SpecialLValueFacts $curve))
    let torsion ← ($ht : Option (TorsionOrderFact $curve))
    let period ← ($hp : Option (RealPeriodFact $curve))
    let regulator ← ($hr : Option (RegulatorFact (($curve).baseChange ℚ)))
    let tamagawa ← ($hc : Option (TamagawaProductFact $curve))
    pure (leading, torsion, period, regulator, tamagawa))
  unless ← hasOptionalProof inputs `analyticSha do return none
  let leading ← `(($hl : Option (SpecialLValueFacts $curve)).get (by rfl))
  let torsion ← `(($ht : Option (TorsionOrderFact $curve)).get (by rfl))
  let period ← `(($hp : Option (RealPeriodFact $curve)).get (by rfl))
  let regulator ← `(($hr : Option (RegulatorFact (($curve).baseChange ℚ))).get (by rfl))
  let tamagawa ← `(($hc : Option (TamagawaProductFact $curve)).get (by rfl))
  let claim := rootIdent (base ++ `sha_an_claim)
  emit (← `(def $claim : DecimalEnclosureClaim := $report))
  let valid := base ++ `sha_an_report_matches
  checked valid (← `(decide (AnalyticShaFact.Valid $leading $torsion $period $regulator $tamagawa
    ($claim).reported (($claim).error.getD 0)) = true)) (← kernelComparison)
  some <$> `(AnalyticShaFact.ofValid $leading $torsion $period $regulator $tamagawa $value
    ($claim).reported (($claim).error.getD 0) (of_decide_eq_true $(rootIdent valid)))

private def checkAttachedSha (base : Name) (fact : TSyntax `term)
    (report value : Option (TSyntax `term)) (exactValue : Bool) : CommandElabM Unit := do
  if let some n := value then
    checked (base ++ `sha_value_matches) (← `(($fact).value = $n))
      (← `(by first | rfl | decide +kernel))
  if let some raw := report then
    -- With exact identification the quotient is the natural center itself.
    let radius ← if exactValue then `((0 : ℚ)) else `(($fact).error.val)
    checked (base ++ `sha_an_report_matches)
      (← `(let claim : DecimalEnclosureClaim := $raw
        $radius + |(($fact).value : ℚ) - claim.reported| ≤
          claim.error.getD ($fact).error.val))
      (← kernelComparison)

/-- Check either strict tightness or its complement by kernel reduction. The radius may
come from a previous certificate with local proof arguments, so syntactic closure of
the comparison is not required. -/
private def checkShaRadius (base : Name) (fact : TSyntax `term) : CommandElabM Bool := do
  let kernelProof ← kernelComparison
  let saved ← get
  try
    checked (base ++ `sha_radius_lt_one) (← `(($fact).error.val < 1)) kernelProof
    return true
  catch _ =>
    set saved
    checked (base ++ `sha_radius_ge_one) (← `(1 ≤ ($fact).error.val)) kernelProof
    return false

/-- Check analytic Sha after the arithmetic and numerical prerequisite facts have been assembled. -/
def certifyAnalyticSha (base : Name) (curve : Ident)
    (facts : Array (Name × TSyntax `term)) : CommandElabM Unit := do
  let w := base ++ `witness
  let report ← optionalInput w `analyticSha
  let value ← optionalInput w `sha
  let primes ← optionalInput w `shaPrimes
  let attachment := base ++ `integral_proofs
  let proofs := if (← getEnv).contains attachment then some (rootIdent attachment) else none
  let attached ← attachedFact proofs `analyticSha
  unless report.isSome || value.isSome || primes.isSome || attached.isSome do return
  let replayOptions (opts : Options) := maxRecDepth.set opts (max 6000 (maxRecDepth.get opts))
  withScope (fun scope => { scope with opts := replayOptions scope.opts }) do
    validateEnclosureRadius base `sha_an_error_nonnegative report
    let support ← primes.mapM fun ps => do
      let supplied := rootIdent (base ++ `reported_sha_primes)
      emit (← `(def $supplied : List Nat := $ps))
      checked (base ++ `sha_primes_distinct) (← `(($supplied).Nodup)) (← `(by decide +kernel))
      pure supplied
    if let some n := value then
      let supplied := rootIdent (base ++ `reported_sha)
      emit (← `(def $supplied : Nat := $n))
      checked (base ++ `sha_positive) (← `(0 < $supplied)) (← `(by decide +kernel))
      if let some ps := support then
        checked (base ++ `sha_prime_report_matches)
          (← `(($ps).toFinset = ($supplied).primeFactors)) (← `(by decide +kernel))
    let fact ← match attached, report, value with
      | some fact, _, _ => pure (some fact)
      | none, some report, some value => composeAnalyticSha base curve report value facts
      | _, _, _ => pure none
    let some fact := fact |
      logInfo m!"Unverified {base} analytic BSD quotient: supply a natural value and checked \
        factor enclosures or a proved attachment"
      return
    let exact := base ++ `sha_exact
    let canIdentify ← match attached with
      | none => pure false
      | some _ => do
        if ← hasOptionalProof (← `(($fact).exact_eq)) exact then checkShaRadius base fact
        else pure false
    if attached.isSome then checkAttachedSha base fact report value canIdentify
    if let some order ← optionalInput w `catalogueAnalyticRank then
      checked (base ++ `sha_an_order_matches)
        (← `((($fact).order : Nat) = $order)) (← `(by first | rfl | decide +kernel))
    let fact ← match canIdentify, support with
      | true, some ps => do
        let supportMatches := base ++ `sha_primes_match_value
        checked supportMatches (← `(($ps).toFinset = ($fact).value.primeFactors))
          (← kernelComparison)
        `({ $fact with primes := some ⟨($ps).toFinset, $(rootIdent supportMatches)⟩ })
      | true, none => pure fact
      | false, _ => `({ $fact with primes := none })
    let name := rootIdent (← catalogueFactName base `analyticSha)
    emit (← `(def $name : AnalyticShaFact $curve := $fact))
    auditAxioms name.getId
    unless canIdentify do
      if support.isSome then
        logInfo m!"Unverified {base} sha_primes: supply exact Sha equality and radius below one"
      return
    let proof := base ++ `sha_exact_proof_present
    let tight := base ++ `sha_radius_lt_one
    checked proof (← `(($name).exact_eq.isSome = true)) (← `(by rfl))
    checked exact
      (← `(∀ m : Modularity.ArithmeticModularRealization $curve,
        Nat.card (($curve).baseChange ℚ).sha = ($name).value))
      (← `(fun m => ($name).card_eq m $(rootIdent proof) $(rootIdent tight)))
    if ← hasOptionalProof (← `(($name).primes)) `shaPrimes then
      let supplied := base ++ `sha_primes_present
      checked supplied (← `(($name).primes.isSome = true)) (← `(by rfl))
      checked (base ++ `sha_primes_exact)
        (← `(∀ m : Modularity.ArithmeticModularRealization $curve,
          (($name).primes.get $(rootIdent supplied)).val =
            (Nat.card (($curve).baseChange ℚ).sha).primeFactors))
        (← `(fun m => ($name).primes_eq m $(rootIdent proof) $(rootIdent tight)
          $(rootIdent supplied)))

/-- Check the submitted period before the final analytic and arithmetic dispatch. -/
def certifyBSDFacts (base : Name) (attachment : Option Ident) : CommandElabM Unit := do
  let curve := rootIdent (base ++ `curve)
  certifyRealPeriod base curve attachment

end VerifiedLmfdb.CertifyEC
