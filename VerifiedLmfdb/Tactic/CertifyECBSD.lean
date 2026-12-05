/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyECArithmeticFacts
public import VerifiedLmfdb.Verification.Tate.TamagawaProduct
public import VerifiedLmfdb.Verification.Support.BSDQuotient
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
  if ← hasOptionalProof candidate `tamagawaProduct then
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

private def validateShaReports (base : Name)
    (report value primes : Option (TSyntax `term)) :
    CommandElabM (Option (Ident × TSyntax `term)) := do
  let support ← if let some ps := primes then do
    let supplied := rootIdent (base ++ `reported_sha_primes)
    emit (← `(def $supplied : List Nat := $ps))
    checked (base ++ `sha_primes_distinct) (← `(($supplied).Nodup)) (← `(by decide +kernel))
    pure (some supplied)
  else pure none
  let some value := value | return none
  let n := rootIdent (base ++ `reported_sha)
  emit (← `(def $n : Nat := $value))
  checked (base ++ `sha_positive) (← `(0 < $n)) (← `(by decide +kernel))
  if let some raw := report then
    checked (base ++ `sha_report_consistent)
      (← `(let raw : DecimalEnclosureClaim := $raw
        if let some error := raw.error then |raw.reported - ($n : ℚ)| + error < 1 / 2
        else True))
      (← `(by dsimp only; first | decide +kernel | trivial))
  let support ← if let some ps := support then do
    let name := base ++ `sha_prime_report_matches
    checked name (← `(($ps).toFinset = ($n).primeFactors)) (← `(by decide +kernel))
    `(some ⟨($ps).toFinset, $(rootIdent name)⟩)
  else `(none)
  return some (n, support)

private def certifyRoundedSha (base : Name) (curve : Ident) (analytic : Ident)
    (n : Ident) (support : TSyntax `term) (report : Option (TSyntax `term)) :
    CommandElabM Unit := do
  let rounds := base ++ `sha_rounds
  let proof ← if report.isSome then
    let agreement := rootIdent (base ++ `sha_an_report_matches)
    `(by
      first
      | decide +kernel
      | rw [← ($agreement).1, ← ($agreement).2]
        simp only [Option.getD_some]
        decide +kernel)
  else `(by decide +kernel)
  checked rounds
    (← `(|($analytic).reported - ($n : ℚ)| + ($analytic).error.val < 1 / 2))
    proof
  let rounded := rootIdent (← catalogueFactName base `sha)
  emit (← `(def $rounded : RoundedAnalyticShaFact $curve :=
    ⟨$analytic, $n, $(rootIdent (base ++ `sha_positive)), $(rootIdent rounds), $support⟩))

private def certifyAnalyticSha (base : Name) (curve : Ident)
    (attachment : Option Ident) : CommandElabM Unit := do
  let w := base ++ `witness
  let report ← optionalInput w `analyticSha
  validateEnclosureRadius base `sha_an_error_nonnegative report
  let value ← optionalInput w `sha
  let primes ← optionalInput w `shaPrimes
  let rounded ← validateShaReports base report value primes
  let some fact ← attachedFact attachment `analyticSha |
    if report.isSome || value.isSome || primes.isSome then
      logInfo m!"Unverified {base} analytic BSD quotient: supply a proved enclosure"
    return
  if let some order ← optionalInput w `catalogueAnalyticRank then
    checked (base ++ `sha_an_order_matches)
      (← `((($fact).order : Nat) = $order)) (← `(by first | rfl | decide +kernel))
  let analytic := rootIdent (← catalogueFactName base `analyticSha)
  emit (← `(def $analytic : AnalyticShaFact $curve := $fact))
  checkEnclosureReport base `sha_an_report_matches report (← `($analytic))
  if let some (n, support) := rounded then
    certifyRoundedSha base curve analytic n support report
  else if primes.isSome then
    logInfo m!"Unverified {base} sha_primes: supply the rounded quotient sha"

/-- Check the submitted period and analytic quotient claims. -/
def certifyBSDFacts (base : Name) (attachment : Option Ident) : CommandElabM Unit := do
  let curve := rootIdent (base ++ `curve)
  certifyRealPeriod base curve attachment
  certifyAnalyticSha base curve attachment

end VerifiedLmfdb.CertifyEC
