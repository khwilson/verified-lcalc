/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.KnowlFacts
public import VerifiedLmfdb.Verification.Support.Arithmetic
public import VerifiedLmfdb.Tactic.CertifyECCommon

/-! # Assemble checked arithmetic fields

Reuse the kernel-checked declarations from the existing certificate pipeline.
Modular facts take an explicit realization argument.
-/

public meta section

namespace VerifiedLmfdb.CertifyEC

open Lean Elab Command EllipticCurve

private def simpleArithmeticFact (base value proof : Name) : CommandElabM (TSyntax `term) := do
  if (← getEnv).contains (base ++ proof) then
    `(some ⟨$(rootIdent (base ++ value)), $(rootIdent (base ++ proof))⟩)
  else
    `(none)

private def modularFactsTerm (base : Name) (curve : Ident) (bad : TSyntax `term) :
    CommandElabM (Array (Name × TSyntax `term)) := do
  let env ← getEnv
  let gm := rootIdent (base ++ `global_minimal)
  let data := rootIdent (base ++ `localData)
  let hdata := rootIdent (base ++ `local_data_valid)
  let n := rootIdent (base ++ `claimed_conductor)
  let w := rootIdent (base ++ `claimed_root_number)
  let hn := rootIdent (base ++ `conductor_claim_valid)
  let hw := rootIdent (base ++ `root_number_claim_valid)
  let levelProof ← `(fun M =>
    (M.wildLevel_eq $gm $data $hdata).trans ((wildLevel_eq_fast $curve $data).trans $hn))
  let conductor ← if env.contains (base ++ `conductor) then
    `(some ⟨$n, $levelProof⟩)
  else `(none)
  let rootNumber ← if env.contains (base ++ `root_number) then
    `(some ⟨$w, fun M =>
      (M.wildSign_eq $gm $data $hdata).trans ((wildSign_eq_fast $curve $data $hdata).trans $hw)⟩)
  else `(none)
  let exponents ← if env.contains (base ++ `conductor_valuation) then
    let values := rootIdent (base ++ `claimed_conductor_valuations)
    let hv := rootIdent (base ++ `conductor_valuation_value_valid)
    `(PrimeRowsFact.ofRows LocalValueFact.prime
      (checkedConductorValuations (curve := $curve) $values (by
      intro row hrow
      have hp := List.all_eq_true.mp $hv row hrow
      refine ⟨(Certification.factorization_of_prime_exponent_check _ _ _ hp).1, ?_⟩
      intro M
      have he : ∀ A : Modularity.ArithmeticModularRealization $curve, A.level = $n := $levelProof
      rw [he M]
      exact (Certification.factorization_of_prime_exponent_check _ _ _ hp).2)) $bad)
  else `(none)
  pure #[(`conductor, conductor), (`rootNumber, rootNumber),
    (`conductorValuation, exponents)]

private def minimalModelFactsTerm (base : Name) (curve : Ident)
    (badReduction : TSyntax `term) :
    CommandElabM (Array (Name × TSyntax `term)) := do
  let env ← getEnv
  unless env.contains (base ++ `minimality_valid) do return #[]
  let m := rootIdent (base ++ `minimality)
  let hm := rootIdent (base ++ `minimality_valid)
  let hglobal := rootIdent (base ++ `global_minimal)
  let minimality := rootIdent (base ++ `global_minimality_fact)
  let squarefree ← if env.contains (base ++ `squarefree_discriminant) then
    `(some (SquarefreeDiscriminantFact.ofFactorization $minimality $m $hm
      $(rootIdent (base ++ `claimed_squarefree_discriminant))
      $(rootIdent (base ++ `squarefree_discriminant_value_valid))))
  else `(none)
  let localSlots ← #[ (`localPrimes, ``checkedLocalPrimes),
      (`discriminantValuation, ``checkedDiscriminantValuations),
      (`jInvariantDenominatorValuation, ``checkedJDenominatorValuations),
      (`reductionType, ``checkedReductionTypes)].mapM fun (slot, constructor) => do
    let fact ← if env.contains (base ++ `local_invariants) then
      let values := rootIdent (base ++ `claimed_local_invariants)
      let hrows := rootIdent (base ++ `local_invariants)
      `(PrimeRowsFact.ofRows LocalValueFact.prime
        ($(rootIdent constructor) (curve := $curve) $values $hrows) $badReduction)
    else `(none)
    pure (slot, fact)
  let kodaira ← if env.contains (base ++ `kodaira_symbols) then
    `(checkedKodairaFacts $curve $(rootIdent (base ++ `claimed_local_invariants))
      $(rootIdent (base ++ `kodaira_symbols)))
  else `([])
  let rootNumberFacts ← if env.contains (base ++ `local_root_numbers) then
    let transcripts := rootIdent (base ++ `localData)
    let rows := rootIdent (base ++ `claimed_local_invariants)
    let sound := rootIdent (base ++ `local_root_numbers)
    `(PrimeRowsFact.ofRows (fun (row : LocalRootNumberFact $curve $transcripts) => row.prime.val)
      (checkedLocalRootNumberFacts $curve $rows $transcripts $hglobal $sound) $badReduction)
  else `(none)
  pure <| #[(`minimalityTranscript, ← `(some ⟨$m, $hm, $hglobal⟩)),
    (`squarefreeDiscriminant, squarefree),
    (`kodairaSymbols, ←
      `(PrimeRowsFact.ofRows (fun (row : LocalKodairaFact $curve) => row.prime.val)
        $kodaira $badReduction)),
    (`localRootNumbers, rootNumberFacts)] ++ localSlots

/-- Reconstruct the shared typed bad-reduction evidence from checked declarations. -/
def badReductionFactsTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let env ← getEnv
  let numBadPrimes ← simpleArithmeticFact base `claimed_num_bad_primes `num_bad_primes
  let badPrimes ← if env.contains (base ++ `bad_reduction_primes) then
    let hv := rootIdent (base ++ `bad_primes_value_valid)
    `(some ⟨$(rootIdent (base ++ `claimed_bad_primes)), ($hv).1,
      $(rootIdent (base ++ `bad_primes)), $(rootIdent (base ++ `bad_reduction_primes))⟩)
  else `(none)
  if env.contains (base ++ `global_minimality_fact) then
    let minimality := rootIdent (base ++ `global_minimality_fact)
    `(BadReductionFact.ofChecked $minimality $badPrimes $numBadPrimes)
  else `(none)

/-- Collect the intrinsic local factors that were individually checked. -/
def tamagawaRowsTerm (base : Name) (curve : Ident) : CommandElabM (TSyntax `term) := do
  let env ← getEnv
  if env.contains (base ++ `tamagawa_numbers) then
    `(checkedTamagawaFacts $curve $(rootIdent (base ++ `claimed_local_invariants))
      $(rootIdent (base ++ `tamagawa_numbers)))
  else `([])

/-- Package verified values and their proofs without retaining unchecked local fields. -/
def arithmeticFactsTerm (base : Name) (curve : Ident) :
    CommandElabM (Array (Name × TSyntax `term)) := do
  let witness := rootIdent (base ++ `witness)
  let env ← getEnv
  let badReduction ← badReductionFactsTerm base
  let minimalModel ← minimalModelFactsTerm base curve badReduction
  let tamagawa ← tamagawaRowsTerm base curve
  let localData ← simpleArithmeticFact base `localData `local_data_valid
  let pgr ← if env.contains (base ++ `potential_good_reduction) then
    `(some (PotentialGoodReductionFact.ofDenominator (curve := $curve)
      $(rootIdent (base ++ `claimed_potential_good_reduction))
      $(rootIdent (base ++ `potential_good_reduction_value_valid))))
  else `(none)
  let nonsingular := rootIdent (base ++ `nonsingular)
  let ap ← if (← optionalInput (base ++ `witness) `primeCoefficients).isSome then
    `(some (PrimeCoefficientsFact.ofTraceCheck $nonsingular
      (($witness).primeCoefficients.getD []) $(rootIdent (base ++ `prime_coefficients_valid))))
  else `(none)
  let m := rootIdent (base ++ `minimality)
  let hm := rootIdent (base ++ `minimality_valid)
  let an ← if env.contains (base ++ `l_function_coefficients) &&
      !env.contains (base ++ `dirichlet_coefficients) then
    `(some ⟨($(rootIdent (base ++ `result))).coefficients,
      $(rootIdent (base ++ `l_function_coefficients))⟩)
  else if env.contains (base ++ `dirichlet_coefficients) then
    `(some (DirichletCoefficientsFact.ofModelCoefficients $nonsingular $m $hm
      $(rootIdent (base ++ `claimed_dirichlet_coefficients))
      $(rootIdent (base ++ `dirichlet_coefficients_value_valid))))
  else `(none)
  let modular ← modularFactsTerm base curve badReduction
  let tamagawaFacts ←
    `(PrimeRowsFact.ofRows (fun (row : LocalTamagawaFact $curve) => row.prime.val)
      $tamagawa $badReduction)
  pure <| #[(`tamagawaNumbers, tamagawaFacts), (`localTranscripts, localData),
    (`badReduction, badReduction),
    (`potentialGoodReduction, pgr), (`primeCoefficients, ap),
    (`dirichletCoefficients, an)] ++ minimalModel ++ modular

end VerifiedLmfdb.CertifyEC
