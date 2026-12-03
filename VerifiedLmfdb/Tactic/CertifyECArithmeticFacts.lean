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

private def modularFactsTerm (base : Name) (curve : Ident) : CommandElabM (TSyntax `term) := do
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
    `(some ⟨$values, by
      intro M row hrow
      have he : ∀ A : Modularity.ArithmeticModularRealization $curve, A.level = $n := $levelProof
      rw [he M]
      exact Certification.factorization_of_prime_exponent_check _ _ _
        (List.all_eq_true.mp $hv row hrow)⟩)
  else `(none)
  `(({
    conductor := $conductor
    rootNumber := $rootNumber
    conductorValuations := $exponents } : ModularArithmeticFacts $curve))

private def minimalModelFactsTerm (base : Name) (curve : Ident) : CommandElabM (TSyntax `term) := do
  let env ← getEnv
  unless env.contains (base ++ `minimality_valid) do return ← `(none)
  let m := rootIdent (base ++ `minimality)
  let hm := rootIdent (base ++ `minimality_valid)
  let hglobal := rootIdent (base ++ `global_minimal)
  let minimality := rootIdent (base ++ `global_minimality_fact)
  let absD ← if env.contains (base ++ `minimal_discriminant_abs) then
    `(some (DiscriminantFact.ofMinimality $minimality
      $(rootIdent (base ++ `claimed_minimal_discriminant_abs))
      $(rootIdent (base ++ `abs_discriminant_value_valid))))
  else `(none)
  let semistable ← if env.contains (base ++ `semistable) then
    `(some (SemistableFact.ofMinimality $minimality $(rootIdent (base ++ `claimed_semistable))
      $(rootIdent (base ++ `semistable_value_valid))))
  else `(none)
  let squarefree ← if env.contains (base ++ `squarefree_discriminant) then
    `(some (SquarefreeDiscriminantFact.ofFactorization $minimality $m $hm
      $(rootIdent (base ++ `claimed_squarefree_discriminant))
      $(rootIdent (base ++ `squarefree_discriminant_value_valid))))
  else `(none)
  let numBadPrimes ← simpleArithmeticFact base `claimed_num_bad_primes `num_bad_primes
  let badPrimes ← if env.contains (base ++ `bad_reduction_primes) then
    let hv := rootIdent (base ++ `bad_primes_value_valid)
    `(some ⟨$(rootIdent (base ++ `claimed_bad_primes)), ($hv).1,
      $(rootIdent (base ++ `bad_primes)), $(rootIdent (base ++ `bad_reduction_primes))⟩)
  else `(none)
  let localRows ← if env.contains (base ++ `local_invariants) then
    let values := rootIdent (base ++ `claimed_local_invariants)
    let hrows := rootIdent (base ++ `local_invariants)
    `(some ⟨($values).map (fun row => ({
        prime := row.prime
        discriminantValuation := row.discriminantValuation
        jDenominatorValuation := row.jDenominatorValuation
        reductionType := row.reductionType } : LocalReductionClaim)), by
      intro row hr
      obtain ⟨input, hinput, hEq⟩ := List.mem_map.mp hr
      subst row
      exact ⟨rfl, rfl, rfl, rfl, $hrows input hinput⟩⟩)
  else `(none)
  let kodaira ← if env.contains (base ++ `kodaira_symbols) then
    `(checkedKodairaFacts $curve $(rootIdent (base ++ `claimed_local_invariants))
      $(rootIdent (base ++ `kodaira_symbols)))
  else `([])
  let localRootNumbers ← if env.contains (base ++ `local_root_numbers) then
    `(checkedLocalRootNumberFacts $curve $(rootIdent (base ++ `claimed_local_invariants))
      $(rootIdent (base ++ `localData)) $hglobal $(rootIdent (base ++ `local_data_valid))
      $(rootIdent (base ++ `local_root_numbers)))
  else `([])
  `(some ({
    minimality := ⟨$m, $hm, $hglobal⟩
    minimalDiscriminantAbs := $absD
    semistable := $semistable
    squarefreeDiscriminant := $squarefree
    badPrimes := $badPrimes
    numBadPrimes := $numBadPrimes
    localRows := $localRows
    kodaira := $kodaira
    localRootNumbers := $localRootNumbers } : MinimalModelArithmeticFacts $curve))

/-- Package verified values and their proofs without retaining unchecked local fields. -/
def arithmeticFactsTerm (base : Name) (curve : Ident) : CommandElabM (TSyntax `term) := do
  let witness := rootIdent (base ++ `witness)
  let minimalModel ← minimalModelFactsTerm base curve
  let env ← getEnv
  let tamagawa ← if env.contains (base ++ `tamagawa_numbers) then
    `(checkedTamagawaFacts $curve $(rootIdent (base ++ `claimed_local_invariants))
      $(rootIdent (base ++ `tamagawa_numbers)))
  else `([])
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
    `(some (DirichletCoefficientsFact.ofModelCoefficients $nonsingular $m $hm
      ($(rootIdent (base ++ `result))).coefficients (by decide +kernel)))
  else if env.contains (base ++ `dirichlet_coefficients) then
    `(some (DirichletCoefficientsFact.ofModelCoefficients $nonsingular $m $hm
      $(rootIdent (base ++ `claimed_dirichlet_coefficients))
      $(rootIdent (base ++ `dirichlet_coefficients_value_valid))))
  else `(none)
  let modular ← modularFactsTerm base curve
  `(({
    minimalModel := $minimalModel
    tamagawa := $tamagawa
    localData := $localData
    potentialGoodReduction := $pgr
    primeCoefficients := $ap
    dirichletCoefficients := $an
    modular := $modular } : ArithmeticFacts $curve))

end VerifiedLmfdb.CertifyEC
