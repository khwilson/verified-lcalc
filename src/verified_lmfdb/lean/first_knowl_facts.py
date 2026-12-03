"""Reapply the guarded #175 Fact/constructor migration after rebasing."""

from pathlib import Path

from verified_lmfdb.paths import checkout

NEW_FILES: dict[str, str] = {
    "VerifiedLmfdb/Certificate/Facts.lean": """\
/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.EllipticCurve.Tate.PotentialGoodReductionSpec
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-! # Knowl-keyed checked facts

Each record contains the reported data and one `correct` field about the indexed curve.
The first migration group covers `ec.discriminant`, `ec.semistable` and four column-named
outputs without a dedicated curve-page knowl in the pinned LMFDB templates. Coefficient lists
certify supplied indices; they assert neither primality nor completeness of prime support.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve

/-- Checked global minimality of the indexed integral equation
(`ec.q.minimal_weierstrass_equation`). The equation is the indexed data. -/
structure GlobalMinimalityFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] : Type where
  /-- The equation is globally minimal over the rational integers. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ)

/-- The absolute discriminant of a checked globally minimal equation (`ec.discriminant`). -/
structure DiscriminantFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The absolute minimal discriminant. -/
  value : ℕ
  /-- The equation is globally minimal and its absolute discriminant is the reported value. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ curve.Δ.natAbs = value

/-- The truth value of semistability of the rational curve (`ec.semistable`). -/
structure SemistableFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Whether the curve has everywhere good or multiplicative reduction. -/
  value : Bool
  /-- Equivalence with the intrinsic semistability predicate. -/
  correct : IsSemistable (𝓞 ℚ) (curve.baseChange ℚ) ↔ value = true

/-- Squarefreeness of a globally minimal equation's absolute discriminant (`squarefree_disc`). -/
structure SquarefreeDiscriminantFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The reported squarefreeness value. -/
  value : Bool
  /-- Global minimality and equivalence with squarefreeness of the absolute discriminant. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧
    (Squarefree curve.Δ.natAbs ↔ value = true)

/-- Potential good reduction at every rational prime (`potential_good_reduction`). -/
structure PotentialGoodReductionFact (curve : WeierstrassCurve ℤ) where
  /-- Whether the curve acquires good reduction at every rational prime. -/
  value : Bool
  /-- Equivalence with potential good reduction over every rational p-adic field. -/
  correct : HasEverywherePotentialGoodReduction (curve.baseChange ℚ) ↔ value = true

/-- Actual rational L-function coefficients at the supplied indices (`aplist`).
This partial evidence makes no assertion that the indices exhaust any prime interval. -/
structure PrimeCoefficientsFact (curve : WeierstrassCurve ℤ) where
  /-- Supplied index/coefficient pairs, in the submitted order. -/
  rows : List (ℕ × ℤ)
  /-- Every supplied pair agrees with the actual arithmetic L-function. -/
  correct : ∀ (p : ℕ) (a : ℤ), (p, a) ∈ rows → (curve.baseChange ℚ).LFunction p = a

/-- Consecutive actual rational L-function coefficients starting at one (`anlist`). -/
structure DirichletCoefficientsFact (curve : WeierstrassCurve ℤ) where
  /-- Consecutive values starting at a₁; the native a₀ sentinel is not included. -/
  values : List ℤ
  /-- The supplied vector is the actual coefficient vector on these consecutive indices. -/
  correct : (List.range values.length).map (fun n => (curve.baseChange ℚ).LFunction (n + 1)) =
    values

end VerifiedLmfdb
""",
    "VerifiedLmfdb/Verification/KnowlFacts.lean": """\
/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Certificate.Witnesses
public import VerifiedLmfdb.Verification.StoredInvariants
public import VerifiedLmfdb.Verification.CurveData

/-! # Construct Facts from checked prerequisites and supplied values

The raw input holds each curve and transcript once. Verification establishes shared
prerequisite Facts, then these constructors check the supplied values. The computational
APIs used in their exposed definitions are intentionally re-exported.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve

/-- Establish the shared prerequisite from an already validated raw minimality transcript. -/
def GlobalMinimalityFact.ofTranscript {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (transcript : MinimalityWitness)
    (valid : transcript.Valid curve) : GlobalMinimalityFact curve :=
  ⟨globalMinimal_of_witness curve transcript valid⟩

/-- Construct a discriminant Fact from shared minimality and a proved formula evaluation. -/
def DiscriminantFact.ofMinimality {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve)
    (value : ℕ) (formula : curve.Δ.natAbs = value) : DiscriminantFact curve :=
  ⟨value, minimality.correct, formula⟩

/-- Construct semistability from shared minimality and the checked invariant criterion. -/
def SemistableFact.ofMinimality {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve)
    (value : Bool) (criterion : decide (Int.gcd curve.Δ curve.c₄ = 1) = value) :
    SemistableFact curve :=
  ⟨value, by
    rw [semistable_iff_coprime_of_isGlobalMinimal curve minimality.correct,
      ← criterion, decide_eq_true_eq]⟩

/-- Construct squarefreeness from shared minimality and a validated factorization. -/
def SquarefreeDiscriminantFact.ofFactorization {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve)
    (transcript : MinimalityWitness) (valid : transcript.Valid curve) (value : Bool)
    (criterion : decide transcript.primes.Nodup = value) : SquarefreeDiscriminantFact curve :=
  ⟨value, minimality.correct, by
    rw [Certification.squarefree_discriminant_iff_nodup curve transcript valid,
      ← criterion, decide_eq_true_eq]⟩

/-- Construct potential good reduction from a checked exact denominator evaluation. -/
def PotentialGoodReductionFact.ofDenominator {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (value : Bool)
    (formula : Certification.jDenominatorIsOne curve = value) : PotentialGoodReductionFact curve :=
  ⟨value, Certification.potential_good_reduction_iff_of_check curve value formula⟩

/-- Construct the supplied-index coefficient Fact from the existing finite trace check. -/
def PrimeCoefficientsFact.ofTraceCheck {curve : WeierstrassCurve ℤ}
    (nonsingular : curve.Δ ≠ 0) (rows : List (ℕ × ℤ))
    (valid : ({ equation := curve, primeCoefficients := some rows } :
      EllipticWitness).primeCoefficientsValid = true) : PrimeCoefficientsFact curve :=
  ⟨rows, EllipticWitness.primeCoefficientsValid_sound
    { equation := curve, primeCoefficients := some rows } nonsingular valid⟩

/-- Construct consecutive coefficients from shared validated local-minimality evidence. -/
def DirichletCoefficientsFact.ofModelCoefficients {curve : WeierstrassCurve ℤ}
    (nonsingular : curve.Δ ≠ 0) (transcript : MinimalityWitness) (valid : transcript.Valid curve)
    (values : List ℤ) (formula : modelCoefficients curve values.length = values) :
    DirichletCoefficientsFact curve :=
  ⟨values, Certification.coefficients_of_minimal_witness curve nonsingular
    transcript valid values formula⟩

/-- Check the absolute discriminant formula using previously established global minimality. -/
def verifyDiscriminant {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve) (value : ℕ) :
    Except String (DiscriminantFact curve) :=
  if h : curve.Δ.natAbs = value then
    .ok (DiscriminantFact.ofMinimality minimality value h)
  else .error "Absolute discriminant does not match the globally minimal equation"

/-- Check the invariant criterion for semistability on the supplied minimal equation. -/
def verifySemistable {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve) (value : Bool) :
    Except String (SemistableFact curve) :=
  if h : decide (Int.gcd curve.Δ curve.c₄ = 1) = value then
    .ok (SemistableFact.ofMinimality minimality value h)
  else .error "Semistability does not match the minimal equation's invariants"

/-- Check squarefreeness using the shared minimality Fact and validated factorization.
The validation proof is a prerequisite about the supplied transcript, not the final result. -/
def verifySquarefreeDiscriminant {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve)
    (transcript : MinimalityWitness) (valid : transcript.Valid curve) (value : Bool) :
    Except String (SquarefreeDiscriminantFact curve) :=
  if h : decide transcript.primes.Nodup = value then
    .ok (SquarefreeDiscriminantFact.ofFactorization minimality transcript valid value h)
  else .error "Squarefreeness does not match the validated discriminant factorization"

/-- Check potential good reduction by the exact rational j-denominator formula. -/
def verifyPotentialGoodReduction {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (value : Bool) :
    Except String (PotentialGoodReductionFact curve) :=
  if h : Certification.jDenominatorIsOne curve = value then
    .ok (PotentialGoodReductionFact.ofDenominator value h)
  else .error "Potential good reduction does not match the exact j-denominator"

/-- Check the supplied prime coefficients and sufficient local minimality at their indices. -/
def verifyPrimeCoefficients {curve : WeierstrassCurve ℤ} (nonsingular : curve.Δ ≠ 0)
    (rows : List (ℕ × ℤ)) : Except String (PrimeCoefficientsFact curve) :=
  let input : EllipticWitness := { equation := curve, primeCoefficients := some rows }
  if h : input.primeCoefficientsValid = true then
    .ok (PrimeCoefficientsFact.ofTraceCheck nonsingular rows h)
  else .error "Prime coefficients or their local minimality checks failed"

/-- Check a consecutive coefficient vector using the already validated shared transcript.
The existing comparison uses its proved completed-local minimality conditions. -/
def verifyDirichletCoefficients {curve : WeierstrassCurve ℤ} (nonsingular : curve.Δ ≠ 0)
    (transcript : MinimalityWitness) (valid : transcript.Valid curve) (values : List ℤ) :
    Except String (DirichletCoefficientsFact curve) :=
  if h : modelCoefficients curve values.length = values then
    .ok (DirichletCoefficientsFact.ofModelCoefficients nonsingular transcript valid values h)
  else .error "Consecutive coefficients do not match the supplied minimal equation"

end VerifiedLmfdb
""",
}

PATCHES: list[tuple[str, str, str]] = [
    (
        "VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean",
        """\
/-- Lean proofs accepted alongside raw claims on an integral Weierstrass equation. -/
structure IntegralCurveProofs (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] extends EllipticProofs curve where
  /-- Proved endpoints of a Mordell–Weil rank interval on the rational curve. -/
  algebraicRank : Option (AlgebraicRankBounds (curve.baseChange ℚ)) := none
  /-- Exhaustive abscissa support for integral points on the supplied equation. -/
""",
        """\
/-- Lean proofs accepted alongside raw claims on an integral Weierstrass equation. -/
structure IntegralCurveProofs (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] extends EllipticProofs curve where
  /-- Previously established global minimality, reused without a new transcript. -/
  globalMinimality : Option (GlobalMinimalityFact curve) := none
  /-- Proved endpoints of a Mordell–Weil rank interval on the rational curve. -/
  algebraicRank : Option (AlgebraicRankBounds (curve.baseChange ℚ)) := none
  /-- Exhaustive abscissa support for integral points on the supplied equation. -/
""",
    ),
    (
        "VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean",
        """\
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Nonsingularity of the supplied integral equation. -/
  nonsingular : curve.Δ ≠ 0
  /-- Checked ring-valued invariants about the fixed equation. -/
  equationFacts : EllipticProofs curve
  /-- Checked integral or rational invariants. -/
""",
        """\
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Nonsingularity of the supplied integral equation. -/
  nonsingular : curve.Δ ≠ 0
  /-- Checked global minimality (`ec.q.minimal_weierstrass_equation`). -/
  minimalWeierstrassEquation : Option (GlobalMinimalityFact curve) := none
  /-- Absolute minimal discriminant (`ec.discriminant`). -/
  discriminant : Option (DiscriminantFact curve) := none
  /-- Intrinsic semistability (`ec.semistable`). -/
  semistable : Option (SemistableFact curve) := none
  /-- Squarefreeness of the checked minimal equation's discriminant. -/
  squarefreeDiscriminant : Option (SquarefreeDiscriminantFact curve) := none
  /-- Potential good reduction at every rational prime. -/
  potentialGoodReduction : Option (PotentialGoodReductionFact curve) := none
  /-- Exact coefficients at the supplied indices, with no completeness claim. -/
  primeCoefficients : Option (PrimeCoefficientsFact curve) := none
  /-- Exact consecutive L-function coefficients starting at one. -/
  dirichletCoefficients : Option (DirichletCoefficientsFact curve) := none
  /-- Checked ring-valued invariants about the fixed equation. -/
  equationFacts : EllipticProofs curve
  /-- Checked integral or rational invariants. -/
""",
    ),
    (
        "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
        """\
-/
module

public import VerifiedLmfdb.Upstream.AdelicImages
public import VerifiedLmfdb.Certificate.Witnesses.Invariants
public import VerifiedLmfdb.Certificate.AdelicImageSpecs
""",
        """\
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Upstream.AdelicImages
public import VerifiedLmfdb.Certificate.Witnesses.Invariants
public import VerifiedLmfdb.Certificate.AdelicImageSpecs
""",
    ),
    (
        "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
        """\
  minimality : { m : MinimalityWitness //
    m.Valid curve ∧ IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) }
  /-- The supplied absolute minimal discriminant. -/
  minimalDiscriminantAbs : Option { d : ℕ //
    IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ curve.Δ.natAbs = d } := none
  /-- Whether the rational curve has semistable reduction. -/
  semistable : Option { b : Bool //
    IsSemistable (𝓞 ℚ) (curve.baseChange ℚ) ↔ b = true } := none
  /-- Whether the absolute minimal discriminant is squarefree. -/
  squarefreeDiscriminant : Option { b : Bool // Squarefree curve.Δ.natAbs ↔ b = true } := none
  /-- The complete, duplicate-free list of bad primes. -/
  badPrimes : Option { ps : List ℕ //
    ps.Nodup ∧
""",
        """\
  minimality : { m : MinimalityWitness //
    m.Valid curve ∧ IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) }
  /-- The supplied absolute minimal discriminant. -/
  minimalDiscriminantAbs : Option (DiscriminantFact curve) := none
  /-- Whether the rational curve has semistable reduction. -/
  semistable : Option (SemistableFact curve) := none
  /-- Whether the absolute minimal discriminant is squarefree. -/
  squarefreeDiscriminant : Option (SquarefreeDiscriminantFact curve) := none
  /-- The complete, duplicate-free list of bad primes. -/
  badPrimes : Option { ps : List ℕ //
    ps.Nodup ∧
""",
    ),
    (
        "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
        """\
  /-- Validity of the supplied finite arithmetic transcripts. -/
  localData : Option { d : WildData // d.Valid curve } := none
  /-- Whether the curve has potential good reduction at every rational prime. -/
  potentialGoodReduction : Option { b : Bool //
    HasEverywherePotentialGoodReduction (curve.baseChange ℚ) ↔ b = true } := none
  /-- The supplied prime-indexed coefficients of the actual rational L-function. -/
  primeCoefficients : Option { rows : List (ℕ × ℤ) //
    ∀ (p : ℕ) (a : ℤ), (p, a) ∈ rows → (curve.baseChange ℚ).LFunction p = a } := none
  /-- The supplied consecutive coefficients of the rational L-function. -/
  dirichletCoefficients : Option { values : List ℤ //
    (List.range values.length).map (fun n => (curve.baseChange ℚ).LFunction (n + 1)) =
      values } := none
  /-- Conditional level and sign facts requiring an explicit realization. -/
  modular : ModularArithmeticFacts curve := {}

""",
        """\
  /-- Validity of the supplied finite arithmetic transcripts. -/
  localData : Option { d : WildData // d.Valid curve } := none
  /-- Whether the curve has potential good reduction at every rational prime. -/
  potentialGoodReduction : Option (PotentialGoodReductionFact curve) := none
  /-- The supplied prime-indexed coefficients of the actual rational L-function. -/
  primeCoefficients : Option (PrimeCoefficientsFact curve) := none
  /-- The supplied consecutive coefficients of the rational L-function. -/
  dirichletCoefficients : Option (DirichletCoefficientsFact curve) := none
  /-- Conditional level and sign facts requiring an explicit realization. -/
  modular : ModularArithmeticFacts curve := {}

""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyEC.lean",
        """\
    emit (← `(def $m : MinimalityWitness := $input))
    checked (base ++ `minimality_eq) (← `(($w).minimality = some $m)) (← `(by rfl))
    checked (base ++ `minimality_valid) (← `(($m).Valid $curve)) (← `(by decide +kernel))
    let hm := rootIdent (base ++ `minimality_valid)
    checked (base ++ `global_minimal)
      (← `(WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
        (($curve).baseChange ℚ)))
      (← `(globalMinimal_of_witness $curve $m $hm))
  if let some input ← optionalInput (base ++ `witness) `localData then
    let d := rootIdent (base ++ `localData)
    emit (← `(def $d : WildData := $input))
""",
        """\
    emit (← `(def $m : MinimalityWitness := $input))
    checked (base ++ `minimality_eq) (← `(($w).minimality = some $m)) (← `(by rfl))
    checked (base ++ `minimality_valid) (← `(($m).Valid $curve)) (← `(by decide +kernel))
  let attachment := if (← getEnv).contains (base ++ `integral_proofs) then
    some (rootIdent (base ++ `integral_proofs)) else none
  let fact := rootIdent (base ++ `global_minimality_fact)
  if let some supplied ← attachedFact attachment `globalMinimality then
    emit (← `(def $fact : GlobalMinimalityFact $curve := $supplied))
  else if (← getEnv).contains (base ++ `minimality_valid) then
    emit (← `(def $fact : GlobalMinimalityFact $curve :=
      GlobalMinimalityFact.ofTranscript $(rootIdent (base ++ `minimality))
        $(rootIdent (base ++ `minimality_valid))))
  if (← getEnv).contains (base ++ `global_minimality_fact) then
    checked (base ++ `global_minimal)
      (← `(WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
        (($curve).baseChange ℚ))) (← `(($fact).correct))
  if let some input ← optionalInput (base ++ `witness) `localData then
    let d := rootIdent (base ++ `localData)
    emit (← `(def $d : WildData := $input))
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyEC.lean",
        """\
  if central.isSome && derivative.isSome then
    throwError "Conflicting rank candidates: supply at most one central or derivative result"
  certifyPointFields name independence
  certifyLocalData base
  certifyStoredInvariants base (← certifyProofAttachment base proofs)
  certifyIsogenyEdge base isogeny
""",
        """\
  if central.isSome && derivative.isSome then
    throwError "Conflicting rank candidates: supply at most one central or derivative result"
  certifyPointFields name independence
  let _ ← bindProofAttachment base proofs
  certifyLocalData base
  certifyStoredInvariants base (← certifyProofAttachment base proofs)
  certifyIsogenyEdge base isogeny
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        """\
-/
module

public import VerifiedLmfdb.Verification.Support.Arithmetic
public import VerifiedLmfdb.Tactic.CertifyECCommon

""",
        """\
-/
module

public import VerifiedLmfdb.Verification.KnowlFacts
public import VerifiedLmfdb.Verification.Support.Arithmetic
public import VerifiedLmfdb.Tactic.CertifyECCommon

""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        """\

private def minimalModelFactsTerm (base : Name) (curve : Ident) : CommandElabM (TSyntax `term) := do
  let env ← getEnv
  unless env.contains (base ++ `global_minimal) do return ← `(none)
  let m := rootIdent (base ++ `minimality)
  let hm := rootIdent (base ++ `minimality_valid)
  let hglobal := rootIdent (base ++ `global_minimal)
  let absD ← simpleArithmeticFact base `claimed_minimal_discriminant_abs `minimal_discriminant_abs
  let semistable ← simpleArithmeticFact base `claimed_semistable `semistable
  let squarefree ← simpleArithmeticFact base
    `claimed_squarefree_discriminant `squarefree_discriminant
  let numBadPrimes ← simpleArithmeticFact base `claimed_num_bad_primes `num_bad_primes
  let badPrimes ← if env.contains (base ++ `bad_reduction_primes) then
    let hv := rootIdent (base ++ `bad_primes_value_valid)
""",
        """\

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
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        """\
      $(rootIdent (base ++ `tamagawa_numbers)))
  else `([])
  let localData ← simpleArithmeticFact base `localData `local_data_valid
  let pgr ← simpleArithmeticFact base `claimed_potential_good_reduction `potential_good_reduction
  let ap ← if (← optionalInput (base ++ `witness) `primeCoefficients).isSome then
    `(some ⟨($witness).primeCoefficients.getD [], $(rootIdent (base ++ `ap_correct))⟩)
  else `(none)
  let an ← if env.contains (base ++ `l_function_coefficients) &&
      !env.contains (base ++ `dirichlet_coefficients) then
    `(some ⟨($(rootIdent (base ++ `result))).coefficients,
      $(rootIdent (base ++ `l_function_coefficients))⟩)
  else simpleArithmeticFact base `claimed_dirichlet_coefficients `dirichlet_coefficients
  let modular ← modularFactsTerm base curve
  `(({
    minimalModel := $minimalModel
""",
        """\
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
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECInvariants.lean",
        """\
      rw [($fact).exactRows, mem_semistableSerreInvariants_iff]))

private def certifyReductionInvariants (base : Name) (curve hn m hm : Ident)
    (hasMinimality hasLocalData : Bool) : CommandElabM Unit := do
  let hglobal := rootIdent (base ++ `global_minimal)
  if let some claim ← bindStored base `semistable `semistable (← `(Bool)) then
    if hasMinimality then
      let hv := rootIdent (base ++ `semistable_value_valid)
      checked (base ++ `semistable_value_valid)
        (← `(decide (Int.gcd ($curve).Δ ($curve).c₄ = 1) = $claim)) (← `(by decide +kernel))
""",
        """\
      rw [($fact).exactRows, mem_semistableSerreInvariants_iff]))

private def certifyReductionInvariants (base : Name) (curve hn m hm : Ident)
    (hasMinimality hasLocalData hasGlobalMinimality : Bool) : CommandElabM Unit := do
  let hglobal := rootIdent (base ++ `global_minimal)
  if let some claim ← bindStored base `semistable `semistable (← `(Bool)) then
    if hasGlobalMinimality then
      let hv := rootIdent (base ++ `semistable_value_valid)
      checked (base ++ `semistable_value_valid)
        (← `(decide (Int.gcd ($curve).Δ ($curve).c₄ = 1) = $claim)) (← `(by decide +kernel))
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECInvariants.lean",
        """\
  let d := rootIdent (base ++ `localData)
  let hd := rootIdent (base ++ `local_data_valid)
  certifySerreInvariants base curve hasMinimality
  certifyReductionInvariants base curve hn m hm hasMinimality hasLocalData
  if let some values ← bindStored base `badPrimes `bad_primes (← `(List Nat)) then
    if hasMinimality then
      let hv := rootIdent (base ++ `bad_primes_value_valid)
""",
        """\
  let d := rootIdent (base ++ `localData)
  let hd := rootIdent (base ++ `local_data_valid)
  certifySerreInvariants base curve hasMinimality
  let hasGlobalMinimality := (← getEnv).contains (base ++ `global_minimality_fact)
  certifyReductionInvariants base curve hn m hm hasMinimality hasLocalData hasGlobalMinimality
  if let some values ← bindStored base `badPrimes `bad_primes (← `(List Nat)) then
    if hasMinimality then
      let hv := rootIdent (base ++ `bad_primes_value_valid)
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECInvariants.lean",
        """\
      logInfo m!"Unverified {base} num_bad_primes: supply minimality evidence"
  if let some a ← bindStored base `minimalDiscriminantAbs `minimal_discriminant_abs
      (← `(Nat)) then
    if hasMinimality then
      let hv := rootIdent (base ++ `abs_discriminant_value_valid)
      checked (base ++ `abs_discriminant_value_valid)
        (← `(($curve).Δ.natAbs = $a)) (← `(by decide +kernel))
      let sound ← catalogueChecker `minimalDiscriminantAbs
      checked (base ++ `minimal_discriminant_abs)
        (← `(WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
          (($curve).baseChange ℚ) ∧ ($curve).Δ.natAbs = $a))
        (← `($sound $curve $m $hm $a $hv))
    else
      logInfo m!"Unverified {base} absD: supply minimality evidence"
  if let some values ← bindStored base `dirichletCoefficients `dirichlet_coefficients
""",
        """\
      logInfo m!"Unverified {base} num_bad_primes: supply minimality evidence"
  if let some a ← bindStored base `minimalDiscriminantAbs `minimal_discriminant_abs
      (← `(Nat)) then
    if hasGlobalMinimality then
      let hv := rootIdent (base ++ `abs_discriminant_value_valid)
      checked (base ++ `abs_discriminant_value_valid)
        (← `(($curve).Δ.natAbs = $a)) (← `(by decide +kernel))
      checked (base ++ `minimal_discriminant_abs)
        (← `(WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
          (($curve).baseChange ℚ) ∧ ($curve).Δ.natAbs = $a))
        (← `(⟨$(rootIdent (base ++ `global_minimal)), $hv⟩))
    else
      logInfo m!"Unverified {base} absD: supply minimality evidence"
  if let some values ← bindStored base `dirichletCoefficients `dirichlet_coefficients
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECMordellWeil.lean",
        """\
      have h : ($fact).lower = $n := by decide +kernel
      exact (($fact).rank_eq_of_equal (by decide +kernel)).trans h))

/-- Elaborate and check the shared proof attachment, then pass the equation proofs on. -/
def certifyProofAttachment (base : Name) (input : Option (TSyntax `term)) :
    CommandElabM (Option (TSyntax `term)) := do
  let curve := rootIdent (base ++ `curve)
  let attachment ← input.mapM fun raw => do
    let name := rootIdent (base ++ `integral_proofs)
    emit (← `(def $name : IntegralCurveProofs $curve := by
      first
      | exact $raw
      | exact { toEllipticProofs := $raw }))
    pure name
  certifyBSDFacts base attachment
  certifyGeometryFacts base attachment
  certifyIwasawa base attachment
""",
        """\
      have h : ($fact).lower = $n := by decide +kernel
      exact (($fact).rank_eq_of_equal (by decide +kernel)).trans h))

/-- Bind supplied Lean prerequisites before choosing verification routes. -/
def bindProofAttachment (base : Name) (input : Option (TSyntax `term)) :
    CommandElabM (Option Ident) := do
  let curve := rootIdent (base ++ `curve)
  input.mapM fun raw => do
    let name := rootIdent (base ++ `integral_proofs)
    emit (← `(def $name : IntegralCurveProofs $curve := by
      first
      | exact $raw
      | exact { toEllipticProofs := $raw }))
    pure name

/-- Verify the supplied proof attachments after shared arithmetic prerequisites. -/
def certifyProofAttachment (base : Name) (input : Option (TSyntax `term)) :
    CommandElabM (Option (TSyntax `term)) := do
  let curve := rootIdent (base ++ `curve)
  let attachment ← if (← getEnv).contains (base ++ `integral_proofs) then
    pure (some (rootIdent (base ++ `integral_proofs)))
  else bindProofAttachment base input
  certifyBSDFacts base attachment
  certifyGeometryFacts base attachment
  certifyIwasawa base attachment
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
        """\
  let catalogue ← if (← getEnv).contains catalogueName then
    `($(rootIdent catalogueName))
  else `({})
  let specialized : Array (Name × TSyntax `term) := #[
    (`nonsingular, ← `($nonsingular)), (`equationFacts, equationFacts),
    (`rational, rational), (`algebraic, algebraic), (`arithmetic, arithmetic),
    (`analytic, analytic), (`torsion, torsion), (`isogeny, isogeny),
    (`isogenyClass, isogenyClass), (`lmfdbCatalogue, catalogue)]
  let mut fields ← specialized.mapM fun (slot, value) =>
    `(structInstField| $(mkIdent slot):ident := $value)
  let env ← getEnv
  let mut needsNoncomputable := env.contains edgeName || env.contains className
  for (slot, fact) in ← directFacts (specialized.map Prod.fst) do
    let decl := base ++ fact
""",
        """\
  let catalogue ← if (← getEnv).contains catalogueName then
    `($(rootIdent catalogueName))
  else `({})
  let env ← getEnv
  let minimality := rootIdent (base ++ `global_minimality_fact)
  let discriminant ← if env.contains (base ++ `minimal_discriminant_abs) then
    `(some (DiscriminantFact.ofMinimality $minimality
      $(rootIdent (base ++ `claimed_minimal_discriminant_abs))
      $(rootIdent (base ++ `abs_discriminant_value_valid))))
  else `(none)
  let semistable ← if env.contains (base ++ `semistable) then
    `(some (SemistableFact.ofMinimality $minimality $(rootIdent (base ++ `claimed_semistable))
      $(rootIdent (base ++ `semistable_value_valid))))
  else `(none)
  let arithmeticName := mkIdent (← liftCoreM <| mkFreshUserName `checkedArithmetic)
  let specialized : Array (Name × TSyntax `term) := #[
    (`nonsingular, ← `($nonsingular)), (`equationFacts, equationFacts),
    (`rational, rational), (`algebraic, algebraic), (`arithmetic, ← `($arithmeticName)),
    (`discriminant, discriminant),
    (`semistable, semistable),
    (`squarefreeDiscriminant, ←
      `(($arithmeticName).minimalModel.bind (·.squarefreeDiscriminant))),
    (`potentialGoodReduction, ← `(($arithmeticName).potentialGoodReduction)),
    (`primeCoefficients, ← `(($arithmeticName).primeCoefficients)),
    (`dirichletCoefficients, ← `(($arithmeticName).dirichletCoefficients)),
    (`analytic, analytic), (`torsion, torsion), (`isogeny, isogeny),
    (`isogenyClass, isogenyClass), (`lmfdbCatalogue, catalogue)]
  let mut fields ← specialized.mapM fun (slot, value) =>
    `(structInstField| $(mkIdent slot):ident := $value)
  let mut needsNoncomputable := env.contains edgeName || env.contains className
  for (slot, fact) in ← directFacts (specialized.map Prod.fst) do
    let decl := base ++ fact
""",
    ),
    (
        "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
        """\
      fields := fields.push
        (← `(structInstField| $(mkIdent slot):ident := some $(rootIdent decl)))
      needsNoncomputable := needsNoncomputable || isNoncomputable env decl
  let record ← `({ $fields:structInstField,* })
  if needsNoncomputable then
    emit (← `(noncomputable def $certificate : EllipticCertificate $curve := $record))
  else
""",
        """\
      fields := fields.push
        (← `(structInstField| $(mkIdent slot):ident := some $(rootIdent decl)))
      needsNoncomputable := needsNoncomputable || isNoncomputable env decl
  let record ← `(let $arithmeticName:ident : ArithmeticFacts $curve := $arithmetic
    { $fields:structInstField,* })
  if needsNoncomputable then
    emit (← `(noncomputable def $certificate : EllipticCertificate $curve := $record))
  else
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
      "Explicit radius and complete factorization, with j distinct from 0 and 1728."
      (verify := vl[`Certification.abcQualityValid]),
    flat ["curvedata"] "absD" vl[`EllipticWitness.minimalDiscriminantAbs] `minimal_discriminant_abs
      [arith, minimalModel, vl[`MinimalModelArithmeticFacts.minimalDiscriminantAbs]]
      "Absolute discriminant of the checked globally minimal equation."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`Certification.minimal_discriminant_abs_of_witness]),
""",
        """\
      "Explicit radius and complete factorization, with j distinct from 0 and 1728."
      (verify := vl[`Certification.abcQualityValid]),
    flat ["curvedata"] "absD" vl[`EllipticWitness.minimalDiscriminantAbs] `minimal_discriminant_abs
      [vl[`EllipticCertificate.discriminant], vl[`DiscriminantFact.correct]]
      "Absolute discriminant of the checked globally minimal equation."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`Certification.minimal_discriminant_abs_of_witness]),
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
      (verify := vl[`CertifyEC.certifyGeometryFacts]),
    flat ["curvedata"] "potential_good_reduction" vl[`EllipticWitness.potentialGoodReduction]
      `potential_good_reduction
      [arith, vl[`ArithmeticFacts.potentialGoodReduction]]
      "Boolean equivalence with potential good reduction at every prime."
      (verify := vl[`Certification.potential_good_reduction_iff_of_check]),
    flat ["curvedata"] "rank" vl[`EllipticWitness.algebraicRank] `algebraic_rank
""",
        """\
      (verify := vl[`CertifyEC.certifyGeometryFacts]),
    flat ["curvedata"] "potential_good_reduction" vl[`EllipticWitness.potentialGoodReduction]
      `potential_good_reduction
      [vl[`EllipticCertificate.potentialGoodReduction], vl[`PotentialGoodReductionFact.correct]]
      "Boolean equivalence with potential good reduction at every prime."
      (verify := vl[`Certification.potential_good_reduction_iff_of_check]),
    flat ["curvedata"] "rank" vl[`EllipticWitness.algebraicRank] `algebraic_rank
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
      [vl[`IntegralCurveProofs.algebraicRank]]
      (verify := vl[`Certification.rankZeroRegulatorValid]),
    flat ["curvedata"] "semistable" vl[`EllipticWitness.semistable] `semistable
      [arith, minimalModel, vl[`MinimalModelArithmeticFacts.semistable]]
      "Boolean equivalence with semistable reduction."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`EllipticCurve.semistable_iff_coprime_of_isGlobalMinimal]),
""",
        """\
      [vl[`IntegralCurveProofs.algebraicRank]]
      (verify := vl[`Certification.rankZeroRegulatorValid]),
    flat ["curvedata"] "semistable" vl[`EllipticWitness.semistable] `semistable
      [vl[`EllipticCertificate.semistable], vl[`SemistableFact.correct]]
      "Boolean equivalence with semistable reduction."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`EllipticCurve.semistable_iff_coprime_of_isGlobalMinimal]),
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
      "Sign of the discriminant of the supplied equation.",
    flat ["curvedata"] "squarefree_disc" vl[`EllipticWitness.squarefreeDiscriminant]
      `squarefree_discriminant
      [arith, minimalModel, vl[`MinimalModelArithmeticFacts.squarefreeDiscriminant]]
      "Boolean equivalence with squarefree absolute minimal discriminant."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`Certification.squarefree_discriminant_iff_nodup]),
""",
        """\
      "Sign of the discriminant of the supplied equation.",
    flat ["curvedata"] "squarefree_disc" vl[`EllipticWitness.squarefreeDiscriminant]
      `squarefree_discriminant
      [vl[`EllipticCertificate.squarefreeDiscriminant], vl[`SquarefreeDiscriminantFact.correct]]
      "Boolean equivalence with squarefree absolute minimal discriminant."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`Certification.squarefree_discriminant_iff_nodup]),
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
      "Full cyclic or two-factor presentation with identified submitted generators."
      [vl[`EllipticWitness.torsionBound]],
    flat ["classdata"] "anlist" vl[`EllipticWitness.dirichletCoefficients] `dirichlet_coefficients
      [arith, vl[`ArithmeticFacts.dirichletCoefficients]]
      "Consecutive actual coefficients from a₁ after checking and removing native a₀."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`Certification.coefficients_of_minimal_witness]),
    flat ["classdata"] "aplist" vl[`EllipticWitness.primeCoefficients] `ap_correct
      [arith, vl[`ArithmeticFacts.primeCoefficients]]
      "Prime coefficients of the curve with checked local minimality at the given indices." (verify
      := vl[`EllipticWitness.primeCoefficientsValid_sound]),
    flat ["classdata"] "isogeny_matrix" vl[`EllipticWitness.isogenyMatrix] `isogeny_matrix
""",
        """\
      "Full cyclic or two-factor presentation with identified submitted generators."
      [vl[`EllipticWitness.torsionBound]],
    flat ["classdata"] "anlist" vl[`EllipticWitness.dirichletCoefficients] `dirichlet_coefficients
      [vl[`EllipticCertificate.dirichletCoefficients], vl[`DirichletCoefficientsFact.correct]]
      "Consecutive actual coefficients from a₁ after checking and removing native a₀."
      [vl[`EllipticWitness.minimality]]
      (verify := vl[`Certification.coefficients_of_minimal_witness]),
    flat ["classdata"] "aplist" vl[`EllipticWitness.primeCoefficients] `ap_correct
      [vl[`EllipticCertificate.primeCoefficients], vl[`PrimeCoefficientsFact.correct]]
      "Prime coefficients of the curve with checked local minimality at the given indices." (verify
      := vl[`EllipticWitness.primeCoefficientsValid_sound]),
    flat ["classdata"] "isogeny_matrix" vl[`EllipticWitness.isogenyMatrix] `isogeny_matrix
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
def extensions : List Path :=
  [
    checkedPath ["ap"] [vl[`EllipticWitness.primeCoefficients]] `ap_correct
      [arith, vl[`ArithmeticFacts.primeCoefficients]]
      "Explicit prime-indexed coefficient pairs."
      (verify := vl[`EllipticWitness.primeCoefficientsValid_sound]),
    checkedPath ["algebraic_rank"] [vl[`EllipticWitness.algebraicRank]] `algebraic_rank
""",
        """\
def extensions : List Path :=
  [
    checkedPath ["ap"] [vl[`EllipticWitness.primeCoefficients]] `ap_correct
      [vl[`EllipticCertificate.primeCoefficients], vl[`PrimeCoefficientsFact.correct]]
      "Explicit prime-indexed coefficient pairs."
      (verify := vl[`EllipticWitness.primeCoefficientsValid_sound]),
    checkedPath ["algebraic_rank"] [vl[`EllipticWitness.algebraicRank]] `algebraic_rank
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\
      "Minimum isogeny degree two for the specified source and target."
      (verify := vl[`CertifyEC.certifyIsogenyEdge]),
    checkedPath ["minimality"] [vl[`EllipticWitness.minimality]] `global_minimal
      [arith, minimalModel, vl[`MinimalModelArithmeticFacts.minimality]]
      "Global minimality from the complete discriminant factorization.",
    checkedPath ["local_data"] [vl[`EllipticWitness.localData]] `local_data_valid
      [arith, vl[`ArithmeticFacts.localData]]
      "Validity of the supplied local transcripts."
""",
        """\
      "Minimum isogeny degree two for the specified source and target."
      (verify := vl[`CertifyEC.certifyIsogenyEdge]),
    checkedPath ["minimality"] [vl[`EllipticWitness.minimality]] `global_minimal
      [vl[`EllipticCertificate.minimalWeierstrassEquation], vl[`GlobalMinimalityFact.correct]]
      "Global minimality from the shared validated transcript."
      (verify := vl[`GlobalMinimalityFact.ofTranscript]) (fact := some `global_minimality_fact),
    checkedPath ["local_data"] [vl[`EllipticWitness.localData]] `local_data_valid
      [arith, vl[`ArithmeticFacts.localData]]
      "Validity of the supplied local transcripts."
""",
    ),
    (
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        """\

/-- All 101 table-qualified EC/Q columns, with shared mappings expanded by table. -/
def columns : List Column :=
  stored.flatMap fun r => r.tables.map fun table => ⟨"ec_" ++ table, r.field, r.paths⟩

private def allPaths : List Path := extensions ++ stored.flatMap (·.paths)

""",
        """\

/-- All 101 table-qualified EC/Q columns, with shared mappings expanded by table. -/
def columns : List Column :=
  stored.flatMap fun r =>
    let paths := if r.field == "absD" || r.field == "semistable" then
      r.paths ++ r.paths.map fun path => { path with
        prerequisites := [vl[`IntegralCurveProofs.globalMinimality]]
        verify := some (if r.field == "absD" then vl[`DiscriminantFact.ofMinimality]
          else vl[`SemistableFact.ofMinimality])
        scope := "The supplied global-minimality Fact belongs to the same indexed curve." }
    else r.paths
    r.tables.map fun table => ⟨"ec_" ++ table, r.field, paths⟩

private def allPaths : List Path := extensions ++ stored.flatMap (·.paths)

""",
    ),
    (
        "tests/consumers/CertifiedECConsumer.lean",
        """\
theorem curve37_certificate_coefficients :
    (List.range 12).map (fun n => (Curve37.curve.baseChange ℚ).LFunction (n + 1)) =
      [1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6] :=
  (Curve37.certificate.arithmetic.dirichletCoefficients.get (by rfl)).property

example : (List.range 1).map (fun n => (Curve11.curve.baseChange ℚ).LFunction (n + 1)) =
    [1] :=
""",
        """\
theorem curve37_certificate_coefficients :
    (List.range 12).map (fun n => (Curve37.curve.baseChange ℚ).LFunction (n + 1)) =
      [1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6] :=
  (Curve37.certificate.dirichletCoefficients.get (by rfl)).correct

example : (List.range 1).map (fun n => (Curve11.curve.baseChange ℚ).LFunction (n + 1)) =
    [1] :=
""",
    ),
    (
        "tests/consumers/FixtureFieldCoverage.lean",
        """\

/-- The checked certificate identifies all 25 entries from the stored prime-indexed list. -/
theorem primeCoefficients112 :
    let facts := LMFDB.C112a2.certificate.arithmetic.primeCoefficients.get (by rfl)
    facts.val.length = 25 ∧
      ∀ (p : ℕ) (a : ℤ), (p, a) ∈ facts.val →
        (LMFDB.C112a2.curve.baseChange ℚ).LFunction p = a :=
  ⟨rfl, (LMFDB.C112a2.certificate.arithmetic.primeCoefficients.get (by rfl)).property⟩

/-- The stored singleton support is exactly the set of prime divisors of the torsion order. -/
theorem torsionPrimeSupport112 (p : ℕ) :
""",
        """\

/-- The checked certificate identifies all 25 entries from the stored prime-indexed list. -/
theorem primeCoefficients112 :
    let facts := LMFDB.C112a2.certificate.primeCoefficients.get (by rfl)
    facts.rows.length = 25 ∧
      ∀ (p : ℕ) (a : ℤ), (p, a) ∈ facts.rows →
        (LMFDB.C112a2.curve.baseChange ℚ).LFunction p = a :=
  ⟨rfl, (LMFDB.C112a2.certificate.primeCoefficients.get (by rfl)).correct⟩

/-- The stored singleton support is exactly the set of prime divisors of the torsion order. -/
theorem torsionPrimeSupport112 (p : ℕ) :
""",
    ),
    (
        "tests/consumers/LmfdbCI.lean",
        """\
theorem imported_112a2_anlist :
    (List.range 20).map (fun n => (LMFDB.C112a2.curve.baseChange ℚ).LFunction (n + 1)) =
      [1, 0, -2, 0, -4, 0, -1, 0, 1, 0, 0, 0, 0, 0, 8, 0, -2, 0, 2, 0] :=
  (LMFDB.C112a2.certificate.arithmetic.dirichletCoefficients.get (by rfl)).property

/-- Taking the first eight entries recovers the shorter coefficient prefix. -/
theorem imported_112a2_anlist_first_eight :
""",
        """\
theorem imported_112a2_anlist :
    (List.range 20).map (fun n => (LMFDB.C112a2.curve.baseChange ℚ).LFunction (n + 1)) =
      [1, 0, -2, 0, -4, 0, -1, 0, 1, 0, 0, 0, 0, 0, 8, 0, -2, 0, 2, 0] :=
  (LMFDB.C112a2.certificate.dirichletCoefficients.get (by rfl)).correct

/-- Taking the first eight entries recovers the shorter coefficient prefix. -/
theorem imported_112a2_anlist_first_eight :
""",
    ),
    (
        "tests/consumers/LmfdbCI.lean",
        """\

/-- The decoded list contains exactly the stored prime-indexed entries in their source order. -/
theorem imported_112a2_aplist_values :
    LMFDB.C112a2.certificate.arithmetic.primeCoefficients.map Subtype.val =
      some primeCoefficients112a2 := rfl

/-- Every coefficient in the stored prime-indexed list agrees with the curve's L-function. -/
theorem imported_112a2_aplist (p : ℕ) (a : ℤ) (h : (p, a) ∈ primeCoefficients112a2) :
    (LMFDB.C112a2.curve.baseChange ℚ).LFunction p = a :=
  (LMFDB.C112a2.certificate.arithmetic.primeCoefficients.get (by rfl)).property p a h

example :
    analyticOrderAt
""",
        """\

/-- The decoded list contains exactly the stored prime-indexed entries in their source order. -/
theorem imported_112a2_aplist_values :
    LMFDB.C112a2.certificate.primeCoefficients.map PrimeCoefficientsFact.rows =
      some primeCoefficients112a2 := rfl

/-- Every coefficient in the stored prime-indexed list agrees with the curve's L-function. -/
theorem imported_112a2_aplist (p : ℕ) (a : ℤ) (h : (p, a) ∈ primeCoefficients112a2) :
    (LMFDB.C112a2.curve.baseChange ℚ).LFunction p = a :=
  (LMFDB.C112a2.certificate.primeCoefficients.get (by rfl)).correct p a h

example :
    analyticOrderAt
""",
    ),
    (
        "tests/consumers/FieldCatalogue.lean",
        """\
run_cmd do
  let owner := ``VerifiedLmfdb.EllipticCertificate
  let specialized := #[`nonsingular, `equationFacts, `rational, `algebraic, `arithmetic,
    `analytic, `torsion, `isogeny, `isogenyClass, `lmfdbCatalogue]
  let fields := Lean.getStructureFields (← getEnv) owner
  let mut direct : NameMap Name := {}
""",
        """\
run_cmd do
  let owner := ``VerifiedLmfdb.EllipticCertificate
  let specialized := #[`nonsingular, `equationFacts, `rational, `algebraic, `arithmetic,
    `discriminant, `semistable, `squarefreeDiscriminant, `potentialGoodReduction,
    `primeCoefficients, `dirichletCoefficients,
    `analytic, `torsion, `isogeny, `isogenyClass, `lmfdbCatalogue]
  let fields := Lean.getStructureFields (← getEnv) owner
  let mut direct : NameMap Name := {}
""",
    ),
]


def migrate(root: Path) -> None:
    """Plan all guarded edits before writing; refuse partial or edited insertions."""
    pending: dict[Path, str] = {}
    for relative, expected in NEW_FILES.items():
        path = root / relative
        if path.exists() and path.read_text() != expected:
            raise SystemExit(f"Edited new module {path}; reconcile before migrating")
        pending[path] = expected
    for relative, before, after in PATCHES:
        path = root / relative
        if path not in pending:
            if not path.is_file():
                raise SystemExit(
                    f"Missing migration input {path}; reconcile before migrating"
                )
            pending[path] = path.read_text()
        text = pending[path]
        if after in text:
            if text.count(after) != 1:
                raise SystemExit(
                    f"Ambiguous migrated region in {path}; reconcile before migrating"
                )
        elif text.count(before) == 1:
            pending[path] = text.replace(before, after, 1)
        else:
            raise SystemExit(
                f"Edited migration region in {path}; reconcile before migrating"
            )
    for path, text in pending.items():
        if not path.exists() or path.read_text() != text:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)


def main() -> None:
    """Reapply the first Fact/constructor migration, refusing edited source regions."""
    migrate(checkout())
