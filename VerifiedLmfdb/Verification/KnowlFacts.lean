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
