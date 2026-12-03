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
import VerifiedLmfdb.Verification.PadicRegulator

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
  ⟨some value, none, ⟨fun _ hd => ⟨minimality.correct, formula.trans (Option.mem_some_iff.mp hd)⟩,
    fun _ hs => nomatch hs⟩⟩

/-- Construct sign evidence for the indexed equation from the proved sign formula. -/
def DiscriminantFact.ofSign {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (value : ℤ) (formula : curve.Δ.sign = value) :
    DiscriminantFact curve :=
  ⟨none, some value, And.intro (fun _ hd => nomatch hd)
    (fun _ hs => formula.trans (Option.mem_some_iff.mp hs))⟩

/-- Add checked sign evidence to a discriminant Fact without changing its absolute component. -/
def DiscriminantFact.withSign {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (fact : DiscriminantFact curve)
    (value : ℤ) (formula : curve.Δ.sign = value) : DiscriminantFact curve :=
  ⟨fact.absolute, some value, ⟨fact.correct.1,
    fun _ hs => formula.trans (Option.mem_some_iff.mp hs)⟩⟩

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

/-- Combine already checked rank conclusions, omitting the Fact when all evidence is absent. -/
def RankFact.ofChecked {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (exactRank : Option { n : ℕ // Module.finrank ℤ (curve.baseChange ℚ).toAffine.Point = n })
    (lowerBound : Option { n : ℕ // n ≤ Module.finrank ℤ (curve.baseChange ℚ).toAffine.Point })
    (bounds : Option (AlgebraicRankBounds (curve.baseChange ℚ))) : Option (RankFact curve) :=
  if exactRank.isNone && lowerBound.isNone && bounds.isNone then none
  else some ⟨exactRank.map Subtype.val, lowerBound.map Subtype.val, bounds, by
    constructor
    · intro n hn
      obtain ⟨value, _, rfl⟩ := Option.mem_map.mp hn
      exact value.property
    · intro n hn
      obtain ⟨value, _, rfl⟩ := Option.mem_map.mp hn
      exact value.property⟩

/-- Combine an exact bad-prime list and count from independent verification routes. -/
def BadReductionFact.ofChecked {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (primes : Option { ps : List ℕ // ps.Nodup ∧
      (∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ (p : ℤ) ∣ curve.Δ) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∈ ps ↔ ¬ (curve.baseChange (ZMod p)).IsElliptic })
    (count : Option { n : ℕ // curve.Δ.natAbs.primeFactors.card = n }) :
    Option (BadReductionFact curve) :=
  if primes.isNone && count.isNone then none
  else some ⟨primes.map Subtype.val, count.map Subtype.val, minimality.correct, by
    constructor
    · intro ps hp
      obtain ⟨value, _, rfl⟩ := Option.mem_map.mp hp
      exact value.property
    · intro n hn
      obtain ⟨value, _, rfl⟩ := Option.mem_map.mp hn
      exact value.property⟩

/-- Package checked rows and compare only their indices against checked bad-reduction evidence. -/
def PrimeRowsFact.ofRows {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    {Row : Type} (prime : Row → ℕ)
    (rows : List Row) (bad : Option (BadReductionFact curve)) :
    Option (PrimeRowsFact curve Row prime) :=
  let partialRows := if rows.isEmpty then none else some ⟨rows, false, fun h => nomatch h⟩
  match bad with
  | none => partialRows
  | some fact =>
    match hprimes : fact.primes with
    | none => partialRows
    | some primes =>
      if h : (rows.map prime).Nodup ∧ (rows.map prime).toFinset = primes.toFinset then
        let roster := fact.correct.2.1 primes (Option.mem_def.mpr hprimes)
        have mem_iff (p : ℕ) : p ∈ rows.map prime ↔ p ∈ primes := by
          rw [← List.mem_toFinset, h.2, List.mem_toFinset]
        some ⟨rows, true, fun _ => ⟨fact.correct.1, h.1, fun p => (mem_iff p).trans (roster.2.1 p),
          fun p _ => (mem_iff p).trans (roster.2.2 p)⟩⟩
      else partialRows

/-- The available checked rows, using an empty list when this knowl was not checked. -/
def _root_.Option.checkedPrimeRows {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    {Row : Type} {prime : Row → ℕ}
    (fact : Option (PrimeRowsFact curve Row prime)) : List Row :=
  (fact.map PrimeRowsFact.rows).getD []

/-- Retain a row only when the selected field has checked input at that prime. -/
def checkedLocalValues {α : Type} {spec : ℕ → α → Prop}
    (rows : List LocalReductionClaim) (field : LocalReductionClaim → Option α)
    (sound : ∀ row ∈ rows, ∀ value ∈ field row, row.prime.Prime ∧ spec row.prime value) :
    List (LocalValueFact α spec) :=
  rows.attach.filterMap fun row =>
    match eq : field row.val with
    | none => none
    | some value => some ⟨row.val.prime, value,
        sound row.val row.property value (Option.mem_def.mpr eq)⟩

/-- Build rows for checked local minimality even when no further value was asserted. -/
def checkedLocalPrimes {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (rows : List LocalReductionClaim) (valid : ∀ row ∈ rows, row.Spec curve) :
    List (LocalValueFact Unit (LocalPrimeSpec curve)) :=
  checkedLocalValues rows (fun _ => some ()) fun row hrow _ _ =>
    let ⟨hp, hminimal, _⟩ := valid row hrow
    ⟨hp, hminimal⟩

/-- Split out the supplied exact discriminant valuations from the verified local rows. -/
def checkedDiscriminantValuations {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (rows : List LocalReductionClaim) (valid : ∀ row ∈ rows, row.Spec curve) :
    List (LocalValueFact ℕ (DiscriminantValuationSpec curve)) :=
  checkedLocalValues rows LocalReductionClaim.discriminantValuation fun row hrow n hn =>
    let ⟨hp, hminimal, hvalue, _⟩ := valid row hrow
    ⟨hp, hminimal, hvalue n (Option.mem_def.mp hn)⟩

/-- Split out the supplied exact j-denominator valuations from the verified local rows. -/
def checkedJDenominatorValuations {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (rows : List LocalReductionClaim) (valid : ∀ row ∈ rows, row.Spec curve) :
    List (LocalValueFact ℕ (fun p n => (curve.baseChange ℚ).j.den.factorization p = n)) :=
  checkedLocalValues rows LocalReductionClaim.jDenominatorValuation fun row hrow n hn =>
    let ⟨hp, _, _, hvalue, _⟩ := valid row hrow
    ⟨hp, hvalue n (Option.mem_def.mp hn)⟩

/-- Split out the supplied exact signed reduction types from the verified local rows. -/
def checkedReductionTypes {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (rows : List LocalReductionClaim) (valid : ∀ row ∈ rows, row.Spec curve) :
    List (LocalValueFact ℤ (ReductionTypeSpec curve)) :=
  checkedLocalValues rows LocalReductionClaim.reductionType fun row hrow code hcode =>
    let ⟨hp, _, _, _, hvalue⟩ := valid row hrow
    ⟨hp, hvalue code (Option.mem_def.mp hcode)⟩

/-- Package exact conductor exponents, keeping the realization explicit in each row. -/
def checkedConductorValuations {curve : WeierstrassCurve ℤ}
    (rows : List (ℕ × ℕ))
    (valid : ∀ row ∈ rows, row.1.Prime ∧ ConductorValuationSpec curve row.1 row.2) :
    List (LocalValueFact ℕ (ConductorValuationSpec curve)) :=
  rows.attach.map fun row =>
    ⟨row.val.1, row.val.2, valid row.val row.property⟩

/-- Read the checked degree from a verified match against a minimum parametrization. -/
def CertifiedModularParametrization.degreeFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (source : CertifiedModularParametrization curve) :
    Option (ModularDegreeFact curve) :=
  source.degree.map fun d => ⟨d.val, source.evidence, d.property⟩

/-- Read the checked Manin constant from a verified differential match. -/
def CertifiedModularParametrization.maninConstantFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (source : CertifiedModularParametrization curve) :
    Option (ManinConstantFact curve) :=
  source.maninConstant.map fun m => ⟨m.val, source.evidence, m.property⟩

/-- Read the checked optimality code from a verified period-image match. -/
def CertifiedModularParametrization.optimalFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (source : CertifiedModularParametrization curve) :
    Option (OptimalFact curve) :=
  source.optimality.map fun o => ⟨o.val, source.evidence, o.property⟩

/-- Reuse checked area and minimality evidence for this knowl. -/
def PeriodGeometryFacts.areaFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (source : PeriodGeometryFacts curve) :
    Option (AreaFact curve) :=
  source.area.map fun enclosure => ⟨enclosure, source.minimal⟩

/-- Reuse the independently checked heights on this minimal model. -/
def PeriodGeometryFacts.heightFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (source : PeriodGeometryFacts curve) :
    Option (FaltingsHeightFact curve) :=
  if source.height.isNone && source.stableHeight.isNone then none
  else some ⟨source.height, source.stableHeight, source.minimal⟩

/-- Combine independently established evidence for the integral points knowl. -/
def IntegralPointsFact.ofChecked {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (points : Option (Σ n : ℕ, Fin n → ↥curve.integralPoints))
    (fibers : Option (IntegralYFiberFacts curve))
    (complete : Option (CompleteIntegralPointFacts curve)) : Option (IntegralPointsFact curve) :=
  if h : (points.isSome || fibers.isSome || complete.isSome) = true then
    some ⟨points, fibers, complete, h⟩
  else none

/-- Combine checked residual image routes without inferring coverage from a single row. -/
def GaloisRepModellImageFact.ofChecked {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)]
    (row : Option (ModPrimeImageFact curve)) (listing : Option (ModPrimeImageListFact curve)) :
    Option (GaloisRepModellImageFact curve) :=
  if h : (row.isSome || listing.isSome) = true then some ⟨row, listing, h⟩ else none

/-- Combine checked prime-adic image routes without inferring coverage from a single row. -/
def GaloisRepElladicImageFact.ofChecked {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)]
    (row : Option (PadicImageLabelFact curve)) (listing : Option (PadicImageListFact curve)) :
    Option (GaloisRepElladicImageFact curve) :=
  if h : (row.isSome || listing.isSome) = true then some ⟨row, listing, h⟩ else none

/-- Combine finite generator and simultaneous adelic evidence without identifying their scopes. -/
def GaloisRepAdelicImageFact.ofChecked {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)]
    (generators : Option (FiniteGaloisImageFact curve))
    (simultaneous : Option (AdelicImageCertificate curve)) :
    Option (GaloisRepAdelicImageFact curve) :=
  if h : (generators.isSome || simultaneous.isSome) = true then
    some ⟨generators, simultaneous, h⟩
  else none

/-- Retain each independently verified component of a torsion-growth row. -/
def TorsionGrowthFact.ofChecked {curve : WeierstrassCurve ℤ}
    (field : Option (TorsionGrowthFieldFact curve))
    (subgroup : Option (StoredTorsionGrowthFact curve)) :
    Option (TorsionGrowthFact curve) :=
  if h : (field.isSome || subgroup.isSome) = true then some ⟨field, subgroup, h⟩ else none

/-- Project the attained maximum from the checked class matrix. -/
def IsogenyClassDegreeFact.ofClass {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (facts : IsogenyClassFacts curve) :
    IsogenyClassDegreeFact curve :=
  ⟨facts.classDegree, facts, facts.classDegree_mem, facts.le_classDegree⟩

/-- Project the subject row and export ordered rows only with native ordering evidence. -/
def IsogenyMatrixFact.ofClass {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (facts : IsogenyClassFacts curve)
    (ordering : Option (IsogenyClassOrdering facts.representatives)) : IsogenyMatrixFact curve :=
  ⟨ordering.map (fun _ => List.ofFn fun i => List.ofFn (facts.isogenyMatrix i)),
    facts.isogenyDegrees, facts, facts.isogenyDegrees_eq, fun _ h => by
      obtain ⟨order, _, rfl⟩ := Option.mem_map.mp h
      exact ⟨⟨order⟩, rfl⟩⟩

/-- Retain the checked catalogue values and their shared ordering evidence when available. -/
def LmfdbLabelFact.ofChecked {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (source : LmfdbCatalogueFacts curve) : Option (LmfdbLabelFact curve) :=
  if source.roster.isNone && source.orderedClass.isNone then none
  else some ⟨source.roster, source.orderedClass, source.number.map Subtype.val,
    source.classIndex.map Subtype.val, source.isoLabel.map Subtype.val,
    source.curveLabel.map Subtype.val, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;>
        obtain ⟨value, _, rfl⟩ := Option.mem_map.mp h <;> exact value.property⟩

/-- Construct the public Fact from existing checked evidence. -/
def ComplexMultiplicationFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (source : ComplexMultiplicationFacts curve) : ComplexMultiplicationFact curve :=
  ⟨source, source.endomorphismRing⟩

/-- Construct the public Fact from existing checked evidence. -/
def IntrinsicTorsionOrderFact.ofEvidence {curve : WeierstrassCurve ℤ}
    (source : IntrinsicTorsionFact curve) : IntrinsicTorsionOrderFact curve :=
  ⟨source, ⟨source.reported_eq_one, source.torsion_card.trans source.reported_eq_one.symm⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def CremonaLabelFact.ofEvidence {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (source : CremonaSingletonFacts curve) : CremonaLabelFact curve :=
  ⟨source, ⟨fun n _ => n.property, fun s _ => s.property, fun s _ => s.property⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def MaximalElladicGaloisRepFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (source : NonmaxPrimeSupportFact curve)
    (radical : Option { n : ℕ // n = source.primes.prod (fun p => (p : ℕ)) }) :
    MaximalElladicGaloisRepFact curve :=
  ⟨source, radical.map Subtype.val, ⟨source.nonCM, source.complete, fun _ h => by
    obtain ⟨n, _, rfl⟩ := Option.mem_map.mp h
    exact n.property⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def SerreInvariantsFact.ofEvidence {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (source : SemistableSerreRecipeFact curve) : SerreInvariantsFact curve :=
  ⟨source, ⟨source.minimal, source.semistable, source.goodAtTwo, source.exactRows⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def SzpiroRatioFact.ofEvidence {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (source : ModifiedSzpiroRatioFacts curve) : SzpiroRatioFact curve :=
  ⟨source, ⟨source.one_lt_conductor, source.error_nonneg, source.within_error⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def AnalyticShaOrderFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (source : RoundedAnalyticShaFact curve) : AnalyticShaOrderFact curve :=
  ⟨source, ⟨source.value_pos, source.rounds, fun ps _ => ps.property⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def MinimalTwistFact.ofEvidence {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (source : MinimumQuadraticTwistEvidence curve) : MinimalTwistFact curve :=
  ⟨source, ⟨source.minimum.minimal, source.minimum.conductor_minimal⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def ModulusImagesFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)]
    (source : ModulusImageListFact curve) : ModulusImagesFact curve :=
  ⟨source, ⟨source.sublist, source.hasEvidence⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def IwasawaInvariantsFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (source : IwasawaFacts curve) : IwasawaInvariantsFact curve :=
  ⟨source, ⟨source.symbols.correct, fun row _ => row.symbol_eq⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def FaltingsHeightIndexFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (source : FaltingsIndexFact curve) : FaltingsHeightIndexFact curve :=
  ⟨source, source.mem_predecessors⟩

/-- Construct the public Fact from existing checked evidence. -/
def FaltingsAreaRatioFact.ofEvidence {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (source : FaltingsRatioFact curve) : FaltingsAreaRatioFact curve :=
  ⟨source, source.area_eq⟩

/-- Construct the public Fact from existing checked evidence. -/
def RegulatorFact.ofEvidence {W : WeierstrassCurve ℚ} [W.toAffine.IsElliptic]
    (source : RegulatorFacts W) : RegulatorFact W :=
  ⟨source, ⟨source.error_nonneg, source.within_error⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def CanonicalHeightFact.ofEvidence {curve : WeierstrassCurve ℚ}
    [curve.IsElliptic] {n : ℕ} {points : Fin n → curve.toAffine.Point}
    (source : CanonicalHeightFacts points) : CanonicalHeightFact points :=
  ⟨source, fun i => ⟨source.error_nonneg i, source.within_error i⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def TorsionSubgroupFact.ofEvidence
    {curve : WeierstrassCurve ℚ} {n : ℕ} {points : Fin n → curve.toAffine.Point}
    (source : TorsionPresentation points) : TorsionSubgroupFact points :=
  ⟨source, ⟨source.factor_nontrivial, source.factors_divide, source.realization⟩⟩

/-- Construct the public Fact from existing checked evidence. -/
def TorsionPrimeSupportFact.ofEvidence {curve : WeierstrassCurve ℤ}
    (source : TorsionPrimeSupportFacts curve) : TorsionPrimeSupportFact curve :=
  ⟨source, ⟨source.nodup, source.exact_support⟩⟩

/-- Expose complete class evidence without requiring a native ordering. -/
def IsogenyClassFact.ofEvidence {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (evidence : IsogenyClassFacts curve) (ordering : Option (IsogenyClassOrdering
      evidence.representatives)) : IsogenyClassFact curve :=
  ⟨evidence, ordering, evidence.distinct, evidence.exhaustive⟩

/-- Project the checked class and prime from the native normalized ball. -/
def PadicRegulatorBallFact.ofEvidence {curve : WeierstrassCurve ℤ}
    (source : StoredPadicRegulatorFact curve) : PadicRegulatorBallFact curve :=
  ⟨source, source.classLabel_eq, source.prime_eq, source.normalized,
    source.valuation_eq, source.contains⟩

/-- Project the verified ball containment in the rank-zero case. -/
def RankZeroPadicRegulatorBallFact.ofEvidence {curve : WeierstrassCurve ℤ}
    (source : RankZeroPadicRegulatorFact curve) : RankZeroPadicRegulatorBallFact curve :=
  ⟨source, source.contains⟩

end VerifiedLmfdb
