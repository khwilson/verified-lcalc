/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts


/-! # Proof attachments and checked elliptic-curve certificates

* `IntegralCurveProofs` extends the equation invariant proofs with optional Mordell–Weil rank
  bounds over ℚ, exhaustive integral abscissa support, complete isogeny class evidence, and
  proofs of the real regulator, real period, Tamagawa product, and analytic BSD quotient.
* `EllipticCertificate` is the checked result indexed by the supplied integral equation and
  exported as `Name.certificate`. It carries nonsingularity, equation and rational invariants,
  algebraic, arithmetic, analytic, torsion and isogeny facts.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve

/-- Lean proofs accepted alongside raw claims on an integral Weierstrass equation. -/
structure IntegralCurveProofs (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] extends EllipticProofs curve where
  /-- Previously established global minimality, reused without a new transcript. -/
  globalMinimality : Option (GlobalMinimalityFact curve) := none
  /-- Proved endpoints of a Mordell–Weil rank interval on the rational curve. -/
  algebraicRank : Option (AlgebraicRankBounds (curve.baseChange ℚ)) := none
  /-- A proved real regulator enclosure for this equation. -/
  regulator : Option (RegulatorFact (curve.baseChange ℚ)) := none
  /-- Checked curve membership with independent evidence for saturation of that same family. -/
  mordellWeilSaturation : Option
    (Σ generators : MwGeneratorsFact curve, MordellWeilSaturationWitness generators.family.2) :=
    none
  /-- Exhaustive abscissa support for integral points on the supplied equation. -/
  integralXSupport : Option (IntegralXSupport curve) := none
  /-- Proof of the complete isogeny class and, optionally, its native LMFDB ordering. -/
  isogenyClass : Option (IsogenyClassEvidence curve) := none
  /-- Complete ordered isogeny classes at the actual conductor, with the subject's index. -/
  conductorClassRoster : Option (ConductorClassRoster curve) := none
  /-- Proof of every arithmetic coefficient used in the published trace fingerprint. -/
  traceHashCoefficients : Option (TraceHashCoefficients curve) := none
  /-- Conductor scope and complete singleton proofs for Cremona label checks. -/
  cremonaSingleton : Option (CremonaSingletonEvidence curve) := none
  /-- Actual non-CM and complete exceptional support evidence for the local Tate modules. -/
  nonmaxSupport : Option (NonmaxPrimeSupportFact curve) := none
  /-- Proof that the submitted matrices generate the entire finite torsion image. -/
  adelicGenerators :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (FiniteGaloisImageFact curve) := none
  /-- Exact simultaneous adelic image evidence for the submitted numeric fields or partial label. -/
  adelicImage :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (AdelicImageFact curve) := none
  /-- Exact residual image evidence for the submitted prime row. -/
  modPrimeImage :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (ModPrimeImageFact curve) := none
  /-- Exact residual image evidence for the submitted curve-level label list. -/
  modPrimeImages :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (ModPrimeImageListFact curve) := none
  /-- Exact comparison with the submitted prime-adic row. -/
  padicImage :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (PadicImageLabelFact curve) := none
  /-- Exact comparisons for the submitted list of prime-adic labels. -/
  padicImages :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (PadicImageListFact curve) := none
  /-- Verified entries of the source list of modular-curve labels for finite images. -/
  modulusImages :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (ModulusImageListFact curve) := none
  /-- Proof identifying the geometric endomorphism ring. -/
  complexMultiplication : Option (ComplexMultiplicationFacts curve) := none
  /-- Proof of a globally minimal integral model of a minimum-conductor quadratic twist. -/
  minimumQuadraticTwist : Option (MinimumQuadraticTwistEvidence curve) := none
  /-- Minimal model and exact conductor identification for a modified Szpiro enclosure. -/
  modifiedSzpiroRatio : Option (ModifiedSzpiroRatioEvidence curve) := none
  /-- Evidence of strict torsion growth in the field presented by the submitted polynomial. -/
  torsionGrowthField : Option (TorsionGrowthFieldFact curve) := none
  /-- An exact presentation of the full torsion group over the reported growth field. -/
  torsionGrowth : Option (TorsionGrowthFacts curve) := none
  /-- A proved height enclosure indexed by its ordered rational point list. -/
  canonicalHeights : Option (Σ points : (Σ n : ℕ,
    Fin n → (curve.baseChange ℚ).toAffine.Point), CanonicalHeightFacts points.2) := none
  /-- Proved position in the complete class's Faltings-height order. -/
  faltingsIndex : Option (FaltingsIndexFact curve) := none
  /-- Proved minimum modular map and its normalized differential and period image. -/
  modularParametrization : Option (ModularParametrizationFacts curve) := none
  /-- Proved complex period area, Faltings heights and class-relative area ratio. -/
  periodGeometry : Option (PeriodGeometryFacts curve) := none
  /-- Normalized cyclotomic interpolation and optional Iwasawa threshold evidence. -/
  iwasawa : Option (IwasawaFacts curve) := none
  /-- Proved enclosure for the full minimal real period. -/
  realPeriod : Option (RealPeriodFact curve) := none
  /-- Proved product of all intrinsic finite-place Tamagawa numbers. -/
  tamagawaProduct : Option (TamagawaProductFact curve) := none
  /-- Proved enclosure for the analytic BSD quotient under explicit realizations. -/
  analyticSha : Option (AnalyticShaFact curve) := none
  /-- Independent rank-one class regulator evidence before matching the reported ball. -/
  storedPadicRegulator : Option (StoredPadicRegulatorEvidence curve) := none

/-- The family-indexed certificate exported by the verification command. -/
structure EllipticCertificate (curve : WeierstrassCurve ℤ)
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
  /-- The j-invariant of the rational curve. -/
  jInvariant : Option (JInvariantFact curve) := none
  /-- The truth value for integrality of the rational j-invariant. -/
  jIntegral : Option (JIntegralFact curve) := none
  /-- The checked abc-quality enclosure. -/
  abcQuality : Option (AbcQualityFacts curve) := none
  /-- The checked integral points at the available proof strength. -/
  integralPoints : Option (IntegralPointsFact curve) := none
  /-- Checked free and torsion generator families, when supplied. -/
  mwGenerators : Option (MordellWeilGeneratorsFact curve) := none
  /-- Checked Néron–Tate height enclosures for the generator list in its supplied order. -/
  canonicalHeight :
    let source := ((mwGenerators.bind MordellWeilGeneratorsFact.free).map
      MwGeneratorsFact.family).getD ⟨0, Fin.elim0⟩
    Option (CanonicalHeightFact source.2) := none
  /-- The supplied indexed integral points checked for infinite order. -/
  infiniteOrderPoints :
    let source := (integralPoints.bind IntegralPointsFact.points).getD ⟨0, Fin.elim0⟩
    Option (List { i : Fin source.1 // ¬ IsOfFinAddOrder (source.2 i).val }) := none
  /-- The indexed family from the integral coordinates checked for integer independence. -/
  independentPoints :
    let source := (integralPoints.bind IntegralPointsFact.points).getD ⟨0, Fin.elim0⟩
    Option (IndependentPointFacts (fun i => (source.2 i).val)) := none
  /-- The indexed family from the rational generator list checked for integer independence. -/
  independentGeneratorPoints :
    let source := ((mwGenerators.bind MordellWeilGeneratorsFact.free).map
      MwGeneratorsFact.family).getD ⟨0, Fin.elim0⟩
    Option (IndependentPointFacts source.2) := none
  /-- Exact and partial evidence about the rational Mordell–Weil rank. -/
  rank : Option (RankFact curve) := none
  /-- A checked enclosure of the intrinsic real regulator. -/
  regulator : Option (RegulatorFact (curve.baseChange ℚ)) := none
  /-- The checked factorization and the resulting global minimality theorem. -/
  minimalityTranscript : Option (MinimalityTranscriptFact curve) := none
  /-- Exact bad-prime list and count, when checked. -/
  badReduction : Option (BadReductionFact curve) := none
  /-- Local minimality of the model at each checked input prime. -/
  localPrimes : Option (PrimeRowsFact curve (LocalValueFact Unit (LocalPrimeSpec curve))
    LocalValueFact.prime) := none
  /-- Checked valuations of the minimal discriminant. -/
  discriminantValuation : Option (PrimeRowsFact curve
    (LocalValueFact ℕ (DiscriminantValuationSpec curve)) LocalValueFact.prime) := none
  /-- Checked valuations of the denominator of the rational j-invariant. -/
  jInvariantDenominatorValuation : Option (PrimeRowsFact curve
    (LocalValueFact ℕ (fun p n => (curve.baseChange ℚ).j.den.factorization p = n))
    LocalValueFact.prime) := none
  /-- Checked signed reduction types at the supplied primes. -/
  reductionType : Option (PrimeRowsFact curve (LocalValueFact ℤ (ReductionTypeSpec curve))
    LocalValueFact.prime) := none
  /-- Checked canonical Kodaira facts at the supplied primes. -/
  kodairaSymbols : Option (PrimeRowsFact curve (LocalKodairaFact curve)
    (fun row => row.prime.val)) := none
  /-- The complete checked Tamagawa and Kodaira rows over the proved bad-prime roster. -/
  tamagawaNumbers : Option (TamagawaNumberFact curve) := none
  /-- Independently checked local Tamagawa rows available without the complete canonical roster. -/
  localTamagawaRows : Option (LocalTamagawaRows curve) := none
  /-- Validity of the supplied finite arithmetic transcripts. -/
  localTranscripts : Option (LocalTranscriptsFact curve) := none
  /-- Checked arithmetic local signs using the same shared finite transcript. -/
  localRootNumbers : Option (PrimeRowsFact curve
    (LocalRootNumberFact curve ((localTranscripts.map LocalTranscriptsFact.d).getD ⟨none, none⟩))
    (fun row => row.prime.val)) := none
  /-- The checked level of the modular realization. -/
  conductor : Option (ConductorFact curve) := none
  /-- The checked root number of the modular realization. -/
  rootNumber : Option (RootNumberFact curve) := none
  /-- Conditional real enclosure of one supplied order of the scaled central Mellin derivative. -/
  mellinMoment : Option (Σ order : ℕ, MellinMomentFact curve order) := none
  /-- Checked prime-power exponents of the level, for the supplied primes only. -/
  conductorValuation : Option (PrimeRowsFact curve
    (LocalValueFact ℕ (ConductorValuationSpec curve)) LocalValueFact.prime) := none
  /-- A central payload, including when it only supports the finite numerical check. -/
  centralNumerics : Option (CentralNumericalFact curve) := none
  /-- A first-derivative payload, including when it only supports the finite numerical check. -/
  derivativeNumerics : Option (DerivativeNumericalFact curve) := none
  /-- A rank result available only with checked arithmetic witnesses and an explicit realization. -/
  analyticRank : Option (ConditionalAnalyticRank curve) := none
  /-- A reported Taylor leading coefficient checked against the actual enclosure. -/
  specialValue : Option (SpecialLValueFacts curve) := none
  /-- A p-adic regulator enclosure supported by a checked rank-zero proof. -/
  padicRegulator : Option (RankZeroPadicRegulatorBallFact curve) := none
  /-- The checked normalized regulator ball for the producer's rank-one class model. -/
  storedPadicRegulator : Option (PadicRegulatorBallFact curve) := none
  /-- The submitted points generate the full rational torsion subgroup, when proved. -/
  torsionGeneration :
    let source := ((mwGenerators.bind MordellWeilGeneratorsFact.torsion).map
      (·.points.family)).getD ⟨0, Fin.elim0⟩
    Option (PLift (AddSubgroup.closure (Set.range source.2) =
      AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point)) := none
  /-- The verified invariant factors and their images in the supplied family. -/
  torsionSubgroup :
    let source := ((mwGenerators.bind MordellWeilGeneratorsFact.torsion).map
      (·.points.family)).getD ⟨0, Fin.elim0⟩
    Option (TorsionSubgroupFact source.2) := none
  /-- Evidence that the full torsion order divides a checked positive bound. -/
  torsionDivisor : Option (TorsionDivisorFacts curve) := none
  /-- The exact cardinality of the whole torsion subgroup when determined. -/
  torsionOrder : Option (TorsionOrderFact curve) := none
  /-- Exact distinct prime support, only when the full torsion cardinality is known. -/
  torsionPrimes : Option (TorsionPrimeSupportFact curve) := none
  /-- Checked intrinsic subgroup order when the full rational torsion group is trivial. -/
  intrinsicTorsion : Option (IntrinsicTorsionOrderFact curve) := none
  /-- The checked field and any exact torsion growth subgroup for this row. -/
  torsionGrowth : Option (TorsionGrowthFact curve) := none
  /-- A checked oriented rational isogeny edge and its integral target. -/
  isogeny : Option (Σ target : WeierstrassCurve ℤ, DegreeTwoIsogenyFact curve target) := none
  /-- The complete isogeny class with derived summaries and optional native LMFDB ordering. -/
  isogenyClass : Option (IsogenyClassFact curve) := none
  /-- Maximum of the minimum degrees across the complete isogeny class. -/
  isogenyClassDegree : Option (IsogenyClassDegreeFact curve) := none
  /-- Exact isogeny degree data, with the ordered matrix when the native order is checked. -/
  isogenyMatrix : Option (IsogenyMatrixFact curve) := none
  /-- Checked LMFDB ordering indices and encoded labels for the supplied equation. -/
  lmfdbCatalogue : Option (LmfdbLabelFact curve) := none
  /-- A published trace fingerprint checked against every prescribed coefficient. -/
  traceHash : Option (TraceHashFact curve) := none
  /-- Cremona number and labels when the relevant orderings are singleton. -/
  cremonaCatalogue : Option (CremonaLabelFact curve) := none
  /-- Complete checked exceptional support for the non-CM curve. -/
  nonmaxPrimes : Option (MaximalElladicGaloisRepFact curve) := none
  /-- The checked finite generators and simultaneous adelic image. -/
  galoisRepAdelicImage :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (GaloisRepAdelicImageFact curve) := none
  /-- Checked residual images from the single-row or curve-level list inputs. -/
  galoisRepModellImage :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (GaloisRepModellImageFact curve) := none
  /-- Checked local Tate-module images from the single-row or curve-level list inputs. -/
  galoisRepElladicImage :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (GaloisRepElladicImageFact curve) := none
  /-- The verified sublist of modular-curve labels for finite images. -/
  modulusImages :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (ModulusImagesFact curve) := none
  /-- Complete exceptional triples under the semistable Serre recipe. -/
  serreInvariants : Option (SerreInvariantsFact curve) := none
  /-- Checked identification of the geometric endomorphism ring. -/
  complexMultiplication : Option (ComplexMultiplicationFact curve) := none
  /-- Checked minimum-conductor twist and its globally minimal integral equation. -/
  minimumQuadraticTwist : Option (MinimalTwistFact curve) := none
  /-- Checked modified Szpiro ratio enclosure. -/
  modifiedSzpiroRatio : Option (SzpiroRatioFact curve) := none
  /-- Checked position in the complete class's Faltings-height order. -/
  faltingsIndex : Option (FaltingsHeightIndexFact curve) := none
  /-- The independently checked minimum modular map and its differential and period evidence. -/
  modularParametrization : Option (ModularParametrizationFacts curve) := none
  /-- Checked degree of a minimum rational modular parametrization. -/
  modularDegree : Option (ModularDegreeFact curve) := none
  /-- Checked differential scaling of a minimum rational modular parametrization. -/
  maninConstant : Option (ManinConstantFact curve) := none
  /-- Checked binary optimality status. -/
  optimal : Option (OptimalFact curve) := none
  /-- Checked area of the complex Néron period lattice. -/
  area : Option (AreaFact curve) := none
  /-- Checked height and stable height, each with its own enclosure. -/
  faltingsHeight : Option (FaltingsHeightFact curve) := none
  /-- Checked ratio to the largest area in the complete isogeny class. -/
  faltingsRatio : Option (FaltingsAreaRatioFact curve) := none
  /-- Checked Iwasawa rows and threshold, with the normalized modular-symbol model. -/
  iwasawa : Option (IwasawaInvariantsFact curve) := none
  /-- Checked full real period enclosure. -/
  realPeriod : Option (RealPeriodFact curve) := none
  /-- Checked product of the intrinsic finite-place Tamagawa numbers. -/
  tamagawaProduct : Option (TamagawaProductFact curve) := none
  /-- Checked analytic BSD quotient enclosure under explicit modular realizations. -/
  analyticSha : Option (AnalyticShaFact curve) := none

end VerifiedLmfdb
