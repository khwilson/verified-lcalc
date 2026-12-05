/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Certificate.Contracts
import VerifiedLmfdb.Certificate.Witnesses
import Lean

/-! This consumer checks the public data contracts without importing certification backends. -/

open VerifiedLmfdb Lean Elab Command

#check GlobalMinimalityFact.correct
#check EllipticCertificate.minimalWeierstrassEquation
#check DiscriminantFact.correct
#check SemistableFact.correct
#check SquarefreeDiscriminantFact.correct
#check PotentialGoodReductionFact.correct
#check PrimeCoefficientsFact.correct
#check DirichletCoefficientsFact.correct
#check EllipticCertificate.discriminant
#check EllipticCertificate.semistable
#check EllipticCertificate.squarefreeDiscriminant
#check EllipticCertificate.potentialGoodReduction
#check EllipticCertificate.primeCoefficients
#check EllipticCertificate.dirichletCoefficients
#check RealPeriodFact
#check TamagawaProductFact
#check AnalyticShaFact
#check RoundedAnalyticShaFact
#check PadicRegulatorClaim
#check StoredPadicRegulatorEvidence
#check StoredPadicRegulatorFact.contains
#check PadicRegulatorReport
#check RankZeroPadicRegulatorFact.contains
#check EllipticCertificate.padicRegulator
#check IntegralXSupport
#check CompleteIntegralPointFacts
#check DegreeTwoIsogenyFact
#check IsogenyClassModel
#check IsogenyClassOrdering
#check ConductorClassRoster
#check LmfdbCatalogueFacts
#check TraceHashCoefficients
#check TraceHashFact.correct
#check EllipticCertificate.traceHash
#check CremonaSingletonEvidence
#check CremonaSingletonFacts
#check EllipticCertificate.cremonaCatalogue
#check EllipticCertificate.lmfdbCatalogue
#check IsogenyClassEvidence
#check EllipticCertificate.isogenyClass
#check NonmaxPrimeSupportFact
#check AdelicGeneratorsClaim
#check FiniteGaloisImageFact
#check SemistableSerreRecipeFact
#check ModPrimeImageFact
#check ModPrimeImageListFact
#check ModPrimeImageCoverage
#check EllipticCertificate.galoisRepModellImage
#check EllipticCertificate.nonmaxPrimes
#check EllipticCertificate.galoisRepAdelicImage
#check PadicImageLabelFact
#check PadicImageListFact
#check ModulusImageLabelFact
#check ModulusImageListFact
#check AdelicImageFact
#check AdelicGenusFact
#check AdelicImageCertificate
#check EllipticCertificate.serreInvariants
#check EllipticCertificate.complexMultiplication
#check EllipticCertificate.minimumQuadraticTwist
#check EllipticCertificate.modifiedSzpiroRatio
#check EllipticCertificate.faltingsHeight
#check EllipticCertificate.modularDegree
#check CertifiedModularParametrization.maninConstant
#check CertifiedModularParametrization.optimality
#check EllipticCertificate.iwasawa
#check IwasawaPrimeEvidence
#check IwasawaThresholdEvidence
#check EllipticCertificate.faltingsIndex
#check FaltingsIndexFact.mem_predecessors
#check EllipticCertificate.intrinsicTorsion
#check IntrinsicTorsionFact.torsion_card
#check PeriodGeometryFacts.area
#check PeriodGeometryFacts.height
#check PeriodGeometryFacts.stableHeight
#check FaltingsRatioFact.area_eq
#check PeriodGeometryEnclosure.within_error
#check ModifiedSzpiroRatioEvidence
#check MinimumQuadraticTwistEvidence.uniqueMinimum
#check TorsionGrowthFact.field
#check EllipticCertificate.canonicalHeight
#check TorsionGrowthFieldFact.growth
#check EllipticWitness.torsionGrowthFactors
#check IntegralCurveProofs.torsionGrowth
#check EllipticCertificate.torsionGrowth
#check StoredTorsionGrowthFact.polynomial_eq
#check StoredTorsionGrowthFact.degree_eq
#check StoredTorsionGrowthFact.factors_eq
#check TorsionGrowthFacts.equivalence
#check CanonicalHeightFacts.within_error
#check Box
#check PrecisionPolicy
#check EllipticCurve.MinimalityWitness
#check EllipticCurve.TateWitness
#check EllipticCurve.WildData
#check EllipticCurve.CentralResult
#check EllipticCurve.DerivativeResult
#check EllipticCurve.CentralPayloadCorrect
#check EllipticCurve.DerivativePayloadCorrect
#check EllipticCurve.AlgebraicRankBounds
#check Witness
#check Certificate
#check Box.Contains
#check Encloses
#check AnalyticCertificate
#check Artifacts.WitnessAccepts
#check Artifacts.Checked
#check NumericalRanks.CutoffAccepts
#check NumericalRanks.Checked
#check Artifacts.AnalyticEvidence
#check NumericalRanks.Evidence
#check NumericalRanks.SmallDerivatives
#check NumericalRanks.ExactVanishingHypothesis
example (curve : WeierstrassCurve ℤ) : Type := IntegralXSupport curve
example (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] :
    Type := CompleteIntegralPointFacts curve
example (source target : WeierstrassCurve ℤ) : Type := DegreeTwoIsogenyFact source target
example : Type := TorsionBoundWitness
#check EllipticCertificate.localRootNumbers
example : LocalReductionClaim → Option ℤ := LocalReductionClaim.rootNumber
example {R : Type} [CommRing R] : Type := DiscriminantWitness R
example {R : Type} [CommRing R] (curve : WeierstrassCurve R) : Type := EllipticProofs curve
example (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] :
    Type := JInvariantFact curve
example (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] :
    Type := IntegralYFiberFacts curve
example (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    (hn : curve.Δ ≠ 0) (generators : MwGeneratorsFact curve)
    (order : Fin generators.family.1 → ℕ) (positive : ∀ i, 0 < order i)
    (exactOrder : ∀ i, addOrderOf (generators.family.2 i) = order i) :
    EllipticCertificate curve :=
  { nonsingular := hn
    equationFacts := {}
    mwGenerators := some ⟨none,
      some ⟨generators, some (fun i => ⟨⟨order i, positive i⟩, exactOrder i⟩)⟩, rfl⟩ }

example (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    (hn : curve.Δ ≠ 0) (x y : ℚ) (h : (curve.baseChange ℚ).toAffine.Equation x y)
    (m : ℕ+) (exactOrder : addOrderOf (WeierstrassCurve.Affine.Point.mk h) = (m : ℕ)) :
    EllipticCertificate curve :=
  { nonsingular := hn
    equationFacts := {}
    mwGenerators := some ⟨none,
      some ⟨{ family := ⟨1, fun _ => .mk h⟩
              coordinates := fun _ => (x, y)
              correct := fun _ => ⟨h, rfl⟩ },
        some (fun _ => ⟨m, exactOrder⟩)⟩, rfl⟩ }

example (curve : WeierstrassCurve ℚ) [curve.IsElliptic] {n : Nat}
    (source : Fin n → curve.toAffine.Point) : Type := IndependentPointFacts source
example (curve : WeierstrassCurve ℤ) : Type := TorsionDivisorFacts curve
example (curve : WeierstrassCurve ℤ) : Type := TorsionPrimeSupportFacts curve
example : Type := Box
example : Type := PrecisionPolicy
example : Type := EllipticCurve.MinimalityWitness
example : Type := EllipticCurve.TateWitness
example : Type := EllipticCurve.WildData
example : Type := EllipticCurve.CentralResult
example : Type := EllipticCurve.DerivativeResult
example (result : EllipticCurve.CentralResult) : Prop := EllipticCurve.CentralPayloadCorrect result
example (result : EllipticCurve.DerivativeResult) : Prop :=
  EllipticCurve.DerivativePayloadCorrect result
example {W : WeierstrassCurve ℚ} [W.toAffine.IsElliptic] :
    Type := EllipticCurve.AlgebraicRankBounds W

run_cmd do
  let env ← getEnv
  let imported := env.allImportedModuleNames
  for removed in [`VerifiedLmfdb.Certificate.Artifacts.Data,
      `VerifiedLmfdb.Certificate.Numerical.Outputs,
      `VerifiedLmfdb.Certificate.Numerical.RankData,
      `VerifiedLmfdb.Certificate.Support.Regulator,
      `VerifiedLmfdb.Certificate.Support.SpecialValue,
      `VerifiedLmfdb.Certificate.Support.Transcripts] do
    if imported.contains removed then
      throwError "contract umbrella imported removed compatibility shim {removed}"
  for aliasName in [`instReprRequest_1, `instDecidableEqRequest_1,
      `instReprArtifact_1, `instDecidableEqArtifact_1] do
    if env.contains aliasName then
      throwError "contract umbrella exposed obsolete instance alias {aliasName}"
  for backend in [`VerifiedLmfdb.Verification.CurveData,
    `VerifiedLmfdb.Verification.PadicRegulator,
    `VerifiedLmfdb.Verification.IntegralPointCount,
    `VerifiedLmfdb.Verification.DegreeTwoIsogeny,
    `VerifiedLmfdb.Verification.DegreeTwoIsogenyRaw,
    `VerifiedLmfdb.Verification.IsogenyClass,
    `VerifiedLmfdb.Verification.LmfdbCatalogue,
    `VerifiedLmfdb.Verification.Support.GaloisImage,
    `VerifiedLmfdb.Verification.Support.AlgebraicRank,
    `VerifiedLmfdb.Verification.Support.CurveProofs,
    `VerifiedLmfdb.Verification.Support.ExtensionData,
    `VerifiedLmfdb.Verification.Support.Isogenies,
    `VerifiedLmfdb.Verification.Support.Points,
    `VerifiedLmfdb.Verification.Support.Torsion,
    `VerifiedLmfdb.Verification.Support.TorsionPresentation,
    `VerifiedLmfdb.Verification.Support.Analytic,
    `VerifiedLmfdb.Verification.Support.Enclosures,
    `VerifiedLmfdb.Verification.Support.Evidence,
    `VerifiedLmfdb.Verification.Support.ArtifactContracts,
    `VerifiedLmfdb.Verification.Support.SerreRecipe,
    `VerifiedLmfdb.Verification.Support.Arithmetic,
    `VerifiedLmfdb.Verification.KnowlFacts,
    `VerifiedLmfdb.Verification.Support.BSDQuotient,
    `VerifiedLmfdb.Verification.Support.CheckedElliptic,
    `VerifiedLmfdb.Verification.Support.EllipticWitness,
    `VerifiedLmfdb.Verification.Support.SerreInvariants,
    `VerifiedLmfdb.Tactic.CertifyECGalois,
    `VerifiedLmfdb.Verification.ModifiedSzpiroRatio,
    `VerifiedLmfdb.Verification.PeriodGeometry,
    `VerifiedLmfdb.Verification.Analytic,
    `VerifiedLmfdb.Verification.TorsionBoundFacts,
    `VerifiedLmfdb.Verification.EllipticCurve.TorsionBound,
    `VerifiedLmfdb.Numerics.Scan,
    `VerifiedLmfdb.Verification.CertificateSoundness,
    `VerifiedLmfdb.Verification.NumericalRankSoundness,
    `VerifiedLmfdb.Numerics.ScanPrecision,
    `VerifiedLmfdb.Verification.ArtifactCheck,
    `VerifiedLmfdb.Numerics.EllipticCurve.CentralCore,
    `VerifiedLmfdb.Numerics.EllipticCurve.DerivativeCore,
    `VerifiedLmfdb.Verification.CentralEvaluator,
    `VerifiedLmfdb.Verification.AbcQuality,
    `VerifiedLmfdb.Verification.StoredInvariants,
    `VerifiedLmfdb.Verification.DerivativeEvaluator] do
    if imported.contains backend then
      throwError m!"contract umbrella imported backend module {backend}"

-- Every migrated Fact has its canonical declaration home and ordinary dependencies.
run_cmd do
  let env ← getEnv
  let moduleName := `VerifiedLmfdb.Certificate.Facts
  for name in [``GlobalMinimalityFact, ``DiscriminantFact, ``SemistableFact,
      ``SquarefreeDiscriminantFact, ``PotentialGoodReductionFact,
      ``PrimeCoefficientsFact, ``DirichletCoefficientsFact] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing Fact {name}"
    unless env.allImportedModuleNames[idx.toNat]! == moduleName do
      throwError "{name} must be declared in {moduleName}"
    for axiomName in ← liftTermElabM (Lean.collectAxioms (name ++ `mk)) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected Fact constructor axiom: {name}: {axiomName}"
