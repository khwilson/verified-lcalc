/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.FinitePrimes
public import VerifiedLmfdb.Certificate.Witnesses.Analytic
public import VerifiedLmfdb.Certificate.Tate.PotentialGoodReductionSpec
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import VerifiedLmfdb.Certificate.ModTwoImageSpec

/-! # Knowl-keyed checked facts

The checked outputs are indexed by the curve and any other prerequisites they use.
A collection can contain separately checked rows, with complete coverage when proved.
Coefficients certify their supplied indices or prefix. The certificate fields do not
assert primality or completeness for the coefficient-index list.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve TauCeti Modularity
open scoped Matrix

/-! ## Checked outputs reused by the certificate -/

/-- A checked factorization and error bound for the curve's abc quality. -/
structure AbcQualityFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Exact rational value reported for the abc quality. -/
  reported : ℚ
  /-- Verified absolute error radius around the reported value. -/
  error : ℚ
  /-- All prime factors of the abc product, with multiplicity. -/
  factors : List ℕ
  /-- The abc quality is defined at this j-invariant. -/
  defined : (curve.baseChange ℚ).j ≠ 0 ∧ (curve.baseChange ℚ).j ≠ 1728
  /-- The factors multiply to the complete abc product. -/
  factorization_eq :
    let q := (curve.baseChange ℚ).j / 1728
    let c : ℤ := q.den
    factors.prod = (q.num * (c - q.num) * c).natAbs
  /-- Every supplied factor is prime. -/
  factors_prime : ∀ p ∈ factors, p.Prime
  /-- The intrinsic abc quality is within the reported error. -/
  within_error :
    |(curve.baseChange ℚ).abcQuality defined - (reported : ℝ)| ≤ (error : ℝ)
  /-- The combined guarantees about the reported abc quality. -/
  correct : (type_of% defined) ∧ (type_of% factorization_eq) ∧
    (type_of% factors_prime) ∧ (type_of% within_error)

/-- An enclosure for the LMFDB modified Szpiro ratio. The numerator uses the minimal
equation's c-invariants and the denominator uses the algorithmic conductor. -/
structure ModifiedSzpiroRatioFacts (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] extends ModifiedSzpiroRatioEvidence curve where
  /-- The logarithm of the conductor is positive. -/
  one_lt_conductor : 1 < conductor
  /-- Rational center of the reported enclosure. -/
  reported : ℚ
  /-- Absolute error radius for the report. -/
  error : ℚ
  /-- The radius is nonnegative. -/
  error_nonneg : 0 ≤ error
  /-- The logarithmic ratio of the larger minimal c-invariant power to the conductor
  lies within the stated error of the report. -/
  within_error :
    |Real.log (max (curve.c₄.natAbs ^ 3) (curve.c₆.natAbs ^ 2) : ℕ) /
      Real.log conductor - (reported : ℝ)| ≤ (error : ℝ)

/-- An exact checked trace fingerprint of the submitted equation. -/
structure TraceHashFact (curve : WeierstrassCurve ℤ) where
  /-- Full coefficient vector and its mathematical proof. -/
  evidence : TraceHashCoefficients curve
  /-- The reported canonical residue. -/
  value : ℤ
  /-- The hash of the actual rational L-function coefficients equals the reported residue. -/
  correct : lmfdbTraceHash (curve.baseChange ℚ) = value

/-- An intrinsic local Tamagawa factor with its completed-field equality. -/
structure LocalTamagawaFact (curve : WeierstrassCurve ℤ) where
  /-- The prime at which the factor was checked. -/
  prime : Nat.Primes
  /-- The verified local factor. -/
  value : ℕ
  /-- The factor agrees with the intrinsic local invariant of this curve. -/
  correct :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    (curve.baseChange ℚ).tamagawaNumberAt (rationalPlace (prime : ℕ)) = value

/-- An exact multiplicative-family index, or a proof of additive reduction at this prime. -/
structure LocalKodairaFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The prime at which the reduction symbol was checked. -/
  prime : Nat.Primes
  /-- The index of `Iₙ`, with `none` denoting the additive family. -/
  index : Option ℕ
  /-- An equality for the exact index, or exclusion of every `Iₙ`. -/
  correct :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    KodairaIndexSpec (curve.baseChange ℚ) (prime : ℕ) index

/-- The full canonical reduction symbol defined by Tate's algorithm over the rational
local ring. The equality applies to the rational curve independently of the input model. -/
structure LocalKodairaSymbolFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The prime at which the symbol was checked. -/
  prime : Nat.Primes
  /-- The full canonical Tate reduction symbol, including additive types. -/
  symbol : TauCeti.ReductionSymbol
  /-- The terminal symbol on a minimal equation over this prime's local ring. -/
  correct :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    (curve.baseChange ℚ).reductionSymbol (RationalLocalRing (prime : ℕ)) = symbol

/-- A local sign from the tame formula or validated wild data on a minimal local equation.
The equality concerns the arithmetic formula; intrinsic local epsilon-factor compatibility
requires a separate comparison theorem. -/
structure LocalRootNumberFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] (transcripts : WildData) where
  /-- The prime at which the sign was checked. -/
  prime : Nat.Primes
  /-- The given integral equation is minimal at this prime. -/
  minimal :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    IsMinimal (RationalLocalRing (prime : ℕ)) (curve.baseChange ℚ)
  /-- The signed value produced by the local arithmetic formula. -/
  value : ℤ
  /-- The value belongs to the set of local signs. -/
  isSign : value = 1 ∨ value = -1
  /-- Equality with the arithmetic formula at this prime. -/
  correct :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    wildLocalRootSpec curve transcripts (prime : ℕ) = value

/-- Verified entries of the submitted curve-level list, with optional non-CM exhaustiveness. -/
structure ModPrimeImageListFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- One exact conjugacy-class identification per listed label, in report order. -/
  images : List (ModPrimeImageFact curve)
  /-- Optional evidence that the list covers all and only the exceptional residual primes. -/
  coverage : Option (PLift (ModPrimeImageCoverage curve images)) := none

/-- The proved adelic invariants and optional formatting proof for a submitted partial label. -/
structure AdelicImageCertificate (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- Simultaneous adelic image with the supplied invariant proofs. -/
  facts : AdelicImageFact curve
  /-- A matching incomplete producer label, with its class suffix unspecified. -/
  partialLabel : Option { label : String //
    formatPartialAdelicImageOf (facts.level.map fun n => (n.val : ℕ))
      (facts.index.map fun i => (i.val : ℕ)) (facts.genus.map AdelicGenusFact.genus) =
        some label } := none

/-- A source list of finite image labels with evidence on an ordered sublist. -/
structure ModulusImageListFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The complete submitted list of raw labels. -/
  reported : List String
  /-- The verified entries in source order. -/
  entries : List (ModulusImageLabelFact curve)
  /-- Evidence for a sublist certifies only the corresponding source entries. -/
  sublist : (entries.map ModulusImageLabelFact.label).Sublist reported
  /-- A nonempty source list requires at least one genuinely verified entry. -/
  hasEvidence : reported = [] ∨ entries ≠ []
  /-- Optional evidence that every reported entry was checked, in source order. -/
  allEntries : Option (PLift ((entries.map ModulusImageLabelFact.label) = reported)) := none

/-- Complete exceptional list for Serre's semistable recipe with good reduction at two. -/
structure SemistableSerreRecipeFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The input integral equation is globally minimal. -/
  minimal : WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ) (curve.baseChange ℚ)
  /-- The curve has only good or multiplicative reduction. -/
  semistable : WeierstrassCurve.IsSemistable (NumberField.RingOfIntegers ℚ) (curve.baseChange ℚ)
  /-- The minimal discriminant is a unit at two. -/
  goodAtTwo : ¬ 2 ∣ curve.Δ.natAbs
  /-- The submitted exceptional primes, weights and conductors. -/
  rows : List (ℕ × ℕ × ℕ)
  /-- The submitted list agrees with the complete arithmetic recipe. -/
  exactRows : rows = semistableSerreInvariants curve.Δ.natAbs

/-- Proved local labels with optional coverage of all exceptional primes for non-CM curves. -/
structure PadicImageListFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The checked labels in source order. -/
  entries : List (PadicImageLabelFact curve)
  /-- Optional proof that the listed primes are precisely the nonmaximal integral primes. -/
  coverage : Option { support : NonmaxPrimeSupportFact curve //
    support.primes = (entries.map PadicImageLabelFact.prime).toFinset } := none

/-- A mathematically proved enclosure for an elliptic-curve regulator. -/
structure RegulatorFacts (W : WeierstrassCurve ℚ) [W.toAffine.IsElliptic] where
  /-- The center of the reported enclosure. -/
  reported : Rat
  /-- Its nonnegative absolute error radius. -/
  error : Rat
  /-- The error radius is nonnegative. -/
  error_nonneg : 0 ≤ error
  /-- TauCeti's regulator lies in the reported enclosure. -/
  within_error : |W.toAffine.regulator - (reported : ℝ)| ≤ (error : ℝ)
  /-- Optional exact rank-zero regulator value. -/
  exact_value : Option { value : ℝ // W.toAffine.regulator = value } := none

/-- Indices into a family of rational points and independence of precisely those points. -/
structure IndependentPointFacts {curve : WeierstrassCurve ℚ}
    [curve.IsElliptic] {n : Nat} (source : Fin n → curve.toAffine.Point) where
  /-- The number of selected points, certifying a rank lower bound. -/
  rank : Nat
  /-- The source index of each selected point. -/
  indices : Fin rank → Fin n
  /-- Integer linear independence of the corresponding rational points. -/
  independent : LinearIndependent ℤ (fun i => source (indices i))

/-- Integral seed points and the complete set of integral y-coordinates over each seed's x. -/
structure IntegralYFiberFacts (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The number of supplied seeds. -/
  n : ℕ
  /-- The supplied integral seed points, in input order. -/
  seeds : Fin n → ↥curve.integralPoints
  /-- The finite set of integral y-coordinates at each seed's abscissa. -/
  fiber : Fin n → Finset ℤ
  /-- The indexed fiber is exactly the set of solutions at that seed's integer abscissa. -/
  complete : ∀ (i : Fin n) (y : ℤ),
    y ∈ fiber i ↔ curve.toAffine.Equation (seeds i).val.xCoord.num y

/-- Complete integral coordinates and their exact affine integral-point count. -/
structure CompleteIntegralPointFacts (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Reusable evidence for exhaustive abscissa support on the same model. -/
  support : IntegralXSupport curve
  /-- The distinct integral solutions, excluding the point at infinity. -/
  coordinates : Finset (ℤ × ℤ)
  /-- Membership is equivalent to satisfying the integral equation. -/
  complete : ∀ p : ℤ × ℤ, p ∈ coordinates ↔ curve.toAffine.Equation p.1 p.2
  /-- The exact number of affine integral points. -/
  count : ℕ
  /-- The checked count is the cardinality of the finite coordinate set. -/
  coordinates_card : coordinates.card = count
  /-- The affine integral points form a finite set, including when the count is zero. -/
  finite : Finite curve.integralPoints
  /-- The checked count is the cardinality in the rational point group. -/
  integralPoints_card : Nat.card curve.integralPoints = count

/-- A positive common point-count divisor bounding the full rational torsion subgroup. -/
structure TorsionDivisorFacts (curve : WeierstrassCurve ℤ) where
  /-- The submitted primes and proposed gcd. -/
  evidence : TorsionBoundWitness
  /-- The first residue characteristic is prime. -/
  firstPrime_prime : evidence.firstPrime.Prime
  /-- The first residue characteristic is odd. -/
  firstPrime_odd : evidence.firstPrime ≠ 2
  /-- The first finite-field equation is nonsingular. -/
  firstGoodReduction :
    letI : Fact evidence.firstPrime.Prime := ⟨firstPrime_prime⟩
    (curve.baseChange (ZMod evidence.firstPrime)).IsElliptic
  /-- The second residue characteristic is prime. -/
  secondPrime_prime : evidence.secondPrime.Prime
  /-- The second residue characteristic is odd. -/
  secondPrime_odd : evidence.secondPrime ≠ 2
  /-- The second finite-field equation is nonsingular. -/
  secondGoodReduction :
    letI : Fact evidence.secondPrime.Prime := ⟨secondPrime_prime⟩
    (curve.baseChange (ZMod evidence.secondPrime)).IsElliptic
  /-- The claimed value is exactly the gcd of TauCeti's mathematical point counts. -/
  pointCountGcd :
    letI : Fact evidence.firstPrime.Prime := ⟨firstPrime_prime⟩
    letI : Fact evidence.secondPrime.Prime := ⟨secondPrime_prime⟩
    Nat.gcd (curve.baseChange (ZMod evidence.firstPrime)).pointCount
      (curve.baseChange (ZMod evidence.secondPrime)).pointCount = evidence.bound
  /-- The full rational torsion cardinality divides the positive bound. -/
  valid : Nat.card (AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point) ∣
    evidence.bound ∧ 0 < evidence.bound
  /-- A supplied exact count consistent with the bound. -/
  consistentClaim : Option { n : ℕ // 0 < n ∧ n ∣ evidence.bound } := none

/-- Exact distinct prime support of a finite rational torsion subgroup. -/
structure TorsionPrimeSupportFacts (curve : WeierstrassCurve ℤ) where
  /-- The distinct prime divisors of the exact group order. -/
  primes : List ℕ
  /-- Each prime appears at most once. -/
  nodup : primes.Nodup
  /-- The list contains exactly the prime divisors of the full subgroup order. -/
  exact_support : ∀ p, p ∈ primes ↔ p.Prime ∧
    p ∣ Nat.card (AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point)

/-- A degree-two edge between the specified rational equations, with its minimum-degree proof. -/
structure DegreeTwoIsogenyFact (source target : WeierstrassCurve ℤ) where
  /-- Nonsingularity of the rational source curve. -/
  source_elliptic : (source.baseChange ℚ).IsElliptic
  /-- Nonsingularity of the rational target curve. -/
  target_elliptic : (target.baseChange ℚ).IsElliptic
  /-- Rational isogeny between the two supplied equations. -/
  isogeny : Isogeny (source.baseChange ℚ).toAffine (target.baseChange ℚ).toAffine
  /-- The exhibited isogeny has degree two. -/
  degree_eq : isogeny.degree = 2
  /-- The rational kernel has both points and has cardinality two. -/
  kernel_card : letI := source_elliptic
    Nat.card isogeny.ker = 2
  /-- Every rational isogeny between these equations has degree at least two. -/
  degree_le : ∀ φ : Isogeny (source.baseChange ℚ).toAffine (target.baseChange ℚ).toAffine,
    2 ≤ φ.degree

/-- Complete distinct rational isomorphism representatives of the isogeny class of
`curve`, with its minimum-degree matrix and the row data for `curve`. -/
structure IsogenyClassFacts (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    extends IsogenyClassData curve where
  /-- Every entry is attained by an actual isogeny in its direction. -/
  isogenies : ∀ i j, Isogeny (representatives i).toAffine (representatives j).toAffine
  /-- The entries equal the degrees of those isogenies. -/
  degree_eq : ∀ i j, (isogenies i j).degree = isogenyMatrix i j
  /-- The maximum entry over the entire class matrix. -/
  classDegree : ℕ
  /-- The maximum is attained. -/
  classDegree_mem : ∃ i j, isogenyMatrix i j = classDegree
  /-- The maximum bounds all entries. -/
  le_classDegree : ∀ i j, isogenyMatrix i j ≤ classDegree
  /-- The distinct minimum isogeny degrees read from the input curve's row. -/
  isogenyDegrees : Finset ℕ
  /-- The recorded degree set is precisely the set of entries in that row. -/
  isogenyDegrees_eq : isogenyDegrees = Finset.univ.image (isogenyMatrix curveIndex)

/-- Checked catalogue fields share their conductor roster and reduced minimal curve order.
Each submitted value is retained only when its required order evidence is available. -/
structure LmfdbCatalogueFacts (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Complete isogeny classes at the subject's conductor, in arithmetic coefficient order. -/
  roster : Option (ConductorClassRoster curve) := none
  /-- Complete reduced minimal representatives of the subject's isogeny class, in order. -/
  orderedClass : Option (Σ m : IsogenyClassModel curve, IsogenyClassOrdering m.representatives) :=
    none
  /-- Checked one-based position of the subject's reduced minimal equation in its own class. -/
  number : Option { n : ℕ // orderedClass.map (fun c => c.1.curveIndex.val + 1) = some n } := none
  /-- Checked zero-based position of the subject's isogeny class among classes of its conductor. -/
  classIndex : Option { n : ℕ // roster.map (fun r => r.classIndex.val) = some n } := none
  /-- Checked class label, formed from the conductor and the class index. -/
  isoLabel : Option { label : String // roster.map
    (fun r => lmfdbIsoLabel r.conductor r.classIndex.val) = some label } := none
  /-- Checked curve label, formed from the conductor and the two indices. -/
  curveLabel : Option { label : String // (roster.bind fun r => orderedClass.map
    (fun c => lmfdbCurveLabel r.conductor r.classIndex.val (c.1.curveIndex.val + 1))) =
      some label } := none

/-- Checked LMFDB labels and indices, with their common ordering prerequisites. -/
structure LmfdbLabelFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The complete conductor roster, when established. -/
  roster : Option (ConductorClassRoster curve)
  /-- The exhaustive reduced minimal order in the subject's class, when established. -/
  orderedClass : Option (Σ m : IsogenyClassModel curve, IsogenyClassOrdering m.representatives)
  /-- The checked one-based curve number. -/
  number : Option ℕ
  /-- The checked zero-based class index. -/
  classIndex : Option ℕ
  /-- The checked class label. -/
  isoLabel : Option String
  /-- The checked full curve label. -/
  curveLabel : Option String
  /-- Each present claim is computed from its appropriate checked ordering. -/
  correct :
    (∀ n ∈ number, orderedClass.map (fun c => c.1.curveIndex.val + 1) = some n) ∧
    (∀ n ∈ classIndex, roster.map (fun r => r.classIndex.val) = some n) ∧
    (∀ label ∈ isoLabel, roster.map
      (fun r => lmfdbIsoLabel r.conductor r.classIndex.val) = some label) ∧
    (∀ label ∈ curveLabel, (roster.bind fun r => orderedClass.map
      (fun c => lmfdbCurveLabel r.conductor r.classIndex.val (c.1.curveIndex.val + 1))) =
        some label)

/-- Checked Cremona metadata for orderings whose relevant indexing sets are singleton. -/
structure CremonaSingletonFacts (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The conductor evidence and each relevant exhaustive singleton proof. -/
  evidence : CremonaSingletonEvidence curve
  /-- The number within the class is one when that class has one rational isomorphism type. -/
  number : Option { n : ℕ // evidence.onlyCurve.isSome ∧ n = 1 } := none
  /-- The class label has letter `a` when there is one isogeny class at the conductor. -/
  isoLabel : Option { s : String // evidence.onlyClass.isSome ∧
    cremonaSingletonClassLabel evidence.conductor.val = s } := none
  /-- The full label follows from both singleton orderings. -/
  curveLabel : Option { s : String // evidence.onlyClass.isSome ∧ evidence.onlyCurve.isSome ∧
    cremonaSingletonCurveLabel evidence.conductor.val = s } := none

/-- Exact description of the endomorphism ring over the separable closure of ℚ.
The zero code specifies the integer ring and a negative code specifies the quadratic
order of that discriminant. -/
structure ComplexMultiplicationFacts (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The LMFDB CM code, either zero or an imaginary quadratic order discriminant. -/
  discriminant : ℤ
  /-- The geometric endomorphism ring agrees with the ring specified by the code. -/
  endomorphismRing :
    (discriminant = 0 ∧ Nonempty (ℤ ≃+* (curve.baseChange ℚ).GeometricEnd)) ∨
      (discriminant < 0 ∧
        ∃ h : discriminant % 4 = 0 ∨ discriminant % 4 = 1,
          Nonempty (QuadraticOrder.toSubalgebra discriminant h ≃+*
            (curve.baseChange ℚ).GeometricEnd))

/-- Exact full torsion evidence matched to the defining polynomial and invariant factors
from the same stored row. The empty list represents the trivial product and unit factors are
omitted. A growth row also carries a point certifying strict growth. -/
structure StoredTorsionGrowthFact (curve : WeierstrassCurve ℤ) where
  /-- The submitted field presentation. -/
  field : TorsionGrowthFieldClaim
  /-- The submitted list of nontrivial factors in divisibility order. -/
  factors : List ℕ
  /-- The full torsion presentation, including strict growth over the same field. -/
  presentation : TorsionGrowthFacts curve
  /-- The polynomial used by the proof equals the polynomial represented by the row. -/
  polynomial_eq : presentation.polynomial = field.polynomial
  /-- The degree of the defining polynomial agrees with the stored degree. -/
  degree_eq : presentation.polynomial.natDegree = field.degree
  /-- The product in the additive equivalence has exactly the listed factors, in order. -/
  factors_eq : List.ofFn presentation.factor = factors

/-- Rational enclosures for the actual heights of the supplied rational points, in
TauCeti's logarithmic x-coordinate height normalization. The point indexing tracks list
order and is independent of any basis or generation claim. -/
structure CanonicalHeightFacts {curve : WeierstrassCurve ℚ} [curve.IsElliptic] {n : ℕ}
    (source : Fin n → curve.toAffine.Point) where
  /-- The rational enclosure center for each point, in coordinate-list order. -/
  reported : Fin n → ℚ
  /-- The rational absolute error radius for each point. -/
  error : Fin n → ℚ
  /-- Each radius is nonnegative. -/
  error_nonneg : ∀ i, 0 ≤ error i
  /-- The canonical height of each indexed point lies in its reported enclosure. -/
  within_error : ∀ i,
    |(source i).canonicalHeight - (reported i : ℝ)| ≤ (error i : ℝ)

/-- Exact evidence for the intrinsic torsion order in the trivial rational torsion case.
Every subgroup of the rational torsion group then has order one. -/
structure IntrinsicTorsionFact (curve : WeierstrassCurve ℤ) where
  /-- The reported intrinsic torsion order. -/
  reported : ℕ
  /-- The report equals the order of a trivial group. -/
  reported_eq_one : reported = 1
  /-- Exact cardinality of all rational torsion points, including the identity. -/
  torsion_card : Nat.card (AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point) = 1

/-- The representatives before the input curve in the catalogue's zero-based Faltings
ordering, with exact height comparisons and the native tie-break. -/
structure FaltingsIndexFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Pairwise distinct and exhaustive rational isogeny class representatives. -/
  model : IsogenyClassModel curve
  /-- Canonical reduced minimal equations in native LMFDB order. -/
  ordering : IsogenyClassOrdering model.representatives
  /-- Exactly the representatives lexicographically before the input by height and native index. -/
  predecessors : Finset (Fin model.classSize)
  /-- Membership is equivalent to a strict height comparison or an exact tie and lower
  native index. -/
  mem_predecessors : ∀ i, i ∈ predecessors ↔
    faltingsPrecedes (fun j =>
      let _ := model.elliptic j
      catalogueFaltingsHeight (model.representatives j)) i model.curveIndex

/-- A proved enclosure for the Taylor leading coefficient at the analytic
order of the actual curve L-function. -/
structure SpecialLValueFacts (curve : WeierstrassCurve ℤ) where
  /-- The order used to normalize the derivative by its factorial. -/
  order : Nat
  /-- The exact reported value and claimed error radius. -/
  claim : SpecialLValueClaim
  /-- The checked order and normalized leading coefficient bound for every
  arithmetic modular realization of this same curve. -/
  correct : ∀ m : ArithmeticModularRealization curve,
    analyticOrderAt m.formL 1 = order ∧
      |(iteratedDeriv order m.formL 1).re / (order.factorial : ℝ) -
        (claim.reported : ℝ)| ≤ (claim.error : ℝ)

/-- A central enclosure payload verified for this integral equation. -/
structure CentralNumericalFact (curve : WeierstrassCurve ℤ) where
  /-- The checked evaluator output. -/
  result : CentralResult
  /-- The output's equation is the subject of the fact. -/
  result_curve : result.equation = curve
  /-- The finite evaluator payload passes the mathematical checks. -/
  payload : CentralPayloadCorrect result
  /-- The enclosure excludes zero. -/
  excludes_zero : result.box.excludesZero = true
  /-- Actual scalar containment when arithmetic evidence is available. -/
  enclosure : Option (CentralCurveEnclosure curve result) := none

/-- A first-derivative enclosure payload verified for this integral equation. -/
structure DerivativeNumericalFact (curve : WeierstrassCurve ℤ) where
  /-- The checked evaluator output. -/
  result : DerivativeResult
  /-- The output's equation is the subject of the fact. -/
  result_curve : result.equation = curve
  /-- The finite evaluator payload passes the mathematical checks. -/
  payload : DerivativePayloadCorrect result
  /-- The enclosure excludes zero. -/
  excludes_zero : result.box.excludesZero = true
  /-- Actual scalar containment when arithmetic evidence is available. -/
  enclosure : Option (DerivativeCurveEnclosure curve result) := none

/-- An analytic rank that can be instantiated with any arithmetic realization. -/
structure ConditionalAnalyticRank (curve : WeierstrassCurve ℤ) where
  /-- The checked rank. -/
  val : Nat
  /-- The rank identification given an explicit arithmetic realization. -/
  correct : ∀ m : ArithmeticModularRealization curve, analyticOrderAt m.formL (1 : ℂ) = val

/-- Package a checked derivative prefix with its curve and supplied realization. -/
structure CurvePrecisionFact (curve : WeierstrassCurve ℤ) (m : ModularRealization curve) where
  /-- The curve, cutoff policy, derivative count and proposed gap. -/
  claim : Assumptions.CurvePrecisionClaim
  /-- The claim concerns the same curve as the realization. -/
  claim_curve : claim.equation = curve
  /-- The checked derivatives satisfy the claim's numerical cutoff. -/
  small : NumericalRanks.SmallDerivatives m.formL 1 claim.derivativeCount claim.policy.cutoff

/-- A reported decimal with an error bound for the full real period of a global minimal model. -/
structure RealPeriodFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Exact rational representation of the reported real period. -/
  reported : ℚ
  /-- Nonnegative rational enclosure radius. -/
  error : { ε : ℚ // 0 ≤ ε }
  /-- The full real period, including all real components, lies within this error. -/
  correct : |(curve.baseChange ℚ).minimalRealPeriod - (reported : ℝ)| ≤ (error.val : ℝ)

/-- Prime-indexed Iwasawa and threshold evidence based on an explicit modular-symbol model. -/
structure IwasawaFacts (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Normalized symbols on the specified minimal equation. -/
  symbols : IwasawaModularSymbols curve
  /-- Supported numeric interpolation data at selected primes. -/
  rows : List (IwasawaPrimeEvidence curve symbols) := []
  /-- Independent hypotheses for checking the good-prime vanishing threshold. -/
  threshold : Option (IwasawaThresholdEvidence curve symbols) := none

/-- The product of all finite-place Tamagawa numbers of the given rational curve. -/
structure TamagawaProductFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The exact positive integer product. -/
  value : ℕ
  /-- Equality with the product over all rational finite places. -/
  correct : (curve.baseChange ℚ).tamagawaProduct (R := ℤ) = value

/-- An enclosure for the analytic BSD quotient using the intrinsic arithmetic factors. -/
structure AnalyticShaFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Order of the leading Taylor coefficient at the central point. -/
  order : ℕ
  /-- Natural value at the center of the certified enclosure. -/
  value : ℕ
  /-- Nonnegative rational enclosure radius. -/
  error : { ε : ℚ // 0 ≤ ε }
  /-- The analytic order is identified for each explicit realization of this equation. -/
  order_correct : ∀ m : ArithmeticModularRealization curve, analyticOrderAt m.formL 1 = order
  /-- The denominator in the analytic BSD quotient is positive. -/
  denominator_pos :
    let E := curve.baseChange ℚ
    0 < E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)
  /-- The true analytic quotient lies within the certified radius of the natural center. -/
  correct : ∀ m : ArithmeticModularRealization curve,
    let E := curve.baseChange ℚ
    |(iteratedDeriv order m.formL 1).re / (order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) -
      (value : ℝ)| ≤ (error.val : ℝ)
  /-- Optional equality of the actual analytic quotient with the algebraic Sha cardinality. -/
  exact_eq : Option (PLift (∀ m : ArithmeticModularRealization curve,
    let E := curve.baseChange ℚ
    (iteratedDeriv order m.formL 1).re / (order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) =
      (Nat.card E.sha : ℝ))) := none
  /-- Optional prime support of the checked natural value. Its interpretation as Sha support
  also requires identification of the value with the exact cardinality. -/
  primes : Option { ps : Finset ℕ // ps = value.primeFactors } := none

/-- A normalized p-adic ball containing the empty ordinary height determinant of the
specified rational curve. The proof is independent of any catalogue class label. -/
structure RankZeroPadicRegulatorFact (curve : WeierstrassCurve ℤ) where
  /-- Prime, precision, valuation and unit supplied by the report. -/
  report : PadicRegulatorReport curve
  /-- The submitted equation is smooth after reduction at the reported prime. -/
  good : (curve.baseChange (ZMod (report.p : ℕ))).Δ ≠ 0
  /-- The reduced elliptic curve is ordinary at the reported prime. -/
  ordinary :
    letI : Fact (report.p : ℕ).Prime := ⟨report.p.property⟩
    (curve.baseChange (ZMod (report.p : ℕ))).IsOrdinary report.p
  /-- The unit representative lies in the canonical residue interval. -/
  normalized : 0 ≤ report.unit ∧
    report.unit < (report.p : ℕ) ^ (report.prec - report.val).toNat
  /-- Nonsingularity of the rational curve. -/
  elliptic : (curve.baseChange ℚ).IsElliptic
  /-- The rank of its rational point module is zero. -/
  rankZero :
    letI := elliptic
    Module.finrank ℤ (curve.baseChange ℚ).toAffine.Point = 0
  /-- The determinant differs from the reported center by an element of `p^prec ℤ_p`. -/
  contains :
    letI := elliptic
    letI : Fact (report.p : ℕ).Prime := ⟨report.p.property⟩
    ‖rankZeroPadicRegulator (curve.baseChange ℚ) rankZero report.p -
      (report.p : ℚ_[(report.p : ℕ)]) ^ report.val * (report.unit : ℚ_[(report.p : ℕ)])‖ ≤
      ((report.p : ℕ) : ℝ) ^ (-report.prec)

/-- A checked native rank-one class regulator ball, with the class binding, geometric
prime conditions and independent sigma evaluation retained. -/
structure StoredPadicRegulatorFact (curve : WeierstrassCurve ℤ) where
  /-- Nonsingularity of the selected rational equation. -/
  elliptic : (curve.baseChange ℚ).IsElliptic
  /-- Independent arithmetic, normalization and input approximation proofs. -/
  evidence : letI := elliptic; StoredPadicRegulatorEvidence curve
  /-- Reported class label. -/
  classLabel : String
  /-- The class label was computed from the proven catalogue order. -/
  classLabel_eq :
    lmfdbIsoLabel evidence.roster.conductor evidence.roster.classIndex.val = classLabel
  /-- The four reported ball coordinates. -/
  report : PadicRegulatorReport curve
  /-- The report and the independent evaluation use the same prime. -/
  prime_eq : (report.p : ℕ) = evidence.p
  /-- The curve has good reduction at the regulator prime. -/
  good : (curve.baseChange (ZMod (evidence.p : ℕ))).Δ ≠ 0
  /-- The reduced curve is ordinary there. -/
  ordinary :
    letI : Fact (evidence.p : ℕ).Prime := ⟨evidence.p.property⟩
    (curve.baseChange (ZMod (evidence.p : ℕ))).IsOrdinary evidence.p
  /-- The canonical unit representative is in the reported precision range. -/
  normalized : 0 ≤ report.unit ∧
    report.unit < (report.p : ℕ) ^ (report.prec - report.val).toNat
  /-- The normalized height on a basis is in the ball. In rank one the
  height-pairing determinant is its single entry. -/
  contains :
    letI : Fact (evidence.p : ℕ).Prime := ⟨evidence.p.property⟩
    ‖ordinaryRankOnePadicRegulator evidence.sigma evidence.x evidence.y.val
        (evidence.denominator.val : ℕ) (evidence.multiple : ℕ) -
      ((evidence.p : ℕ) : ℚ_[(evidence.p : ℕ)]) ^ report.val *
        (report.unit : ℚ_[(evidence.p : ℕ)])‖ ≤ ((evidence.p : ℕ) : ℝ) ^ (-report.prec)

/-! ## Knowl-specific and combined checked outputs -/

/-- Checked global minimality of the indexed integral equation
(`ec.q.minimal_weierstrass_equation`). The equation is the indexed data. -/
structure GlobalMinimalityFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] : Type where
  /-- The equation is globally minimal over the rational integers. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ)

/-- Independently checked parts of the discriminant (`ec.discriminant`). -/
structure DiscriminantFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Absolute discriminant, when the equation has also been proved globally minimal. -/
  absolute : Option ℕ
  /-- Sign of the indexed integral equation's discriminant, when supplied and checked. -/
  sign : Option ℤ
  /-- Each present component has its own exact conclusion. -/
  correct :
    (∀ d ∈ absolute, IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ curve.Δ.natAbs = d) ∧
    (∀ s ∈ sign, curve.Δ.sign = s)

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

/-- The j-invariant of the rational curve. -/
structure JInvariantFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked value. -/
  j : ℚ
  /-- The mathematical specification of the checked value. -/
  correct : (curve.baseChange ℚ).j = j

/-- Whether the rational j-invariant is integral. -/
structure JIntegralFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked value. -/
  b : Bool
  /-- The mathematical specification of the checked value. -/
  correct : IsLocalization.IsInteger ℤ (curve.baseChange ℚ).j ↔ b = true

/-- Checked exact and partial information about the Mordell–Weil rank (`ec.rank`). -/
structure RankFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Exact rank, when established. -/
  exactRank : Option ℕ
  /-- A checked lower bound from the explicit independent point family. -/
  lowerBound : Option ℕ
  /-- Independently established rank bounds that can be reused by other constructors. -/
  bounds : Option (AlgebraicRankBounds (curve.baseChange ℚ))
  /-- Each numeric claim is about the actual rank of the indexed curve. -/
  correct :
    (∀ n ∈ exactRank, Module.finrank ℤ (curve.baseChange ℚ).toAffine.Point = n) ∧
    (∀ n ∈ lowerBound, n ≤ Module.finrank ℤ (curve.baseChange ℚ).toAffine.Point)

/-- Validity of the supplied factorization and local checks. -/
structure MinimalityTranscriptFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked value. -/
  m : MinimalityWitness
  /-- The mathematical specification of the checked value. -/
  correct : m.Valid curve ∧ IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ)

/-- Checked list or count of primes of bad reduction (`ec.bad_reduction`). -/
structure BadReductionFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The complete list, when checked. -/
  primes : Option (List ℕ)
  /-- The number of bad primes, when checked. -/
  count : Option ℕ
  /-- The exact scope of each of the independently checked components. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧
    (∀ ps ∈ primes, ps.Nodup ∧
      (∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ (p : ℤ) ∣ curve.Δ) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∈ ps ↔ ¬ (curve.baseChange (ZMod p)).IsElliptic) ∧
    (∀ n ∈ count, curve.Δ.natAbs.primeFactors.card = n)

/-- A checked collection indexed by rational primes. Row types carry their own proofs.
The coverage claim is available only after checking the indices against a proved bad-prime list. -/
structure PrimeRowsFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    (Row : Type) (prime : Row → ℕ) where
  /-- The individually checked rows. -/
  rows : List Row
  /-- Whether complete, duplicate-free coverage of the bad primes was checked. -/
  exhaustive : Bool
  /-- Complete coverage, including the exclusion of any extraneous rows. -/
  correct : exhaustive = true →
    IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ (rows.map prime).Nodup ∧
      (∀ p : ℕ, p ∈ rows.map prime ↔ p.Prime ∧ (p : ℤ) ∣ curve.Δ) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∈ rows.map prime ↔ ¬ (curve.baseChange (ZMod p)).IsElliptic

/-- The canonical Kodaira symbol and intrinsic Tamagawa factor at one rational prime. -/
structure LocalTamagawaNumberFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The prime for this row. -/
  prime : Nat.Primes
  /-- The canonical Kodaira symbol of the curve at this prime. -/
  symbol : TauCeti.ReductionSymbol
  /-- The intrinsic local Tamagawa factor. -/
  value : ℕ
  /-- The checked symbol agrees with the canonical Kodaira symbol. -/
  kodaira_eq :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    (curve.baseChange ℚ).reductionSymbol (RationalLocalRing (prime : ℕ)) = symbol
  /-- The checked factor agrees with the geometric local Tamagawa number. -/
  tamagawa_eq :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    (curve.baseChange ℚ).tamagawaNumberAt (rationalPlace (prime : ℕ)) = value
  /-- Both reported values agree with the curve's local invariants. -/
  correct : (type_of% kodaira_eq) ∧ (type_of% tamagawa_eq)

/-- The exact Tamagawa factors and Kodaira symbols at all bad primes of this curve. -/
structure TamagawaNumberFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The fully checked local rows. -/
  rows : List (LocalTamagawaNumberFact curve)
  /-- The indexed equation is globally minimal. -/
  is_global_minimal : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ)
  /-- Each prime is recorded at most once. -/
  distinct_primes : (rows.map fun row => row.prime.val).Nodup
  /-- The rows cover exactly the prime divisors of the minimal discriminant. -/
  discriminant_support :
    ∀ p : ℕ, p ∈ (rows.map fun row => row.prime.val) ↔ p.Prime ∧ (p : ℤ) ∣ curve.Δ
  /-- The rows cover exactly the primes of bad reduction. -/
  bad_prime_coverage :
    ∀ (p : ℕ) [Fact p.Prime], p ∈ (rows.map fun row => row.prime.val) ↔
      ¬ (curve.baseChange (ZMod p)).IsElliptic
  /-- Each row gives the canonical Kodaira symbol and intrinsic Tamagawa factor. -/
  local_equalities : ∀ row ∈ rows, (type_of% row.kodaira_eq) ∧ (type_of% row.tamagawa_eq)
  /-- The exact local equalities together with the unconditional coverage proof. -/
  correct : (type_of% is_global_minimal) ∧ (type_of% distinct_primes) ∧
    (type_of% discriminant_support) ∧ (type_of% bad_prime_coverage) ∧ (type_of% local_equalities)

/-- Checked local Tamagawa evidence available independently of a complete canonical roster. -/
structure LocalTamagawaRows (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Terminal rows checked without a complete bad-prime roster. -/
  terminal : List (LocalTamagawaNumberFact curve)
  /-- Independently checked factors from the specialized local witnesses. -/
  factors : Option (PrimeRowsFact curve (LocalTamagawaFact curve) (fun row => row.prime.val))
  /-- The two local equalities on each terminal row and the exact scope of the specialized rows. -/
  correct : (∀ row ∈ terminal, (type_of% row.kodaira_eq) ∧ (type_of% row.tamagawa_eq)) ∧
    (∀ rows ∈ factors, type_of% rows.correct)

/-- One local value with a proof at its specified rational prime. -/
structure LocalValueFact (α : Type) (spec : ℕ → α → Prop) where
  /-- The rational prime to which the proof applies. -/
  prime : ℕ
  /-- The checked value at this prime. -/
  value : α
  /-- Primality and the exact local specification at this prime. -/
  correct : prime.Prime ∧ spec prime value

/-- Validity of the supplied local arithmetic transcripts. -/
structure LocalTranscriptsFact (curve : WeierstrassCurve ℤ) where
  /-- The checked value. -/
  d : WildData
  /-- The mathematical specification of the checked value. -/
  correct : d.Valid curve

/-- The level for each explicit arithmetic realization. -/
structure ConductorFact (curve : WeierstrassCurve ℤ) where
  /-- The checked value. -/
  n : ℕ
  /-- The mathematical specification of the checked value. -/
  correct : ∀ M : Modularity.ArithmeticModularRealization curve, M.level = n

/-- A real enclosure of the raw derivative of the scaled Mellin transform at one. -/
structure MellinMomentFact (curve : WeierstrassCurve ℤ) (order : ℕ) where
  /-- Checked lower endpoint. -/
  lo : ℚ
  /-- Checked upper endpoint. -/
  hi : ℚ
  /-- Every explicit arithmetic realization has its central derivative in the interval. -/
  correct : ∀ m : Modularity.ArithmeticModularRealization curve,
    let value := (iteratedDeriv order
      (mellin m.toModularRealization.imaginaryFunction) 1).re
    (lo : ℝ) ≤ value ∧ value ≤ (hi : ℝ)

/-- The root number for each explicit arithmetic realization. -/
structure RootNumberFact (curve : WeierstrassCurve ℤ) where
  /-- The checked value. -/
  w : ℤ
  /-- The mathematical specification of the checked value. -/
  correct : ∀ M : Modularity.ArithmeticModularRealization curve, M.rootNumber = w

/-- The exact order of the rational torsion subgroup. -/
structure TorsionOrderFact (curve : WeierstrassCurve ℤ) where
  /-- The checked value. -/
  n : ℕ
  /-- The mathematical specification of the checked value. -/
  correct : Nat.card (AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point) = n

/-- The reported degree agrees with the checked minimum modular map for the curve. -/
structure ModularDegreeFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked modular degree. -/
  value : ℕ
  /-- A minimum parametrization has this degree. -/
  correct : ∃ evidence : ModularParametrizationFacts curve, evidence.degree.val = value

/-- The reported scaling agrees with the Néron differential of the minimum modular map. -/
structure ManinConstantFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked differential scaling. -/
  value : ℕ
  /-- A minimum parametrization has this Manin constant. -/
  correct : ∃ evidence : ModularParametrizationFacts curve, evidence.maninConstant.val = value

/-- The binary optimality code agrees with the integral period image criterion. -/
structure OptimalFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked binary code. -/
  value : ℕ
  /-- A minimum parametrization has the stated period-image status. -/
  correct : ∃ evidence : ModularParametrizationFacts curve, ∃ status,
    evidence.optimal = some status ∧ Modularity.optimalityStatusCode status.val = value

/-- An enclosure of the complex period area on the globally minimal model. -/
structure AreaFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The enclosure of the exact complex period area. -/
  enclosure : PeriodGeometryEnclosure (complexPeriodArea (curve.baseChange ℚ))
  /-- The differential comes from an integral minimal equation. -/
  correct : IsGlobalMinimal ℤ (curve.baseChange ℚ)

/-- The independently checked height and stable height enclosures (`ec.q.faltings_height`). -/
structure FaltingsHeightFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The enclosure of the catalogue height, when established. -/
  height : Option (PeriodGeometryEnclosure (catalogueFaltingsHeight (curve.baseChange ℚ)))
  /-- The enclosure of the stable height, when established. -/
  stable : Option (PeriodGeometryEnclosure (catalogueStableFaltingsHeight (curve.baseChange ℚ)))
  /-- Both enclosures refer to the globally minimal equation. -/
  correct : IsGlobalMinimal ℤ (curve.baseChange ℚ)

/-- A basis of the rational points modulo torsion, indexed by the supplied points. -/
structure MordellWeilBasisFact {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {n : ℕ} (points : Fin n → W.toAffine.Point) where
  /-- A ℤ-basis of the full quotient by torsion. -/
  basis : Module.Basis (Fin n) ℤ W.toAffine.PointModTorsion
  /-- The basis vector at each index is the class of that supplied point. -/
  correct : ∀ i, Submodule.Quotient.mk (points i) = basis i

/-- Checked membership for the submitted Mordell–Weil generator coordinates. -/
structure MwGeneratorsFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The indexed points of the rational Weierstrass curve, in source order. -/
  family : Σ n : ℕ, Fin n → (curve.baseChange ℚ).toAffine.Point
  /-- The submitted rational affine coordinates at those indices. -/
  coordinates : Fin family.1 → ℚ × ℚ
  /-- Each checked point is the affine point with the submitted coordinates at its index. -/
  correct : ∀ i, ∃ h : (curve.baseChange ℚ).toAffine.Equation
    (coordinates i).1 (coordinates i).2, family.2 i = .mk h

  /-- Exact spanning and independence modulo torsion when separately proved. -/
  basis : Option (MordellWeilBasisFact family.2) := none

/-- The submitted torsion family, with exact orders when separately checked. -/
structure TorsionGeneratorFamilyFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Membership and submitted coordinates in source order. -/
  points : MwGeneratorsFact curve
  /-- Positive exact orders indexed by this same point family. -/
  orders : Option ((i : Fin points.family.1) →
    {m : ℕ+ // addOrderOf (points.family.2 i) = (m : ℕ)})

/-- Checked generator families for the `ec.mw_generators` knowl. -/
structure MordellWeilGeneratorsFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Membership for the submitted free-generator list. -/
  free : Option (MwGeneratorsFact curve)
  /-- Membership and optional exact orders for the submitted torsion-generator list. -/
  torsion : Option (TorsionGeneratorFamilyFact curve)
  /-- At least one submitted family was checked. The families carry their own proofs. -/
  correct : (free.isSome || torsion.isSome) = true

/-- Membership, finite fibers and exact completeness (`ec.q.integral_points`). -/
structure IntegralPointsFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- An indexed family of points already proved integral on the supplied equation. -/
  points : Option (Σ n : ℕ, Fin n → ↥curve.integralPoints)
  /-- Complete y-fibers over the checked abscissas. -/
  fibers : Option (IntegralYFiberFacts curve)
  /-- Exact full set and cardinality, when established by exhaustive evidence. -/
  complete : Option (CompleteIntegralPointFacts curve)
  /-- At least one route provides evidence. The member types state their exact scope. -/
  correct : (points.isSome || fibers.isSome || complete.isSome) = true

/-- Exact residual image at two, acting over the splitting field of the two-division cubic. -/
structure ModTwoImageFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked Sutherland label of the single row at prime two. -/
  label : String
  /-- The full image is the reference group for the checked label in some basis. -/
  correct : ModTwoImageSpec curve label

/-- Independently checked single residual image rows and the curve-level residual image list. -/
structure GaloisRepModellImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- A checked single exact image at the submitted rational prime. -/
  row :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (ModPrimeImageFact curve)
  /-- The checked exact image list, with exhaustiveness only when proved. -/
  listing :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    Option (ModPrimeImageListFact curve)
  /-- A finite polynomial proof of the single exact image at prime two. -/
  modTwo : Option (ModTwoImageFact curve)
  /-- At least one exact image route has been checked. -/
  correct : (row.isSome || listing.isSome || modTwo.isSome) = true

/-- The submitted single row and the separately verified curve-level prime-adic image list. -/
structure GaloisRepElladicImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- A checked single exact integral Tate-module image. -/
  row : Option (PadicImageLabelFact curve)
  /-- The checked exact image list, with exhaustiveness only when proved. -/
  listing : Option (PadicImageListFact curve)
  /-- At least one exact image route has been checked. -/
  correct : (row.isSome || listing.isSome) = true

/-- Independent finite generator and simultaneous adelic image evidence under their own scopes. -/
structure GaloisRepAdelicImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The exact image at the submitted generator modulus. -/
  generators : Option (FiniteGaloisImageFact curve)
  /-- The exact simultaneous adelic image and the checked native fields. -/
  simultaneous : Option (AdelicImageCertificate curve)
  /-- At least one route has been checked. Finite generators carry their own modulus. -/
  correct : (generators.isSome || simultaneous.isSome) = true

/-- Checked field and subgroup components of the torsion-growth knowl. -/
structure TorsionGrowthFact (curve : WeierstrassCurve ℤ) where
  /-- Checked field presentation and evidence of strict torsion growth. -/
  field : Option (TorsionGrowthFieldFact curve)
  /-- Exact invariant factors for the full torsion subgroup over the submitted field. -/
  subgroup : Option (StoredTorsionGrowthFact curve)
  /-- At least one component is available, with its own checked field or subgroup statement. -/
  correct : (field.isSome || subgroup.isSome) = true

/-- Maximum of the minimum isogeny degrees among all ordered pairs in the complete class. -/
structure IsogenyClassDegreeFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The checked maximum degree. -/
  value : ℕ
  /-- A complete class has an attained, everywhere maximal entry of this degree. -/
  correct : ∃ C : IsogenyClassFacts curve, (∃ i j, C.isogenyMatrix i j = value) ∧
    ∀ i j, C.isogenyMatrix i j ≤ value

/-- The native ordered matrix and the subject's set of degrees. -/
structure IsogenyMatrixFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The matrix rows, when their order has been proved. -/
  matrix : Option (List (List ℕ))
  /-- The minimum degrees from the subject to the class representatives. -/
  degrees : Finset ℕ
  /-- Both views come from an exhaustive class with a proved minimum-degree matrix. -/
  correct : ∃ C : IsogenyClassFacts curve,
    degrees = Finset.univ.image (C.isogenyMatrix C.curveIndex) ∧
    ∀ rows ∈ matrix, Nonempty (IsogenyClassOrdering C.representatives) ∧
      rows = List.ofFn fun i => List.ofFn (C.isogenyMatrix i)

/-- Geometric endomorphisms specified by the submitted CM code. -/
structure ComplexMultiplicationFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic]
    extends ComplexMultiplicationFacts curve where
  /-- The exact checked conclusion of the native field. -/
  correct : (discriminant = 0 ∧ Nonempty (ℤ ≃+* (curve.baseChange ℚ).GeometricEnd)) ∨
      (discriminant < 0 ∧ ∃ h : discriminant % 4 = 0 ∨ discriminant % 4 = 1,
        Nonempty (QuadraticOrder.toSubalgebra discriminant h ≃+*
          (curve.baseChange ℚ).GeometricEnd))

/-- Exact intrinsic torsion in the trivial full rational torsion case. -/
structure IntrinsicTorsionOrderFact (curve : WeierstrassCurve ℤ)
    extends IntrinsicTorsionFact curve where
  /-- The exact checked conclusion of the native field. -/
  correct : reported = 1 ∧
    Nat.card (AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point) = reported

/-- Cremona fields supported by the proved singleton orderings. -/
structure CremonaLabelFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    extends CremonaSingletonFacts curve where
  /-- The exact checked conclusion of the native field. -/
  correct : (∀ n ∈ number, evidence.onlyCurve.isSome ∧ n.val = 1) ∧
    (∀ s ∈ isoLabel, evidence.onlyClass.isSome ∧
      cremonaSingletonClassLabel evidence.conductor.val = s.val) ∧
    (∀ s ∈ curveLabel, evidence.onlyClass.isSome ∧ evidence.onlyCurve.isSome ∧
      cremonaSingletonCurveLabel evidence.conductor.val = s.val)

/-- Complete exceptional integral image support for a non-CM curve. -/
structure MaximalElladicGaloisRepFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic]
    extends NonmaxPrimeSupportFact curve where
  /-- The submitted radical when independently matched to the checked support. -/
  radical : Option ℕ
  /-- The actual exceptional support and the reported product, when checked. -/
  correct : (¬ (curve.baseChange ℚ).HasGeometricCM) ∧
    (letI := Classical.decEq (AlgebraicClosure ℚ)
     ∀ p : Nat.Primes, ∃ image : PadicGaloisImageFact curve p,
       p ∈ primes ↔ image.image ≠ ⊤) ∧
    ∀ n ∈ radical, n = primes.prod (fun p => (p : ℕ))

/-- Exact exceptional triples with the hypotheses of the semistable recipe. -/
structure SerreInvariantsFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    extends SemistableSerreRecipeFact curve where
  /-- The exact checked conclusion of the native field. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧
    IsSemistable (𝓞 ℚ) (curve.baseChange ℚ) ∧
    (¬ 2 ∣ curve.Δ.natAbs) ∧ rows = semistableSerreInvariants curve.Δ.natAbs

/-- Checked modified Szpiro ratio with a positive logarithmic denominator. -/
structure SzpiroRatioFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    extends ModifiedSzpiroRatioFacts curve where
  /-- The exact checked conclusion of the native field. -/
  correct : 1 < conductor ∧ 0 ≤ error ∧
    |Real.log (max (curve.c₄.natAbs ^ 3) (curve.c₆.natAbs ^ 2) : ℕ) /
      Real.log conductor - (reported : ℝ)| ≤ (error : ℝ)

/-- A globally minimal representative of a least-conductor quadratic twist. -/
structure MinimalTwistFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    extends MinimumQuadraticTwistEvidence curve where
  /-- The exact checked conclusion of the native field. -/
  correct : letI := minimum.elliptic
    WeierstrassCurve.IsGlobalMinimal ℤ (minimum.equation.baseChange ℚ) ∧
      ∀ (d : ℚ), d ≠ 0 →
        let W := (curve.baseChange ℚ).quadraticTwistOf 0 (-d)
        ∀ hW : W.IsElliptic,
          letI := hW
          Ideal.absNorm ((minimum.equation.baseChange ℚ).algorithmicConductor ℤ) ≤
            Ideal.absNorm (W.algorithmicConductor ℤ)

/-- The checked ordered sublist of composite-modulus image labels. -/
structure ModulusImagesFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)]
    extends ModulusImageListFact curve where
  /-- The exact checked conclusion of the native field. -/
  correct : (entries.map ModulusImageLabelFact.label).Sublist reported ∧
    (reported = [] ∨ entries ≠ [])

/-- Checked Iwasawa evidence uses the normalized modular symbols of this realization. -/
structure IwasawaInvariantsFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic]
    extends IwasawaFacts curve where
  /-- The exact checked conclusion of the native field. -/
  correct :
    (∀ r, (symbols.value r : ℝ) = Modularity.normalizedRealModularSymbol symbols.realization r) ∧
    ∀ row ∈ rows, letI : Fact row.prime.val.Prime := ⟨row.prime.property⟩
      ∀ r, (row.integralSymbol r : ℚ_[row.prime.val]) = (symbols.value r : ℚ_[row.prime.val])

/-- The exact set of predecessors in the Faltings height order. -/
structure FaltingsHeightIndexFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic]
    extends FaltingsIndexFact curve where
  /-- The exact checked conclusion of the native field. -/
  correct : ∀ i, i ∈ predecessors ↔
    faltingsPrecedes (fun j =>
      let _ := model.elliptic j
      catalogueFaltingsHeight (model.representatives j)) i model.curveIndex

/-- The ratio to the attained maximum area in the complete class. -/
structure FaltingsAreaRatioFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic]
    extends FaltingsRatioFact curve where
  /-- The exact checked conclusion of the native field. -/
  correct : letI := model.elliptic maximizingIndex
    complexPeriodArea (model.representatives maximizingIndex) =
      (ratio.val : ℝ) * complexPeriodArea (curve.baseChange ℚ)

/-- Checked interval for the rational Néron–Tate regulator. -/
structure RegulatorFact (W : WeierstrassCurve ℚ) [W.toAffine.IsElliptic]
    extends RegulatorFacts W where
  /-- The exact checked conclusion of the native field. -/
  correct : 0 ≤ error ∧ |W.toAffine.regulator - (reported : ℝ)| ≤ (error : ℝ)

/-- Checked canonical heights for the indexed points. -/
structure CanonicalHeightFact {curve : WeierstrassCurve ℚ}
    [curve.IsElliptic] {n : ℕ}
    (points : Fin n → curve.toAffine.Point)
    extends CanonicalHeightFacts points where
  /-- The exact checked conclusion of the native field. -/
  correct : ∀ i, 0 ≤ error i ∧ |(points i).canonicalHeight - (reported i : ℝ)| ≤ (error i : ℝ)

/-- Exact invariant factors and the images of their standard generators. -/
structure TorsionSubgroupFact {curve : WeierstrassCurve ℚ} {n : ℕ}
    (points : Fin n → curve.toAffine.Point)
    extends TorsionPresentation points where
  /-- The exact checked conclusion of the native field. -/
  correct : (∀ j, 1 < factor j) ∧ (∀ i j, i < j → factor i ∣ factor j) ∧
    ∃ e : (∀ j, ZMod (factor j)) ≃+ AddCommGroup.torsion curve.toAffine.Point,
      ∀ j, (e (Pi.single j 1) : curve.toAffine.Point) = points (indices j)

/-- The complete duplicate-free prime support of the exact rational torsion order. -/
structure TorsionPrimeSupportFact (curve : WeierstrassCurve ℤ)
    extends TorsionPrimeSupportFacts curve where
  /-- The exact checked conclusion of the native field. -/
  correct : primes.Nodup ∧ ∀ p, p ∈ primes ↔ p.Prime ∧
      p ∣ Nat.card (AddCommGroup.torsion (curve.baseChange ℚ).toAffine.Point)

/-- Complete distinct isogeny class representatives and optional native order. -/
structure IsogenyClassFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The representatives and the proved minimum degrees between them. -/
  evidence : IsogenyClassFacts curve
  /-- Native order, when verified separately. -/
  ordering : Option (IsogenyClassOrdering evidence.representatives)
  /-- Distinct representatives cover every rational isomorphism type in the class. -/
  correct :
    (∀ i j (C : WeierstrassCurve.VariableChange ℚ),
      C • evidence.representatives i = evidence.representatives j → i = j) ∧
    ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
      Nonempty (Isogeny (curve.baseChange ℚ).toAffine W.toAffine) →
        ∃ (i : Fin evidence.classSize) (C : WeierstrassCurve.VariableChange ℚ),
          C • W = evidence.representatives i

/-- The checked native p-adic regulator ball, including its class binding. -/
structure PadicRegulatorBallFact (curve : WeierstrassCurve ℤ)
    extends StoredPadicRegulatorFact curve where
  /-- Class and prime binding, canonical unit, exact valuation and height containment. -/
  correct :
    letI := elliptic
    let p : ℕ := evidence.p
    letI : Fact p.Prime := ⟨evidence.p.property⟩
    let value := ordinaryRankOnePadicRegulator evidence.sigma evidence.x evidence.y.val
      (evidence.denominator.val : ℕ) (evidence.multiple : ℕ)
    lmfdbIsoLabel evidence.roster.conductor evidence.roster.classIndex.val = classLabel ∧
      (report.p : ℕ) = p ∧
      (0 ≤ report.unit ∧ report.unit < (report.p : ℕ) ^ (report.prec - report.val).toNat) ∧
      (value ≠ 0 ∧ value.valuation = report.val) ∧
      ‖value - (p : ℚ_[p]) ^ report.val * (report.unit : ℚ_[p])‖ ≤ (p : ℝ) ^ (-report.prec)

/-- The rank-zero regulator ball in canonical storage form. -/
structure RankZeroPadicRegulatorBallFact (curve : WeierstrassCurve ℤ)
    extends RankZeroPadicRegulatorFact curve where
  /-- The p-adic value is in the ball specified by the report. -/
  correct :
    letI := elliptic
    letI : Fact (report.p : ℕ).Prime := ⟨report.p.property⟩
    ‖rankZeroPadicRegulator (curve.baseChange ℚ) rankZero report.p -
      (report.p : ℚ_[(report.p : ℕ)]) ^ report.val * (report.unit : ℚ_[(report.p : ℕ)])‖ ≤
      ((report.p : ℕ) : ℝ) ^ (-report.prec)

end VerifiedLmfdb
