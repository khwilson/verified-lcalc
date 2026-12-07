/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.InputData
public import VerifiedLmfdb.Certificate.Witnesses.Tamagawa

/-! # The input record for certify_ec

`EllipticWitness` is the common submission record for Lean and JSON inputs. It contains the
integral Weierstrass equation and optional claims and finite witnesses for the verifier.
An absent list omits a check, while a submitted empty list asks the verifier to check that list.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve

/-- Finite evidence for the factorization type of the two-division cubic. -/
inductive ModTwoCubicWitness where
  /-- Three proposed distinct rational roots. -/
  | split (r s t : ℚ)
  /-- A rational root whose complementary factor should be irreducible. -/
  | linearQuadratic (r : ℚ)
  /-- An odd prime for the no-root test, or a request to check all rational root candidates. -/
  | irreducible (reductionPrime : Option ℕ)
  deriving Repr, DecidableEq

/-- Finite cubic evidence and the proposed Sutherland label for the image at two. -/
structure ModTwoImageWitness where
  /-- The proposed way to check the factorization type. -/
  cubic : ModTwoCubicWitness
  /-- The label to compare with the image determined by the cubic. -/
  label : String
  deriving Repr, DecidableEq

/-- Replay settings and a proposed upper bound for a central Mellin moment's tail. -/
structure MellinMomentWitness where
  /-- Binary precision for the outward-rounded numerical bounds. -/
  policy : PrecisionPolicy
  /-- Right endpoint of the integration interval starting at one. -/
  cutoff : ℕ
  /-- Number of equal quadrature cells per unit interval. -/
  stepsPerUnit : ℕ
  /-- Absolute tail bound before applying the Fricke factor. -/
  tailUpper : ℚ
  deriving Repr, DecidableEq

/-- Rational brackets and dyadic precision for the full real period when the
2-division cubic has three distinct real roots. -/
structure ThreeRootRealPeriodWitness where
  /-- Strict bracket for the largest real root. -/
  root₁ : ℚ × ℚ
  /-- Strict bracket for the middle real root. -/
  root₂ : ℚ × ℚ
  /-- Strict bracket for the smallest real root. -/
  root₃ : ℚ × ℚ
  /-- Number of arithmetic-geometric mean iterations. -/
  steps : ℕ
  /-- Number of fractional bits for outward dyadic rounding. -/
  precisionBits : ℕ
  deriving Repr, DecidableEq

/-- A rational bracket, AGM iteration count, and dyadic precision for a one-root period. -/
structure OneRootRealPeriodWitness where
  /-- A strict sign-changing bracket for the real two-division root. -/
  root : ℚ × ℚ
  /-- Number of arithmetic-geometric mean iterations. -/
  steps : ℕ
  /-- Number of fractional bits for outward dyadic rounding. -/
  precisionBits : ℕ
  deriving Repr, DecidableEq

/-- The single input record for elliptic-curve certification. `none` means that
no data of that kind was supplied; `some []` is an explicitly supplied empty
list, not a claim of completeness. Numerical results are rank candidates;
analytic certification additionally needs checked minimality and local data.
This record asserts no mathematical validity. -/
structure EllipticWitness where
  /-- Integral Weierstrass equation representing the input curve. -/
  equation : WeierstrassCurve ℤ
  /-- A stored Taylor leading coefficient with explicit absolute-error evidence. -/
  specialLValue : Option SpecialLValueClaim := none
  /-- LMFDB analytic rank to compare with an independently checked analytic payload. -/
  catalogueAnalyticRank : Option Nat := none
  /-- A supplied minimum-degree rational isogeny edge. -/
  isogenyEdge : Option IsogenyEdgeClaim := none
  /-- The claimed number of rational isomorphism classes. -/
  classSize : Option Nat := none
  /-- The claimed maximum of the minimum isogeny degrees between representatives. -/
  classDegree : Option Nat := none
  /-- The claimed minimum isogeny degrees in native LMFDB class index order. -/
  isogenyMatrix : Option (List (List Nat)) := none
  /-- The claimed distinct minimum isogeny degrees from the input curve's row. -/
  isogenyDegrees : Option (List Nat) := none
  /-- Reported one-based index within the LMFDB isogeny class. -/
  lmfdbNumber : Option Nat := none
  /-- Reported zero-based index among isogeny classes of this conductor. -/
  isoNlabel : Option Nat := none
  /-- Reported conductor and alphabetic isogeny class code. -/
  lmfdbIso : Option String := none
  /-- Reported conductor, isogeny class code, and curve number. -/
  lmfdbLabel : Option String := none
  /-- Reported rational LMFDB trace hash. -/
  traceHash : Option Int := none
  /-- Reported Cremona isogeny class identifier. -/
  cremonaIso : Option String := none
  /-- Reported full Cremona curve label. -/
  cremonaLabel : Option String := none
  /-- Reported number of the curve in its Cremona class. -/
  cremonaNumber : Option Nat := none
  /-- The reported complete exceptional-prime list. -/
  nonmaxPrimes : Option (List Nat) := none
  /-- The reported product of the exceptional primes. -/
  nonmaxRadical : Option Nat := none
  /-- The matrix generators reported for the adelic image reduced at its stated modulus. -/
  adelicGenerators : Option AdelicGeneratorsClaim := none
  /-- The reported minimal adelic congruence level. -/
  adelicLevel : Option Nat := none
  /-- The reported index in the integral adelic matrix group. -/
  adelicIndex : Option Nat := none
  /-- The reported genus of the associated coarse modular curve. -/
  adelicGenus : Option Nat := none
  /-- The source prime sentinel and reported adelic label. -/
  adelicImage : Option (Nat × String) := none
  /-- A reported residual image at its source row's prime. -/
  modPrimeImage : Option (Nat × String) := none
  /-- Finite two-division cubic evidence for a single image at prime two. -/
  modTwoImage : Option ModTwoImageWitness := none
  /-- The reported curve-level residual image labels. -/
  modPrimeImages : Option (List String) := none
  /-- A source prime and its prime-adic image label. -/
  padicImage : Option (Nat × String) := none
  /-- The source list of prime-adic image labels. -/
  padicImages : Option (List String) := none
  /-- The source list of modular-curve labels for finite images. -/
  modulusImages : Option (List String) := none
  /-- Reported exceptional residual primes with Serre weight and prime-to-ℓ conductor. -/
  serreInvariants : Option (List (ℕ × ℕ × ℕ)) := none
  /-- Claims for the ordered tuple of b₂, b₄, b₆ and b₈. -/
  bInvariants : Option (Int × Int × Int × Int) := none
  /-- Claims for the ordered pair of c₄ and c₆. -/
  cInvariants : Option (Int × Int) := none
  /-- Claimed discriminant of the supplied equation. -/
  discriminant : Option Int := none
  /-- Claimed exact rational j-invariant. -/
  jInvariant : Option Rat := none
  /-- An error bound on the reported abc quality. -/
  abcQuality : Option AbcQualityClaim := none
  /-- Catalogue code for the geometric endomorphism ring. -/
  complexMultiplication : Option Int := none
  /-- Claimed integral model of a minimum-conductor quadratic twist. -/
  minimumTwistEquation : Option (WeierstrassCurve ℤ) := none
  /-- Claimed fundamental discriminant of a minimum-conductor quadratic twist. -/
  minimumTwistDiscriminant : Option Int := none
  /-- Reported modified Szpiro ratio and optional absolute error radius. -/
  modifiedSzpiroRatio : Option DecimalEnclosureClaim := none
  /-- The field and degree from one torsion growth row. -/
  torsionGrowthField : Option TorsionGrowthFieldClaim := none
  /-- Reported invariant factors over the field in `torsionGrowthField`. -/
  torsionGrowthFactors : Option (List ℕ) := none
  /-- Reported canonical heights in the order of `generatorCoordinates`. -/
  canonicalHeights : Option CanonicalHeightsClaim := none
  /-- Exact doubling and height-gap evidence for the submitted canonical heights. -/
  canonicalHeightDoubling : Option CanonicalHeightDoublingWitness := none
  /-- Stored regulator value and any explicit error evidence. -/
  regulator : Option DecimalEnclosureClaim := none
  /-- Reported minimum degree of the modular parametrization. -/
  modularDegree : Option Nat := none
  /-- Reported positive factor of the Néron differential. -/
  maninConstant : Option Nat := none
  /-- Producer optimality code, including ambiguity codes above one. -/
  optimality : Option Nat := none
  /-- Reported complex period area and optional absolute error radius. -/
  area : Option DecimalEnclosureClaim := none
  /-- Reported Faltings height and optional absolute error radius. -/
  faltingsHeight : Option DecimalEnclosureClaim := none
  /-- Reported stable Faltings height and optional absolute error radius. -/
  stableFaltingsHeight : Option DecimalEnclosureClaim := none
  /-- Reported zero-based position in the class ordered by Faltings height. -/
  faltingsIndex : Option Nat := none
  /-- Reported ratio of the largest area in the class to the input area. -/
  faltingsRatio : Option Nat := none
  /-- Prime-indexed Iwasawa values or status markers in the native producer format. -/
  iwasawaData : Option (List (Nat × Sum String (List Nat))) := none
  /-- Proposed good-prime vanishing threshold. Zero is the producer's sentinel. -/
  iwasawaThreshold : Option Nat := none
  /-- A p-adic regulator ball proposed for the supplied equation. -/
  padicRegulator : Option PadicRegulatorClaim := none
  /-- The class label carried by a native stored p-adic regulator row. -/
  padicRegulatorClassLabel : Option String := none
  /-- Derivative order and numerical settings for the scaled central Mellin transform. -/
  mellinMoment : Option (ℕ × MellinMomentWitness) := none
  /-- Reported full real period and optional absolute error radius. -/
  realPeriod : Option DecimalEnclosureClaim := none
  /-- Finite real-period evidence for a cubic with three distinct real roots. -/
  realPeriodThreeRoots : Option ThreeRootRealPeriodWitness := none
  /-- Finite period evidence when the two-division cubic has one real root. -/
  realPeriodOneRoot : Option OneRootRealPeriodWitness := none
  /-- Reported product of finite-place Tamagawa numbers. -/
  tamagawaProduct : Option Nat := none
  /-- Reported analytic BSD quotient and optional absolute error radius. -/
  analyticSha : Option DecimalEnclosureClaim := none
  /-- Reported natural Sha value, used as the center of the checked analytic enclosure. -/
  sha : Option Nat := none
  /-- Reported distinct primes, interpreted as Sha prime support after exact identification. -/
  shaPrimes : Option (List Nat) := none
  /-- Whether the rational j-invariant belongs to the image of ℤ. -/
  jIntegral : Option Bool := none
  /-- Whether the curve has potential good reduction at every rational prime. -/
  potentialGoodReduction : Option Bool := none
  /-- Claimed sign of the discriminant. -/
  discriminantSign : Option Int := none
  /-- LMFDB absD; certification needs a checked globally minimal model. -/
  minimalDiscriminantAbs : Option Nat := none
  /-- Identification with the modular level uses the authorized modularity axiom. -/
  conductor : Option Nat := none
  /-- Claimed global root number of the curve. -/
  rootNumber : Option Int := none
  /-- Consecutive a_n values starting at n=1; JSON anlist also carries a_0=0. -/
  dirichletCoefficients : Option (List Int) := none
  /-- Claimed complete list of primes of bad reduction. -/
  badPrimes : Option (List Nat) := none
  /-- Claimed number of primes of bad reduction. -/
  numBadPrimes : Option Nat := none
  /-- Claimed truth value of semistability of the curve. -/
  semistable : Option Bool := none
  /-- Claimed squarefreeness of the absolute minimal discriminant. -/
  squarefreeDiscriminant : Option Bool := none
  /-- Local reduction claims at the supplied primes. -/
  localInvariants : Option (List LocalReductionClaim) := none
  /-- Proposed terminal equations for canonical Kodaira and Tamagawa numbers. -/
  terminalTamagawa : Option (List LocalTamagawaWitness) := none
  /-- Reduction evidence bounding the order of the full rational torsion subgroup. -/
  torsionBound : Option TorsionBoundWitness := none
  /-- Reported order of the radical of the rational torsion pairing. -/
  intrinsicTorsion : Option Nat := none
  /-- Claimed exact order of the full rational torsion subgroup. -/
  torsion : Option Nat := none
  /-- Claims for individual prime-indexed L-function coefficients. -/
  primeCoefficients : Option (List (Nat × Int)) := none
  /-- Claimed integral point coordinates on the supplied equation. -/
  integralCoordinates : Option (List (Int × Int)) := none
  /-- One candidate integral root for each supplied x-coordinate whose fiber is certified. -/
  integralFiberRoots : Option (List (Int × Int)) := none
  /-- Claimed number of distinct affine integral points on this equation. -/
  numIntegralPoints : Option Nat := none
  /-- Suggested modulus (2, 3 or 4) with no affine solutions, for a claimed empty list. -/
  integralPointObstructionModulus : Option Nat := none
  /-- Rational affine coordinates for the LMFDB generator list, checked for membership. -/
  generatorCoordinates : Option (List (Rat × Rat)) := none
  /-- Claimed length of the supplied generator coordinate list. -/
  generatorCount : Option Nat := none
  /-- Claimed Mordell–Weil rank, distinct from a numerical analytic-rank candidate. -/
  algebraicRank : Option Nat := none
  /-- Supplied lower and upper bounds on the Mordell–Weil rank. -/
  algebraicRankBounds : Option (Nat × Nat) := none
  /-- Rational affine coordinates for the LMFDB torsion generator list, checked for membership. -/
  torsionGeneratorCoordinates : Option (List (Rat × Rat)) := none
  /-- Claimed exact additive orders, in the same order as the torsion coordinates. -/
  torsionGeneratorOrders : Option (List Nat) := none
  /-- Claimed invariant factors of rational torsion. -/
  torsionStructure : Option (List Nat) := none
  /-- Claimed distinct prime divisors of the exact rational torsion order. -/
  torsionPrimes : Option (List Nat) := none
  /-- Indices into the supplied integral-coordinate list. -/
  infiniteOrderPoints : Option (List Nat) := none
  /-- Indices into integral coordinates for a supplied independence proof. -/
  independentPoints : Option (List Nat) := none
  /-- Indices into rational generator coordinates for a supplied independence proof. -/
  independentGeneratorPoints : Option (List Nat) := none
  /-- Numerical witness for a central-value enclosure. -/
  centralResult : Option CentralResult := none
  /-- Numerical witness for a first-derivative enclosure. -/
  derivativeResult : Option DerivativeResult := none
  /-- Prime factorization witness for minimality of the supplied equation. -/
  minimality : Option MinimalityWitness := none
  /-- Optional Lucas checks for the large primes in the minimality factorization. -/
  minimalityPratt : Option (List PrattNode) := none
  /-- Transcripts at 2 and 3 for the arithmetic conductor and root number. -/
  localData : Option WildData := none
  deriving Repr, DecidableEq

end VerifiedLmfdb
