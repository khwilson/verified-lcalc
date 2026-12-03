/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.Algebraic
public import VerifiedLmfdb.EllipticCurve.Modularity.IwasawaSpecs
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import VerifiedLmfdb.Certificate.Witnesses.ArtifactData
public import VerifiedLmfdb.EllipticCurve.OrdinaryPadicSigma
public import VerifiedLmfdb.EllipticCurve.RationalPlace
public import VerifiedLmfdb.Certificate.Analytic.EvidencePredicates
public import VerifiedLmfdb.Certificate.Analytic.EnclosurePredicates
public import VerifiedLmfdb.Certificate.Artifacts.ScanWitness
public import VerifiedLmfdb.Certificate.Artifacts.Contracts
public import VerifiedLmfdb.Certificate.Numerical.RankContracts
public import VerifiedLmfdb.Certificate.Numerical.CentralFormula
public import VerifiedLmfdb.Certificate.Numerical.Payloads
public import VerifiedLmfdb.EllipticCurve.Modularity.ArithmeticRealizationData
public import VerifiedLmfdb.EllipticCurve.PadicRegulator
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product

/-! # L-values, derivatives and analytic rank

* `VerifiedLmfdb.Verification.ArtifactCheck` certifies a finite scan of given boxes.
  `AnalyticCertificate` also proves the exact analytic order for the specified function
  and center. `SpecialLValueFacts` bounds the error in a reported Taylor leading coefficient
  for any arithmetic modular realization of the given curve.
* `EllipticCurve.CentralSeriesEvidence` gives the convergent split Mellin series, its finite
  sum, and a summand bound used to enclose the central value.
* `Artifacts.Checked` certifies the finite exact-rank artifact contract.
  `NumericalRanks.Checked` certifies the finite cutoff contract. `Artifacts.AnalyticEvidence`
  and `NumericalRanks.Evidence` supply the function, analyticity, and actual derivative
  enclosures for their respective artifacts.
* `CentralCurveEnclosure` and `DerivativeCurveEnclosure` bind the central and scaled
  first-derivative bounds to the real parts of the corresponding values for any explicit
  arithmetic modular realization. `CentralNumericalFact` and `DerivativeNumericalFact`
  retain finite payload checks, zero exclusion, and optional actual containment.
* `ConditionalAnalyticRank` gives the exact order at 1 for any explicit arithmetic modular
  realization. `CurvePrecisionFact` gives a checked derivative prefix within a cutoff for a
  fixed realization. `AnalyticFacts` collects optional payloads, rank, and special values.
* `RealPeriodFact` encloses the full minimal real period. `TamagawaProductFact` identifies
  the intrinsic product over finite places. `ComplexPeriodAreaReport` retains a reported
  covolume pending a comparison with the curve's Néron differential.
* `AnalyticShaFact` encloses the BSD quotient obtained from the leading coefficient.
  `RoundedAnalyticShaFact` identifies its nearest integer and optional prime support.
  Finiteness and order of the cohomological Sha group require independent evidence.
* `PadicRegulatorReport` preserves the reported ball. `StoredPadicRegulatorEvidence`
  retains the independent class, basis and sigma evaluation hypotheses for a native
  rank-one row. `StoredPadicRegulatorFact` supplies the checked enclosure.
* `OrdinaryIwasawaInvariants` and `SupersingularIwasawaInvariants` retain source values
  in `IwasawaPrimeReport` and `IwasawaReport`. The curve's normalized p-adic
  L-series is a separate mathematical obligation.
-/

@[expose] public section

/-! ## Orders of vanishing and reported special values -/

namespace VerifiedLmfdb

open EllipticCurve Modularity

/-- A proof-carrying finite rank contract. Its proof is entirely about the
supplied rectangles; the executable scan equation is exposed by compatibility. -/
structure Certificate (bs : List Box) where
  /-- First derivative index whose box excludes zero. -/
  rank : Nat
  /-- Finite mathematical witness for this rank and these boxes. -/
  sound : Witness bs rank

/-- An analytic order is certified by a finite witness on these exact boxes. -/
structure AnalyticCertificate (f : ℂ → ℂ) (center : ℂ) (bs : List Box) where
  /-- Claimed order of vanishing. -/
  rank : ℕ
  /-- The same boxes witness the first nonzero derivative at this rank. -/
  sound : Witness bs rank
  /-- The function has this analytic order at the specified center. -/
  correct : analyticOrderAt f center = rank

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

end VerifiedLmfdb

/-! ## Enclosures and numerical evidence -/

namespace VerifiedLmfdb.EllipticCurve

/-- Remaining analytic obligations for an actual central value. The series
must be the convergent split-Mellin exponential series, not the raw Dirichlet
series evaluated outside its convergence domain. -/
structure CentralSeriesEvidence (r : CentralResult) (value : ℝ) where
  /-- Summands of the split Mellin series. -/
  series : Nat → ℝ
  /-- The summands converge to the actual value. -/
  formula : HasSum series value
  /-- The initial series sum is the exact finite Mellin expression. -/
  finiteSum : (∑ j ∈ Finset.range r.termLimit, series j) =
    centralFiniteValue r.coefficients r.rootNumber (2 * Real.pi / Real.sqrt r.conductor)
  /-- A quadratic-times-geometric majorant for every summand. -/
  majorant : ∀ j, |series j| ≤ ((1 + r.rootNumber : Int).natAbs : ℝ) *
    (((j + 1 : Nat) : ℝ) ^ 2 * (r.geometricUpper : ℝ) ^ (j + 1))

end VerifiedLmfdb.EllipticCurve

namespace VerifiedLmfdb.Artifacts

/-- A checked artifact retains a proof of its pure contract. -/
structure Checked (expected : Request) where
  /-- Artifact that passed the mathematical contract. -/
  artifact : Artifact
  /-- Proof that its request and boxes satisfy the expected contract. -/
  contract : WitnessAccepts expected artifact

end VerifiedLmfdb.Artifacts

namespace VerifiedLmfdb.NumericalRanks

/-- A checked numerical observation retains a proof of its pure contract. -/
structure Checked (expected : Request) where
  /-- Artifact that passed the mathematical acceptance conditions. -/
  artifact : Artifact
  /-- Proof that request, bound, and boxes satisfy the expected conditions. -/
  contract : CutoffAccepts expected artifact

end VerifiedLmfdb.NumericalRanks

namespace VerifiedLmfdb.Artifacts

/-- Proof obligations connecting a finite artifact to its intended function. -/
structure AnalyticEvidence (expected : Request) (artifact : Artifact) where
  /-- Function whose derivatives are enclosed. -/
  function : ℂ → ℂ
  /-- The request's subject denotes this function. -/
  denotes : expected.subject.Denotes function
  /-- The function is analytic at the documented center. -/
  analytic : AnalyticAt ℂ function (expected.subject.center : ℂ)
  /-- Each supplied box encloses the corresponding derivative. -/
  enclosures : Encloses artifact.derivativeBoxes
    (fun k => iteratedDeriv k function (expected.subject.center : ℂ))

end VerifiedLmfdb.Artifacts

namespace VerifiedLmfdb.NumericalRanks

/-- The numerical request's subject, analyticity, and true-derivative boxes. -/
structure Evidence (expected : Request) (artifact : Artifact) where
  /-- Function whose derivatives are enclosed. -/
  function : ℂ → ℂ
  /-- The request's subject denotes this function. -/
  denotes : expected.computation.subject.Denotes function
  /-- The function is analytic at the documented center. -/
  analytic : AnalyticAt ℂ function (expected.computation.subject.center : ℂ)
  /-- Each supplied box encloses the corresponding derivative. -/
  enclosures : Encloses artifact.derivativeBoxes
    (fun k => iteratedDeriv k function (expected.computation.subject.center : ℂ))

end VerifiedLmfdb.NumericalRanks

/-! ## Analytic certificate fields -/

namespace VerifiedLmfdb

open EllipticCurve Modularity

/-- The central box encloses the real part of the actual central value. -/
structure CentralCurveEnclosure (curve : WeierstrassCurve ℤ) (r : CentralResult) : Type where
  /-- Containment for an explicit arithmetic realization. -/
  contains : ∀ m : ArithmeticModularRealization curve,
    r.box.Contains (Complex.ofReal (m.formL 1).re)

/-- The scaled first-derivative bounds enclose the actual raw derivative's real part. -/
structure DerivativeCurveEnclosure (curve : WeierstrassCurve ℤ) (r : DerivativeResult) : Type where
  /-- Containment after scaling the normalized integral enclosure. -/
  contains : ∀ m : ArithmeticModularRealization curve,
    r.realDerivativeBounds.Contains (deriv m.formL 1).re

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

/-! ## Periods and the BSD quotient -/

/-- A reported decimal with an error bound for the full real period of a global minimal model. -/
structure RealPeriodFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Exact rational representation of the reported real period. -/
  reported : ℚ
  /-- Nonnegative rational enclosure radius. -/
  error : { ε : ℚ // 0 ≤ ε }
  /-- The full real period, including all real components, lies within this error. -/
  correct : |(curve.baseChange ℚ).minimalRealPeriod - (reported : ℝ)| ≤ (error.val : ℝ)

/-- The rational real modular symbols of the given minimal curve, shared by all primes. -/
structure IwasawaModularSymbols (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The weight-two cusp form with the actual curve's Fourier coefficients. -/
  realization : ModularRealization curve
  /-- The equation is a globally minimal integral model. -/
  minimal : WeierstrassCurve.IsGlobalMinimal ℤ (curve.baseChange ℚ)
  /-- The level is the norm of the algorithmic conductor ideal. -/
  level_eq : realization.level =
    Ideal.absNorm ((curve.baseChange ℚ).algorithmicConductor ℤ)
  /-- Rational values of the plus modular symbol at the rational cusps. -/
  value : ℚ → ℚ
  /-- The symbols are normalized by the full minimal real period of this curve. -/
  correct : ∀ r, (value r : ℝ) = Modularity.normalizedRealModularSymbol realization r

/-- Valuation data locating the first coefficient of minimum valuation. -/
structure IwasawaSeriesOrder (p : ℕ) [Fact p.Prime] (series : PowerSeries ℤ_[p]) where
  /-- First index that attains the least valuation. -/
  lambda : ℕ
  /-- The common lower bound, attained at that index. -/
  mu : ℕ
  /-- No coefficient has smaller valuation. -/
  lower : ∀ n, (mu : ℕ∞) ≤
    IsDiscreteValuationRing.addVal ℤ_[p] (PowerSeries.coeff n series)
  /-- The coefficient at this index attains the lower bound. -/
  attained : IsDiscreteValuationRing.addVal ℤ_[p] (PowerSeries.coeff lambda series) = mu
  /-- No earlier coefficient attains the lower bound. -/
  earlier : ∀ n < lambda, (mu : ℕ∞) <
    IsDiscreteValuationRing.addVal ℤ_[p] (PowerSeries.coeff n series)

/-- Exact interpolation and coefficient orders for an ordinary or multiplicative prime. -/
structure IwasawaUnsignedSeries (curve : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (symbol : ℚ → ℤ_[p]) where
  /-- The selected cyclotomic coordinate convention is for odd primes. -/
  odd : 2 < p
  /-- The ordinary unit root or multiplicative Euler unit. -/
  alpha : ℤ_[p]ˣ
  /-- The integral p-adic L-series. -/
  series : PowerSeries ℤ_[p]
  /-- All finite-level congruences in the appropriate local reduction case. -/
  interpolation : Modularity.UnsignedIwasawaInterpolation curve symbol alpha series
  /-- Coefficient valuation witnesses for the unsigned series. -/
  order : IwasawaSeriesOrder p series

/-- Exact interpolation and coefficient orders for a signed supersingular pair. -/
structure IwasawaSignedSeries (curve : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (symbol : ℚ → ℤ_[p]) where
  /-- The odd prime has good reduction and is in the range of the signed convention. -/
  good : 5 ≤ p ∧ Modularity.iwasawaGood curve p
  /-- The arithmetic trace vanishes. -/
  trace_eq_zero : Modularity.iwasawaTrace curve p = 0
  /-- The plus p-adic L-series. -/
  plus : PowerSeries ℤ_[p]
  /-- The minus p-adic L-series. -/
  minus : PowerSeries ℤ_[p]
  /-- The signed pair satisfies the congruence at every finite level. -/
  interpolation : Modularity.SignedlyInterpolates symbol plus minus
  /-- Coefficient valuation witnesses for the plus series. -/
  plusOrder : IwasawaSeriesOrder p plus
  /-- Coefficient valuation witnesses for the minus series. -/
  minusOrder : IwasawaSeriesOrder p minus
  /-- The producer's numeric format uses one common μ for both signs. -/
  mu_eq : plusOrder.mu = minusOrder.mu

/-- Supported exact Iwasawa data at a prime, tied to normalized symbols. -/
structure IwasawaPrimeEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] (symbols : IwasawaModularSymbols curve) where
  /-- The prime indexing the cyclotomic row. -/
  prime : Nat.Primes
  /-- Integral p-adic values of the rational symbols. -/
  integralSymbol : letI : Fact prime.val.Prime := ⟨prime.property⟩
    ℚ → ℤ_[prime.val]
  /-- The integral symbol values represent the same rational numbers in the p-adic field. -/
  symbol_eq : letI : Fact prime.val.Prime := ⟨prime.property⟩
    ∀ r, (integralSymbol r : ℚ_[prime.val]) = (symbols.value r : ℚ_[prime.val])
  /-- A proved additive marker from the two invariants of the globally minimal equation. -/
  additive : Option (PLift (¬ Modularity.iwasawaGood curve prime.val ∧
    (curve.baseChange (ZMod prime.val)).c₄ = 0)) := none
  /-- A proved unsigned row, if submitted. -/
  unsigned : letI : Fact prime.val.Prime := ⟨prime.property⟩
    Option (IwasawaUnsignedSeries curve prime.val integralSymbol) := none
  /-- A proved signed row, if submitted. -/
  signed : letI : Fact prime.val.Prime := ⟨prime.property⟩
    Option (IwasawaSignedSeries curve prime.val integralSymbol) := none

/-- Independent normalized interpolation hypotheses above a proposed good-prime bound. -/
structure IwasawaThresholdEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] (symbols : IwasawaModularSymbols curve) where
  /-- The proposed prime threshold. -/
  prime : Nat.Primes
  /-- This criterion uses the ordinary and trace-zero signed cases at primes at least five. -/
  atLeastFive : 5 ≤ prime.val
  /-- For every good prime in range, integral symbols and the arithmetic interpolation inputs. -/
  atGoodPrime : ∀ (p : Nat.Primes), prime.val ≤ p.val → Modularity.iwasawaGood curve p.val →
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ symbol : ℚ → ℤ_[p.val],
      (∀ r, (symbol r : ℚ_[p.val]) = (symbols.value r : ℚ_[p.val])) ∧
      Modularity.GoodPrimeIwasawaUnitInput curve symbol

/-- Prime-indexed Iwasawa and threshold evidence based on an explicit modular-symbol model. -/
structure IwasawaFacts (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Normalized symbols on the specified minimal equation. -/
  symbols : IwasawaModularSymbols curve
  /-- Supported numeric interpolation data at selected primes. -/
  rows : List (IwasawaPrimeEvidence curve symbols) := []
  /-- Independent hypotheses for checking the good-prime vanishing threshold. -/
  threshold : Option (IwasawaThresholdEvidence curve symbols) := none

/-- A reported covolume of the complex period lattice for the Néron differential on this curve. -/
structure ComplexPeriodAreaReport (curve : WeierstrassCurve ℤ) where
  /-- Positive reported area represented as an exact rational decimal. -/
  reported : { a : ℚ // 0 < a }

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
  /-- Exact rational representation of the reported analytic quotient. -/
  reported : ℚ
  /-- Nonnegative rational enclosure radius. -/
  error : { ε : ℚ // 0 ≤ ε }
  /-- The analytic order is identified for each explicit realization of this equation. -/
  order_correct : ∀ m : ArithmeticModularRealization curve, analyticOrderAt m.formL 1 = order
  /-- The denominator in the analytic BSD quotient is positive. -/
  denominator_pos :
    let E := curve.baseChange ℚ
    0 < E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)
  /-- The true analytic quotient lies within the reported error for each realization. -/
  correct : ∀ m : ArithmeticModularRealization curve,
    let E := curve.baseChange ℚ
    |(iteratedDeriv order m.formL 1).re / (order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) -
      (reported : ℝ)| ≤ (error.val : ℝ)

/-- The analytic quotient's enclosure lies strictly in a single integer rounding cell. -/
structure RoundedAnalyticShaFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The analytic quotient and its checked enclosure. -/
  analytic : AnalyticShaFact curve
  /-- Unique nearest integer to the analytic quotient. -/
  value : ℕ
  /-- The reported positive integer has a finite prime factorization. -/
  value_pos : 0 < value
  /-- The entire closed error interval lies strictly within half of the integer. -/
  rounds : |analytic.reported - (value : ℚ)| + analytic.error.val < 1 / 2
  /-- Optional exact prime support of the rounded integer. -/
  primes : Option { ps : Finset ℕ // ps = value.primeFactors } := none

/-! ## Reported p-adic data -/

/-- A reported ball for a p-adic regulator on the curve used by the producer.

The LMFDB display looks up a stored positive-rank row only for curve number 1
in the class and displays one directly for rank zero. The ball has center
`p^val * unit` and additive error subgroup `p^prec ℤ_p`. The source's `prec` counts
absolute precision, so the unit has `prec - val` relative digits. -/
structure PadicRegulatorReport (curve : WeierstrassCurve ℤ) where
  /-- The rational prime of the reported regulator. -/
  p : Nat.Primes
  /-- The source's exponent of the absolute error subgroup. -/
  prec : ℤ
  /-- Valuation of the nonzero reported ball, allowing negative values. -/
  val : ℤ
  /-- The residue retains at least one digit of the unit. -/
  precise : val < prec
  /-- Unit representative of the reported residue. -/
  unit : ℤ
  /-- The representative is a p-adic unit. -/
  unit_not_dvd : ¬ ((p : ℕ) : ℤ) ∣ unit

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

/-- Arithmetic and analytic prerequisites for the rank-one ordinary regulator on
the unique reduced minimal model in its rational isogeny class. -/
structure StoredPadicRegulatorEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The class label follows from this exhaustive conductor roster. -/
  roster : ConductorClassRoster curve
  /-- The class has just one rational isomorphism type. -/
  singletonClass : {m : IsogenyClassModel curve // m.classSize = 1}
  /-- The supplied integral equation is already the producer's reduced minimal one. -/
  reduced : (curve.baseChange ℚ).IsReducedMinimal
  /-- The prime at which all p-adic evidence is given. -/
  p : Nat.Primes
  /-- Domain of the ordinary sigma normalization. -/
  prime_gt_three : 3 < (p : ℕ)
  /-- A genuine integral basis of the rational points modulo torsion. -/
  basis : Module.Basis (Fin 1) ℤ (curve.baseChange ℚ).toAffine.PointModTorsion
  /-- A rational point lifting the single basis vector. -/
  generator : (curve.baseChange ℚ).toAffine.Point
  /-- The lift represents the entire free rank-one quotient. -/
  generator_eq : Submodule.Quotient.mk generator = basis 0
  /-- A positive multiple used as the local height argument. -/
  multiple : ℕ+
  /-- The abscissa of that rational multiple. -/
  x : ℚ
  /-- The nonzero ordinate of that rational multiple. -/
  y : {y : ℚ // y ≠ 0}
  /-- The rational coordinates satisfy the original Weierstrass equation. -/
  onCurve : (curve.baseChange ℚ).toAffine.Equation x y.val
  /-- The coordinates are those of the actual group multiple. -/
  multiple_eq : (multiple : ℕ) • generator =
    WeierstrassCurve.Affine.Point.mk (x := x) (y := y.val) onCurve
  /-- This multiple has nonsingular reduction at every finite prime,
  so no bad-place correction is missing from the sigma formula. -/
  goodAtFinite : ∀ l : Nat.Primes,
    letI : Fact (l : ℕ).Prime := ⟨l.property⟩
    (multiple : ℕ) • generator ∈
      (curve.baseChange ℚ).toAffine.nonsingularReduction ((rationalPlace l).valuation ℚ)
  /-- The positive square root of the reduced denominator of the abscissa. -/
  denominator : {d : ℕ+ // (d : ℕ) ^ 2 = x.den}
  /-- The formal expansion of the parameter `s = -1/y` is specified by the model. -/
  parameter : letI : Fact (p : ℕ).Prime := ⟨p.property⟩; PowerSeries ℚ_[(p : ℕ)]
  /-- The chosen expansion is the unique one at infinity. -/
  parameter_spec :
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    IsWeierstrassParameterSeries (curve.baseChange ℚ_[(p : ℕ)]) parameter ∧
      ∀ s, IsWeierstrassParameterSeries (curve.baseChange ℚ_[(p : ℕ)]) s → s = parameter
  /-- The actual integral ordinary sigma series on this model. -/
  sigma : letI : Fact (p : ℕ).Prime := ⟨p.property⟩; PowerSeries ℚ_[(p : ℕ)]
  /-- The normalized differential equation and integrality characterize the series uniquely. -/
  sigma_spec :
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    IsNormalizedOrdinarySigma (curve.baseChange ℚ_[(p : ℕ)]) parameter sigma ∧
      ∀ s, IsNormalizedOrdinarySigma (curve.baseChange ℚ_[(p : ℕ)]) parameter s → s = sigma
  /-- The point used in the height lies in the formal neighbourhood of infinity at `p`. -/
  formal :
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    ‖-(x : ℚ_[(p : ℕ)]) / (y.val : ℚ_[(p : ℕ)])‖ < 1
  /-- Rational approximation of the argument of the logarithm series. -/
  approximation : ℚ
  /-- Absolute precision of the independently supplied approximation. -/
  approximationPrecision : ℤ
  /-- Error bound on the sigma evaluation before applying the logarithm. -/
  approximation_correct :
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    ‖ordinarySigmaLogArgument sigma x y.val (denominator.val : ℕ) -
      (approximation : ℚ_[(p : ℕ)])‖ ≤ ((p : ℕ) : ℝ) ^ (-approximationPrecision)
  /-- Number of terms in the finite logarithm calculation. -/
  logTerms : ℕ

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

/-- The reported analytic Iwasawa invariants at an ordinary or multiplicative prime. -/
structure OrdinaryIwasawaInvariants where
  /-- Index of the first coefficient of minimal valuation in the source normalization. -/
  lambda : ℕ
  /-- Minimal coefficient valuation in the source normalization. -/
  mu : ℕ

/-- The reported analytic Iwasawa invariants at a supersingular prime. -/
structure SupersingularIwasawaInvariants where
  /-- Lambda invariant of the plus branch. -/
  lambdaPlus : ℕ
  /-- Lambda invariant of the minus branch. -/
  lambdaMinus : ℕ
  /-- The single mu value the source reports for both branches. -/
  mu : ℕ

/-- One reported analytic Iwasawa entry for this curve. -/
structure IwasawaPrimeReport (curve : WeierstrassCurve ℤ) where
  /-- The prime indexing this entry. -/
  p : Nat.Primes
  /-- Outer `none` records additive reduction. The left branch records the
  ordinary or multiplicative case and the right branch the supersingular case.
  Inner `none` means the source lists the prime but lacks invariant values. -/
  data : Option (Sum (Option OrdinaryIwasawaInvariants)
    (Option SupersingularIwasawaInvariants))

/-- Prime-indexed Iwasawa data and any reported good-prime vanishing threshold. -/
structure IwasawaReport (curve : WeierstrassCurve ℤ) where
  /-- Entries present in the reported finite prime list. -/
  entries : List (IwasawaPrimeReport curve)
  /-- A prime appears at most once in the reported list. -/
  distinct : (entries.map IwasawaPrimeReport.p).Nodup
  /-- The source claims vanishing of the analytic invariants at every good
  prime greater than or equal to this prime when a threshold is supplied. -/
  vanishingThreshold : Option Nat.Primes := none

/-- Optional verified numerical and analytic results attached to the same equation. -/
structure AnalyticFacts (curve : WeierstrassCurve ℤ) where
  /-- A central payload, including when it only supports the finite numerical check. -/
  central : Option (CentralNumericalFact curve) := none
  /-- A first-derivative payload, including when it only supports the finite numerical check. -/
  derivative : Option (DerivativeNumericalFact curve) := none
  /-- A rank result available only with checked arithmetic witnesses and an explicit realization. -/
  rank : Option (ConditionalAnalyticRank curve) := none
  /-- A reported Taylor leading coefficient checked against the actual enclosure. -/
  specialValue : Option (SpecialLValueFacts curve) := none
  /-- A p-adic regulator enclosure supported by a checked rank-zero proof. -/
  padicRegulator : Option (RankZeroPadicRegulatorFact curve) := none
  /-- The checked normalized regulator ball for the producer's rank-one class model. -/
  storedPadicRegulator : Option (StoredPadicRegulatorFact curve) := none

end VerifiedLmfdb
