/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Support.TorsionGrowthField
public import VerifiedLmfdb.Certificate.PeriodGeometrySpecs
public import VerifiedLmfdb.Upstream.EllipticCurve.LmfdbLabel
public import VerifiedLmfdb.Upstream.Modularity.ParametrizationSpecs
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.RingTheory.AdjoinRoot

/-! # Rational and integral points, Mordell–Weil invariants and isogenies

* `EllipticCurve.AlgebraicRankBounds` records proved Mordell–Weil rank endpoints over ℚ.
  `RegulatorFacts` encloses the regulator of the nonsingular rational curve.
* `IndependentPointFacts` proves ℤ-linear independence of selected rational points.
  `TorsionWitness` ties orders and full-generation evidence to the supplied torsion generators.
* `IntegralYFiberFacts` enumerates all integral ordinates at each supplied abscissa.
  `CompleteIntegralPointFacts` uses exhaustive abscissa support to certify the full affine
  integral point set and its cardinality.
* `TorsionDivisorFacts` bounds the full rational torsion order by divisibility using good
  reduction point counts. `TorsionPresentation` identifies the full group as a product of
  invariant factors with specified images among the submitted points.
  `TorsionWitness` collects the generator family and optional group facts.
* `DegreeTwoIsogenyFact` and `IsogenyClassFacts` record minimum degrees of actual rational
  isogenies. The class witness also requires exhaustive and distinct representatives.
* `ComplexMultiplicationFacts` identifies the geometric endomorphism ring.
  `TorsionGrowthFacts` identifies a number field and its full base-changed torsion group.
  `CanonicalHeightFacts` encloses the canonical heights of indexed rational points.
* `MinimumQuadraticTwistFacts` specifies the twist relationship and minimum algorithmic conductor.
  The producer's tie rules require a separate comparison.
* `IntrinsicTorsionInput`, `ModularParametrizationInput`, and `FaltingsInput` record
  the respective catalogue reports.
* `ConductorClassRoster` proves the complete rational isogeny classes at a specified conductor,
  ordered by the arithmetic q-expansion. `LmfdbCatalogueFacts` uses this roster and the reduced
  minimal order within the subject's class to check catalogue indices and labels.
* `PeriodGeometryFacts` carries enclosures for complex period area and Faltings heights,
  and an exact area ratio when the entire isogeny class has been proved.
* `ModularParametrizationFacts` carries a minimum rational modular map, its differential
  and optional full-period comparison. `CertifiedModularParametrization` records checked
  matches to the submitted modular-map claims.
* `CremonaSingletonFacts` uses exhaustive singleton proofs to identify the indices that
  are independent of the historical Cremona order.
* `AlgebraicFacts` collects optional checked points, orders, rank bounds, and regulator data.
-/

@[expose] public section

/-! ## Mordell–Weil rank and regulator -/

namespace VerifiedLmfdb.EllipticCurve

/-- Checked lower and upper bounds on the Mordell–Weil rank of a nonsingular
rational Weierstrass curve. -/
structure AlgebraicRankBounds (W : WeierstrassCurve ℚ) [W.toAffine.IsElliptic] where
  /-- The claimed lower endpoint. -/
  lower : ℕ
  /-- The claimed upper endpoint. -/
  upper : ℕ
  /-- The actual rank is at least the lower endpoint. -/
  lower_le_finrank : lower ≤ Module.finrank ℤ W.toAffine.Point
  /-- The actual rank is at most the upper endpoint. -/
  finrank_le_upper : Module.finrank ℤ W.toAffine.Point ≤ upper

end VerifiedLmfdb.EllipticCurve

namespace VerifiedLmfdb

open EllipticCurve TauCeti

/-! ## Integral and rational points -/

/-- Finite observations used to certify saturation at a single prime. -/
structure MordellWeilPrimeWitness {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {n : ℕ} (points : Fin n → W.toAffine.Point) (p : ℕ) where
  /-- The number of coordinates in the finite observation space. -/
  dimension : ℕ
  /-- A homomorphism from the rational points modulo torsion to a group killed by `p`.
  A caller may obtain it from good reduction followed by finite quotient coordinates. -/
  observe : W.toAffine.PointModTorsion →+ (Fin dimension → ZMod p)
  /-- The observed column for each supplied point. -/
  images : Matrix (Fin dimension) (Fin n) (ZMod p)
  /-- The submitted matrix records the actual observations. -/
  images_correct : ∀ i j, images i j = observe (Submodule.Quotient.mk (points j)) i
  /-- A candidate left inverse to check over `ZMod p`. -/
  leftInverse : Matrix (Fin n) (Fin dimension) (ZMod p)

/-- Global prerequisites and finite observations for a saturation certificate. -/
structure MordellWeilSaturationWitness {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {n : ℕ} (points : Fin n → W.toAffine.Point) where
  /-- A nonzero common multiple of the orders in the quotient by the submitted span. -/
  indexMultiple : ℕ+
  /-- Multiplication by this integer lands in the submitted span on the full quotient by torsion. -/
  annihilates : ∀ x : W.toAffine.PointModTorsion,
    (indexMultiple : ℕ) • x ∈ Submodule.span ℤ (Set.range
      (fun i : Fin n => (Submodule.Quotient.mk (points i) : W.toAffine.PointModTorsion)))
  /-- Independence of the submitted classes over ℤ. -/
  independent : LinearIndependent ℤ
    (fun i : Fin n => (Submodule.Quotient.mk (points i) : W.toAffine.PointModTorsion))
  /-- Observations are required at every prime divisor of the supplied index multiple. -/
  prime : (p : (indexMultiple : ℕ).primeFactors) → MordellWeilPrimeWitness points p.val

/-! ## Rational torsion -/

/-- A presentation of the full rational torsion subgroup by invariant factors whose standard
generators map to specified indices of the submitted family. -/
structure TorsionPresentation {curve : WeierstrassCurve ℚ} {n : ℕ}
    (source : Fin n → curve.toAffine.Point) where
  /-- The number of nontrivial invariant factors. -/
  k : ℕ
  /-- The order of each cyclic factor. -/
  factor : Fin k → ℕ
  /-- Each factor has order greater than one. -/
  factor_nontrivial : ∀ j, 1 < factor j
  /-- Earlier factors divide later factors. -/
  factors_divide : ∀ i j, i < j → factor i ∣ factor j
  /-- The submitted point index corresponding to each factor's standard generator. -/
  indices : Fin k → Fin n
  /-- The invariant-factor product is the full subgroup, with the specified generator images. -/
  realization :
    ∃ e : (∀ j, ZMod (factor j)) ≃+ AddCommGroup.torsion curve.toAffine.Point,
      ∀ j, (e (Pi.single j 1) : curve.toAffine.Point) = source (indices j)

/-! ## Isogenies -/

/-! ## Isogeny classes, complex multiplication and twists -/

/-- The common complete class data, with a lower bound for each ordered pair of representatives. -/
structure IsogenyClassData (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The number of rational isomorphism classes. -/
  classSize : ℕ
  /-- The rational equations, in the same order as the rows and columns of the degree matrix. -/
  representatives : Fin classSize → WeierstrassCurve ℚ
  /-- Each representative is nonsingular. -/
  elliptic : ∀ i, (representatives i).IsElliptic
  /-- The row and column corresponding to the input curve. -/
  curveIndex : Fin classSize
  /-- The change of variables from the input curve to its representative. -/
  curveChange : WeierstrassCurve.VariableChange ℚ
  /-- The selected representative is rationally isomorphic to the input curve. -/
  curveChange_eq : curveChange • (curve.baseChange ℚ) = representatives curveIndex
  /-- No two distinct representatives are rationally isomorphic. -/
  distinct : ∀ i j (C : WeierstrassCurve.VariableChange ℚ),
    C • representatives i = representatives j → i = j
  /-- Any nonsingular rational equation admitting an isogeny from the input curve
  is rationally isomorphic to a listed representative. -/
  exhaustive : ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
    Nonempty (Isogeny (curve.baseChange ℚ).toAffine W.toAffine) →
      ∃ (i : Fin classSize) (C : WeierstrassCurve.VariableChange ℚ), C • W = representatives i
  /-- The minimum isogeny degrees indexed by source and target, in that order. -/
  isogenyMatrix : Fin classSize → Fin classSize → ℕ
  /-- Every isogeny in that direction has degree at least the given entry. -/
  degree_min : ∀ i j (φ : Isogeny (representatives i).toAffine (representatives j).toAffine),
    isogenyMatrix i j ≤ φ.degree

/-- The supplied model proves existence of isogenies attaining each minimum degree. -/
structure IsogenyClassModel (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    extends IsogenyClassData curve where
  /-- Each matrix entry is attained by a rational isogeny in its direction. -/
  attained : ∀ i j, ∃ φ : Isogeny (representatives i).toAffine (representatives j).toAffine,
    φ.degree = isogenyMatrix i j

/-- Reduced global minimal models in the lexicographic order used by LMFDB's labels.
This orders the rows and columns of the native LMFDB isogeny matrix. -/
structure IsogenyClassOrdering {n : ℕ}
    (representatives : Fin n → WeierstrassCurve ℚ) : Type where
  /-- The ordered equations are nonsingular. -/
  elliptic : ∀ i, (representatives i).IsElliptic
  /-- The representatives are the canonical reduced minimal Weierstrass equations over ℤ. -/
  reducedMinimal : ∀ i,
    letI : (representatives i).IsElliptic := elliptic i
    (representatives i).IsReducedMinimal
  /-- The five coefficients increase lexicographically. Reduced minimality ensures they
  lie in ℤ, where their order agrees with the order in ℚ used here. -/
  ordered : ∀ i j, i < j → List.Lex (· < ·)
    [(representatives i).a₁, (representatives i).a₂, (representatives i).a₃,
      (representatives i).a₄, (representatives i).a₆]
    [(representatives j).a₁, (representatives j).a₂, (representatives j).a₃,
      (representatives j).a₄, (representatives j).a₆]

/-- Complete isogeny class evidence and optional LMFDB index ordering. -/
structure IsogenyClassEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Pairwise distinct and exhaustive rational representatives with minimum degree proofs. -/
  model : IsogenyClassModel curve
  /-- Evidence of the native LMFDB order, required when comparing an ordered matrix. -/
  ordering : Option (IsogenyClassOrdering model.representatives) := none

/-- All rational isogeny classes of the subject's conductor in strict order of their normalized
q-expansion coefficients. The subject is proved isogenous to the representative at its index. -/
structure ConductorClassRoster (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The common conductor of the listed rational isogeny classes. -/
  conductor : ℕ
  /-- The conductor equals the norm of the intrinsic rational algorithmic conductor. -/
  conductor_eq : Ideal.absNorm ((curve.baseChange ℚ).algorithmicConductor ℤ) = conductor
  /-- Number of isogeny classes at this conductor. -/
  size : ℕ
  /-- One rational elliptic curve from each class. -/
  representatives : Fin size → WeierstrassCurve ℚ
  /-- Each representative is nonsingular. -/
  elliptic : ∀ i, (representatives i).IsElliptic
  /-- Each representative has the same conductor as the subject. -/
  sameConductor : ∀ i,
    letI := elliptic i
    Ideal.absNorm ((representatives i).algorithmicConductor ℤ) = conductor
  /-- Every rational elliptic curve with this conductor is isogenous to a listed representative. -/
  exhaustive : ∀ W : WeierstrassCurve ℚ, ∀ h : W.IsElliptic,
    letI := h
    Ideal.absNorm (W.algorithmicConductor ℤ) = conductor →
      ∃ i, Nonempty (TauCeti.Isogeny W.toAffine (representatives i).toAffine)
  /-- For each increasing pair, the first unequal arithmetic coefficient increases.
  The coefficient at positive index `n` is TauCeti's `LFunction n` of that curve. -/
  ordered : ∀ i j, i < j → ∃ n : ℕ, 0 < n ∧
    (∀ m : ℕ, 0 < m → m < n → (representatives i).LFunction m =
      (representatives j).LFunction m) ∧
    (representatives i).LFunction n < (representatives j).LFunction n
  /-- Zero-based position of the subject's isogeny class. -/
  classIndex : Fin size
  /-- The subject belongs to the selected isogeny class. -/
  subjectIsogenous : Nonempty
    (TauCeti.Isogeny (curve.baseChange ℚ).toAffine (representatives classIndex).toAffine)

/-- Complete singleton enumeration evidence for the historically ordered Cremona labels.
The conductor lies in the published range. The two singleton proofs are independent. -/
structure CremonaSingletonEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Conductor in the published Cremona table domain. -/
  conductor : { n : ℕ // 0 < n ∧ n ≤ 500000 }
  /-- The supplied integer is the actual algorithmic conductor norm of the rational curve. -/
  conductor_eq : Ideal.absNorm ((curve.baseChange ℚ).algorithmicConductor ℤ) = conductor.val
  /-- Exhaustive singleton roster at the same actual conductor, if supplied. -/
  onlyClass : Option { r : ConductorClassRoster curve // r.size = 1 } := none
  /-- Exhaustive singleton presentation of the subject's rational isogeny class, if supplied. -/
  onlyCurve : Option { m : IsogenyClassModel curve // m.classSize = 1 } := none

/-- A quadratic twist attaining the minimum algorithmic conductor. The fundamental
discriminant and rational isomorphism identify the twist. Producer ordering among
equal-conductor candidates is a separate catalogue convention. -/
structure MinimumQuadraticTwistFacts (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The submitted integral equation of the candidate twist. -/
  equation : WeierstrassCurve ℤ
  /-- The submitted twist discriminant, with one denoting the trivial twist. -/
  discriminant : ℤ
  /-- The discriminant is fundamental. Mathlib includes one for the trivial twist. -/
  fundamental : discriminant.IsFundamentalDiscr
  /-- A rational change of variables from TauCeti's twist to the submitted model. -/
  change : WeierstrassCurve.VariableChange ℚ
  /-- Twisting by trace zero and norm minus the discriminant gives the same square class
  as the discriminant itself. The submitted model is rationally isomorphic to that twist. -/
  twist_eq : change • ((curve.baseChange ℚ).quadraticTwistOf 0 (-(discriminant : ℚ))) =
    equation.baseChange ℚ
  /-- The reported twist is nonsingular over the rationals. -/
  elliptic : (equation.baseChange ℚ).IsElliptic
  /-- The reported equation is globally minimal over the integers. -/
  minimal : WeierstrassCurve.IsGlobalMinimal ℤ (equation.baseChange ℚ)
  /-- No quadratic twist of the original curve has smaller algorithmic conductor norm. -/
  conductor_minimal :
    letI := elliptic
    ∀ (d : ℚ), d ≠ 0 →
      let W := (curve.baseChange ℚ).quadraticTwistOf 0 (-d)
      ∀ (hW : W.IsElliptic),
        letI := hW
        Ideal.absNorm ((equation.baseChange ℚ).algorithmicConductor ℤ) ≤
          Ideal.absNorm (W.algorithmicConductor ℤ)

/-- Proof that the reduced minimum-conductor quadratic twist, including its fundamental
discriminant, is unique. The domain excludes the producer's CM and exceptional-j cases. -/
structure UniqueMinimumQuadraticTwist (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] (minimum : MinimumQuadraticTwistFacts curve) : Type where
  /-- There is no geometric complex multiplication. -/
  nonCM : Nonempty (ℤ ≃+* (curve.baseChange ℚ).GeometricEnd)
  /-- The input is in the ordinary quadratic-twist selection domain. -/
  nonexceptional : (curve.baseChange ℚ).j ≠ 0 ∧ (curve.baseChange ℚ).j ≠ 1728
  /-- The proposed equation is in reduced minimal form. -/
  reduced :
    let := minimum.elliptic
    WeierstrassCurve.IsReducedMinimal (minimum.equation.baseChange ℚ)
  /-- Every reduced minimum has precisely the proposed equation and discriminant. -/
  unique : ∀ other : MinimumQuadraticTwistFacts curve,
    let := other.elliptic
    WeierstrassCurve.IsReducedMinimal (other.equation.baseChange ℚ) →
      other.equation = minimum.equation ∧ other.discriminant = minimum.discriminant

/-- A minimum-conductor witness with optional proof that the reduced minimizer is unique. -/
structure MinimumQuadraticTwistEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The submitted minimum-conductor quadratic twist. -/
  minimum : MinimumQuadraticTwistFacts curve
  /-- Optional stronger evidence resolving selection without any producer tie-breaking. -/
  uniqueMinimum : Option (UniqueMinimumQuadraticTwist curve minimum) := none

/-! ## Torsion over number fields and canonical heights -/

/-- A field presentation and a new torsion point over that field. -/
structure TorsionGrowthFieldFact (curve : WeierstrassCurve ℤ) where
  /-- The defining polynomial over ℚ. -/
  polynomial : Polynomial ℚ
  /-- The polynomial presents a field by adjoining a root. -/
  irreducible : Irreducible polynomial
  /-- A finite-order point over this field outside the image of the rational points. -/
  growth :
    letI : Fact (Irreducible polynomial) := ⟨irreducible⟩
    let K := AdjoinRoot polynomial
    letI : DecidableEq K := Classical.decEq K
    ∃ P : (curve.baseChange K).toAffine.Point, IsOfFinAddOrder P ∧
      ∀ Q : (curve.baseChange ℚ).toAffine.Point,
        WeierstrassCurve.Affine.Point.map (Algebra.ofId ℚ K) Q ≠ P

/-- The full torsion group over a presented growth field.
This describes one field and makes no primitive-growth or exhaustivity claim. -/
structure TorsionGrowthFacts (curve : WeierstrassCurve ℤ)
    extends TorsionGrowthFieldFact curve where
  /-- Nonsingularity after base change to the presented field. -/
  elliptic :
    letI : Fact (Irreducible polynomial) := ⟨irreducible⟩
    (curve.baseChange (AdjoinRoot polynomial)).IsElliptic
  /-- The number of nontrivial invariant factors. -/
  factorCount : ℕ
  /-- The invariant factors in divisibility order. -/
  factor : Fin factorCount → ℕ
  /-- All factors have order at least two. -/
  factors_nontrivial : ∀ i, 2 ≤ factor i
  /-- Earlier invariant factors divide later ones. -/
  factors_divide : ∀ i j, i < j → factor i ∣ factor j
  /-- The product of cyclic groups is additively equivalent to the full torsion subgroup. -/
  equivalence :
    letI : Fact (Irreducible polynomial) := ⟨irreducible⟩
    (∀ i, ZMod (factor i)) ≃+
      AddCommGroup.torsion (curve.baseChange (AdjoinRoot polynomial)).toAffine.Point

/-! ## Input records pending mathematical specifications -/

/-- Input only. The claimed order of the radical of the rational torsion pairing. -/
structure IntrinsicTorsionInput (curve : WeierstrassCurve ℤ) where
  /-- The decoded `intrinsic_torsion` value. -/
  order : ℕ

/-- Input only. The degree and differential scaling of a modular parametrization,
and the producer's status code for optimality. -/
structure ModularParametrizationInput (curve : WeierstrassCurve ℤ) where
  /-- The claimed modular parametrization degree, when present. -/
  degree : Option ℕ := none
  /-- The claimed Manin constant, when present. -/
  maninConstant : Option ℕ := none
  /-- The producer's optimality code, which can express ambiguity among candidates. -/
  optimalityCode : Option ℕ := none

/-- A minimum-degree pointed rational modular parametrization, its positive Manin
scaling, and optional verification of the full period-image criterion for optimality. -/
structure ModularParametrizationFacts (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The matching weight-two cusp form with its actual arithmetic Fourier coefficients. -/
  realization : Modularity.ModularRealization curve
  /-- The model's invariant differential is a Néron differential. -/
  minimal : WeierstrassCurve.IsGlobalMinimal ℤ (curve.baseChange ℚ)
  /-- The level is the norm of the algorithmic conductor ideal. -/
  level_eq : realization.level =
    Ideal.absNorm ((curve.baseChange ℚ).algorithmicConductor ℤ)
  /-- The actual rational-map pullback on modular and elliptic function fields. -/
  pullback : letI : NeZero realization.level := ⟨Nat.ne_of_gt realization.positiveLevel⟩
    Modularity.ModularPullback realization.level curve
  /-- The modular cusp at infinity maps to the identity of the elliptic curve. -/
  pointed : letI : NeZero realization.level := ⟨Nat.ne_of_gt realization.positiveLevel⟩
    pullback.IsPointed
  /-- The positive degree of the function field extension. -/
  degree : ℕ+
  /-- The supplied degree equals the actual function field extension degree. -/
  degree_eq : letI : NeZero realization.level := ⟨Nat.ne_of_gt realization.positiveLevel⟩
    pullback.degree = degree.val
  /-- The degree is minimum among all finite rational parametrizations of this target. -/
  minimum : letI : NeZero realization.level := ⟨Nat.ne_of_gt realization.positiveLevel⟩
    ∀ other : Modularity.ModularPullback realization.level curve,
      0 < other.degree → degree.val ≤ other.degree
  /-- The positive factor on the Néron differential for the oriented map. -/
  maninConstant : ℕ+
  /-- The actual pullback of the Néron differential is the stated multiple of the newform. -/
  differential : letI : NeZero realization.level := ⟨Nat.ne_of_gt realization.positiveLevel⟩
    pullback.PullsBackDifferential realization.form maninConstant
  /-- All periods on the source land in the target Néron period lattice. -/
  periodImage_le :
    Modularity.gammaZeroDifferentialPeriods realization.form maninConstant ≤
      ((curve.baseChange ℚ).map (Rat.castHom ℂ)).periodLattice.toAddSubgroup
  /-- Optional equality or properness of the integral period image in the target lattice. -/
  optimal : Option { b : Bool //
    Modularity.gammaZeroDifferentialPeriods realization.form maninConstant =
      ((curve.baseChange ℚ).map (Rat.castHom ℂ)).periodLattice.toAddSubgroup ↔ b = true } := none

/-- The supplied geometric evidence and the exact report matches emitted from it.
An omitted or ambiguous raw field has no matching entry. -/
structure CertifiedModularParametrization (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The independently proved minimum parametrization and differential evidence. -/
  evidence : ModularParametrizationFacts curve
  /-- A submitted modular degree and its equality to the true minimum degree. -/
  degree : Option { n : ℕ // evidence.degree.val = n } := none
  /-- A submitted Manin constant and its equality to the proved differential scaling. -/
  maninConstant : Option { n : ℕ // evidence.maninConstant.val = n } := none
  /-- A submitted binary optimality code with the corresponding full period-image proof. -/
  optimality : Option { n : ℕ //
    ∃ status, evidence.optimal = some status ∧
      Modularity.optimalityStatusCode status.val = n } := none

/-- Input only. The reported Faltings heights and class-relative data. -/
structure FaltingsInput (curve : WeierstrassCurve ℤ) where
  /-- The reported Faltings height in the producer's normalization. -/
  height : Option ℚ := none
  /-- The reported stable Faltings height. -/
  stableHeight : Option ℚ := none
  /-- The proposed Néron lattice index relative to the least-height curve in the class. -/
  ratio : Option ℕ := none
  /-- The producer's position in the Faltings-height ordering of the class. -/
  orderingIndex : Option ℕ := none

/-- A rational center and nonnegative absolute error with a proof for a specified real value. -/
structure PeriodGeometryEnclosure (value : ℝ) where
  /-- Exact rational center of the enclosure. -/
  reported : ℚ
  /-- Exact rational absolute error radius. -/
  error : { r : ℚ // 0 ≤ r }
  /-- The target value lies in the claimed interval. -/
  within_error : |value - (reported : ℝ)| ≤ (error.val : ℝ)

/-- The exact catalogue ratio for the input curve, obtained from an attained maximum
of the Néron areas of a proved complete rational isogeny class. -/
structure FaltingsRatioFact (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- The input equation uses a Néron differential. -/
  inputMinimal : WeierstrassCurve.IsGlobalMinimal ℤ (curve.baseChange ℚ)
  /-- Complete, pairwise distinct rational isogeny class with attained minimum degrees. -/
  model : IsogenyClassModel curve
  /-- Each representative uses a globally minimal equation, hence a Néron differential. -/
  minimal : ∀ i, haveI := model.elliptic i
    WeierstrassCurve.IsGlobalMinimal ℤ (model.representatives i)
  /-- The class representative attaining the largest area. -/
  maximizingIndex : Fin model.classSize
  /-- The chosen representative has area at least that of every class member. -/
  isMaximum : ∀ i,
    haveI := model.elliptic i
    haveI := model.elliptic maximizingIndex
    complexPeriodArea (model.representatives i) ≤
      complexPeriodArea (model.representatives maximizingIndex)
  /-- The reported positive integer ratio. -/
  ratio : { n : ℕ // 0 < n }
  /-- The greatest area is exactly the input area multiplied by the reported ratio. -/
  area_eq : haveI := model.elliptic maximizingIndex
    complexPeriodArea (model.representatives maximizingIndex) =
      (ratio.val : ℝ) * complexPeriodArea (curve.baseChange ℚ)

/-- Optional independently proved area and height enclosures and exact class ratio,
all on the same globally minimal input equation. -/
structure PeriodGeometryFacts (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] where
  /-- Global minimality of the supplied integral equation. -/
  minimal : WeierstrassCurve.IsGlobalMinimal ℤ (curve.baseChange ℚ)
  /-- Enclosure for the full complex period area. -/
  area : Option (PeriodGeometryEnclosure (complexPeriodArea (curve.baseChange ℚ))) := none
  /-- Enclosure for the catalogue's Faltings height. -/
  height : Option (PeriodGeometryEnclosure (catalogueFaltingsHeight (curve.baseChange ℚ))) := none
  /-- Enclosure for the catalogue's stable Faltings height. -/
  stableHeight : Option
    (PeriodGeometryEnclosure (catalogueStableFaltingsHeight (curve.baseChange ℚ))) := none
  /-- Exact class-relative ratio when a complete class and attained maximum are proved. -/
  ratio : Option (FaltingsRatioFact curve) := none


/-! ## Algebraic certificate fields -/

end VerifiedLmfdb
