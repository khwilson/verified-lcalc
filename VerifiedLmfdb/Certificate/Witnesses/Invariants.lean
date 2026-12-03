/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.InvariantSpecs
public import VerifiedLmfdb.Certificate.Witnesses.InputData
public import VerifiedLmfdb.EllipticCurve.Modularity.ArithmeticRealizationData
public import TauCeti.AlgebraicGeometry.EllipticCurve.AbcQuality
public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor

/-! # Global invariants of an elliptic curve

* `DiscriminantWitness` packages an equation with its exact discriminant.
  `EllipticProofs` provides optional proofs of discriminant, b-invariants and c-invariants for
  an indexed equation over a commutative ring.
* `RationalInvariantFacts` records discriminant sign, rational j-invariant and its
  integrality, and abc quality. `AbcQualityFacts` supplies a factorization and quality
  enclosure for j distinct from 0 and 1728.
* `ModifiedSzpiroRatioFacts` bounds the error in the reported modified Szpiro ratio of a
  globally minimal equation, using the norm of TauCeti's algorithmic conductor.
* `ModularArithmeticFacts` records conductor, root number, and conductor exponents at supplied
  primes, conditional on an explicit arithmetic modular realization.
  `Certification.ArithmeticCompatibility` pairs one realization with its conductor and
  root number equalities.
-/

@[expose] public section

/-! ## Weierstrass invariants and abc quality -/

namespace VerifiedLmfdb

open EllipticCurve

/-- A discriminant value together with the equation and its exact proof. -/
structure DiscriminantWitness (R : Type*) [CommRing R] where
  /-- The equation whose discriminant is certified. -/
  curve : WeierstrassCurve R
  /-- The value of the discriminant. -/
  discriminant : R
  /-- The discriminant of the supplied equation equals the supplied value. -/
  discriminant_eq : curve.Δ = discriminant

/-- Optional proved facts about one fixed Weierstrass equation. -/
structure EllipticProofs {R : Type*} [CommRing R] (curve : WeierstrassCurve R) where
  /-- A discriminant value with a proof about the indexed equation. -/
  discriminant : Option { d : R // curve.Δ = d } := none
  /-- The ordered tuple of b₂, b₄, b₆ and b₈ with a proof about the equation. -/
  bInvariants : Option { b : R × R × R × R //
    (curve.b₂, curve.b₄, curve.b₆, curve.b₈) = b } := none
  /-- The ordered pair of c₄ and c₆ with a proof about the equation. -/
  cInvariants : Option { c : R × R // (curve.c₄, curve.c₆) = c } := none

/-! ## Conductor and root number -/

/-- Arithmetic evidence fixing the numerator model and denominator for the modified Szpiro
ratio. The conductor identification uses TauCeti's algorithmic conductor ideal. -/
structure ModifiedSzpiroRatioEvidence (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The supplied equation is globally minimal over the integers. -/
  minimal : WeierstrassCurve.IsGlobalMinimal ℤ (curve.baseChange ℚ)
  /-- The natural-number conductor used in the denominator. -/
  conductor : ℕ
  /-- Identification of the conductor with the norm of TauCeti's conductor ideal. -/
  conductor_eq : Ideal.absNorm ((curve.baseChange ℚ).algorithmicConductor ℤ) = conductor


end VerifiedLmfdb

namespace VerifiedLmfdb.Certification

open VerifiedLmfdb.Modularity

/-- Proof-carrying conductor/sign compatibility for a modular realization. -/
structure ArithmeticCompatibility (e : WeierstrassCurve ℤ) (N : Nat) (w : Int) where
  /-- Modular realization whose arithmetic data is being matched. -/
  realization : ModularRealization e
  /-- The realization has the supplied conductor. -/
  conductor_eq : realization.level = N
  /-- The realization has the supplied root number. -/
  rootNumber_eq : realization.rootNumber = w

end VerifiedLmfdb.Certification
