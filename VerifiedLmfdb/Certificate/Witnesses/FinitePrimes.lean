/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Upstream.AdelicImages
public import VerifiedLmfdb.Certificate.Witnesses.Invariants
public import VerifiedLmfdb.Certificate.AdelicImageSpecs
public import VerifiedLmfdb.Certificate.ImageCatalogue
public import VerifiedLmfdb.Certificate.LocalReductionSpecs
public import VerifiedLmfdb.Certificate.ResidualImageLabels
public import VerifiedLmfdb.Certificate.SerreInvariantSpecs
public import VerifiedLmfdb.Numerics.EllipticCurve.LmfdbTraceHash
public import VerifiedLmfdb.Upstream.Tate.ArithmeticSpecs
public import VerifiedLmfdb.Upstream.Tate.KodairaSpecs
public import VerifiedLmfdb.Certificate.Tate.PotentialGoodReductionSpec
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Basic

/-! # Local reduction, arithmetic coefficients, and Galois images

* `LocalTamagawaFact` identifies the intrinsic Tamagawa number at a specified rational prime.
  `LocalKodairaFact` gives the exact `Iₙ` index or excludes the entire `Iₙ` family.
  `LocalKodairaSymbolFact` identifies the full Tate-algorithm symbol.
  `LocalRootNumberFact` identifies the arithmetic sign of a valid transcript.
* `MinimalModelArithmeticFacts` starts with checked global minimality and collects
  discriminant, bad-prime, semistability, and local reduction data on that model.
* `ArithmeticFacts` collects optional minimal-model facts, intrinsic Tamagawa factors,
  finite transcript validity, potential good reduction, and prime-indexed and consecutive
  L-function coefficients. Its modular facts require an explicit arithmetic realization.
* `TraceHashCoefficients` proves the full prime coefficient vector, and `TraceHashFact`
  identifies its published weighted fingerprint.
* `FiniteGaloisImageFact` and `PadicGaloisImageFact` give exact images in supplied bases.
* `ModPrimeImageFact` identifies the exact residual image up to conjugacy. A checked
  `ModPrimeImageListFact` can also carry exhaustive non-CM `ModPrimeImageCoverage`.
* `NonmaxPrimeSupportFact` proves complete non-CM exceptional support for the integral
  Tate-module images and determines the radical as the product of those primes.
* `AdelicImageFact` identifies the simultaneous integral Tate-module image and supports
  checked level, index, and coarse modular-curve genus. `AdelicImageCertificate` also records
  a verified partial label when the producer leaves the class suffix unspecified.
* `AdelicGaloisImageClaim`, `PrimeGaloisImageClaim`, `SerreInvariantClaim` and
  `GaloisImageClaims` hold producer data whose interpretation needs further comparison theorems.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve

/-- Exact arithmetic coefficients for all prime indices of the published trace hash. -/
structure TraceHashCoefficients (curve : WeierstrassCurve ℤ) where
  /-- Coefficients in the fixed ascending prime order of the source. -/
  coefficients : List ℤ
  /-- The full vector is exactly the prescribed sequence of actual curve coefficients. -/
  correct : coefficients = lmfdbTraceHashPrimes.map (fun p => (curve.baseChange ℚ).LFunction p)

open scoped Matrix

/-- A finite image of the absolute Galois group on the full geometric torsion of a
nonsingular rational curve. The choice of torsion basis specifies the conjugate in which the
matrix generators are given. -/
structure FiniteGaloisImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The torsion modulus. -/
  modulus : ℕ+
  /-- Invertible matrices generating the image in the supplied basis. -/
  generators : List (Matrix.GeneralLinearGroup (Fin 2) (ZMod (modulus : ℕ)))
  /-- In an ordered basis over the residue ring, membership is equivalent to acting
  on the full geometric torsion as a rational Galois automorphism. -/
  correct : ∃ basis : Module.Basis (Fin 2) (ZMod (modulus : ℕ))
      (AddSubgroup.torsionBy ((curve.baseChange ℚ).baseChange (AlgebraicClosure ℚ)).toAffine.Point
        ((modulus : ℕ) : ℤ)),
    ∀ g, g ∈ Subgroup.closure {g | g ∈ generators} ↔
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ P,
        basis.equivFun
            (Multiplicative.toAdd
              ((curve.baseChange ℚ).torsionGaloisAction ((modulus : ℕ) : ℤ) σ) P) =
          (g : Matrix (Fin 2) (Fin 2) (ZMod (modulus : ℕ))) *ᵥ basis.equivFun P

/-- An exact residual Galois image identified with a supported Sutherland conjugacy class. -/
structure ModPrimeImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The full geometric torsion image in an ordered basis. -/
  finiteImage : FiniteGaloisImageFact curve
  /-- The torsion modulus is a rational prime. -/
  prime : Nat.Prime (finiteImage.modulus : ℕ)
  /-- The Sutherland label of the image. -/
  label : String
  /-- The generated image is a conjugate of the reference subgroup for the label. -/
  conjugate : ∃ rows,
    residualImageLabelGenerators label = some ((finiteImage.modulus : ℕ), rows) ∧
      ∃ c : Matrix.GeneralLinearGroup (Fin 2) (ZMod (finiteImage.modulus : ℕ)),
        Subgroup.closure {g | g ∈ finiteImage.generators} =
          (residualImageReferenceGroup (finiteImage.modulus : ℕ) rows).map
            (MulAut.conj c).toMonoidHom

/-- Exhaustiveness of a residual image list under the non-CM reporting convention. -/
structure ModPrimeImageCoverage (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)]
    (images : List (ModPrimeImageFact curve)) : Prop where
  /-- The curve has no geometric complex multiplication. -/
  nonCM : ¬ (curve.baseChange ℚ).HasGeometricCM
  /-- The primes appearing in the list are precisely the primes with proper residual image. -/
  complete : ∀ p : Nat.Primes, ∃ image : FiniteGaloisImageFact curve,
    (image.modulus : ℕ) = (p : ℕ) ∧
      ((∃ entry ∈ images, (entry.finiteImage.modulus : ℕ) = (p : ℕ)) ↔
        Subgroup.closure {g | g ∈ image.generators} ≠ ⊤)

/-- The exact image on the full Tate module over the algebraic closure of the rationals.
The subgroup carries the entire prime-adic conclusion. -/
structure PadicGaloisImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] (prime : Nat.Primes) where
  /-- The ordered integral basis of the Tate module. -/
  basis :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    Module.Basis (Fin 2) ℤ_[(prime : ℕ)]
      (TauCeti.TateModule (prime : ℕ)
        ((curve.baseChange ℚ).baseChange (AlgebraicClosure ℚ)).toAffine.Point)
  /-- The exact image subgroup in the given basis. -/
  image :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[(prime : ℕ)])
  /-- Membership is equivalent to acting on the Tate module as a rational Galois
  automorphism in the supplied basis. -/
  correct :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    ∀ g, g ∈ image ↔ ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ t,
      basis.equivFun ((curve.baseChange ℚ).tateModuleGaloisRepresentation (prime : ℕ) σ t) =
        (g : Matrix (Fin 2) (Fin 2) ℤ_[(prime : ℕ)]) *ᵥ basis.equivFun t

/-- A native prime-adic label identified with the exact integral Tate-module image. -/
structure PadicImageLabelFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The prime of the representation. -/
  prime : Nat.Primes
  /-- The exact prime-adic image, including the ordered Tate basis. -/
  exactImage : PadicGaloisImageFact curve prime
  /-- The Rouse–Sutherland–Zureick-Brown label. -/
  label : String
  /-- The entire local image is conjugate to the full inverse image of the reference subgroup. -/
  correct :
    letI : Fact prime.val.Prime := ⟨prime.property⟩
    ∃ depth rows, padicImageReference label = some (prime.val, depth, rows) ∧
      ∃ c : Matrix.GeneralLinearGroup (Fin 2) (AdelicLocalRing prime),
        exactImage.image = ((residualImageReferenceGroup (prime.val ^ depth) rows).comap
          (localImageReduction prime depth)).map (MulAut.conj c).toMonoidHom

/-- A genus certificate on the actual coarse modular curve associated to an adelic image. -/
structure AdelicGenusFact (H : Subgroup AdelicGL) where
  /-- A modulus defining the open subgroup. This modulus need not be minimal. -/
  modulus : ℕ+
  /-- The subgroup is the full inverse image of its reduction at this modulus. -/
  kernel : (adelicReduction modulus).ker ≤ H
  /-- The integral pullback has finite index in the determinant-one group. -/
  finiteIndex : (adelicCongruenceSubgroup H).FiniteIndex
  /-- The compactified effective quotient has finite CW type. -/
  finiteCW : TauCeti.FiniteCWType (adelicProjectiveSubgroup H).CompactifiedQuotient
  /-- The genus of this compactified quotient. -/
  genus : ℕ
  /-- The quotient's Euler characteristic gives the genus without truncation. -/
  correct :
    letI := finiteCW
    TauCeti.eulerChar (adelicProjectiveSubgroup H).CompactifiedQuotient = 2 - 2 * (genus : ℤ)

/-- The exact simultaneous integral Tate-module image and its optional invariants. -/
structure AdelicImageFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The image inside the product of the integral local matrix groups. -/
  image : Subgroup AdelicGL
  /-- One family of ordered Tate bases. A single Galois automorphism acts on every component
  of each image element, so this condition preserves entanglement between primes. -/
  correct :
    ∃ basis : (p : Nat.Primes) →
        Module.Basis (Fin 2) (AdelicLocalRing p)
          (TauCeti.TateModule p.val
            (((curve.baseChange ℚ).baseChange (AlgebraicClosure ℚ)).toAffine.Point)),
      ∀ g : AdelicGL, g ∈ image ↔
        ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ (p : Nat.Primes) t,
          letI : Fact p.val.Prime := ⟨p.property⟩
          (basis p).equivFun ((curve.baseChange ℚ).tateModuleGaloisRepresentation p.val σ t) =
            (g p : Matrix (Fin 2) (Fin 2) (AdelicLocalRing p)) *ᵥ (basis p).equivFun t
  /-- The least positive modulus whose full adelic reduction kernel lies in the image. -/
  level : Option { N : ℕ+ // IsLeast { M | (adelicReduction M).ker ≤ image } N } := none
  /-- The finite index of this subgroup in the full integral adelic matrix group. -/
  index : Option { i : ℕ+ // image.index = (i : ℕ) } := none
  /-- The genus of the actual compactified effective modular quotient for this image. -/
  genus : Option (AdelicGenusFact image) := none

/-- An exact finite image identified by a native modular-curve label or its proved prefix. -/
structure ModulusImageLabelFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] where
  /-- The exact Galois action on the full geometric torsion of the label's level. -/
  exactImage : FiniteGaloisImageFact curve
  /-- The reported modular-curve label, possibly with an unspecified class suffix. -/
  label : String
  /-- A defined label identifies the finite subgroup up to conjugacy. An incomplete label
  identifies the level, full index and coarse genus of its adelic inverse image. -/
  correct :
    let group := Subgroup.closure {g | g ∈ exactImage.generators}
    let reduction := adelicReduction exactImage.modulus
    let lift := group.comap reduction
    (∃ rows, finiteImageReference label = some ((exactImage.modulus : ℕ), rows) ∧
      ∃ c, group = (residualImageReferenceGroup (exactImage.modulus : ℕ) rows).map
        (MulAut.conj c).toMonoidHom) ∨
    ∃ (index : ℕ+) (genus : AdelicGenusFact lift),
      IsLeast {N | (adelicReduction N).ker ≤ lift} exactImage.modulus ∧
      group.index = (index : ℕ) ∧
      formatPartialAdelicImage (exactImage.modulus : ℕ) (index : ℕ) genus.genus = label

/-- Claimed adelic row, whose database prime sentinel is zero. The generator modulus is
explicit even when the producer's adelic level has yet to be justified. -/
structure AdelicGaloisImageClaim (curve : WeierstrassCurve ℤ) where
  /-- The producer's adelic image label, if supplied. -/
  adelicImage : Option String := none
  /-- The producer's matrices over the stated positive modulus. -/
  adelicGenerators : Option ((m : ℕ+) × List (Matrix.GeneralLinearGroup (Fin 2) (ZMod (m : ℕ))))
    := none

/-- Claimed labels of a local Galois image row at an actual rational prime. -/
structure PrimeGaloisImageClaim (curve : WeierstrassCurve ℤ) where
  /-- The local prime as a checked prime number. -/
  prime : Nat.Primes
  /-- The producer's mod-prime image label, when present. -/
  modPrimeImage : Option String := none
  /-- The producer's prime-adic image label, when present. -/
  padicImage : Option String := none

/-- A producer's claimed Serre weight and conductor for an exceptional residual prime. -/
structure SerreInvariantClaim (curve : WeierstrassCurve ℤ) where
  /-- The characteristic of the residual representation. -/
  prime : Nat.Primes
  /-- The supplied Serre weight. -/
  weight : ℕ+
  /-- The supplied Serre conductor. -/
  conductor : ℕ+

/-- The producer's image metadata. The labels, genus, adelic level and adelic index need
database and modular-curve comparison theorems. Exceptional primes and Serre invariants
also need their producer conventions and intrinsic comparisons. -/
structure GaloisImageClaims (curve : WeierstrassCurve ℤ) where
  /-- The adelic row (the producer's prime-zero row), when supplied. -/
  adelic : Option (AdelicGaloisImageClaim curve) := none
  /-- The producer's local rows, each indexed by an actual prime. -/
  localRows : List (PrimeGaloisImageClaim curve) := []
  /-- The claimed adelic image level. -/
  adelicLevel : Option ℕ+ := none
  /-- The claimed adelic image index. -/
  adelicIndex : Option ℕ+ := none
  /-- The claimed genus of the associated modular curve. -/
  adelicGenus : Option ℕ := none
  /-- The producer's curve-level mod-prime image labels. -/
  modPrimeImages : Option (List String) := none
  /-- The producer's curve-level prime-adic image labels. -/
  padicImages : Option (List String) := none
  /-- The producer's curve-level composite-modulus image labels. -/
  modmImages : Option (List String) := none
  /-- The producer's exceptional primes under its convention for the curve. -/
  nonmaxPrimes : Option (List Nat.Primes) := none
  /-- The claimed product of the distinct exceptional primes. -/
  nonmaxRadical : Option ℕ+ := none
  /-- The producer's list of exceptional-prime Serre triples. -/
  serreInvariants : Option (List (SerreInvariantClaim curve)) := none

/-- Complete non-CM exceptional support for the local integral Tate-module images. -/
structure NonmaxPrimeSupportFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The geometric endomorphism ring consists of the integer multiplications. -/
  nonCM : ¬ (curve.baseChange ℚ).HasGeometricCM
  /-- The complete finite set of exceptional primes. -/
  primes : Finset Nat.Primes
  /-- At each rational prime, the actual integral Tate-module image in a supplied basis
  is proper precisely when the prime belongs to the finite set. -/
  complete :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    ∀ p : Nat.Primes, ∃ image : PadicGaloisImageFact curve p, p ∈ primes ↔ image.image ≠ ⊤

end VerifiedLmfdb
