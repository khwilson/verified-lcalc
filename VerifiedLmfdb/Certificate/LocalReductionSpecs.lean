/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.InputData
public import VerifiedLmfdb.EllipticCurve.Modularity.ArithmeticRealizationData
public import VerifiedLmfdb.EllipticCurve.Tate.RationalLocalRing
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.RingTheory.Localization.AtPrime
public import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! # Mathematical specifications for local row claims -/

@[expose] public section

namespace VerifiedLmfdb
open EllipticCurve NumberField WeierstrassCurve

/-- Optional local claims on a minimal equation. The signed reduction code is
the trace of the singular reduction (zero for additive and ±1 for the two
multiplicative types). -/
def LocalReductionClaim.Spec (row : LocalReductionClaim) (e : WeierstrassCurve ℤ)
    [(e.baseChange ℚ).IsElliptic] : Prop :=
  ∃ hp : row.prime.Prime,
    letI : Fact row.prime.Prime := ⟨hp⟩
    let R := RationalLocalRing row.prime
    letI : IsDiscreteValuationRing R :=
      IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime
        (rationalPlace row.prime)
    IsMinimal R (e.baseChange ℚ) ∧
    (∀ n, row.discriminantValuation = some n → e.Δ.natAbs.factorization row.prime = n) ∧
    (∀ n, row.jDenominatorValuation = some n →
      (e.baseChange ℚ).j.den.factorization row.prime = n) ∧
    (∀ k, row.reductionType = some k →
      ((e.baseChange ℚ).HasAdditiveReduction R ∧ k = 0 ∨
        (e.baseChange ℚ).HasMultiplicativeReduction R ∧
          (k = 1 ∧ (e.baseChange ℚ).HasSplitMultiplicativeReduction R ∨
           k = -1 ∧ ¬ (e.baseChange ℚ).HasSplitMultiplicativeReduction R)) ∧
      (e.baseChange (ZMod row.prime)).frobeniusTrace = k)

/-- Local minimality at a supplied prime, including rows with only the prime asserted. -/
def LocalPrimeSpec (curve : WeierstrassCurve ℤ) (p : ℕ) (_ : Unit) : Prop :=
  ∀ [Fact p.Prime], IsMinimal (RationalLocalRing p) (curve.baseChange ℚ)

/-- Explains the reported signed reduction type at a rational prime. -/
def ReductionTypeSpec (curve : WeierstrassCurve ℤ) (p : ℕ) (code : ℤ) : Prop :=
  ∀ [Fact p.Prime] [IsDiscreteValuationRing (RationalLocalRing p)],
    let R := RationalLocalRing p
    ((curve.baseChange ℚ).HasAdditiveReduction R ∧ code = 0 ∨
        (curve.baseChange ℚ).HasMultiplicativeReduction R ∧
          (code = 1 ∧ (curve.baseChange ℚ).HasSplitMultiplicativeReduction R ∨
           code = -1 ∧ ¬ (curve.baseChange ℚ).HasSplitMultiplicativeReduction R)) ∧
      (curve.baseChange (ZMod p)).frobeniusTrace = code

/-- The claimed prime exponent of the level in each explicit arithmetic realization. -/
def ConductorValuationSpec (curve : WeierstrassCurve ℤ) (p n : ℕ) : Prop :=
  ∀ M : Modularity.ArithmeticModularRealization curve, M.level.factorization p = n

/-- A claimed discriminant valuation on the locally minimal model at this prime. -/
def DiscriminantValuationSpec (curve : WeierstrassCurve ℤ) (p n : ℕ) : Prop :=
  LocalPrimeSpec curve p () ∧ curve.Δ.natAbs.factorization p = n

end VerifiedLmfdb
