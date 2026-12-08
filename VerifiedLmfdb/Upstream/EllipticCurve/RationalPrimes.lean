/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

/-! # Norms and rational prime places of the integer ring -/

@[expose] public section
namespace VerifiedLmfdb.RationalPrimes
open NumberField IsDedekindDomain

/-- Transport a rational-number-field prime ideal to an actual integer prime
ideal, using mathlib's ring-of-integers equivalence. -/
noncomputable def integerPlace (v : HeightOneSpectrum (𝓞 ℚ)) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.equivOfRingEquiv Rat.ringOfIntegersEquiv v

theorem integerPlace_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    (integerPlace v).asIdeal = v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
  change v.asIdeal.comap Rat.ringOfIntegersEquiv.symm.toRingHom = _
  exact Ideal.comap_symm Rat.ringOfIntegersEquiv

/-- The ideal norm is unchanged by transporting from O_Q to Z. -/
theorem norm_integerPlace (v : HeightOneSpectrum (𝓞 ℚ)) :
    (integerPlace v).asIdeal.absNorm = v.asIdeal.absNorm := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv v.asIdeal (integerPlace v).asIdeal
    Rat.ringOfIntegersEquiv (integerPlace_asIdeal v)).symm.toEquiv

end VerifiedLmfdb.RationalPrimes
