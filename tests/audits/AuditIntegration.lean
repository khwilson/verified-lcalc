/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.Modularity.Prefix
import VerifiedLmfdb.Verification.CentralEvaluator
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-! # Arithmetic and analytic integration axioms -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

-- These implications accept mathematical witnesses as arguments. They must
-- not depend on ellipticModularity, sorryAx, or native reduction axioms.

/-- info: 'WeierstrassCurve.localPolynomial_eq_of_not_hasGoodReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeierstrassCurve.localPolynomial_eq_of_not_hasGoodReduction

/-- info: 'WeierstrassCurve.isMultiplicative_LFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeierstrassCurve.isMultiplicative_LFunction

/-- info: 'VerifiedLmfdb.EllipticCurve.localEulerFactor_apply_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.localEulerFactor_apply_pow_eq

/-- info: 'VerifiedLmfdb.EllipticCurve.curveCoefficient_abs_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.curveCoefficient_abs_le_cube

/-- info: 'VerifiedLmfdb.Numerics.hasSum_integral_exponential_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.hasSum_integral_exponential_series

/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.imaginaryFunction_hasSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.imaginaryFunction_hasSum

/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.central_exponential_hasSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.central_exponential_hasSum

/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.evaluateCentral_contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.evaluateCentral_contains

/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.analyticOrder_zero_of_centralPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.analyticOrder_zero_of_centralPayload

/-- info: 'VerifiedLmfdb.EulerProduct.apply_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EulerProduct.apply_prime_pow

/-- info: 'Rat.HeightOneSpectrum.absNorm_asIdeal_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rat.HeightOneSpectrum.absNorm_asIdeal_injective

/-- info: 'Rat.HeightOneSpectrum.absNorm_asIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rat.HeightOneSpectrum.absNorm_asIdeal

/-- info: 'Rat.HeightOneSpectrum.prime_natGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rat.HeightOneSpectrum.prime_natGenerator

/-- info: 'VerifiedLmfdb.EllipticCurve.LFunction_apply_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.LFunction_apply_prime_pow

/-- info: 'VerifiedLmfdb.EllipticCurve.LFunction_abs_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.LFunction_abs_le_cube

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.prefix_of_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.prefix_of_supported
