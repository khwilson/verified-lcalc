/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.BoxSound
import VerifiedLmfdb.Verification.Support.Evidence
import VerifiedLmfdb.Verification.Support.ArtifactContracts
import VerifiedLmfdb.Verification.Support.SerreRecipe
import VerifiedLmfdb.Verification.Support.Enclosures
import VerifiedLmfdb.Numerics.EllipticCurve.Bounds
import VerifiedLmfdb.Numerics.MellinSplit
import VerifiedLmfdbTests.Arithmetic.CentralExamples
import VerifiedLmfdbTests.Fixtures.Curve11Central
import VerifiedLmfdbTests.Fixtures.NumericalQuartic
import VerifiedLmfdbTests.Arithmetic.Monomial
import VerifiedLmfdbTests.Arithmetic.Numerics
import VerifiedLmfdbTests.Arithmetic.Lmfdb
import VerifiedLmfdbTests.Fixtures.Cubic
import VerifiedLmfdbTests.Fixtures.Curve11Arithmetic

/-! # Core bounds, numerical verification, and certificate axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLmfdb.Box.valid_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.valid_correct
/-- info: 'VerifiedLmfdb.Box.isZero_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.isZero_correct
/-- info: 'VerifiedLmfdb.Box.excludesZero_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.excludesZero_correct
/-- info: 'VerifiedLmfdb.scan_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.scan_correct
/-- info: 'VerifiedLmfdb.certify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.certify_correct
/-- info: 'VerifiedLmfdb.Box.isZero_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.isZero_sound
/-- info: 'VerifiedLmfdb.Box.excludesZero_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.excludesZero_sound
/-- info: 'VerifiedLmfdb.Witness.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Witness.sound
/-- info: 'VerifiedLmfdb.scan_analyticOrderAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.scan_analyticOrderAt
/-- info: 'VerifiedLmfdb.computeRank_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.computeRank_correct
/-- info: 'VerifiedLmfdb.Examples.cubic_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Examples.cubic_rank
/-- info: 'VerifiedLmfdb.Examples.cubicResult_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Examples.cubicResult_correct


/-- info: 'VerifiedLmfdb.Regression.checkCase_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Regression.checkCase_correct
/-- info: 'VerifiedLmfdb.Regression.pendingBackend_correct' does not depend on any axioms -/
#guard_msgs in
#print axioms VerifiedLmfdb.Regression.pendingBackend_correct
/-- info: 'VerifiedLmfdb.Lmfdb.has_100_cases' does not depend on any axioms -/
#guard_msgs in
#print axioms VerifiedLmfdb.Lmfdb.has_100_cases
/-- info: 'VerifiedLmfdb.Lmfdb.distinct_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Lmfdb.distinct_labels
/-- info: 'VerifiedLmfdb.Lmfdb.ranks_covered' does not depend on any axioms -/
#guard_msgs in
#print axioms VerifiedLmfdb.Lmfdb.ranks_covered

/-- info: 'VerifiedLmfdb.Artifacts.Subject.center_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.Subject.center_correct
/-- info: 'VerifiedLmfdb.Artifacts.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.check_correct
/-- info: 'VerifiedLmfdb.Artifacts.check_request_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.check_request_eq
/-- info: 'VerifiedLmfdb.Artifacts.validate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.validate_correct
/-- info: 'VerifiedLmfdb.Artifacts.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.check_sound
/-- info: 'VerifiedLmfdb.Artifacts.check_monomial_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.check_monomial_sound
/-- info: 'VerifiedLmfdb.Artifacts.ellipticCurve_not_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Artifacts.ellipticCurve_not_denotes
/-- info: 'VerifiedLmfdb.Examples.cubicArtifact_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Examples.cubicArtifact_rank
/-- info: 'VerifiedLmfdb.Examples.firstCurve_no_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Examples.firstCurve_no_evidence
/-- info: 'VerifiedLmfdbTests.Fixtures.Cubic.certified_analytic_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Cubic.certified_analytic_order


/-- info: 'VerifiedLmfdb.EllipticCurve.computePointCount_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.computePointCount_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.computeFrobeniusTrace_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.computeFrobeniusTrace_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.isPrime_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.isPrime_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.goodReduction_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.goodReduction_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.analysePrime_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.analysePrime_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.analysePrime_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.analysePrime_sound
/-- info: 'VerifiedLmfdb.EllipticCurve.localCoefficient_recurrence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.localCoefficient_recurrence
/--
info: 'VerifiedLmfdb.EllipticCurve.localCoefficient_eq_coeff_invOfUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.localCoefficient_eq_coeff_invOfUnit
/--
info: 'VerifiedLmfdbTests.Fixtures.Curve11Arithmetic.point_count_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Curve11Arithmetic.point_count_two
/-- info: 'VerifiedLmfdbTests.Fixtures.Curve11Arithmetic.trace_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Curve11Arithmetic.trace_two
/--
info: 'VerifiedLmfdbTests.Fixtures.Curve11Arithmetic.euler_factor_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Curve11Arithmetic.euler_factor_two
/-- info: 'VerifiedLmfdb.Numerics.rational_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.rational_bound
/-- info: 'VerifiedLmfdb.Numerics.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.square_bound

/-- info: 'Inclusion.IntervalDyadicReal.expBounds_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inclusion.IntervalDyadicReal.expBounds_bounds
/-- info: 'Inclusion.IntervalDyadicReal.exp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inclusion.IntervalDyadicReal.exp_mem
/-- info: 'VerifiedLmfdb.Numerics.exp_one_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.exp_one_enclosure
/-- info: 'VerifiedLmfdb.Numerics.exp_neg_one_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.exp_neg_one_enclosure
/-- info: 'VerifiedLmfdb.Numerics.exp_negative_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.exp_negative_interval

/-- info: 'VerifiedLmfdb.PrecisionPolicy.cutoff_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.PrecisionPolicy.cutoff_correct
/-- info: 'VerifiedLmfdb.globalPrecision_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.globalPrecision_correct
/-- info: 'VerifiedLmfdb.Box.withinCutoff_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.withinCutoff_correct
/-- info: 'VerifiedLmfdb.Box.withinCutoff_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Box.withinCutoff_sound
/-- info: 'VerifiedLmfdb.NumericalRanks.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.NumericalRanks.check_correct
/-- info: 'VerifiedLmfdb.NumericalRanks.check_request_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.NumericalRanks.check_request_eq
/-- info: 'VerifiedLmfdb.NumericalRanks.validate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.NumericalRanks.validate_correct
/-- info: 'VerifiedLmfdb.NumericalRanks.enclosures_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.NumericalRanks.enclosures_small
/-- info: 'VerifiedLmfdb.NumericalRanks.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.NumericalRanks.check_sound
/-- info: 'VerifiedLmfdb.NumericalRanks.check_conditional_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.NumericalRanks.check_conditional_lowerBound
/-- info: 'VerifiedLmfdbTests.Fixtures.NumericalQuartic.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.NumericalQuartic.checked
/--
info: 'VerifiedLmfdbTests.Fixtures.NumericalQuartic.certified_small_derivatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.NumericalQuartic.certified_small_derivatives
/--
info: 'VerifiedLmfdbTests.Fixtures.NumericalQuartic.conditional_analytic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.NumericalQuartic.conditional_analytic_lower_bound
/--
info: 'VerifiedLmfdbTests.Fixtures.NumericalQuartic.small_does_not_imply_rank_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.NumericalQuartic.small_does_not_imply_rank_four

/-- info: 'VerifiedLmfdb.Numerics.rationalExpBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.rationalExpBounds_correct
/-- info: 'VerifiedLmfdb.Numerics.rationalWeightedBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.rationalWeightedBounds_correct
/-- info: 'VerifiedLmfdb.Numerics.rationalExpSumBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.rationalExpSumBounds_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.primePowerTable_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.primePowerTable_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.primePowerTable_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.primePowerTable_prime
/--
info: 'VerifiedLmfdb.EllipticCurve.coefficientFromPrimePowers_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.coefficientFromPrimePowers_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.modelCoefficients_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.modelCoefficients_euler
/-- info: 'VerifiedLmfdb.EllipticCurve.piBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.piBounds_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.alphaBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.alphaBounds_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.centralFiniteBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.centralFiniteBounds_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.squareTailBound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.squareTailBound_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.square_geometric_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.square_geometric_majorant
/-- info: 'VerifiedLmfdb.EllipticCurve.central_tail_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.central_tail_error
/-- info: 'VerifiedLmfdb.EllipticCurve.evaluateCentral_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.evaluateCentral_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.centralPayload_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.centralPayload_sound
/-- info: 'VerifiedLmfdb.EllipticCurve.evaluateCentral_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.evaluateCentral_sound
/-- info: 'VerifiedLmfdb.EllipticCurve.analyticOrder_zero_of_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.analyticOrder_zero_of_central
/--
info: 'VerifiedLmfdb.EllipticCurve.Examples.curve11_coefficient_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.Examples.curve11_coefficient_prefix
/--
info: 'VerifiedLmfdbTests.Fixtures.Central_11_a2_M8_P53_plus.payload_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Central_11_a2_M8_P53_plus.payload_correct
/--
info: 'VerifiedLmfdbTests.Fixtures.Central_11_a2_M8_P53_plus.encloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Central_11_a2_M8_P53_plus.encloses

-- The optional modularity assumption must not leak into the numerical core.
/-- info: 'VerifiedLmfdb.EllipticCurve.centralPayload_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.centralPayload_sound

/--
info: 'VerifiedLmfdb.EllipticCurve.coefficientFromPrimePowers_model_eq_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.coefficientFromPrimePowers_model_eq_euler
/--
info: 'VerifiedLmfdb.EllipticCurve.model_eulerCoefficient_abs_le_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.model_eulerCoefficient_abs_le_cube
/-- info: 'VerifiedLmfdb.Numerics.mellin_one_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.mellin_one_split

/-- info: 'VerifiedLmfdb.Numerics.mellin_one_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Numerics.mellin_one_split

/--
info: 'VerifiedLmfdb.EllipticCurve.model_eulerCoefficient_abs_le_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.EllipticCurve.model_eulerCoefficient_abs_le_cube
