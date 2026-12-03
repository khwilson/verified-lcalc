import VerifiedLcalc.EllipticCurve.Bounds
import VerifiedLcalc.Numerics.MellinSplit
import VerifiedLcalcTests.Arithmetic.CentralExamples
import VerifiedLcalcTests.Fixtures.Curve11Central
import VerifiedLcalcTests.Fixtures.NumericalQuartic
import VerifiedLcalcTests.Arithmetic.Monomial
import VerifiedLcalcTests.Arithmetic.Numerics
import VerifiedLcalc.Lmfdb
import VerifiedLcalcTests.Fixtures.Cubic
import VerifiedLcalcTests.Fixtures.Curve11Arithmetic

/-! # Core bounds, numerical verification, and certificate axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLcalc.Box.valid_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.valid_correct
/-- info: 'VerifiedLcalc.Box.isZero_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.isZero_correct
/-- info: 'VerifiedLcalc.Box.excludesZero_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.excludesZero_correct
/-- info: 'VerifiedLcalc.scan_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.scan_correct
/-- info: 'VerifiedLcalc.certify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.certify_correct
/-- info: 'VerifiedLcalc.Box.isZero_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.isZero_sound
/-- info: 'VerifiedLcalc.Box.excludesZero_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.excludesZero_sound
/-- info: 'VerifiedLcalc.Witness.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Witness.sound
/-- info: 'VerifiedLcalc.scan_analyticOrderAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.scan_analyticOrderAt
/-- info: 'VerifiedLcalc.computeRank_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.computeRank_correct
/-- info: 'VerifiedLcalc.Examples.cubic_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Examples.cubic_rank
/-- info: 'VerifiedLcalc.Examples.cubicResult_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Examples.cubicResult_correct


/-- info: 'VerifiedLcalc.Regression.checkCase_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms VerifiedLcalc.Regression.checkCase_correct
/-- info: 'VerifiedLcalc.Regression.pendingBackend_correct' does not depend on any axioms -/
#guard_msgs in
#print axioms VerifiedLcalc.Regression.pendingBackend_correct
/-- info: 'VerifiedLcalc.Lmfdb.has_100_cases' does not depend on any axioms -/
#guard_msgs in
#print axioms VerifiedLcalc.Lmfdb.has_100_cases
/-- info: 'VerifiedLcalc.Lmfdb.distinct_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Lmfdb.distinct_labels
/-- info: 'VerifiedLcalc.Lmfdb.ranks_covered' does not depend on any axioms -/
#guard_msgs in
#print axioms VerifiedLcalc.Lmfdb.ranks_covered

/-- info: 'VerifiedLcalc.Artifacts.Subject.center_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.Subject.center_correct
/-- info: 'VerifiedLcalc.Artifacts.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.check_correct
/-- info: 'VerifiedLcalc.Artifacts.check_request_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.check_request_eq
/-- info: 'VerifiedLcalc.Artifacts.validate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.validate_correct
/-- info: 'VerifiedLcalc.Artifacts.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.check_sound
/-- info: 'VerifiedLcalc.Artifacts.check_monomial_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.check_monomial_sound
/-- info: 'VerifiedLcalc.Artifacts.ellipticCurve_not_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Artifacts.ellipticCurve_not_denotes
/-- info: 'VerifiedLcalc.Examples.cubicArtifact_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Examples.cubicArtifact_rank
/-- info: 'VerifiedLcalc.Examples.firstCurve_no_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Examples.firstCurve_no_evidence
/-- info: 'VerifiedLcalcTests.Fixtures.Cubic.certified_analytic_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.Cubic.certified_analytic_order


/-- info: 'VerifiedLcalc.EllipticCurve.computePointCount_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.computePointCount_correct
/-- info: 'VerifiedLcalc.EllipticCurve.computeFrobeniusTrace_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.computeFrobeniusTrace_correct
/-- info: 'VerifiedLcalc.EllipticCurve.isPrime_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.isPrime_correct
/-- info: 'VerifiedLcalc.EllipticCurve.goodReduction_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.goodReduction_correct
/-- info: 'VerifiedLcalc.EllipticCurve.analysePrime_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.analysePrime_correct
/-- info: 'VerifiedLcalc.EllipticCurve.analysePrime_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.analysePrime_sound
/-- info: 'VerifiedLcalc.EllipticCurve.localCoefficient_recurrence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.localCoefficient_recurrence
/--
info: 'VerifiedLcalc.EllipticCurve.localCoefficient_eq_coeff_invOfUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.localCoefficient_eq_coeff_invOfUnit
/--
info: 'VerifiedLcalcTests.Fixtures.Curve11Arithmetic.point_count_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.Curve11Arithmetic.point_count_two
/-- info: 'VerifiedLcalcTests.Fixtures.Curve11Arithmetic.trace_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.Curve11Arithmetic.trace_two
/--
info: 'VerifiedLcalcTests.Fixtures.Curve11Arithmetic.euler_factor_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.Curve11Arithmetic.euler_factor_two
/-- info: 'VerifiedLcalc.Numerics.rational_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.rational_bound
/-- info: 'VerifiedLcalc.Numerics.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.square_bound

/-- info: 'Inclusion.IntervalDyadicReal.expBounds_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inclusion.IntervalDyadicReal.expBounds_bounds
/-- info: 'Inclusion.IntervalDyadicReal.exp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inclusion.IntervalDyadicReal.exp_mem
/-- info: 'VerifiedLcalc.Numerics.exp_one_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.exp_one_enclosure
/-- info: 'VerifiedLcalc.Numerics.exp_neg_one_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.exp_neg_one_enclosure
/-- info: 'VerifiedLcalc.Numerics.exp_negative_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.exp_negative_interval

/-- info: 'VerifiedLcalc.PrecisionPolicy.cutoff_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.PrecisionPolicy.cutoff_correct
/-- info: 'VerifiedLcalc.globalPrecision_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.globalPrecision_correct
/-- info: 'VerifiedLcalc.Box.withinCutoff_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.withinCutoff_correct
/-- info: 'VerifiedLcalc.Box.withinCutoff_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Box.withinCutoff_sound
/-- info: 'VerifiedLcalc.NumericalRanks.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.NumericalRanks.check_correct
/-- info: 'VerifiedLcalc.NumericalRanks.check_request_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.NumericalRanks.check_request_eq
/-- info: 'VerifiedLcalc.NumericalRanks.validate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.NumericalRanks.validate_correct
/-- info: 'VerifiedLcalc.NumericalRanks.enclosures_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.NumericalRanks.enclosures_small
/-- info: 'VerifiedLcalc.NumericalRanks.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.NumericalRanks.check_sound
/-- info: 'VerifiedLcalc.NumericalRanks.check_conditional_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.NumericalRanks.check_conditional_lowerBound
/-- info: 'VerifiedLcalcTests.Fixtures.NumericalQuartic.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.NumericalQuartic.checked
/--
info: 'VerifiedLcalcTests.Fixtures.NumericalQuartic.certified_small_derivatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.NumericalQuartic.certified_small_derivatives
/--
info: 'VerifiedLcalcTests.Fixtures.NumericalQuartic.conditional_analytic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.NumericalQuartic.conditional_analytic_lower_bound
/--
info: 'VerifiedLcalcTests.Fixtures.NumericalQuartic.small_does_not_imply_rank_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.NumericalQuartic.small_does_not_imply_rank_four

/-- info: 'VerifiedLcalc.Numerics.rationalExpBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.rationalExpBounds_correct
/-- info: 'VerifiedLcalc.Numerics.rationalWeightedBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.rationalWeightedBounds_correct
/-- info: 'VerifiedLcalc.Numerics.rationalExpSumBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.rationalExpSumBounds_correct
/-- info: 'VerifiedLcalc.EllipticCurve.primePowerTable_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.primePowerTable_correct
/-- info: 'VerifiedLcalc.EllipticCurve.primePowerTable_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.primePowerTable_prime
/--
info: 'VerifiedLcalc.EllipticCurve.coefficientFromPrimePowers_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.coefficientFromPrimePowers_correct
/-- info: 'VerifiedLcalc.EllipticCurve.modelCoefficients_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.modelCoefficients_euler
/-- info: 'VerifiedLcalc.EllipticCurve.piBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.piBounds_correct
/-- info: 'VerifiedLcalc.EllipticCurve.alphaBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.alphaBounds_correct
/-- info: 'VerifiedLcalc.EllipticCurve.centralFiniteBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.centralFiniteBounds_correct
/-- info: 'VerifiedLcalc.EllipticCurve.squareTailBound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.squareTailBound_correct
/-- info: 'VerifiedLcalc.EllipticCurve.square_geometric_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.square_geometric_majorant
/-- info: 'VerifiedLcalc.EllipticCurve.central_tail_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.central_tail_error
/-- info: 'VerifiedLcalc.EllipticCurve.evaluateCentral_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.evaluateCentral_correct
/-- info: 'VerifiedLcalc.EllipticCurve.centralPayload_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.centralPayload_sound
/-- info: 'VerifiedLcalc.EllipticCurve.evaluateCentral_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.evaluateCentral_sound
/-- info: 'VerifiedLcalc.EllipticCurve.analyticOrder_zero_of_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.analyticOrder_zero_of_central
/--
info: 'VerifiedLcalc.EllipticCurve.Examples.curve11_coefficient_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.Examples.curve11_coefficient_prefix
/--
info: 'VerifiedLcalcTests.Fixtures.Central_11_a2_M8_P53_plus.payload_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.Central_11_a2_M8_P53_plus.payload_correct
/--
info: 'VerifiedLcalcTests.Fixtures.Central_11_a2_M8_P53_plus.encloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalcTests.Fixtures.Central_11_a2_M8_P53_plus.encloses

-- The optional modularity assumption must not leak into the numerical core.
/-- info: 'VerifiedLcalc.EllipticCurve.centralPayload_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.centralPayload_sound

/--
info: 'VerifiedLcalc.EllipticCurve.coefficientFromPrimePowers_model_eq_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.coefficientFromPrimePowers_model_eq_euler
/--
info: 'VerifiedLcalc.EllipticCurve.model_eulerCoefficient_abs_le_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.model_eulerCoefficient_abs_le_cube
/-- info: 'VerifiedLcalc.Numerics.mellin_one_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.mellin_one_split

/-- info: 'VerifiedLcalc.Numerics.mellin_one_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLcalc.Numerics.mellin_one_split

/--
info: 'VerifiedLcalc.EllipticCurve.model_eulerCoefficient_abs_le_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLcalc.EllipticCurve.model_eulerCoefficient_abs_le_cube
