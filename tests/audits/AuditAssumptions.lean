import VerifiedLmfdb.Verification.CentralCertification
import VerifiedLmfdbTests.Fixtures.AssumedCurve11Central
import VerifiedLmfdb.Verification.NegativeSign
import VerifiedLmfdbTests.Fixtures.AssumedCurve11
import VerifiedLmfdb.Verification.NumericalCertification
import VerifiedLmfdbTests.Fixtures.AssumedCurve37

/-! # Modularity-dependent certificate axioms -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

-- This audit is opt-in. Its named modularity axiom is an expected dependency.
-- The default Audit.lean and default certificate modules do not import it.
/--
info: 'VerifiedLmfdb.Assumptions.ellipticModularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Assumptions.ellipticModularity
/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.formL_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.formL_differentiable
/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.formL_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.formL_hasSum
/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.formL_eq_curveLSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.formL_eq_curveLSeries
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_entire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_entire
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_matches_euler_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_matches_euler_series
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_agrees_with_curveLSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_agrees_with_curveLSeries
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.form_coefficient_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.form_coefficient_two

/--
info: 'VerifiedLmfdb.Certification.check_assumed_exact_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Certification.check_assumed_exact_sound
/--
info: 'VerifiedLmfdb.Certification.check_assumed_numerical_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Certification.check_assumed_numerical_sound
/--
info: 'VerifiedLmfdb.Certification.check_assumed_numerical_lowerBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Certification.check_assumed_numerical_lowerBound

-- Fail if the general implication acquires the custom axiom, or if the
-- assumption-dependent continuation acquires any additional custom axiom.
/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.formL_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.formL_hasSum

/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_matches_euler_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_matches_euler_series

/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.central_upper_mellin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.central_upper_mellin
/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.central_zero_of_negative_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.central_zero_of_negative_sign
/-- info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.arithmetic_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.arithmetic_level
/-- info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.arithmetic_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.arithmetic_sign
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.realization_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.realization_level
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_central_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11.continuedL_central_integral
/-- info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve37.arithmetic_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve37.arithmetic_sign
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve37.central_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve37.central_vanishing
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve37.analytic_rank_at_least_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve37.analytic_rank_at_least_one

/--
info: 'VerifiedLmfdb.Modularity.ModularRealization.central_upper_mellin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.central_upper_mellin

/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve37.analytic_rank_at_least_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve37.analytic_rank_at_least_one

/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.actual_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.actual_prefix
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.analytic_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.analytic_rank_zero
/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.certifiedRank_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.certifiedRank_correct

/--
info: 'VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.analytic_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 VerifiedLmfdb.Assumptions.ellipticModularity]
-/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.AssumedCurve11Central.analytic_rank_zero

/-- info: 'VerifiedLmfdb.Certification.certifySemistableCentral' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifySemistableCentral

/-- info: 'VerifiedLmfdb.Certification.certifySemistableCentralModel' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifySemistableCentralModel

/-- info: 'VerifiedLmfdb.Certification.certifyMinimalCentralModel' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifyMinimalCentralModel

/-- info: 'VerifiedLmfdb.Certification.rank_lower_bound_of_semistable_negative' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.rank_lower_bound_of_semistable_negative
