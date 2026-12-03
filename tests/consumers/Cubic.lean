import VerifiedLmfdbTests.Fixtures.Cubic

/-! # Import-only consumer of the compiled cubic certificate -/

-- This consumer intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

-- Import-only consumer of the previously checked, compiled certificate.
#check VerifiedLmfdbTests.Fixtures.Cubic.certified_analytic_order
/-- info: 'VerifiedLmfdbTests.Fixtures.Cubic.certified_computation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Cubic.certified_computation
/-- info: 'VerifiedLmfdbTests.Fixtures.Cubic.certified_analytic_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLmfdbTests.Fixtures.Cubic.certified_analytic_order
