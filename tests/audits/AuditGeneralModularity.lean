import VerifiedLmfdbTests.Fixtures.GeneralModularityExamples

/-! # General modularity axiom dependencies and the imported rank lower bound -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.formL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.formL_eq

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.analyticOrder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.analyticOrder_eq

/-- info: 'VerifiedLmfdb.Certification.certifyCentralWithRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifyCentralWithRealization

/-- info: 'VerifiedLmfdb.Certification.certifyGeneralMinimalCentral' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifyGeneralMinimalCentral

/-- info: 'VerifiedLmfdbTests.Fixtures.GeneralModularityExamples.additive_modularity' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdbTests.Fixtures.GeneralModularityExamples.additive_modularity

/-- info: 'VerifiedLmfdbTests.Fixtures.GeneralModularityExamples.curve37_via_general_interface' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdbTests.Fixtures.GeneralModularityExamples.curve37_via_general_interface

open VerifiedLmfdbTests.Fixtures.GeneralModularityExamples in
example : certifiedLowerBound.val = 1 := rfl
