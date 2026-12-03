import VerifiedLmfdbTests.Arithmetic.WildExamples
import VerifiedLmfdb.Verification.WildCertification

/-! # Wild reduction axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLmfdb.EllipticCurve.tateWitness?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.tateWitness?_sound



/-- info: 'VerifiedLmfdb.EllipticCurve.cubicRepeated_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.cubicRepeated_correct


/-- info: 'VerifiedLmfdb.EllipticCurve.tateWitness_valid_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.tateWitness_valid_correct

/-- info: 'VerifiedLmfdb.EllipticCurve.wildRoot_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.wildRoot_correct

/-- info: 'VerifiedLmfdb.EllipticCurve.wildLevel_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.wildLevel_eq_fast

/-- info: 'VerifiedLmfdb.EllipticCurve.wildSign_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.wildSign_eq_fast

/-- info: 'VerifiedLmfdb.Certification.certifyWildCentralModel' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifyWildCentralModel

/-- info: 'VerifiedLmfdb.Certification.rank_lower_bound_of_wild_negative' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.rank_lower_bound_of_wild_negative
