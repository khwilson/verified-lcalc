import VerifiedLmfdb.Verification.TameCertification
import VerifiedLmfdb.Verification.TameNegativeSign

/-! # Tame reduction axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

open VerifiedLmfdb.EllipticCurve VerifiedLmfdb.Modularity VerifiedLmfdb.Certification
set_option linter.style.setOption false
set_option pp.fullNames true
/-- info: 'VerifiedLmfdb.EllipticCurve.tameAdditiveRoot_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tameAdditiveRoot_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.localConductorRoot?_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localConductorRoot?_correct
/-- info: 'VerifiedLmfdb.EllipticCurve.tameLevel_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tameLevel_eq_fast
/-- info: 'VerifiedLmfdb.EllipticCurve.tameSign_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tameSign_eq_fast
/-- info: 'VerifiedLmfdb.Certification.certifyTameCentralModel' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms certifyTameCentralModel
/-- info: 'VerifiedLmfdb.Certification.rank_lower_bound_of_tame_negative' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_lower_bound_of_tame_negative
