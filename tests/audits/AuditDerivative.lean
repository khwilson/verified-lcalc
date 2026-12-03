import VerifiedLmfdb.Verification.DerivativeCertification

/-! # First derivative certificate axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLmfdb.Numerics.intervalMul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.intervalMul_sound

/-- info: 'VerifiedLmfdb.Numerics.logBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.logBounds_sound

/-- info: 'VerifiedLmfdb.Numerics.derivativeCellBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.derivativeCellBounds_sound

/-- info: 'VerifiedLmfdb.Numerics.derivative_tail_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.derivative_tail_error

/-- info: 'VerifiedLmfdb.Numerics.derivativeFiniteBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.derivativeFiniteBounds_sound

/-- info: 'VerifiedLmfdb.EllipticCurve.derivativePayload_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.derivativePayload_contains

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.mellin_first_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.mellin_first_derivative

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.deriv_one_re_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.deriv_one_re_integral

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.realDerivativeBounds_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.realDerivativeBounds_contains

/-- info: 'VerifiedLmfdb.Modularity.ModularRealization.analyticOrder_one_of_derivativePayload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.ModularRealization.analyticOrder_one_of_derivativePayload

/-- info: 'VerifiedLmfdb.Certification.certifyDerivativeModel' depends on axioms: [propext, Classical.choice, Quot.sound, VerifiedLmfdb.Assumptions.ellipticModularity] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Certification.certifyDerivativeModel
