import VerifiedLmfdb.Verification.DerivativeCertification

/-! # Interval arithmetic and evaluator axioms -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLmfdb.Numerics.roundInterval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.roundInterval_sound

/-- info: 'VerifiedLmfdb.Numerics.intervalAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.intervalAdd_sound

/-- info: 'VerifiedLmfdb.Numerics.polynomialBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.polynomialBounds_sound

/-- info: 'VerifiedLmfdb.Numerics.mapM_sumIntervalBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.mapM_sumIntervalBounds_sound

/-- info: 'VerifiedLmfdb.Numerics.polynomialTailBound_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.polynomialTailBound_correct

/-- info: 'VerifiedLmfdb.Numerics.polynomial_geometric_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.polynomial_geometric_majorant

/-- info: 'VerifiedLmfdb.Numerics.polynomial_tail_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.polynomial_tail_error

/-- info: 'VerifiedLmfdb.Numerics.prefix_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.prefix_polynomial

/-- info: 'VerifiedLmfdb.Numerics.fourier_prefix_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.fourier_prefix_error

/-- info: 'VerifiedLmfdb.Numerics.fourier_tail_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.fourier_tail_pointwise

/-- info: 'VerifiedLmfdb.EllipticCurve.derivativeInfiniteTail_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.derivativeInfiniteTail_correct

/-- info: 'VerifiedLmfdb.EllipticCurve.evaluateDerivative_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.evaluateDerivative_correct

/-- info: 'VerifiedLmfdb.Numerics.rationalExpBounds_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Numerics.rationalExpBounds_correct

/-- info: 'VerifiedLmfdb.EllipticCurve.minimal_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.minimal_prefix
