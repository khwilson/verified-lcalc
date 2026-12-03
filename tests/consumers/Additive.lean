import VerifiedLmfdbTests.Arithmetic.ReductionExamples

/-- info: 'VerifiedLmfdb.EllipticCurve.ReductionExamples.C32_a4.coefficients_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.ReductionExamples.C32_a4.coefficients_correct

#check VerifiedLmfdb.EllipticCurve.ReductionExamples.curve32_coefficient_four
#reduce VerifiedLmfdb.EllipticCurve.modelCoefficients
  VerifiedLmfdb.EllipticCurve.ReductionExamples.C32_a4.equation 8
