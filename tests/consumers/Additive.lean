import VerifiedLmfdbTests.Arithmetic.ReductionExamples

/-! # Imported coefficients at additive primes -/

open Lean Elab Command in
run_cmd do
  let name := ``VerifiedLmfdb.EllipticCurve.ReductionExamples.C32_a4.coefficients_correct
  let actual ← liftTermElabM (Lean.collectAxioms name)
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "Unexpected axioms for {name}: {actual}"

#check VerifiedLmfdb.EllipticCurve.ReductionExamples.curve32_coefficient_four
#reduce VerifiedLmfdb.EllipticCurve.modelCoefficients
  VerifiedLmfdb.EllipticCurve.ReductionExamples.C32_a4.equation 8
