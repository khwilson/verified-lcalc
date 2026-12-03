/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Arithmetic.BadPrimeExamples
import VerifiedLmfdb.Verification.Tate.InvariantMinimality
import VerifiedLmfdbTests.Arithmetic.LmfdbSupplementProofs
import VerifiedLmfdb.Verification.Modularity.FastSign

/-! # Extended curve arithmetic axiom dependencies -/

-- This audit intentionally uses `#print axioms` to check proof dependencies.
set_option linter.hashCommand false

/-- info: 'VerifiedLmfdb.EllipticCurve.singularTrace_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.singularTrace_correct

/-- info: 'VerifiedLmfdb.EllipticCurve.BadPrimeExamples.curve389_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.BadPrimeExamples.curve389_trace

/-- info: 'VerifiedLmfdb.EllipticCurve.BadPrimeExamples.curve5077_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.BadPrimeExamples.curve5077_trace

/-- info: 'VerifiedLmfdb.EllipticCurve.invariantMinimalAt_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.EllipticCurve.invariantMinimalAt_correct

/-- info: 'VerifiedLmfdb.Modularity.semistableSign_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Modularity.semistableSign_eq_fast

/-- info: 'VerifiedLmfdb.Lmfdb.has_1100_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Lmfdb.has_1100_cases

/-- info: 'VerifiedLmfdb.Lmfdb.all_labels_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedLmfdb.Lmfdb.all_labels_nodup
