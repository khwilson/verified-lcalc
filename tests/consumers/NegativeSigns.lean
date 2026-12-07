import VerifiedLmfdbTests.Fixtures.NegativeSigns

/-! # Imported rank-bound axiom audit for a negative root number -/

open Lean Elab Command in
run_cmd do
  let name := ``VerifiedLmfdbTests.Fixtures.NegativeSigns.C5077_a1.analytic_rank_at_least_one
  let actual ← liftTermElabM (Lean.collectAxioms name)
  let expected := #[``propext, ``Classical.choice, ``Quot.sound,
    ``VerifiedLmfdb.Assumptions.ellipticModularity]
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "Unexpected axioms for {name}: {actual}"
