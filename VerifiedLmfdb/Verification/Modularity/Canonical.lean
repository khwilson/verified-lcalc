/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Assumptions.Modularity

/-! # Chosen realizations from the authorized modularity assumption -/

@[expose] public section
namespace VerifiedLmfdb.Modularity

/-- The single assumed package, before forgetting its arithmetic fields. -/
noncomputable def arithmeticModularWitness (equation : (WeierstrassCurve ℤ))
    (nonsingular : equation.Δ ≠ 0) : ArithmeticModularRealization equation :=
  Classical.choice (Assumptions.ellipticModularity equation nonsingular)

/-- Choice of a normalized weight-two cusp form from the authorized package. -/
noncomputable def modularWitness (equation : (WeierstrassCurve ℤ))
    (nonsingular : equation.Δ ≠ 0) : ModularRealization equation :=
  (arithmeticModularWitness equation nonsingular).toModularRealization

end VerifiedLmfdb.Modularity
