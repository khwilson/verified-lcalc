/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.Data.Rat.Defs
public import VerifiedLmfdb.Certificate.Witnesses.Invariants

/-! # Generic curve-indexed proof-carrying data -/

@[expose] public section

namespace VerifiedLmfdb

/-- Attach a standalone discriminant witness to its own equation. -/
def EquationDiscriminantWitness.toProofs {R : Type*} [CommRing R]
    (w : EquationDiscriminantWitness R) :
    EllipticProofs w.curve :=
  { discriminant := some ⟨w.discriminant, w.discriminant_eq⟩ }

end VerifiedLmfdb
