/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.Data.Rat.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Symbol

/-! # Witnesses for local Tamagawa factors -/

@[expose] public section

namespace VerifiedLmfdb

/-- Proposed root information for the residue polynomial derived from a terminal equation. -/
inductive TamagawaResidueWitness where
  /-- One residue root, encoded by its least nonnegative representative. -/
  | root (x : ℕ)
  /-- The distinct roots and Bézout coefficients for the remaining factor and its Frobenius
  remainder. The coefficient lists are in increasing degree order. -/
  | allRoots (roots bezoutLeft bezoutRight : List ℕ)
  deriving Repr, DecidableEq

/-- A proposed terminal model and intrinsic Tamagawa factor at one rational prime. -/
structure LocalTamagawaWitness where
  /-- The proposed rational prime. -/
  prime : ℕ
  /-- The proposed local Tamagawa factor. -/
  value : ℕ
  /-- The nonzero scale in Mathlib's Weierstrass change of variables. -/
  u : ℚ
  /-- The translation in the abscissa. -/
  r : ℚ
  /-- The coefficient of the abscissa in the ordinate change. -/
  s : ℚ
  /-- The translation in the ordinate. -/
  t : ℚ
  /-- The proposed Tate terminal symbol. -/
  symbol : TauCeti.ReductionSymbol
  /-- The residue root information required by the local-index formula. -/
  residue : Option TamagawaResidueWitness
  deriving Repr, DecidableEq

end VerifiedLmfdb
