/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.Data.Rat.Defs

/-! Shared exact numerical input data, independent of certificate records. -/

@[expose] public section

namespace VerifiedLmfdb

/-- Closed rational rectangle in the real and imaginary coordinates. -/
structure Box where
  /-- Lower real endpoint. -/
  reLo : Rat
  /-- Upper real endpoint. -/
  reHi : Rat
  /-- Lower imaginary endpoint. -/
  imLo : Rat
  /-- Upper imaginary endpoint. -/
  imHi : Rat
  deriving Repr, DecidableEq

/-- Immutable precision settings recorded in numerical evidence. -/
structure PrecisionPolicy where
  /-- Number of binary precision bits requested by the exact evaluator. -/
  precisionBits : Nat
  deriving Repr, DecidableEq

end VerifiedLmfdb
