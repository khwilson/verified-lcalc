/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.ArtifactCheck

/-! # Compare a backend's optional result with an independent reference rank -/

@[expose] public section

namespace VerifiedLmfdb.Regression

/-- Exact curve input, kept separate from the expected answer. Arithmetic center
is s=1; unitary lcalc normalization moves this to s=1/2. -/
structure CurveInput where
  /-- Reference label used to identify the input. -/
  label : String
  /-- Supplied arithmetic conductor. -/
  conductor : Nat
  /-- The integral Weierstrass equation passed to the backend. -/
  equation : WeierstrassCurve ℤ
  deriving Repr, DecidableEq

/-- A curve input paired with the reference rank used only for comparison. -/
structure Case where
  /-- Curve data passed to the backend. -/
  input : CurveInput
  /-- Reference answer withheld from the backend. -/
  expectedRank : Nat
  deriving Repr, DecidableEq

/-- The result of comparing an optional backend answer with a reference value. -/
inductive Outcome
  /-- The backend returned the reference value. -/
  | agree
  /-- The reference and returned values differ. -/
  | mismatch (expected actual : Nat)
  /-- The backend returned no answer. -/
  | inconclusive
  deriving Repr, DecidableEq

/-- The backend sees only the curve, never the expected database answer. -/
def checkCase (backend : CurveInput → Option Nat) (c : Case) : Outcome :=
  match backend c.input with
  | none => .inconclusive
  | some n => if n = c.expectedRank then .agree else .mismatch c.expectedRank n

/-- Agreement means the backend returned precisely the reference rank. -/
theorem checkCase_correct (backend : CurveInput → Option Nat) (c : Case) :
    checkCase backend c = .agree ↔ backend c.input = some c.expectedRank := by
  unfold checkCase
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i hn
    · simp_all
    · simp_all

/-- Unimplemented backend: all curves remain explicitly inconclusive. This must
be replaced by a proved elliptic-curve analytic backend; no lookup is performed. -/
def pendingBackend (_input : CurveInput) : Option Nat := none

/-- The pending backend always leaves the comparison inconclusive. -/
theorem pendingBackend_correct (c : CurveInput) : pendingBackend c = none := rfl

end VerifiedLmfdb.Regression
