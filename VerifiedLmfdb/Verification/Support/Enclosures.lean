/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

import VerifiedLmfdb.Numerics.BoxSound
public import VerifiedLmfdb.Certificate.Artifacts.ScanWitness
public import VerifiedLmfdb.Certificate.Analytic.EnclosurePredicates


import Mathlib.Tactic

/-! Exact coordinate-rectangle semantics for analytic derivative enclosures. -/

@[expose] public section

namespace VerifiedLmfdb

/-- A finite box witness proves exact vanishing before its index and
nonvanishing at that index for every sequence enclosed by the boxes. -/
theorem Witness.sound {bs : List Box} {n : ℕ} (h : Witness bs n)
    (a : ℕ → ℂ) (ha : Encloses bs a) :
    (∀ k < n, a k = 0) ∧ a n ≠ 0 := by
  induction h generalizing a with
  | here hv hn =>
    exact ⟨by intro k hk; omega, Box.excludesZero_sound hn ha.1⟩
  | @next b bs n hv hz hw ih =>
    obtain ⟨hbefore, hne⟩ := ih (fun k => a (k + 1)) ha.2
    refine ⟨?_, hne⟩
    intro k hk
    cases k with
    | zero => exact Box.isZero_sound hz ha.1
    | succ k => exact hbefore k (by omega)

end VerifiedLmfdb
