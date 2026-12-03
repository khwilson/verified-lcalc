/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.BoxSound
import VerifiedLmfdb.Verification.Support.Enclosures
import VerifiedLmfdb.Verification.Support.Evidence
import VerifiedLmfdb.Verification.Support.ArtifactContracts
import VerifiedLmfdb.Verification.Support.SerreRecipe

/-! Imported consumers retain the exact proof interfaces after #130 G3. -/

open VerifiedLmfdb

example {b : Box} {z : ℂ} (h : b.isZero = true) (hz : b.Contains z) : z = 0 :=
  Box.isZero_sound h hz

example {bs : List Box} {n : ℕ} (h : Witness bs n) (a : ℕ → ℂ)
    (ha : Encloses bs a) : (∀ k < n, a k = 0) ∧ a n ≠ 0 :=
  Witness.sound h a ha

example (e : WeierstrassCurve ℤ) (n : Artifacts.Normalization) (f : ℂ → ℂ) :
    ¬ (Artifacts.Subject.ellipticCurve e n).Denotes f :=
  Artifacts.ellipticCurve_not_denotes e n f

example (s : Artifacts.Subject) : s.center = match s with
    | .monomial _ => 0
    | .ellipticCurve _ .arithmetic => 1
    | .ellipticCurve _ .unitary => 1 / 2 :=
  Artifacts.Subject.center_correct s

example (d p k n : ℕ) : (p, k, n) ∈ semistableSerreInvariants d ↔
    p.Prime ∧ (k, n) = semistableSerrePair d p ∧ (k, n) ≠ usualSerrePair d :=
  mem_semistableSerreInvariants_iff d p k n
