/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.EllipticCertificate
public import VerifiedLmfdb.Certificate.Witnesses.EllipticWitness

/-! # Ordinary witness structures for elliptic-curve certificates

Import this module for the ordinary records used by `certify_ec`. For a specific subject,
choose a module under `VerifiedLmfdb.Certificate.Witnesses`.

* `InputData` defines shared claims, transcripts, numerical payloads, and point evidence.
  `ArtifactData` defines requests and recorded derivative boxes.
* `Invariants` covers Weierstrass invariants, abc quality, and conductor and root number
  compatibility. `FinitePrimes` covers local reduction, minimal models, coefficients,
  and Galois images.
* `Algebraic` covers points, Mordell–Weil bounds, the regulator, torsion, isogenies,
  complex period area and Faltings heights.
  `Analytic` covers finite checks, analytic enclosures, special values, and rank.
* `EllipticWitness` defines the command input. `EllipticCertificate` defines the optional Lean
  proof attachments and the checked result available as `Name.certificate`.

Import `VerifiedLmfdb.Certificate.Witnesses.Assumptions` explicitly for evidence stated in
terms of the canonical realization supplied by the modularity assumption.
-/

@[expose] public section

namespace VerifiedLmfdb

/-- A claimed absolute minimal discriminant (`ec.discriminant`).
Global minimality and the value equality must be verified before constructing a Fact. -/
structure DiscriminantWitness where
  /-- Proposed absolute minimal discriminant. -/
  value : ℕ
  deriving Repr, DecidableEq

/-- A claimed semistability value (`ec.semistable`), with no validity assertion. -/
structure SemistableWitness where
  /-- Proposed truth value of semistability. -/
  value : Bool
  deriving Repr, DecidableEq

/-- A proposed squarefreeness value for the minimal discriminant (`squarefree_disc`). -/
structure SquarefreeDiscriminantWitness where
  /-- Proposed truth value; the checker separately establishes model minimality. -/
  value : Bool
  deriving Repr, DecidableEq

/-- A proposed everywhere-potential-good-reduction value (`potential_good_reduction`). -/
structure PotentialGoodReductionWitness where
  /-- Proposed truth value of potential good reduction at every rational prime. -/
  value : Bool
  deriving Repr, DecidableEq

/-- Supplied arithmetic coefficients at selected indices (`aplist`). -/
structure PrimeCoefficientsWitness where
  /-- Proposed index/coefficient pairs; no completeness or primality claim is implicit. -/
  rows : List (ℕ × ℤ)
  deriving Repr, DecidableEq

/-- Supplied consecutive arithmetic coefficients starting at one (`anlist`). -/
structure DirichletCoefficientsWitness where
  /-- Proposed values beginning with a₁, after validating the JSON a₀ sentinel. -/
  values : List ℤ
  deriving Repr, DecidableEq

end VerifiedLmfdb
