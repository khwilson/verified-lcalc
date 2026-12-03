/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module
public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Invariant certificates for 37.a1 -/

@[expose] public section

open VerifiedLmfdb VerifiedLmfdb.EllipticCurve

-- Exact LMFDB 37.a1 data, with supplied arithmetic evidence but no rank search.
certify_ec Invariants37 from
  { equation := ⟨0, 0, 1, -1, 0⟩
    bInvariants := some (0, -2, 1, -1)
    cInvariants := some (48, -216)
    discriminant := some 37
    jInvariant := some (110592 / 37)
    discriminantSign := some 1
    minimalDiscriminantAbs := some 37
    badPrimes := some [37]
    numBadPrimes := some 1
    semistable := some true
    squarefreeDiscriminant := some true
    localInvariants := some [
      { prime := 37, discriminantValuation := some 1, conductorValuation := some 1,
        jDenominatorValuation := some 1, reductionType := some (-1) }]
    conductor := some 37
    rootNumber := some (-1)
    dirichletCoefficients := some [1, -2, -3, 2, -2, 6, -1, 0]
    minimality := some ⟨[37]⟩
    localData := some ⟨none, none⟩ }

certify_ec PartialLocal37 from
  { equation := Invariants37.curve
    minimality := some ⟨[37]⟩
    localInvariants := some [{ prime := 37, discriminantValuation := some 1 }] }

example : (Invariants37.curve.baseChange ℚ).j = 110592 / 37 := Invariants37.j_invariant
example : Invariants37.curve.Δ = 37 := Invariants37.discriminant

certify_ec ProofCarrying37 from
  { equation := Invariants37.curve, bInvariants := some (0, -2, 1, -1) }
  with_proofs
    { Invariants37.discriminant_witness.toProofs with
      cInvariants := some ⟨(48, -216), Invariants37.c_invariants⟩ }

certify_ec FileProofCarrying37 from_json "../../../data/curve-data/37a1.json"
  with_proofs Invariants37.discriminant_witness.toProofs
