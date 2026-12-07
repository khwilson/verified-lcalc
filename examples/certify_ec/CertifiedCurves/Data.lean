/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module
public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Curve-data JSON certificates for the example library -/

@[expose] public section

set_option maxRecDepth 100000

-- Explicit prime/value pairs from ec_classdata, including the bad prime.
-- These are arithmetic certificates, independent of analytic rank.
set_option maxHeartbeats 10000000 in
-- Replay the finite arithmetic and numerical certificate within the same command.
certify_ec Data11 from_json "../../../data/curve-data/11a1.json"
set_option maxHeartbeats 10000000 in
-- Replay the finite arithmetic and numerical certificate within the same command.
certify_ec Data37 from_json "../../../data/curve-data/37a1.json"
