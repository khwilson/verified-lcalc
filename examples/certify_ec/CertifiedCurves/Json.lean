/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module
public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Rank certificates loaded from the checked JSON fixtures -/

@[expose] public section

set_option maxRecDepth 100000

set_option maxHeartbeats 10000000 in
-- Replay the finite arithmetic and numerical certificate within the same command.
certify_ec Curve11 from_json "../../../data/witnesses/11a1.json"
set_option maxHeartbeats 10000000 in
-- Replay the finite arithmetic and numerical certificate within the same command.
certify_ec Curve37 from_json "../../../data/witnesses/37a1.json"
set_option maxHeartbeats 10000000 in
-- Replay the finite arithmetic and numerical certificate within the same command.
certify_ec Curve112 from_json "../../../data/witnesses/112a2.json"
