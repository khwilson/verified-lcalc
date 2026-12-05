/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Finite full-period fixtures for 17.a2 and 37.a1

The equations and reported decimals are from their LMFDB data pages.
The untrusted proposer in `verified_lmfdb.produce.real_period` isolates the roots of the
doubled-ordinate cubic, including the irrational roots of 37.a1.
-/

@[expose] public section

namespace VerifiedLmfdbTests.ThreeRootRealPeriod

certify_ec C17a2 from_json "../../fixtures/lmfdb/17.a2-real-period.json"
certify_ec C37a1 from_json "../../fixtures/lmfdb/37.a1-real-period.json"

end VerifiedLmfdbTests.ThreeRootRealPeriod
