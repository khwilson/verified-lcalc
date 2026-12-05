/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # LMFDB fixtures for the four exact mod-2 images -/

@[expose] public section

namespace VerifiedLmfdbTests.ModTwoImage

certify_ec C40a2 from_json "../../fixtures/lmfdb/40.a2-mod-two-image.json"
certify_ec C1040c2 from_json "../../fixtures/lmfdb/1040.c2-mod-two-image.json"
certify_ec C648a1 from_json "../../fixtures/lmfdb/648.a1-mod-two-image.json"
certify_ec C11a2 from_json "../../fixtures/lmfdb/11.a2-mod-two-image.json"
certify_ec C11a2Divisors from_json "../../fixtures/lmfdb/11.a2-divisors-mod-two-image.json"

end VerifiedLmfdbTests.ModTwoImage
