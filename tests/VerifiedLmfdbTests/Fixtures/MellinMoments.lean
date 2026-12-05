/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Certified central Mellin derivatives with even and odd order -/

@[expose] public section

namespace VerifiedLmfdbTests.MellinMoments

certify_ec Curve389 from_json "../../fixtures/lmfdb/389.a1-mellin.json"
certify_ec Curve37 from_json "../../fixtures/lmfdb/37.a1-mellin.json"

end VerifiedLmfdbTests.MellinMoments
