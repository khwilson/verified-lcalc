/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Native semistable Serre-invariant records -/

@[expose] public section

namespace VerifiedLmfdbTests.SerreInvariants

open VerifiedLmfdb

-- https://www.lmfdb.org/EllipticCurve/Q/data/37.a1
certify_ec Serre37 from_json_string
  r#"{"ainvs":[0,0,1,-1,0],"minimality":[37],"serre_invariants":[[37,38,1]]}"#

-- https://www.lmfdb.org/EllipticCurve/Q/data/69.a1
certify_ec Serre69 from
  { equation := ⟨1, 0, 1, -16, -25⟩, minimality := some ⟨[3, 23, 23]⟩,
    serreInvariants := some [(2, 2, 3), (3, 4, 23), (23, 24, 3)] }

-- https://www.lmfdb.org/EllipticCurve/Q/data/11.a2
certify_ec Serre11 from
  { equation := ⟨0, -1, 1, -10, -20⟩, minimality := some ⟨[11, 11, 11, 11, 11]⟩,
    serreInvariants := some [(5, 2, 1), (11, 12, 1)] }

-- The 645.f1 factors are deliberately unsorted to exercise multiplicities independently of order.
certify_ec Serre645 from_json_string
  r#"{
    "ainvs":[0,-1,1,-16780,855303],
    "minimality":[43,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,43,43,5],
    "serre_invariants":[[2,2,43],[3,4,5],[5,6,129],[7,2,215],[43,44,15]]
  }"#

end VerifiedLmfdbTests.SerreInvariants
