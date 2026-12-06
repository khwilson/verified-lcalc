/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! Check a finite witness for the [LMFDB height of `(0, 0)` on 43.a1][curve].

[curve]: https://www.lmfdb.org/EllipticCurve/Q/43/a/1
-/

@[expose] public section

namespace VerifiedLmfdbTests.HeightDoubling

certify_ec Curve43 from
  { equation := ⟨0, 1, 1, 0, 0⟩
    generatorCoordinates := some [(0, 0)]
    canonicalHeights := some ⟨[0.062816507087487649265708791467], some [1 / 40]⟩
    canonicalHeightDoubling := some {
      gap := ⟨⟨[6, 4, 20, 43], [6, 16, 4, -5], 43⟩,
        ⟨[-16, 32, 48, 0], [27, 0, 4, -12], 43⟩⟩
      points := [⟨(0, 0), 4, [some (-1, -1), some (2, 3), some (11 / 49, 20 / 343),
        some (-8338438 / 7187761, -6053168484 / 19270387241)], 16, 6⟩] } }

end VerifiedLmfdbTests.HeightDoubling
