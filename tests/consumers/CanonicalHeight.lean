/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.CanonicalHeight

/-! Read the proved canonical-height enclosure from the imported curve certificate. -/

open VerifiedLmfdb VerifiedLmfdbTests.HeightDoubling

/-- The typed height Fact from the public curve certificate. -/
def checkedHeight43 := Curve43.certificate.canonicalHeight.get (by rfl)

/-- The certificate's enclosure is about the exact submitted point on 43.a1. -/
theorem imported_doubling_height (i : Fin Curve43.generators.coordinates.length) :
    |(Curve43.generators.point i).canonicalHeight - (checkedHeight43.reported i : ℝ)| ≤
      (checkedHeight43.error i : ℝ) :=
  (checkedHeight43.correct i).2

run_cmd do
  for name in [`Curve43.certificate, `imported_doubling_height] do
    CertifyEC.auditAxioms name
