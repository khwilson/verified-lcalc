/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Verification.Tate.WildArithmetic

/-! # Check the conductor from already verified arithmetic data -/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve

/-- Build a conductor Fact from a checked computation on the indexed minimal model.
The result identifies the level of each explicit arithmetic modular realization. -/
def ConductorFact.ofCheckedLevel {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (localData : LocalTranscriptsFact curve)
    (value : ℕ) (checkedLevel : wildLevelFast curve localData.d = value) :
    ConductorFact curve :=
  ⟨value, fun M => (M.wildLevel_eq minimality.correct localData.d localData.correct).trans
    ((wildLevel_eq_fast curve localData.d).trans checkedLevel)⟩

/-- Compare the reported conductor with the executable local-level product. -/
def verifyConductor {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (minimality : GlobalMinimalityFact curve) (localData : LocalTranscriptsFact curve)
    (value : ℕ) : Except String (ConductorFact curve) :=
  if h : wildLevelFast curve localData.d = value then
    .ok (ConductorFact.ofCheckedLevel minimality localData value h)
  else .error "Conductor does not match the checked local level"

end VerifiedLmfdb
