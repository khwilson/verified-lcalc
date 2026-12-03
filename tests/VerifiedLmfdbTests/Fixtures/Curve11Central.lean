/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.EllipticCurve.Central

@[expose] public section
open VerifiedLmfdb

namespace VerifiedLmfdbTests.Fixtures.Central_11_a2_M8_P53_plus

open VerifiedLmfdb VerifiedLmfdb.EllipticCurve

private def tailNumerator : Rat :=
  7511367 * 10 ^ 125 +
    4065892363036725440968891 * 10 ^ 100 +
    6767870149484236142434213 * 10 ^ 75 +
    4104306741652793870158582 * 10 ^ 50 +
    7795025003086641985638951 * 10 ^ 25 +
    4089871217986442056446741

private def tailDenominator : Rat :=
  958844504420 * 10 ^ 125 +
    4980596374095639954807128 * 10 ^ 100 +
    8909430552409637038116121 * 10 ^ 75 +
    1769751659793653633778111 * 10 ^ 50 +
    9891708711313313094482817 * 10 ^ 25 +
    3598733533035675854569472

private def lowerNumerator : Rat :=
  3650810712489 * 10 ^ 125 +
    9407140475822928729449042 * 10 ^ 100 +
    6680044069131444313802671 * 10 ^ 75 +
    7600066544104606036281434 * 10 ^ 50 +
    7082460483372819869482133 * 10 ^ 25 +
    5338306875232455633732037

private def lowerDenominator : Rat :=
  14382667566307 * 10 ^ 125 +
    4708945611434599322106933 * 10 ^ 100 +
    3641458286144555571741817 * 10 ^ 75 +
    6546274896904804506671679 * 10 ^ 50 +
    8375630669699696417242260 * 10 ^ 25 +
    3981002995535137818542080

private def upperNumerator : Rat :=
  8519084124861 * 10 ^ 125 +
    6834625011344791525280062 * 10 ^ 100 +
    6484379419416967774440783 * 10 ^ 75 +
    6117495756613816042292765 * 10 ^ 50 +
    4170346317470017925412785 * 10 ^ 25 +
    5668311909014239899745247

private def upperDenominator : Rat :=
  33559557654717 * 10 ^ 125 +
    4320873093347398418249511 * 10 ^ 100 +
    1830069334337296334064241 * 10 ^ 75 +
    1941308092777877182233919 * 10 ^ 50 +
    6209804895965958306898607 * 10 ^ 25 +
    5955673656248654909931520

private def tailWitnessDenominator : Rat :=
  1917689008840 * 10 ^ 125 +
    9961192748191279909614257 * 10 ^ 100 +
    7818861104819274076232242 * 10 ^ 75 +
    3539503319587307267556223 * 10 ^ 50 +
    9783417422626626188965634 * 10 ^ 25 +
    7197467066071351709138944

-- Model central expression. No analytic rank or elliptic continuation is asserted.
/-- The exact fixture payload for the central model expression. -/
def result : CentralResult :=
  { equation := { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 },
    conductor := 11,
    rootNumber := 1,
    policy := { precisionBits := 53 },
    termLimit := 8,
    coefficients := [1, -2, -1, 2, 1, 2, -2, 0],
    alphaLo := (5397215081808807583435051761664 : Rat)/2848959001535859775543212890625,
    alphaHi := (337325942613050473965764476928 : Rat)/178059937595991230010986328125,
    geometricUpper := (169336229459221 : Rat)/1125899906842624,
    tail := tailNumerator / tailDenominator,
    box :=
      { reLo := lowerNumerator / lowerDenominator,
        reHi := upperNumerator / upperDenominator,
        imLo := 0,
        imHi := 0 } }

theorem payload_correct : CentralPayloadCorrect result := by
  unfold CentralPayloadCorrect
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    tailNumerator / tailWitnessDenominator, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem encloses (value : ℝ) (e : CentralSeriesEvidence result value) :
    result.box.Contains (Complex.ofReal value) :=
  centralPayload_sound payload_correct e

end VerifiedLmfdbTests.Fixtures.Central_11_a2_M8_P53_plus
