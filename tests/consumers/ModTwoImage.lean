/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.ModTwoImage
import Lean

/-! # Imported exact mod-2 image proofs and rejection of faulty evidence -/

open Lean Elab Command VerifiedLmfdb VerifiedLmfdbTests.ModTwoImage

/-- The split curve has trivial matrix image. -/
theorem split40 : ModTwoImageSpec C40a2.curve "2Cs" := by
  let fact := (C40a2.certificate.galoisRepModellImage.get (by decide +kernel)).modTwo.get
    (by decide +kernel)
  have label : fact.label = "2Cs" := by decide +kernel
  exact label ▸ fact.correct

/-- The curve with a single rational two-torsion point has the order-two image. -/
theorem fixed1040 : ModTwoImageSpec C1040c2.curve "2B" := by
  let fact := (C1040c2.certificate.galoisRepModellImage.get (by decide +kernel)).modTwo.get
    (by decide +kernel)
  have label : fact.label = "2B" := by decide +kernel
  exact label ▸ fact.correct

/-- The irreducible cubic with square discriminant gives the order-three image. -/
theorem cyclic648 : ModTwoImageSpec C648a1.curve "2Cn" := by
  let fact := (C648a1.certificate.galoisRepModellImage.get (by decide +kernel)).modTwo.get
    (by decide +kernel)
  have label : fact.label = "2Cn" := by decide +kernel
  exact label ▸ fact.correct

/-- Full image is accessible through the certificate even when LMFDB omits the row. -/
theorem full11 : ModTwoImageSpec C11a2.curve "2G" := by
  let fact := (C11a2.certificate.galoisRepModellImage.get (by decide +kernel)).modTwo.get
    (by decide +kernel)
  have label : fact.label = "2G" := by decide +kernel
  exact label ▸ fact.correct

/-- The rational-divisor fallback proves the same full image. -/
theorem full11Divisors : ModTwoImageSpec C11a2Divisors.curve "2G" := by
  let fact := (C11a2Divisors.certificate.galoisRepModellImage.get (by decide +kernel)).modTwo.get
    (by decide +kernel)
  have label : fact.label = "2G" := by decide +kernel
  exact label ▸ fact.correct

example : (2, C40a2.mod_two_image_fact.label) = C40a2.claimed_modell_image :=
  C40a2.modell_image
example : (2, C1040c2.mod_two_image_fact.label) = C1040c2.claimed_modell_image :=
  C1040c2.modell_image
example : (2, C648a1.mod_two_image_fact.label) = C648a1.claimed_modell_image :=
  C648a1.modell_image

certify_ec RepeatedModTwo from {
  equation := C40a2.curve, modTwoImage := some ⟨.split (-2) (-2) 3, "2Cs"⟩ }
certify_ec ForgedModTwo from {
  equation := C1040c2.curve, modTwoImage := some ⟨.linearQuadratic (-4), "2B"⟩ }
certify_ec BadPrimeModTwo from {
  equation := C11a2.curve, modTwoImage := some ⟨.irreducible (some 9), "2G"⟩ }
certify_ec EvenPrimeModTwo from {
  equation := C11a2.curve, modTwoImage := some ⟨.irreducible (some 2), "2G"⟩ }
certify_ec ReducibleModTwo from {
  equation := C648a1.curve, modTwoImage := some ⟨.irreducible (some 3), "2Cn"⟩ }
certify_ec WrongModTwoLabel from {
  equation := C11a2.curve, modTwoImage := some ⟨.irreducible (some 3), "2Cn"⟩ }
certify_ec WrongNativeModTwoLabel from {
  equation := C11a2.curve, modPrimeImage := some (2, "2Cn"),
  modTwoImage := some ⟨.irreducible (some 3), "2G"⟩ }

example : RepeatedModTwo.certificate.galoisRepModellImage = none := rfl
example : ForgedModTwo.certificate.galoisRepModellImage = none := rfl
example : BadPrimeModTwo.certificate.galoisRepModellImage = none := rfl
example : EvenPrimeModTwo.certificate.galoisRepModellImage = none := rfl
example : ReducibleModTwo.certificate.galoisRepModellImage = none := rfl
example : WrongModTwoLabel.certificate.galoisRepModellImage = none := rfl
example : WrongNativeModTwoLabel.certificate.galoisRepModellImage = none := rfl

run_cmd do
  for name in [``split40, ``fixed1040, ``cyclic648, ``full11, ``full11Divisors,
      ``C11a2.certificate, ``verifyModTwoImage] do
    for assumption in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumption do
        throwError "Unexpected mod-two image axiom: {assumption} in {name}"
