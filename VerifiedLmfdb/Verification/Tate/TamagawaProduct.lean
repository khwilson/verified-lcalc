/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.KnowlFacts
import VerifiedLmfdb.Verification.Tate.TamagawaTransport

/-! # The global Tamagawa product from complete checked local rows -/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve IsDedekindDomain WeierstrassCurve

private noncomputable def localRowPlace {curve : WeierstrassCurve ℤ}
    (row : LocalTamagawaFact curve) : HeightOneSpectrum ℤ :=
  letI : Fact row.prime.val.Prime := ⟨row.prime.property⟩
  RationalPrimes.integerPlace (rationalPlace row.prime.val)

private theorem localRowPlace_norm {curve : WeierstrassCurve ℤ} (row : LocalTamagawaFact curve) :
    (localRowPlace row).asIdeal.absNorm = row.prime.val := by
  let : Fact row.prime.val.Prime := ⟨row.prime.property⟩
  rw [localRowPlace, RationalPrimes.norm_integerPlace, rationalPlace_norm]

/-- Complete checked Tamagawa rows multiply to the product over all integer finite places. -/
theorem tamagawaProduct_of_complete_rows {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (rows : PrimeRowsFact curve (LocalTamagawaFact curve) (fun r => r.prime.val))
    (complete : rows.exhaustive = true) :
    (curve.baseChange ℚ).tamagawaProduct (R := ℤ) =
      (rows.rows.map LocalTamagawaFact.value).prod := by
  classical
  obtain ⟨minimal, nodup, exactPrimes, _⟩ := rows.correct complete
  let places := (rows.rows.map localRowPlace).toFinset
  have nodupPlaces : (rows.rows.map localRowPlace).Nodup := by
    have norm : (fun v : HeightOneSpectrum ℤ => v.asIdeal.absNorm) ∘ localRowPlace =
        (fun row : LocalTamagawaFact curve => row.prime.val) := funext localRowPlace_norm
    have h : ((rows.rows.map localRowPlace).map
        (fun v => v.asIdeal.absNorm)).Nodup := by
      simpa only [List.map_map, norm] using nodup
    exact h.of_map _
  have good (v : HeightOneSpectrum ℤ) (hv : v ∉ places) :
      (curve.baseChange ℚ).tamagawaNumberAt v = 1 := by
    let p := v.asIdeal.absNorm
    have hp : p.Prime := (Int.prime_absNorm v.asIdeal).mpr
      ((Ideal.prime_iff_isPrime v.ne_bot).mpr v.isPrime)
    apply tamagawaNumberAt_eq_one_of_not_dvd_norm
    intro hd
    obtain ⟨row, hrow, hr⟩ := List.mem_map.mp ((exactPrimes p).mpr ⟨hp, hd⟩)
    apply hv
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨row, hrow, HeightOneSpectrum.ext ?_⟩
    rw [← Int.ideal_span_absNorm_eq_self (localRowPlace row).asIdeal, localRowPlace_norm, hr,
      Int.ideal_span_absNorm_eq_self]
  rw [WeierstrassCurve.tamagawaProduct_eq_prod _ places good, List.prod_toFinset _ nodupPlaces]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  let : Fact row.prime.val.Prime := ⟨row.prime.property⟩
  exact (tamagawaNumberAt_integerPlace_eq (rationalPlace row.prime.val) (curve.baseChange ℚ)
    minimal).trans row.correct

/-- Verify a reported global Tamagawa product from intrinsic local factors and a
duplicate-free complete bad-prime list for the same minimal curve. -/
def verifyTamagawaProduct {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (bad : BadReductionFact curve) (rows : List (LocalTamagawaFact curve)) (value : ℕ) :
    Except String (TamagawaProductFact curve) := do
  let some facts := PrimeRowsFact.ofRows (fun r => r.prime.val) rows (some bad)
    | throw "Supply a complete checked bad-prime list and its local factors"
  if complete : facts.exhaustive = true then
    if equal : (facts.rows.map LocalTamagawaFact.value).prod = value then
      return ⟨value, (tamagawaProduct_of_complete_rows facts complete).trans equal⟩
    else throw "Wrong reported Tamagawa product"
  else throw "Local Tamagawa rows must cover every bad prime exactly once"

end VerifiedLmfdb
