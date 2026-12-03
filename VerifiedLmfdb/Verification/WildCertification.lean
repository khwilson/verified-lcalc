/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.CentralCertification
public import VerifiedLmfdb.Verification.NegativeSign
public import VerifiedLmfdb.Verification.EllipticCurve.ReductionArithmetic

/-! # Central enclosures and vanishing for curves with checked wild local data -/

@[expose] public section
namespace VerifiedLmfdb.Certification
open Modularity EllipticCurve
open EllipticCurve

/-- Actual minimal-model coefficients, checked Tate transcripts, proved finite
products and the existing analytic enclosure together certify rank zero. -/
theorem certifyWildCentralModel (r : CentralResult)
    (hn : r.equation.Δ ≠ 0) (v : MinimalityWitness) (hv : v.Valid r.equation)
    (d : WildData) (hd : d.Valid r.equation)
    (hN : wildLevelFast r.equation d = r.conductor)
    (hw : wildSignFast r.equation d = r.rootNumber)
    (hp : CentralPayloadCorrect r) (hz : r.box.excludesZero = true) :
    analyticOrderAt (modularWitness r.equation hn).formL (1 : ℂ) = 0 := by
  let : (r.equation.baseChange ℚ).IsElliptic := ⟨by
    apply isUnit_iff_ne_zero.mpr
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast] using
      (show (r.equation.Δ : ℚ) ≠ 0 by exact_mod_cast hn)⟩
  have hm := minimal_of_witness r.equation v hv
  have hglobal := globalMinimal_of_witness r.equation v hv
  apply certifyMinimalCentralModel r hn hm
  · exact ((arithmeticModularWitness r.equation hn).wildLevel_eq hglobal d hd).trans
      ((wildLevel_eq_fast r.equation d).trans hN)
  · exact ((arithmeticModularWitness r.equation hn).wildSign_eq hglobal d hd).trans
      ((wildSign_eq_fast r.equation d hd).trans hw)
  · exact hp
  · exact hz

/-- A verified negative root number from the wild local transcripts forces central vanishing. -/
theorem central_zero_of_wild_negative (e : (WeierstrassCurve ℤ))
    (hn : e.Δ ≠ 0) (v : MinimalityWitness) (hv : v.Valid e)
    (d : WildData) (hd : d.Valid e) (hw : wildSignFast e d = -1) :
    (modularWitness e hn).formL 1 = 0 := by
  let : (e.baseChange ℚ).IsElliptic := ⟨by
    apply isUnit_iff_ne_zero.mpr
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast] using
      (show (e.Δ : ℚ) ≠ 0 by exact_mod_cast hn)⟩
  apply (modularWitness e hn).central_zero_of_negative_sign
  exact ((arithmeticModularWitness e hn).wildSign_eq (globalMinimal_of_witness e v hv) d hd).trans
    ((wildSign_eq_fast e d hd).trans hw)

/-- A verified negative root number from the wild local transcripts gives analytic order at
least one. -/
theorem rank_lower_bound_of_wild_negative (e : (WeierstrassCurve ℤ))
    (hn : e.Δ ≠ 0) (v : MinimalityWitness) (hv : v.Valid e)
    (d : WildData) (hd : d.Valid e) (hw : wildSignFast e d = -1) :
    1 ≤ analyticOrderAt (modularWitness e hn).formL (1 : ℂ) := by
  have hz := central_zero_of_wild_negative e hn v hv d hd hw
  have hne : analyticOrderAt (modularWitness e hn).formL (1 : ℂ) ≠ 0 :=
    ((modularWitness e hn).formL_differentiable.analyticAt 1).analyticOrderAt_ne_zero.mpr hz
  exact Order.one_le_iff_ne_zero.mpr hne
end VerifiedLmfdb.Certification
