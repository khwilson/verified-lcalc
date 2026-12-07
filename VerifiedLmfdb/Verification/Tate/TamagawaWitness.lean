/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Tate.TamagawaIndex
public import VerifiedLmfdb.Verification.KnowlFacts

/-! # Check rational local Tamagawa witnesses -/

@[expose] public section

namespace VerifiedLmfdb.Certification

open WeierstrassCurve EllipticCurve IsDedekindDomain

/-- Reflection of the rational stopping and residue checks into the two intrinsic local
invariants after changing the model. -/
theorem localTamagawaChecks_sound (curve : WeierstrassCurve ℚ) [curve.IsElliptic]
    (p : ℕ) [Fact p.Prime] (D : VariableChange ℚ) (symbol : TauCeti.ReductionSymbol)
    (integral : rationalCoefficientsIntegralAt p (D • curve))
    (terminal : rationalTateTerminal p (D • curve) symbol)
    {evidence : Option TamagawaResidueWitness} {value : ℕ}
    (hindex : checkTateLocalIndex p (D • curve) symbol evidence = some value) :
    curve.reductionSymbol (RationalLocalRing p) = symbol ∧
      curve.tamagawaNumberAt (rationalPlace p) = value := by
  let model := rationalLocalModel p (D • curve) integral
  have hchange : D • curve = model.baseChange ℚ :=
    (rationalLocalModel_baseChange p (D • curve) integral).symm
  have hterminal : model.IsTateTerminal (p : RationalLocalRing p) symbol :=
    (rationalTateTerminal_baseChange_iff p model symbol).mp (hchange ▸ terminal)
  exact ⟨reductionSymbol_eq_of_isTateTerminal D hchange
      (rationalLocalRing_irreducible_natCast p) hterminal,
    (tamagawaNumberAt_eq_tateLocalIndex_of_local_terminal curve p D model hchange
      symbol hterminal).trans
      (checkTateLocalIndex_correct p model hterminal (hchange ▸ hindex))⟩

/-- Verify the supplied terminal model, reduction symbol, and intrinsic Tamagawa factor. -/
def verifyLocalTamagawaNumber {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (w : LocalTamagawaWitness) : Except String (LocalTamagawaNumberFact curve) := by
  if hp : w.prime.Prime then
    letI : Fact w.prime.Prime := ⟨hp⟩
    if hu : w.u ≠ 0 then
      let changeOfVariables : VariableChange ℚ := ⟨Units.mk0 w.u hu, w.r, w.s, w.t⟩
      let equation := changeOfVariables • curve.baseChange ℚ
      if hintegral : rationalCoefficientsIntegralAt w.prime equation then
        if hterminal : rationalTateTerminal w.prime equation w.symbol then
          if hindex : checkTateLocalIndex w.prime equation w.symbol w.residue = some w.value then
            have h := localTamagawaChecks_sound (curve.baseChange ℚ) w.prime changeOfVariables
              w.symbol hintegral hterminal hindex
            exact .ok ⟨⟨w.prime, hp⟩, w.symbol, w.value, h.1, h.2, h⟩
          else
            exact .error s!"Invalid Tate residue evidence or wrong Tamagawa factor at {w.prime}"
        else
          exact .error s!"The model is not terminal for the proposed Kodaira symbol at {w.prime}"
      else
        exact .error s!"The changed model is not integral at {w.prime}"
    else
      exact .error "A Weierstrass change of variables needs nonzero scale"
  else
    exact .error s!"The proposed rational place {w.prime} is not prime"

/-- Verify individual rows without requiring global minimality, and reject duplicate primes. -/
def verifyLocalTamagawaRows {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (witnesses : List LocalTamagawaWitness) :
    Except String (List (LocalTamagawaNumberFact curve)) :=
  if (witnesses.map LocalTamagawaWitness.prime).Nodup then
    witnesses.mapM verifyLocalTamagawaNumber
  else .error "Duplicate Tamagawa prime"

/-- Check coverage of the bad primes by the already verified canonical rows. -/
def completeLocalTamagawaRows {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (bad : BadReductionFact curve) (rows : List (LocalTamagawaNumberFact curve)) :
    Except String (TamagawaNumberFact curve) := by
  match PrimeRowsFact.ofRows (fun row => row.prime.val) rows (some bad) with
  | none => exact .error "Expected the full proved roster of bad primes"
  | some roster =>
    if hr : roster.exhaustive = true then
      have hc := roster.correct hr
      have hlocal (row : LocalTamagawaNumberFact curve) (_ : row ∈ roster.rows) := row.correct
      exact .ok ⟨roster.rows, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hlocal,
        hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hlocal⟩
    else
      exact .error "Tamagawa rows do not cover exactly the proved roster of bad primes"

/-- Verify every submitted row and check that its prime appears exactly once in the complete
bad-prime roster. -/
def verifyLocalTamagawaNumbers {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (bad : BadReductionFact curve) (witnesses : List LocalTamagawaWitness) :
    Except String (TamagawaNumberFact curve) := do
  completeLocalTamagawaRows bad (← verifyLocalTamagawaRows witnesses)

/-- View a canonical terminal row just as an intrinsic local Tamagawa equality. -/
def _root_.VerifiedLmfdb.LocalTamagawaNumberFact.toLocalTamagawaFact
    {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (row : LocalTamagawaNumberFact curve) : LocalTamagawaFact curve :=
  ⟨row.prime, row.value, row.tamagawa_eq⟩

/-- Package partial terminal rows and separately checked specialized factors. -/
def _root_.VerifiedLmfdb.LocalTamagawaRows.ofRows {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic]
    (terminal : List (LocalTamagawaNumberFact curve))
    (specialized : Option (PrimeRowsFact curve (LocalTamagawaFact curve) (·.prime.val))) :
    Option (LocalTamagawaRows curve) :=
  if terminal.isEmpty && specialized.isNone then none
  else some ⟨terminal, specialized, fun row _ => row.correct, fun rows _ => rows.correct⟩

/-- Combine canonical and specialized rows at distinct primes, preferring canonical evidence. -/
def mergeLocalTamagawaRows {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (terminal : List (LocalTamagawaNumberFact curve))
    (specialized : List (LocalTamagawaFact curve)) :
    List (LocalTamagawaFact curve) :=
  terminal.map LocalTamagawaNumberFact.toLocalTamagawaFact ++
    specialized.filter (fun row => !terminal.any (fun t => t.prime.val == row.prime.val))

/-- Access the intrinsic factor at each checked prime, from either the complete roster or the
available local rows. Canonical symbol equalities remain on the terminal rows themselves. -/
def _root_.VerifiedLmfdb.EllipticCertificate.checkedTamagawaRows
    {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (cert : EllipticCertificate curve) : List (LocalTamagawaFact curve) :=
  let terminal := cert.tamagawaNumbers.map TamagawaNumberFact.rows |>.getD
    ((cert.localTamagawaRows.map LocalTamagawaRows.terminal).getD [])
  let specialized := (cert.localTamagawaRows.bind LocalTamagawaRows.factors).checkedPrimeRows
  mergeLocalTamagawaRows terminal specialized

end VerifiedLmfdb.Certification
