/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Tate.AdditiveArithmetic
public import VerifiedLmfdb.Verification.Tate.LocalReduction
public import VerifiedLmfdb.Numerics.Tate.TamagawaSpecs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.Data.Nat.Prime.IntCast
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic

/-! # Intrinsic Tamagawa numbers of rational curves

Good reduction and multiplicative reduction of index one both give the
intrinsic Tamagawa number one over the completed field. Multiplicative index
two and the checked terminal type III case both give factor two.
-/

@[expose] public section

namespace VerifiedLmfdb.EllipticCurve

open WeierstrassCurve NumberField IsDedekindDomain
open scoped WithZero

private theorem rationalPlace_asIdeal_span (p : ℕ) [Fact p.Prime] :
    (rationalPlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  let v := rationalPlace p
  have hInt : (RationalPrimes.integerPlace v).asIdeal = Ideal.span {(p : ℤ)} := by
    rw [← Int.ideal_span_absNorm_eq_self (RationalPrimes.integerPlace v).asIdeal,
      RationalPrimes.norm_integerPlace, rationalPlace_norm]
  have hMapped :
      Ideal.map Rat.ringOfIntegersEquiv.toRingHom v.asIdeal =
        Ideal.map Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p : 𝓞 ℚ)}) := by
    calc
    v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom =
        (RationalPrimes.integerPlace v).asIdeal :=
      (RationalPrimes.integerPlace_asIdeal v).symm
    _ = Ideal.span {(p : ℤ)} := hInt
    _ = (Ideal.span {(p : 𝓞 ℚ)}).map Rat.ringOfIntegersEquiv.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]
      simp
  have hcomap := congrArg (Ideal.comap Rat.ringOfIntegersEquiv.toRingHom) hMapped
  simpa only [Ideal.comap_map_of_surjective Rat.ringOfIntegersEquiv.toRingHom
      Rat.ringOfIntegersEquiv.surjective,
    Ideal.comap_bot_of_injective Rat.ringOfIntegersEquiv.toRingHom
      Rat.ringOfIntegersEquiv.injective, sup_bot_eq] using hcomap

private theorem rationalLocalRing_maximalIdeal (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (RationalLocalRing p) =
      Ideal.span {(p : RationalLocalRing p)} := by
  let v := rationalPlace p
  let f := algebraMap (𝓞 ℚ) (RationalLocalRing p)
  calc
    _ = Ideal.map f v.asIdeal := (IsLocalization.AtPrime.map_eq_maximalIdeal
      v.asIdeal (RationalLocalRing p)).symm
    _ = Ideal.map f (Ideal.span {(p : 𝓞 ℚ)}) :=
      congrArg (Ideal.map f) (rationalPlace_asIdeal_span p)
    _ = _ := by rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The rational prime is a uniformizer of its rational local ring. -/
theorem rationalLocalRing_irreducible_natCast (p : ℕ) [Fact p.Prime] :
    Irreducible (p : RationalLocalRing p) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (rationalLocalRing_maximalIdeal p)

private theorem rationalCompletion_irreducible_natCast (p : ℕ) [Fact p.Prime] :
    Irreducible (p : (rationalPlace p).adicCompletionIntegers ℚ) := by
  let v := rationalPlace p
  simpa only [map_natCast] using
    (v.irreducible_localizationToCompletionIntegers_iff (K := ℚ)).mpr
      (rationalLocalRing_irreducible_natCast p)

/-- At a rational prime, an integer prime to the residue characteristic
has normalized valuation one in the completion. -/
private theorem completion_valuation_of_not_dvd (p : ℕ) [Fact p.Prime] (n : ℤ)
    (h : ¬ (p : ℤ) ∣ n) :
    Valued.v (n : (rationalPlace p).adicCompletion ℚ) = 1 := by
  simpa using completion_intCast_valuation_eq p 0 n (by simp) (by simpa using h)

private theorem finite_quotient_rationalPlace (p : ℕ) [Fact p.Prime] :
    Finite (𝓞 ℚ ⧸ (rationalPlace p).asIdeal) := by
  have hres : (𝓞 ℚ ⧸ (rationalPlace p).asIdeal) ≃+* ZMod p := by
    let h := idealQuotientEquivZMod (rationalPlace p)
    rw [rationalPlace_norm p] at h
    exact h
  exact Finite.of_equiv (ZMod p) hres.symm.toEquiv

section Place

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

private theorem completedIntegral (e : WeierstrassCurve ℤ) (v : HeightOneSpectrum R) :
    ((e.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsIntegral
      (v.adicCompletionIntegers ℚ) := by
  refine ⟨⟨e.baseChange _, ?_⟩⟩
  ext <;> simp [WeierstrassCurve.baseChange]

variable [Ring.HasFiniteQuotients R]

/-- Express the completed-field Tamagawa factor using the normalized adic valuation. -/
theorem tamagawaNumberAt_adicValued (e : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum R) :
    e.tamagawaNumberAt v =
      (e.baseChange (v.adicCompletion ℚ)).tamagawaNumber
        (Valued.v : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ))) := by
  let F := v.adicCompletion ℚ
  let V : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
  let W := e.baseChange F
  rw [tamagawaNumberAt_def]
  convert W.tamagawaNumber_congr (ValuativeRel.valuation F)
    (ValuativeRel.isEquiv (ValuativeRel.valuation F) V) using 2
  dsimp only [W, WeierstrassCurve.baseChange]
  exact congrArg (fun f : ℚ →+* F => e.map f) (Subsingleton.elim _ _)

/-- Unit discriminant of the integral model gives Tamagawa factor one. -/
theorem tamagawaNumberAt_eq_one_of_unit_discriminant (e : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum R)
    (h : Valued.v (e.Δ : v.adicCompletion ℚ) = 1) :
    (e.baseChange ℚ).tamagawaNumberAt v = 1 := by
  let F := v.adicCompletion ℚ
  let V : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
  let S := v.adicCompletionIntegers ℚ
  let W := (e.baseChange ℚ).baseChange F
  let := completedIntegral e v
  have hΔ : W.Δ = (e.Δ : F) := by
    simp only [W, WeierstrassCurve.baseChange, map_Δ, eq_intCast, map_intCast]
  have hv : (IsDiscreteValuationRing.maximalIdeal S).valuation _ W.Δ = 1 := by
    rw [v.valuation_maximalIdeal_adicCompletionIntegers, hΔ, h]
  let : W.IsMinimal V.valuationSubring := isMinimal_of_valuation_Δ_eq_one S W hv
  let : W.HasGoodReduction V.valuationSubring := ⟨hv⟩
  rw [tamagawaNumberAt_adicValued]
  exact W.tamagawaNumber_eq_one_of_hasGoodReduction V

local instance (v : HeightOneSpectrum R) : Finite (R ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private theorem completedSymbol_eq_I (e : WeierstrassCurve ℤ) (v : HeightOneSpectrum R)
    [(e.baseChange ℚ).IsElliptic]
    (n : ℕ) (hn : 0 < n)
    (hd : Valued.v (e.Δ : v.adicCompletion ℚ) = WithZero.exp (-(n : ℤ)))
    (hc : Valued.v (e.c₄ : v.adicCompletion ℚ) = 1) :
    ((e.baseChange ℚ).baseChange (v.adicCompletion ℚ)).reductionSymbol
      (v.adicCompletionIntegers ℚ) = .I n := by
  let F := v.adicCompletion ℚ
  let S := v.adicCompletionIntegers ℚ
  let W := (e.baseChange ℚ).baseChange F
  let := completedIntegral e v
  have hΔ : W.Δ = (e.Δ : F) := by
    simp only [W, WeierstrassCurve.baseChange, map_Δ, eq_intCast, map_intCast]
  have hc₄ : W.c₄ = (e.c₄ : F) := by
    simp only [W, WeierstrassCurve.baseChange, map_c₄, eq_intCast, map_intCast]
  have hcval : (IsDiscreteValuationRing.maximalIdeal S).valuation _ W.c₄ = 1 := by
    rw [v.valuation_maximalIdeal_adicCompletionIntegers, hc₄, hc]
  let := isMinimal_of_valuation_c₄_eq_one S W hcval
  have hmul : W.HasMultiplicativeReduction S := by
    refine ⟨?_, hcval⟩
    rw [v.valuation_maximalIdeal_adicCompletionIntegers, hΔ, hd, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hminval := W.valuation_Δ_eq_exp_neg_of_isMinimal_smul S 1 (one_smul _ _)
  rw [v.valuation_maximalIdeal_adicCompletionIntegers, hΔ, hd] at hminval
  have hval : W.localMinimalDiscriminantValuation S = n := by
    exact_mod_cast neg_injective (WithZero.exp_injective hminval.symm)
  change W.reductionSymbol S = .I n
  rw [W.reductionSymbol_eq_I_of_hasMultiplicativeReduction (R := S), hval]

/-- Discriminant valuation one and unit c₄ give Tamagawa factor one at the completed place. -/
theorem tamagawaNumberAt_eq_one_of_valuation_I_one (e : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum R) [(e.baseChange ℚ).IsElliptic]
    (hd : Valued.v (e.Δ : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ))
    (hc : Valued.v (e.c₄ : v.adicCompletion ℚ) = 1) :
    (e.baseChange ℚ).tamagawaNumberAt v = 1 := by
  let F := v.adicCompletion ℚ
  let V : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
  let S := V.valuationSubring
  let W := (e.baseChange ℚ).baseChange F
  let : IsAdicComplete (IsLocalRing.maximalIdeal S) S :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := ℚ)).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  let : Finite (IsLocalRing.ResidueField S) := by
    change Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    infer_instance
  have hsymbol : W.reductionSymbol S = .I 1 := completedSymbol_eq_I e v 1 (by decide) hd hc
  obtain ⟨C, D, ϖ, _, hD, hϖ, hterminal⟩ := (W.reductionSymbol_eq_iff (R := S)).mp hsymbol
  have hspan : IsLocalRing.maximalIdeal S = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let : (C.baseChange F).IsElliptic := hD ▸ inferInstanceAs (D • W).IsElliptic
  have hlocal := (C.baseChange F).tamagawaNumber_eq_tateLocalIndex V hspan
    (by simpa only [integralModel_baseChange_self] using hterminal)
  rw [tamagawaNumberAt_adicValued]
  change W.tamagawaNumber V = 1
  rw [← W.tamagawaNumber_smul V D, hD, hlocal, integralModel_baseChange_self,
    tateLocalIndex_I_one]

end Place

/-- The rational-local completion map reflects the stopping conditions of Tate's algorithm. -/
theorem isTateTerminal_map_completion_iff (p : ℕ) [Fact p.Prime]
    (model : WeierstrassCurve (RationalLocalRing p)) (symbol : TauCeti.ReductionSymbol) :
    (model.map ((rationalPlace p).localizationToCompletionIntegers (K := ℚ))).IsTateTerminal
        (p : (rationalPlace p).adicCompletionIntegers ℚ) symbol ↔
      model.IsTateTerminal (p : RationalLocalRing p) symbol := by
  let v := rationalPlace p
  let f := v.localizationToCompletionIntegers (K := ℚ)
  have hdvd (n : ℕ) (x : RationalLocalRing p) :
      f (p : RationalLocalRing p) ^ n ∣ f x ↔ (p : RationalLocalRing p) ^ n ∣ x := by
    rw [← map_pow]
    exact v.localizationToCompletionIntegers_dvd_iff (K := ℚ)
  simpa only [map_natCast] using (isTateTerminal_map_iff f hdvd (W := model) (s := symbol))

/-- A rational change to a terminal equation over the rational local ring computes the
intrinsic Tamagawa number after mapping the equation to the completed local integers. -/
theorem tamagawaNumberAt_eq_tateLocalIndex_of_local_terminal
    (e : WeierstrassCurve ℚ) [e.IsElliptic] (p : ℕ) [Fact p.Prime]
    (D : WeierstrassCurve.VariableChange ℚ) (model : WeierstrassCurve (RationalLocalRing p))
    (hchange : D • e = model.baseChange ℚ) (symbol : TauCeti.ReductionSymbol)
    (hterminal : model.IsTateTerminal (p : RationalLocalRing p) symbol) :
    e.tamagawaNumberAt (rationalPlace p) =
      (model.map ((rationalPlace p).localizationToCompletionIntegers (K := ℚ))).tateLocalIndex
        (p : (rationalPlace p).adicCompletionIntegers ℚ) symbol := by
  let v := rationalPlace p
  let F := v.adicCompletion ℚ
  let V : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
  let S := V.valuationSubring
  let f : RationalLocalRing p →+* S := v.localizationToCompletionIntegers (K := ℚ)
  let C : WeierstrassCurve S := model.map f
  let W := e.baseChange F
  let : IsAdicComplete (IsLocalRing.maximalIdeal S) S :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := ℚ)).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  let : Finite (IsLocalRing.ResidueField S) := by
    change Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    infer_instance
  have hS : (ValuativeRel.valuation F).valuationSubring = S :=
    (Valuation.isEquiv_iff_valuationSubring (ValuativeRel.valuation F) V).mp
      (ValuativeRel.isEquiv (ValuativeRel.valuation F) V)
  let : HenselianLocalRing S := hS ▸ TauCeti.henselianLocalRing_valuationSubring F
  have hϖ : Irreducible (p : S) := rationalCompletion_irreducible_natCast p
  have hspan : IsLocalRing.maximalIdeal S = Ideal.span {(p : S)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : S)).mp hϖ
  have hterminalC : C.IsTateTerminal (p : S) symbol :=
    (isTateTerminal_map_completion_iff p model symbol).mpr hterminal
  have hD : (D.baseChange F) • W = C.baseChange F := by
    rw [baseChange_smul_baseChange F, hchange]
    change (model.map (algebraMap (RationalLocalRing p) ℚ)).map (algebraMap ℚ F) =
      (model.map f).map (algebraMap S F)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    have hmap := (v.algebraMap_comp_localizationToCompletionIntegers (K := ℚ)).symm
    refine congrArg model.map (Eq.trans ?_ hmap)
    exact congrArg (fun g : ℚ →+* F => g.comp (algebraMap (RationalLocalRing p) ℚ))
      (Subsingleton.elim _ _)
  let : (C.baseChange F).IsElliptic :=
    hD ▸ inferInstanceAs ((D.baseChange F) • W).IsElliptic
  have hlocal := (C.baseChange F).tamagawaNumber_eq_tateLocalIndex V hspan
    (by simpa only [integralModel_baseChange_self] using hterminalC)
  rw [tamagawaNumberAt_adicValued]
  change W.tamagawaNumber V = C.tateLocalIndex (p : S) symbol
  rw [← W.tamagawaNumber_smul V (D.baseChange F), hD, hlocal,
    integralModel_baseChange_self]

/-- A supplied integer terminal equation suffices for the shared rational-local transport. -/
private theorem tamagawaNumberAt_eq_tateLocalIndex_of_terminal
    (e : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [(e.baseChange ℚ).IsElliptic] (D : WeierstrassCurve.VariableChange ℤ)
    (symbol : TauCeti.ReductionSymbol)
    (hterminal : (D • e).IsTateTerminal (p : ℤ) symbol) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) =
      ((D • e).map
        (algebraMap ℤ ((rationalPlace p).adicCompletionIntegers ℚ))).tateLocalIndex
          (p : (rationalPlace p).adicCompletionIntegers ℚ) symbol := by
  let v := rationalPlace p
  let A := RationalLocalRing p
  let f := v.localizationToCompletionIntegers (K := ℚ)
  let C := (D • e).baseChange A
  have hD : (D.baseChange ℚ) • (e.baseChange ℚ) = C.baseChange ℚ := by
    rw [baseChange_smul_baseChange ℚ]
    change (D • e).map (algebraMap ℤ ℚ) =
      ((D • e).map (algebraMap ℤ A)).map (algebraMap A ℚ)
    rw [WeierstrassCurve.map_map]
    exact congrArg (D • e).map (Subsingleton.elim _ _)
  have hterminalC : C.IsTateTerminal (p : A) symbol := by
    let g := Int.castRingHom A
    have hϖ := rationalLocalRing_irreducible_natCast p
    have hdvd := (Fact.out : p.Prime).pow_dvd_intCast_iff
      (.of_ne_zero hϖ.ne_zero) hϖ.not_isUnit
    have hc : C = (D • e).map g := congrArg (D • e).map (Subsingleton.elim _ _)
    rw [hc, ← map_natCast g p, isTateTerminal_map_iff g
      (fun n x => by simpa [g] using hdvd n x)]
    exact hterminal
  have hcomp : C.map f = (D • e).map (algebraMap ℤ (v.adicCompletionIntegers ℚ)) := by
    rw [show C = (D • e).map (algebraMap ℤ A) from rfl, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hcomp]
  exact tamagawaNumberAt_eq_tateLocalIndex_of_local_terminal _ p _ C hD symbol hterminalC

/-- A supplied tame type II terminal change gives the intrinsic factor one.
The displayed scale-one change is checked exactly; this theorem discovers no
normalization. -/
theorem tamagawaNumberAt_eq_one_of_typeII_shift (e : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (shift : TamagawaTypeIIShift) (hcheck : checkTameTypeII e p shift = true) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 1 := by
  have h' : 3 < p ∧ (p : ℤ) ∣ (typeIIChange shift • e).b₂ ∧
      (p : ℤ) ∣ (typeIIChange shift • e).a₃ ∧
      (p : ℤ) ∣ (typeIIChange shift • e).a₄ ∧
      (p : ℤ) ∣ (typeIIChange shift • e).a₆ ∧
      ¬ (p : ℤ) ^ 2 ∣ (typeIIChange shift • e).a₆ := by
    simpa [checkTameTypeII] using hcheck
  have hterminal : (typeIIChange shift • e).IsTateTerminal (p : ℤ) .II := by
    rw [isTateTerminal_II]
    exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
  calc
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) =
        ((typeIIChange shift • e).map
          (algebraMap ℤ ((rationalPlace p).adicCompletionIntegers ℚ))).tateLocalIndex
            (p : (rationalPlace p).adicCompletionIntegers ℚ) .II :=
      tamagawaNumberAt_eq_tateLocalIndex_of_terminal e p (typeIIChange shift) .II hterminal
    _ = 1 := tateLocalIndex_II

/-- A terminal predicate on an integer equation transfers to the completed
integer ring when the rational prime remains its uniformizer. -/
private theorem isTateTerminal_baseChange_int {R : Type*} [CommRing R] [IsDomain R]
    (e : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hϖ : Irreducible (p : R)) {symbol : TauCeti.ReductionSymbol}
    (h : e.IsTateTerminal (p : ℤ) symbol) :
    (e.baseChange R).IsTateTerminal (p : R) symbol := by
  let f := Int.castRingHom R
  have hdvd := (Fact.out : p.Prime).pow_dvd_intCast_iff
    (.of_ne_zero hϖ.ne_zero) hϖ.not_isUnit
  change (e.map f).IsTateTerminal (p : R) symbol
  rw [← map_natCast f p, isTateTerminal_map_iff _ fun n x => by simpa [f] using hdvd n x]
  exact h

private theorem cast_divisor_mul_quotient {R : Type*} [CommRing R] {p k : ℕ} {x : ℤ}
    (h : (p : ℤ) ^ k ∣ x) :
    (x : R) = (p : R) ^ k * ((x / (p : ℤ) ^ k : ℤ) : R) := by
  rw [← Int.cast_natCast p, ← Int.cast_pow, ← Int.cast_mul, mul_comm,
    Int.ediv_mul_cancel_of_dvd h]

private theorem map_residue_intCast {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ}
    (f : IsLocalRing.ResidueField R ≃+* ZMod p) (x : ℤ) :
    f (IsLocalRing.residue R (x : R)) = (x : ZMod p) :=
  map_intCast (f.toRingHom.comp (IsLocalRing.residue R)) x

/-- The completed type IV Tate root condition is equivalent to a root of the
derived finite quadratic. Its coefficients are the quotients of the submitted
terminal model, not separately trusted payload values. -/
private theorem hasTateYRoot_iff_typeIVResiduePolynomial
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (p : ℕ)
    (f : IsLocalRing.ResidueField R ≃+* ZMod p) (e : WeierstrassCurve ℤ)
    (hspan : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (hp : (p : R) ≠ 0) (h₃ : (p : ℤ) ∣ e.a₃) (h₆ : (p : ℤ) ^ 2 ∣ e.a₆) :
    (e.baseChange R).HasTateYRoot (p : R) 1 ↔
      ∃ y : ZMod p, typeIVResiduePolynomial e p y = 0 := by
  have ha₃ : (e.baseChange R).a₃ = (p : R) ^ 1 * ((e.a₃ / (p : ℤ) : ℤ) : R) := by
    change (e.a₃ : R) = _
    simpa only [pow_one] using
      cast_divisor_mul_quotient (R := R) (k := 1) (by simpa using h₃)
  have ha₆ : (e.baseChange R).a₆ = (p : R) ^ 2 * ((e.a₆ / (p : ℤ) ^ 2 : ℤ) : R) := by
    change (e.a₆ : R) = _
    exact cast_divisor_mul_quotient h₆
  rw [hasTateYRoot_iff_exists_residue_root hspan hp ha₃ ha₆]
  refine f.toEquiv.exists_congr fun y => ?_
  rw [← f.map_eq_zero_iff]
  simp only [map_sub, map_add, map_mul, map_pow, map_residue_intCast,
    typeIVResiduePolynomial]
  rfl

/-- Euler's nonsquare certificate excludes roots of the type IV quadratic over
an odd prime field. -/
private theorem no_typeIV_residue_root_of_euler_power (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (b₃ b₆ : ℤ)
    (hpow : ((b₃ ^ 2 + 4 * b₆ : ℤ) : ZMod p) ^ ((p - 1) / 2) = -1) :
    ¬ ∃ y : ZMod p, y ^ 2 + (b₃ : ZMod p) * y - (b₆ : ZMod p) = 0 := by
  rintro ⟨y, hy⟩
  let d : ZMod p := ((b₃ ^ 2 + 4 * b₆ : ℤ) : ZMod p)
  let z : ZMod p := 2 * y + (b₃ : ZMod p)
  have hdisc : ((b₃ ^ 2 + 4 * b₆ : ℤ) : ZMod p) =
      (b₃ : ZMod p) ^ 2 + 4 * (b₆ : ZMod p) := by push_cast; ring
  have hsq : z ^ 2 = d := by
    dsimp [z, d]
    calc
      (2 * y + (b₃ : ZMod p)) ^ 2 =
          4 * (y ^ 2 + (b₃ : ZMod p) * y - (b₆ : ZMod p)) +
            ((b₃ ^ 2 + 4 * b₆ : ℤ) : ZMod p) := by rw [hdisc]; ring
      _ = ((b₃ ^ 2 + 4 * b₆ : ℤ) : ZMod p) := by rw [hy]; ring
  have hpodd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have hodd : p / 2 = (p - 1) / 2 := by obtain ⟨k, hk⟩ := hpodd; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hcharValue : quadraticChar (ZMod p) d = -1 := by
    have hpowD : d ^ ((p - 1) / 2) = -1 := by simpa [d] using hpow
    have hd : d ≠ 0 := by
      intro hz
      rw [hz] at hpowD
      have hexp : 0 < (p - 1) / 2 := by omega
      rw [zero_pow hexp.ne'] at hpowD
      norm_num at hpowD
    have hpowNe : d ^ (Fintype.card (ZMod p) / 2) ≠ 1 := by
      rw [ZMod.card, hodd, hpowD]
      have hne : (-1 : ZMod p) ≠ 1 := by
        have : Fact (2 < p) := ⟨by omega⟩
        exact ZMod.neg_one_ne_one
      exact hne
    rw [quadraticChar_eq_pow_of_char_ne_two hchar hd, ite_eq_right hpowNe]
  have hnotSquare : ¬ IsSquare d :=
    (quadraticChar_neg_one_iff_not_isSquare).mp hcharValue
  exact hnotSquare ⟨z, by simpa [pow_two] using hsq.symm⟩

/-- At multiplicative reduction with discriminant valuation two, the intrinsic
Tamagawa number is two in both splitting cases. -/
theorem tamagawaNumberAt_eq_two_of_valuation_I_two (e : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (hd : Valued.v (e.Δ : (rationalPlace p).adicCompletion ℚ) = WithZero.exp (-2 : ℤ))
    (hc : Valued.v (e.c₄ : (rationalPlace p).adicCompletion ℚ) = 1) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 2 := by
  let v := rationalPlace p
  let F := v.adicCompletion ℚ
  let V : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
  let S := V.valuationSubring
  let W := (e.baseChange ℚ).baseChange F
  let : IsAdicComplete (IsLocalRing.maximalIdeal S) S :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := ℚ)).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  let : Finite (IsLocalRing.ResidueField S) := by
    change Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    infer_instance
  have hsymbol : W.reductionSymbol S = .I 2 := completedSymbol_eq_I e v 2 (by decide) hd hc
  obtain ⟨C, D, ϖ, _, hD, hϖ, hterminal⟩ := (W.reductionSymbol_eq_iff (R := S)).mp hsymbol
  have hspan : IsLocalRing.maximalIdeal S = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let : (C.baseChange F).IsElliptic := hD ▸ inferInstanceAs (D • W).IsElliptic
  have hlocal := (C.baseChange F).tamagawaNumber_eq_tateLocalIndex V hspan
    (by simpa only [integralModel_baseChange_self] using hterminal)
  have hindex : C.tateLocalIndex ϖ (.I 2) = 2 := by
    by_cases hroot : C.HasTateTangentRoot ϖ
    · simpa using (tateLocalIndex_I_add_one_of_hasTateTangentRoot hroot 1)
    · simpa using (tateLocalIndex_I_add_one_of_not_hasTateTangentRoot hroot 1)
  rw [tamagawaNumberAt_adicValued]
  change W.tamagawaNumber V = 2
  rw [← W.tamagawaNumber_smul V D, hD, hlocal, integralModel_baseChange_self,
    hindex]

/-- A supplied integral variable change whose model satisfies Tate's terminal
type III divisibilities gives intrinsic Tamagawa factor two. The only input is
the exact checked terminal model; no classification from invariant valuations
is asserted. -/
theorem tamagawaNumberAt_eq_two_of_typeIII_shift (e : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (D : WeierstrassCurve.VariableChange ℤ)
    (hb₂ : (p : ℤ) ∣ (D • e).b₂)
    (ha₃ : (p : ℤ) ∣ (D • e).a₃)
    (ha₄ : (p : ℤ) ∣ (D • e).a₄)
    (ha₆ : (p : ℤ) ^ 2 ∣ (D • e).a₆)
    (hb₈ : ¬ (p : ℤ) ^ 3 ∣ (D • e).b₈) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 2 := by
  have hterminal : (D • e).IsTateTerminal (p : ℤ) .III := by
    rw [isTateTerminal_III]
    exact ⟨hb₂, ha₃, ha₄, ha₆, hb₈⟩
  calc
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) =
        ((D • e).map
          (algebraMap ℤ ((rationalPlace p).adicCompletionIntegers ℚ))).tateLocalIndex
            (p : (rationalPlace p).adicCompletionIntegers ℚ) .III :=
      tamagawaNumberAt_eq_tateLocalIndex_of_terminal e p D .III hterminal
    _ = 2 := tateLocalIndex_III

/-- The supplied type IV translation and residue certificate determine the
intrinsic local factor: three for a checked root, one for a checked nonsplit
Euler value. No root or normalization is discovered by this theorem. -/
theorem tamagawaNumberAt_eq_typeIV_of_evidence (e : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (evidence : TamagawaTypeIVEvidence) (hcheck : checkTameTypeIV e p evidence = true) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) =
      match evidence.residue with
      | .root _ => 3
      | .nonsplitEulerPower _ => 1 := by
  let D := typeIVChange evidence
  let A := D • e
  let v := rationalPlace p
  let S := v.adicCompletionIntegers ℚ
  let hϖ : Irreducible (p : S) := rationalCompletion_irreducible_natCast p
  let f := completionResidueEquiv p
  have hspan : IsLocalRing.maximalIdeal S = Ideal.span {(p : S)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : S)).mp hϖ
  cases he : evidence.residue with
  | root y =>
    have hcheck' :
        (decide (3 < p ∧ (p : ℤ) ∣ A.b₂ ∧ (p : ℤ) ∣ A.a₃ ∧
          (p : ℤ) ∣ A.a₄ ∧ (p : ℤ) ^ 2 ∣ A.a₆ ∧
          (p : ℤ) ^ 3 ∣ A.b₈ ∧ ¬ (p : ℤ) ^ 3 ∣ A.b₆) &&
        decide (y < p ∧ typeIVResiduePolynomial A p (y : ZMod p) = 0)) = true := by
      simp only [checkTameTypeIV, typeIVChange, he] at hcheck
      exact hcheck
    rcases Bool.and_eq_true_iff.mp hcheck' with ⟨ht, hroot⟩
    have ht' : 3 < p ∧ (p : ℤ) ∣ A.b₂ ∧ (p : ℤ) ∣ A.a₃ ∧
        (p : ℤ) ∣ A.a₄ ∧ (p : ℤ) ^ 2 ∣ A.a₆ ∧
        (p : ℤ) ^ 3 ∣ A.b₈ ∧ ¬ (p : ℤ) ^ 3 ∣ A.b₆ := of_decide_eq_true ht
    have hroot' : y < p ∧ typeIVResiduePolynomial A p (y : ZMod p) = 0 :=
      of_decide_eq_true hroot
    have hterminalInt : A.IsTateTerminal (p : ℤ) .IV := by
      rw [isTateTerminal_IV]
      exact ⟨ht'.2.1, ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1,
        ht'.2.2.2.2.2.1, ht'.2.2.2.2.2.2⟩
    have hrootIff := hasTateYRoot_iff_typeIVResiduePolynomial p f A hspan hϖ.ne_zero
      ht'.2.2.1 ht'.2.2.2.2.1
    have hrootTate : (A.baseChange S).HasTateYRoot (p : S) 1 :=
      hrootIff.mpr ⟨(y : ZMod p), hroot'.2⟩
    calc
      (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) =
          (A.baseChange S).tateLocalIndex (p : S) .IV :=
        tamagawaNumberAt_eq_tateLocalIndex_of_terminal e p D .IV hterminalInt
      _ = 3 := tateLocalIndex_IV_of_hasTateYRoot hrootTate
  | nonsplitEulerPower value =>
    have hcheck' :
        (decide (3 < p ∧ (p : ℤ) ∣ A.b₂ ∧ (p : ℤ) ∣ A.a₃ ∧
          (p : ℤ) ∣ A.a₄ ∧ (p : ℤ) ^ 2 ∣ A.a₆ ∧
          (p : ℤ) ^ 3 ∣ A.b₈ ∧ ¬ (p : ℤ) ^ 3 ∣ A.b₆) &&
        decide (value + 1 = p ∧
          (((A.a₃ / (p : ℤ)) ^ 2 + 4 * (A.a₆ / (p : ℤ) ^ 2) : ℤ) : ZMod p) ^
            ((p - 1) / 2) = -1)) = true := by
      simp only [checkTameTypeIV, typeIVChange, he] at hcheck
      exact hcheck
    rcases Bool.and_eq_true_iff.mp hcheck' with ⟨ht, heuler⟩
    have ht' : 3 < p ∧ (p : ℤ) ∣ A.b₂ ∧ (p : ℤ) ∣ A.a₃ ∧
        (p : ℤ) ∣ A.a₄ ∧ (p : ℤ) ^ 2 ∣ A.a₆ ∧
        (p : ℤ) ^ 3 ∣ A.b₈ ∧ ¬ (p : ℤ) ^ 3 ∣ A.b₆ := of_decide_eq_true ht
    have heuler' : value + 1 = p ∧
        (((A.a₃ / (p : ℤ)) ^ 2 + 4 * (A.a₆ / (p : ℤ) ^ 2) : ℤ) : ZMod p) ^
          ((p - 1) / 2) = -1 := of_decide_eq_true heuler
    have hterminalInt : A.IsTateTerminal (p : ℤ) .IV := by
      rw [isTateTerminal_IV]
      exact ⟨ht'.2.1, ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1,
        ht'.2.2.2.2.2.1, ht'.2.2.2.2.2.2⟩
    have hrootIff := hasTateYRoot_iff_typeIVResiduePolynomial p f A hspan hϖ.ne_zero
      ht'.2.2.1 ht'.2.2.2.2.1
    have hnotRootFinite : ¬ ∃ y : ZMod p, typeIVResiduePolynomial A p y = 0 :=
      no_typeIV_residue_root_of_euler_power p ht'.1 (A.a₃ / (p : ℤ))
        (A.a₆ / (p : ℤ) ^ 2) heuler'.2
    have hnotRootTate : ¬ (A.baseChange S).HasTateYRoot (p : S) 1 :=
      fun hroot => hnotRootFinite (hrootIff.mp hroot)
    calc
      (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) =
          (A.baseChange S).tateLocalIndex (p : S) .IV :=
        tamagawaNumberAt_eq_tateLocalIndex_of_terminal e p D .IV hterminalInt
      _ = 1 := tateLocalIndex_IV_of_not_hasTateYRoot hnotRootTate

/-- The intrinsic local Tamagawa number is one at a good prime of the
checked model. The point-group index is taken over the completion. -/
theorem tamagawaNumberAt_eq_one_of_good_prime (e : WeierstrassCurve ℤ) (p : ℕ)
    [Fact p.Prime] (hd : ¬ (p : ℤ) ∣ e.Δ) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 1 :=
  tamagawaNumberAt_eq_one_of_unit_discriminant e (rationalPlace p)
    (completion_valuation_of_not_dvd p e.Δ hd)

/-- At multiplicative reduction with discriminant valuation one, the
intrinsic Tamagawa number is one in both splitting cases. -/
theorem tamagawaNumberAt_eq_one_of_multiplicative_index_one (e : WeierstrassCurve ℤ) (p : ℕ)
    [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (hd : (p : ℤ) ∣ e.Δ)
    (hd₂ : ¬ (p : ℤ) ^ 2 ∣ e.Δ) (hc : ¬ (p : ℤ) ∣ e.c₄) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 1 :=
  tamagawaNumberAt_eq_one_of_valuation_I_one e (rationalPlace p)
    (by simpa using completion_intCast_valuation_eq p 1 e.Δ (by simpa using hd) hd₂)
    (completion_valuation_of_not_dvd p e.c₄ hc)

/-- Discriminant valuation two and unit c₄ give multiplicative reduction of
type `I₂`, whose local index is two in either splitting case. -/
theorem tamagawaNumberAt_eq_two_of_multiplicative_index_two (e : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (hd₂ : (p : ℤ) ^ 2 ∣ e.Δ) (hd₃ : ¬ (p : ℤ) ^ 3 ∣ e.Δ)
    (hc : ¬ (p : ℤ) ∣ e.c₄) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 2 :=
  tamagawaNumberAt_eq_two_of_valuation_I_two e p
    (by simpa using completion_intCast_valuation_eq p 2 e.Δ (by simpa using hd₂) hd₃)
    (completion_valuation_of_not_dvd p e.c₄ hc)

/-- The finite support test implies that the intrinsic Tamagawa factor is one. -/
theorem supportsTamagawaOne_correct (e : WeierstrassCurve ℤ) (p : ℕ)
    [Fact p.Prime] [(e.baseChange ℚ).IsElliptic]
    (h : supportsTamagawaOne e p = true) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = 1 := by
  simp only [supportsTamagawaOne, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hd | ⟨hd, hd₂, hc⟩
  · exact tamagawaNumberAt_eq_one_of_good_prime e p hd
  · exact tamagawaNumberAt_eq_one_of_multiplicative_index_one e p hd hd₂ hc

/-- Every non-`none` result of the supported Tamagawa computation is the
intrinsic local Tamagawa number at the completed place. -/
private theorem tamagawaExpected_base_correct (e : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [(e.baseChange ℚ).IsElliptic] {shift : Option TamagawaTypeIIIShift}
    {typeIV : Option TamagawaTypeIVEvidence} {value : ℕ}
    (h : tamagawaExpected? e p shift typeIV = some value) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = value := by
  cases shift with
  | some shift =>
    cases typeIV with
    | some evidence => simp [tamagawaExpected?] at h
    | none =>
      by_cases ht : checkTameTypeIII e p shift = true
      · rw [tamagawaExpected?, ht] at h
        cases h
        have ht' : 3 < p ∧ (p : ℤ) ∣ (typeIIIChange shift • e).b₂ ∧
            (p : ℤ) ∣ (typeIIIChange shift • e).a₃ ∧
            (p : ℤ) ∣ (typeIIIChange shift • e).a₄ ∧
            (p : ℤ) ^ 2 ∣ (typeIIIChange shift • e).a₆ ∧
            ¬ (p : ℤ) ^ 3 ∣ (typeIIIChange shift • e).b₈ := by
          simpa [checkTameTypeIII] using ht
        exact tamagawaNumberAt_eq_two_of_typeIII_shift e p (typeIIIChange shift)
          ht'.2.1 ht'.2.2.1 ht'.2.2.2.1 ht'.2.2.2.2.1 ht'.2.2.2.2.2
      · simp [tamagawaExpected?, ht] at h
  | none =>
    cases typeIV with
    | some evidence =>
      by_cases ht : checkTameTypeIV e p evidence = true
      · rw [tamagawaExpected?, ht] at h
        cases h
        exact tamagawaNumberAt_eq_typeIV_of_evidence e p evidence ht
      · simp [tamagawaExpected?, ht] at h
    | none =>
      by_cases hs : supportsTamagawaOne e p = true
      · rw [tamagawaExpected?, hs] at h
        cases h
        exact supportsTamagawaOne_correct e p hs
      · by_cases hm : multiplicativeIndexTwo e p = true
        · have hsf : supportsTamagawaOne e p = false := Bool.eq_false_of_not_eq_true hs
          rw [tamagawaExpected?, hsf, hm] at h
          cases h
          have hm' : (p : ℤ) ^ 2 ∣ e.Δ ∧ ¬ (p : ℤ) ^ 3 ∣ e.Δ ∧
              ¬ (p : ℤ) ∣ e.c₄ := by
            simpa [multiplicativeIndexTwo] using hm
          exact tamagawaNumberAt_eq_two_of_multiplicative_index_two e p
            hm'.1 hm'.2.1 hm'.2.2
        · have hsf : supportsTamagawaOne e p = false := Bool.eq_false_of_not_eq_true hs
          have hmf : multiplicativeIndexTwo e p = false := Bool.eq_false_of_not_eq_true hm
          simp [tamagawaExpected?, hsf, hmf] at h

/-- Every supported result, including a supplied tame type II terminal change,
is the intrinsic local Tamagawa number. -/
theorem tamagawaExpected_correct (e : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [(e.baseChange ℚ).IsElliptic] {shift : Option TamagawaTypeIIIShift}
    {typeIV : Option TamagawaTypeIVEvidence} {typeII : Option TamagawaTypeIIShift}
    {value : ℕ} (h : tamagawaExpected? e p shift typeIV typeII = some value) :
    (e.baseChange ℚ).tamagawaNumberAt (rationalPlace p) = value := by
  cases typeII with
  | none =>
    exact tamagawaExpected_base_correct e p (by simpa [tamagawaExpected?] using h)
  | some shiftII =>
    cases shift with
    | some _ => simp [tamagawaExpected?] at h
    | none =>
      cases typeIV with
      | some _ => simp [tamagawaExpected?] at h
      | none =>
        by_cases hcheck : checkTameTypeII e p shiftII = true
        · rw [tamagawaExpected?, hcheck] at h
          cases h
          exact tamagawaNumberAt_eq_one_of_typeII_shift e p shiftII hcheck
        · simp [tamagawaExpected?, hcheck] at h

set_option backward.isDefEq.respectTransparency.types false in
private theorem integerPlaceValuation_eq (v : HeightOneSpectrum ℤ) (p k : ℕ) (n : ℤ)
    (hp : v.asIdeal = Ideal.span {(p : ℤ)}) (h : (p : ℤ) ^ k ∣ n)
    (hnext : ¬ (p : ℤ) ^ (k + 1) ∣ n) :
    Valued.v (n : v.adicCompletion ℚ) = WithZero.exp (-(k : ℤ)) := by
  have hpow (j : ℕ) : v.intValuation n ≤ WithZero.exp (-(j : ℤ)) ↔ (p : ℤ) ^ j ∣ n := by
    rw [v.intValuation_le_pow_iff_mem, hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hlo : WithZero.exp (-((k + 1 : ℕ) : ℤ)) < v.intValuation n :=
    lt_of_not_ge fun ht => hnext ((hpow (k + 1)).mp ht)
  have hhi := (hpow k).mpr h
  have hne : v.intValuation n ≠ 0 := by
    intro hz
    rw [hz] at hlo
    exact not_lt_zero hlo
  have hv : Valued.v (n : v.adicCompletion ℚ) = v.intValuation n := by
    have he := v.valuedAdicCompletion_eq_valuation' (K := ℚ) (n : ℚ)
    have hf := v.valuation_of_algebraMap (K := ℚ) n
    change v.valuation ℚ (algebraMap ℤ ℚ n) = _ at hf
    have hi : algebraMap ℤ ℚ n = (n : ℚ) := by
      rw [algebraMap_int_eq]
      rfl
    rw [hi] at hf
    have hc := congrFun (v.algebraMap_adicCompletion (K := ℚ) (S := ℚ)) (n : ℚ)
    simp only [Function.comp_apply, Algebra.algebraMap_self_apply] at hc
    have hcast (f : ℚ →+* v.adicCompletion ℚ) : f (n : ℚ) = (n : v.adicCompletion ℚ) :=
      map_intCast f n
    rw [hcast] at hc
    exact (congrArg (fun x : v.adicCompletion ℚ => Valued.v x) hc).trans (he.trans hf)
  rw [hv, ← WithZero.exp_log hne]
  rw [← WithZero.exp_log hne] at hlo hhi
  have hlow := WithZero.exp_lt_exp.mp hlo
  have hhigh := WithZero.exp_le_exp.mp hhi
  congr 1
  omega


/-- A prime of `ℤ` with norm prime to the equation's discriminant contributes one. -/
theorem tamagawaNumberAt_eq_one_of_not_dvd_norm (e : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum ℤ) (h : ¬ (v.asIdeal.absNorm : ℤ) ∣ e.Δ) :
    (e.baseChange ℚ).tamagawaNumberAt v = 1 := by
  apply tamagawaNumberAt_eq_one_of_unit_discriminant
  simpa using integerPlaceValuation_eq v v.asIdeal.absNorm 0 e.Δ
    (Int.ideal_span_absNorm_eq_self _).symm (by simp) (by simpa using h)

/-- The intrinsic Tamagawa product is one when an exhaustive discriminant-prime
list passes the good-or-`I₁` local support test. -/
theorem tamagawaProduct_eq_one_of_supported_primes (e : WeierstrassCurve ℤ)
    [(e.baseChange ℚ).IsElliptic] (primes : List ℕ)
    (covers : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ e.Δ → p ∈ primes)
    (supported : primes.all (supportsTamagawaOne e) = true) :
    (e.baseChange ℚ).tamagawaProduct (R := ℤ) = 1 := by
  rw [WeierstrassCurve.tamagawaProduct_eq_prod _ ∅]
  · simp
  · intro v _
    let p := v.asIdeal.absNorm
    have hp : p.Prime := (Int.prime_absNorm v.asIdeal).mpr
      ((Ideal.prime_iff_isPrime v.ne_bot).mpr v.isPrime)
    have hspan : v.asIdeal = Ideal.span {(p : ℤ)} := (Int.ideal_span_absNorm_eq_self _).symm
    have localSupport : supportsTamagawaOne e p = true := by
      by_cases hd : (p : ℤ) ∣ e.Δ
      · exact List.all_eq_true.mp supported p (covers p hp hd)
      · simp [supportsTamagawaOne, hd]
    simp only [supportsTamagawaOne, Bool.or_eq_true, decide_eq_true_eq] at localSupport
    rcases localSupport with hd | ⟨hd, hd₂, hc⟩
    · apply tamagawaNumberAt_eq_one_of_unit_discriminant
      simpa using integerPlaceValuation_eq v p 0 e.Δ hspan (by simp) (by simpa using hd)
    · apply tamagawaNumberAt_eq_one_of_valuation_I_one
      · simpa using integerPlaceValuation_eq v p 1 e.Δ hspan (by simpa using hd) hd₂
      · simpa using integerPlaceValuation_eq v p 0 e.c₄ hspan (by simp) (by simpa using hc)

end VerifiedLmfdb.EllipticCurve
