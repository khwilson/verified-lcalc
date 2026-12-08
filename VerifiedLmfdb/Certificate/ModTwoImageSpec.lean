/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import VerifiedLmfdb.Certificate.ResidualImageLabels

/-! # The exact mod-two image proposition -/

@[expose] public section

namespace VerifiedLmfdb

/-- The four points killed by two and their exact matrix image in a suitable basis. -/
def ModTwoImageSpec (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic]
    (label : String) : Prop :=
  let E := curve.baseChange ℚ
  let K := E.Ψ₂Sq.SplittingField
  (fun [_decEq : DecidableEq K] =>
    let T := AddSubgroup.torsionBy (E.baseChange K).toAffine.Point ((2 : ℕ) : ℤ)
    letI : Module (ZMod 2) T := AddSubgroup.torsionBy.zmodModule
    Nat.card T = 4 ∧
    ∃ rows, residualImageLabelGenerators label = some (2, rows) ∧
      ∃ basis : Module.Basis (Fin 2) (ZMod 2) T, ∀ g,
        g ∈ residualImageReferenceGroup 2 rows ↔
          ∃ σ : K ≃ₐ[ℚ] K, ∀ P,
            basis.equivFun (Multiplicative.toAdd (E.torsionGaloisAction 2 σ) P) =
              Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) (basis.equivFun P))
    (_decEq := Classical.decEq K)

end VerifiedLmfdb
