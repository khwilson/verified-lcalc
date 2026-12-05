/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement

/-! # Opt-in full BSD assumption in analytic ranks zero and one over ℚ -/

public section

namespace VerifiedLmfdb.Assumptions

/-- Temporary assumption authorized on 2026-12-05. In analytic ranks zero and one,
the full BSD statement over `ℚ` and finiteness of Sha hold. Use the exact
leading-term theorem of *Exact Birch–Swinnerton-Dyer Formula from Low Selmer
Corank* (2026-10-07, Theorem 1.1), together with the forward low-analytic-rank
comparison and the Kummer exact sequence, until this implication is formalized. -/
axiom birchSwinnertonDyer_of_analyticOrder_le_one
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U)
    (hr : analyticOrderAt F 1 ≤ (1 : ℕ∞)) :
    E.BirchSwinnertonDyer ∧ Finite E.sha

end VerifiedLmfdb.Assumptions
