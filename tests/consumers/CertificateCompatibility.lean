/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.Analytic
import VerifiedLmfdb.Verification.ArtifactCheck
import VerifiedLmfdb.Verification.NumericalRank

/-! Existing checker projections and canonical data instances survive shim deletion. -/

open VerifiedLmfdb

variable {bs : List Box}

example (c : Certificate bs) : scan bs = some c.rank := c.computed

variable {f : ℂ → ℂ} {center : ℂ}

example (c : AnalyticCertificate f center bs) : scan bs = some c.rank :=
  c.computed

variable {request : Artifacts.Request} (c : Artifacts.Checked request)

example : Artifacts.check request c.artifact = true := c.accepted

variable {numericalRequest : NumericalRanks.Request}
  (n : NumericalRanks.Checked numericalRequest)

example : NumericalRanks.check numericalRequest n.artifact = true := n.accepted

example : DecidableEq Artifacts.Request := Artifacts.instDecidableEqRequest

example : Repr NumericalRanks.Artifact := NumericalRanks.instReprArtifact

example : DecidableEq EllipticCurve.CentralResult := EllipticCurve.instDecidableEqCentralResult

example : Repr NumericalRanks.Request := NumericalRanks.instReprRequest
example : DecidableEq NumericalRanks.Artifact := NumericalRanks.instDecidableEqArtifact
example : Repr EllipticCurve.DerivativeResult := inferInstance
example : DecidableEq EllipticCurve.MinimalityWitness := inferInstance
example : Repr EllipticCurve.TateWitness := inferInstance
example : DecidableEq EllipticCurve.WildData := inferInstance
example : Repr DecimalEnclosureClaim := inferInstance
example : DecidableEq SpecialLValueClaim := inferInstance
