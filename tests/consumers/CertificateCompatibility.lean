/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Analytic
import VerifiedLmfdb.Verification.ArtifactCheck
import VerifiedLmfdb.NumericalRank

/-! Compatibility projections remain available from the established imports. -/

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

example : DecidableEq Artifacts.Request := instDecidableEqRequest

example : Repr NumericalRanks.Artifact := instReprArtifact_1

example : DecidableEq EllipticCurve.CentralResult := instDecidableEqCentralResult
