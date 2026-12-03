/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.ArtifactData
public import VerifiedLmfdb.Certificate.Artifacts.Data
public import VerifiedLmfdb.Certificate.Numerical.RankContracts
public import VerifiedLmfdb.Certificate.Witnesses.Analytic

/-! Compatibility imports for numerical-rank records. -/

@[expose] public section

/-- Compatibility name for the numerical-rank request representation. -/
abbrev instReprRequest_1 := VerifiedLmfdb.NumericalRanks.instReprRequest

/-- Compatibility name for decidable equality of numerical-rank requests. -/
abbrev instDecidableEqRequest_1 := VerifiedLmfdb.NumericalRanks.instDecidableEqRequest

/-- Compatibility name for the numerical-rank artifact representation. -/
abbrev instReprArtifact_1 := VerifiedLmfdb.NumericalRanks.instReprArtifact

/-- Compatibility name for decidable equality of numerical-rank artifacts. -/
abbrev instDecidableEqArtifact_1 := VerifiedLmfdb.NumericalRanks.instDecidableEqArtifact
