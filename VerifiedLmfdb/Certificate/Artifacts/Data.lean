/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Artifacts.Primitives
public import VerifiedLmfdb.Certificate.Witnesses.ArtifactData
public import VerifiedLmfdb.Certificate.Artifacts.Contracts
public import VerifiedLmfdb.Certificate.Witnesses.Analytic
public import VerifiedLmfdb.Certificate.Support.WeierstrassInstances

/-! Compatibility imports for exact artifact records. -/

public section

export VerifiedLmfdb.Artifacts (
  instReprSettings instDecidableEqSettings
  instReprNormalization instDecidableEqNormalization
  instReprSubject instDecidableEqSubject
  instReprBuildIdentity instDecidableEqBuildIdentity
  instReprRequest instDecidableEqRequest
  instReprArtifact instDecidableEqArtifact
)
