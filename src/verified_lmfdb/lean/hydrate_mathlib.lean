/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

import Cache.Requests

/-! # Hydrate targeted Mathlib artifacts without a network request

Thin adapter over the pinned Mathlib cache APIs, matching the setup in
`Cache/Main.lean` (Arthur Paulino, Jon Eugster and Marcelo Lynch, Apache 2.0).
Unlike the upstream CLI's argument-free `unpack`, this includes explicitly
requested roots that need not be imported by the `Mathlib` umbrella.
-/

/-- Check compatibility and unpack only already downloaded, hash-linked artifacts.
The optional `--require-complete` refuses missing archives for the warm CI probe. -/
public def main (args : List String) : IO Unit := Cache.IO.CacheM.run do
  Cache.Requests.checkForToolchainMismatch
  Cache.Requests.checkForManifestMismatch
  let complete := args.contains "--require-complete"
  let modules := args.filter (· != "--require-complete")
  if modules.isEmpty then throw <| IO.userError "Expected explicit Mathlib cache roots"
  let roots ← Cache.IO.parseArgs ("unpack" :: modules)
  let memo ← Cache.Hashing.getHashMemo roots
  let hashes ← memo.filterByRootModules roots.keys
  Cache.IO.unpackCache hashes false
  if complete then
    let missing ← hashes.filterExists false
    unless missing.isEmpty do
      throw <| IO.userError s!"Missing {missing.size} targeted archives"
