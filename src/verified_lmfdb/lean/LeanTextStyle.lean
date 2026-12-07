module

public meta import Lean.Linter.Init
public meta import Mathlib.Tactic.Linter.TextBased


/-!
# Run Mathlib's text linters on explicit source paths
-/

open Lean Mathlib.Linter.TextBased

/-- Lint the named files, optionally applying Mathlib's text fixes in a staging directory. -/
public meta def main (args : List String) : IO UInt32 := do
  let args ← match args with
    | "--directory" :: dir :: rest => do
      IO.Process.setCurrentDir dir
      pure rest
    | _ => pure args
  let (fix, files) := match args with
    | "--fix" :: rest => (true, rest)
    | _ => (false, args)
  let modules := files.toArray.map fun file =>
    ((System.FilePath.mk file).withExtension "").components.foldl Name.str Name.anonymous
  let opts : Lean.Linter.LinterOptions := ⟨{}, {}⟩
  let errors ← lintModules opts #[] modules .github fix
  let names ← modulesOSForbidden opts modules
  return if names == 0 && (fix || errors == 0) then 0 else 1
