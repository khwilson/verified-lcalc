/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Numerics.EllipticCurve.CentralDefinitions
import VerifiedLmfdb.Numerics.EllipticCurve.DerivativeDefinitions
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Lean

/-!
# Opt-in comparison of Mathlib and existing exp/log enclosures

The exact inputs come from the checked 11.a1 central payload, the 37.a1
first-derivative payload and the 37.a1 and 389.a1 Mellin fixtures. The first two
cases compare the serialized derived values. The Mellin cases keep the recorded
tail allowances and report the width after applying the Fricke factor.

Run with `lake -f lakefile.certificates.lean lean tests/MathlibExpLogComparison.lean`
under the project's Lean build lock. Append `-- -Dtrace.profiler=true
-Dtrace.profiler.threshold=1` and read the `Kernel` spans for the named comparisons.
-/

namespace VerifiedLmfdbTests.MathlibExpLog

open VerifiedLmfdb VerifiedLmfdb.Numerics VerifiedLmfdb.EllipticCurve
open Inclusion Inclusion.IntervalDyadicReal

/-- Round a rational lower endpoint down and an upper endpoint up on the dyadic grid. -/
private def rationalIntervalToDyadic (lo hi : ℚ) (bits : ℕ) : Interval Dyadic :=
  ⟨(rat lo bits).lb, (rat hi bits).ub⟩

private theorem outward_mem {x : ℝ} {lo hi : ℚ} (bits : ℕ)
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) : x ∈ rationalIntervalToDyadic lo hi bits := by
  have left := (Interval.mem_map_iff _).mp (mem_iff_mem_map.mp (ratCast_mem lo bits))
  have right := (Interval.mem_map_iff _).mp (mem_iff_mem_map.mp (ratCast_mem hi bits))
  exact mem_iff_mem_map.mpr <| (Interval.mem_map_iff _).mpr
    ⟨fun a ha => (left.1 a ha).trans hlo, fun a ha => hhi.trans (right.2 a ha)⟩

/-- Read the two rational endpoints of a bounded dyadic interval. -/
private def dyadicIntervalToRational (I : Interval Dyadic) : Option RealInterval :=
  match I.lb, I.ub with
  | some lo, some hi => some (lo.toRat, hi.toRat)
  | _, _ => none

private theorem finiteRational_sound {I : Interval Dyadic} {x : ℝ} {bounds : RealInterval}
    (hx : x ∈ I) (h : dyadicIntervalToRational I = some bounds) : bounds.Contains x := by
  rcases I with ⟨_ | lo, _ | hi⟩ <;> cases h
  have hm := (Interval.mem_map_iff _).mp (mem_iff_mem_map.mp hx)
  exact ⟨hm.1 lo rfl, hm.2 hi rfl⟩

/-- Enclose the exponential of a rational interval when both output endpoints are finite. -/
private def mathlibExpBounds (lo hi : ℚ) (bits : ℕ) : Option RealInterval :=
  dyadicIntervalToRational (exp (rationalIntervalToDyadic lo hi bits) bits)

/-- A finite result encloses the exponential of every real argument between the inputs. -/
private theorem mathlibExpBounds_sound {lo hi : ℚ} {bits : ℕ} {bounds : RealInterval} {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ))
    (h : mathlibExpBounds lo hi bits = some bounds) : bounds.Contains (Real.exp x) :=
  finiteRational_sound (exp_mem (outward_mem bits hlo hhi) bits) h

/-- Enclose the logarithm of a rational input when both output endpoints are finite. -/
private def mathlibLogBounds (x : ℚ) (bits : ℕ) : Option RealInterval :=
  dyadicIntervalToRational (log (rat x bits) bits)

/-- A finite result encloses the real logarithm of the rational input. -/
private theorem mathlibLogBounds_sound {x : ℚ} {bits : ℕ} {bounds : RealInterval}
    (h : mathlibLogBounds x bits = some bounds) : bounds.Contains (Real.log (x : ℝ)) :=
  finiteRational_sound (log_mem bits (ratCast_mem x bits)) h

open Lean Elab Command in
run_cmd do
  for declaration in [``mathlibExpBounds_sound, ``mathlibLogBounds_sound] do
    for axiomName in ← liftTermElabM (Lean.collectAxioms declaration) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected exp/log comparison axiom in {declaration}: {axiomName}"

private def expChoice (alt : Bool) (lo hi : ℚ) (bits : ℕ) : Option (Dyadic × Dyadic) :=
  if alt then
    let interval := exp (rationalIntervalToDyadic lo hi bits) bits
    match interval.lb, interval.ub with
    | some lower, some upper => some (lower, upper)
    | _, _ => none
  else some (rationalExpDyadicBounds lo hi bits)

private def expRatChoice (alt : Bool) (lo hi : ℚ) (bits : ℕ) : Option RealInterval :=
  if alt then mathlibExpBounds lo hi bits else some (rationalExpBounds lo hi bits)

private def logChoice (alt : Bool) (x : ℚ) (bits : ℕ) : Option RealInterval :=
  if alt then mathlibLogBounds x bits else some (logBounds x 8 bits)

private def central (alt : Bool) : Option (ℚ × RealInterval) := do
  let a := alphaBounds 11 53
  let q ← expRatChoice alt (-a.1) (-a.1) 53
  let tail ← squareTailBound q.2 1
  let e ← expRatChoice alt (-a.2) (-a.1) 53
  return (q.2, (2 * e.1 - 2 * tail, 2 * e.2 + 2 * tail))

private def momentCell (altExp altLog : Bool) (order : ℕ) (cs : List ℤ)
    (a : RealInterval) (left right : ℚ) (bits : ℕ) : Option RealInterval := do
  let d ← expChoice altExp (-a.2 * right) (-a.1 * left) bits
  let q := Prod.map Dyadic.toRat Dyadic.toRat d
  let rem ← polynomialTailBound q.2 3 cs.length
  let poly := Prod.map Dyadic.toRat Dyadic.toRat (dyadicPolynomialBounds bits d cs)
  let partialSum := intervalMul q poly
  let f := (partialSum.1 - rem, partialSum.2 + rem)
  let l ← logChoice altLog left bits
  let u ← logChoice altLog right bits
  let logs := if order = 1 then (l.1, u.2) else (max 0 l.1 ^ order, max 0 u.2 ^ order)
  return roundInterval bits (intervalMul (right - left, right - left) (intervalMul logs f))

private def momentFinite (altExp altLog : Bool) (order : ℕ) (cs : List ℤ)
    (a : RealInterval) (bits steps cutoff : ℕ) : Option RealInterval := do
  let cells ← (List.range (steps * (cutoff - 1))).mapM fun (j : ℕ) =>
    momentCell altExp altLog order cs a (1 + (j : ℚ) / steps)
      (1 + ((j + 1 : ℕ) : ℚ) / steps) bits
  return sumIntervalBounds bits cells

private def first (altExp altLog : Bool) : Option (ℚ × RealInterval) := do
  let a := alphaBounds 37 53
  let q ← expRatChoice altExp (-a.1 * 8) (-a.1 * 8) 53
  if 8 * q.2 ≥ 1 then none else
    let finite ← momentFinite altExp altLog 1 [1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6] a 53 1 8
    return (16 / a.1 * q.2 / (1 - 8 * q.2), finite)

private def moments (altExp altLog : Bool) (conductor order bits cutoff : ℕ)
    (cs : List ℤ) (tail : ℚ) : Option RealInterval := do
  let a := alphaBounds conductor bits
  let t ← expRatChoice altExp (-a.1 * cutoff) (-a.1 * cutoff) bits
  if 8 * t.2 ≥ 1 ∨ 2 * (cutoff : ℚ) ^ order / a.1 * t.2 / (1 - 8 * t.2) > tail then none else
    let finite ← momentFinite altExp altLog order cs a bits 1 cutoff
    return (2 * (finite.1 - tail), 2 * (finite.2 + tail))

private def moment37 (e l : Bool) : Option RealInterval :=
  moments e l 37 1 24 16
    [1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6, -2, 2, 6, -4, 0, -12, 0, -4, 3, 10, 2, 0]
    (1 / 100000)

private def moment389 (e l : Bool) : Option RealInterval :=
  moments e l 389 2 24 40
    [1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -3, 10, 6, -4, -6, -2, 5, -6, 10, 8, -4, 0,
      4, 6, 4, -10, -6, -12, 4, 8, 8, 12, 15, 2, -8, -10, 6, 0, -3, -20, 12, -8, -3, 8, -2, 8]
    (1 / 25)

private def width (i : RealInterval) : Rat := i.2 - i.1
private def ordered (i : Option RealInterval) : Bool := i.any (fun i => i.1 < i.2)
private def summarize (i : Option (ℚ × RealInterval)) : Option (ℚ × ℚ) :=
  i.map (fun pair => (pair.1, width pair.2))

-- The first two groups report the tail input or bound and the corresponding width.
-- Each Mellin group reports current, exponential-only, logarithm-only, and both.
#eval summarize (central false)
#eval summarize (central true)
#eval summarize (first false false)
#eval summarize (first true false)
#eval summarize (first false true)
#eval summarize (first true true)
#eval (moment37 false false).map width
#eval (moment37 true false).map width
#eval (moment37 false true).map width
#eval (moment37 true true).map width
#eval (moment389 false false).map width
#eval (moment389 true false).map width
#eval (moment389 false true).map width
#eval (moment389 true true).map width

set_option maxRecDepth 100000 in
example : ((central false).map Prod.fst) = some (169336229459221 / 1125899906842624) :=
  by decide +kernel
set_option maxRecDepth 100000 in
example : ((first false false).map Prod.snd) =
    some (67275646462285 / 2251799813685248, 916571988775781 / 2251799813685248) :=
  by decide +kernel
set_option maxRecDepth 100000 in
private theorem centralCurrent : ordered ((central false).map Prod.snd) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem centralCandidate : ordered ((central true).map Prod.snd) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem firstCurrent : ordered ((first false false).map Prod.snd) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem firstCandidate : ordered ((first true true).map Prod.snd) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin37Current : ordered (moment37 false false) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin37Candidate : ordered (moment37 true true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin389Current : ordered (moment389 false false) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin389Candidate : ordered (moment389 true true) = true := by decide +kernel

set_option maxRecDepth 100000 in
example : ((central false).map Prod.snd) =
    some (366028917649787835048376743221 / 13418806384615817897124636393472,
      963345890145134125303004031503 / 1677350798076977237140579549184) := by decide +kernel
set_option maxRecDepth 100000 in
example : (central true).map Prod.snd ≠ (central false).map Prod.snd := by decide +kernel
set_option maxRecDepth 100000 in
example : first false true ≠ first false false := by decide +kernel
set_option maxRecDepth 100000 in
example : first true false ≠ first false false := by decide +kernel
set_option maxRecDepth 100000 in
private theorem firstOnlyExp : ordered ((first true false).map Prod.snd) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem firstOnlyLog : ordered ((first false true).map Prod.snd) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin37OnlyExp : ordered (moment37 true false) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin37OnlyLog : ordered (moment37 false true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin389OnlyExp : ordered (moment389 true false) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mellin389OnlyLog : ordered (moment389 false true) = true := by decide +kernel

set_option maxRecDepth 100000 in
example : (moment37 true true).any (fun i => 0 < i.1) = true := by decide +kernel
set_option maxRecDepth 100000 in
example : (moment389 true true).any (fun i => 0 < i.1) = true := by decide +kernel

end VerifiedLmfdbTests.MathlibExpLog
