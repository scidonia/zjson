/-
A concrete world and concrete phase inputs exercising the model, the golden
argument values, and the instantiated model theorems.

The golden values are deliberately non-uniform: `len = 3` versus `outn = 2`
distinguishes the source-span and decoded scan instances; the escape table has
two ordered entries; `sourceOf 0 = 1` and `sourceOf 1 = 2` exercise the map; the
three gap sites use distinct output cells; and `witnessWorldForm1` exercises the
line 391 `form == 1` branch.
-/
import Zjson.ParserProof.SourceModel.WalkBody
import Zjson.ParserProof.SourceModel.ScalarAt

namespace Zjson.ParserProof.SourceModel

open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.ParserProof.Consume

/-! ## The concrete world -/

/-- A concrete snapshot: win 100/64, xp 400/8 (two ordered entries),
scratch 500/128, ep 700/56 (entry value 1), doc 900/64, and twelve output cells.
`b = 900` is the pinned `doc` selection of the general `padded_base = false`
configuration. -/
def witnessWorld : World :=
  { bytes := fun i =>
      if i = 400 then 1 else if i = 404 then 2 else if i = 700 then 1 else 0
    ext := fun b =>
      match b with
      | .win => ⟨100, 64⟩
      | .xp => ⟨400, 8⟩
      | .scratch => ⟨500, 128⟩
      | .ep => ⟨700, 56⟩
      | .doc => ⟨900, 64⟩
      | .xjCell => ⟨200, 8⟩
      | .reasonCell => ⟨208, 4⟩
      | .offCell => ⟨216, 8⟩
      | .at319 => ⟨224, 8⟩
      | .sur319 => ⟨232, 8⟩
      | .outnCell => ⟨240, 8⟩
      | .errOffCell => ⟨248, 8⟩
      | .nc366 => ⟨256, 8⟩
      | .sur366 => ⟨264, 8⟩
      | .at391 => ⟨272, 8⟩
      | .sur391 => ⟨280, 8⟩
      | .hasErr707 => ⟨288, 4⟩
      | .gapOff707 => ⟨296, 8⟩
      | .hasErr735 => ⟨304, 4⟩
      | .gapOff735 => ⟨312, 8⟩
      | .hasErr744 => ⟨320, 4⟩
      | .gapOff744 => ⟨328, 8⟩
    bBase := 900, n := 6, nxp := 2, k := 0, quote := 0, close := 4,
    ixLen := 14, outnValue := 2, noncharAt := 1, form := 2, xjValue := 0,
    p := 0, sourceOf := fun i => if i = 1 then 2 else 1 }

/-- The same world with `form = 1`, exercising the line 391 source-span branch. -/
def witnessWorldForm1 : World := { witnessWorld with form := 1 }

/-- A `Nat` below two is zero or one. -/
private theorem nat_lt_two {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 => omega
#print axioms nat_lt_two

theorem witnessWorldWF : WorldWF witnessWorld where
  quoteLtClose := by decide
  closeLeN := by decide
  covers := by intro b; cases b <;> decide
  outnLeBody := by decide
  startAligned := by intro b; cases b <;> decide
  sep := by
    intro p; cases p <;>
      simp [SepPair.regions, witnessWorld, Region.disjoint, Region.end]
  bIsDocOrWin := by decide
  xjWord := by decide
  xjBound := by decide
  escapeSorted := by
    intro i j hij hj
    have hj' : j = 0 ∨ j = 1 := nat_lt_two hj
    rcases hj' with rfl | rfl
    · exfalso; omega
    · have hi : i = 0 := by omega
      rw [hi]; decide
  escapeCursor := by
    intro k hk hkn
    have hk' : k = 0 ∨ k = 1 := nat_lt_two hkn
    rcases hk' with rfl | rfl <;> decide
  epEntry := by decide
  sourceOfInBody := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 := nat_lt_two hi
    rcases hi' with rfl | rfl <;> decide
  u32Quote := by decide
  u32Close := by decide
  u64N := by decide
  u64Nxp := by decide
  u64P := by decide
  u64Outn := by decide
  u64NoncharAt := by decide
  ixLenLtMax := by decide
  bytesBound := by
    intro i
    by_cases h1 : i = 400
    · subst i; decide
    by_cases h2 : i = 404
    · subst i; decide
    by_cases h3 : i = 700
    · subst i; decide
    · simp [witnessWorld, h1, h2, h3]
#print axioms witnessWorldWF

theorem witnessWorldForm1WF : WorldWF witnessWorldForm1 where
  quoteLtClose := witnessWorldWF.quoteLtClose
  closeLeN := witnessWorldWF.closeLeN
  covers := witnessWorldWF.covers
  outnLeBody := witnessWorldWF.outnLeBody
  startAligned := witnessWorldWF.startAligned
  sep := witnessWorldWF.sep
  bIsDocOrWin := witnessWorldWF.bIsDocOrWin
  xjWord := witnessWorldWF.xjWord
  xjBound := witnessWorldWF.xjBound
  escapeSorted := witnessWorldWF.escapeSorted
  escapeCursor := witnessWorldWF.escapeCursor
  epEntry := witnessWorldWF.epEntry
  sourceOfInBody := witnessWorldWF.sourceOfInBody
  u32Quote := witnessWorldWF.u32Quote
  u32Close := witnessWorldWF.u32Close
  u64N := witnessWorldWF.u64N
  u64Nxp := witnessWorldWF.u64Nxp
  u64P := witnessWorldWF.u64P
  u64Outn := witnessWorldWF.u64Outn
  u64NoncharAt := witnessWorldWF.u64NoncharAt
  ixLenLtMax := witnessWorldWF.ixLenLtMax
  bytesBound := witnessWorldWF.bytesBound
#print axioms witnessWorldForm1WF

/-! ## Concrete phase inputs -/

def witnessBodyInput : BodyInput :=
  { base := { n := 6, ep := [1,1,1,1,1,1,1,1,1,1,1,1,1,1], xp := [1,1],
              nxp := 2, depthLimit := 520 },
    quote := 0, close := 4, isKey := false }

def witnessScalarInput : ScalarInput :=
  { base := { n := 6, ep := [1,1,1,1,1,1,1,1,1,1,1,1,1,1], xp := [1,1],
              nxp := 2, depthLimit := 520 },
    p := 0, ip := 1, k := 0 }

def witnessBodyState : PhaseState :=
  { doc := [0,0,0,0,0,0], win := [0,0,0,0,0,0], scratch := [], tape := [],
    count := 0, capacity := 4, anyHi := false, error := none, refusal := none }

def witnessScalarState : PhaseState := witnessBodyState

theorem witnessBodyPre : walkBodyContract.pre witnessBodyInput witnessBodyState := by
  refine ⟨?_, by decide, by decide⟩
  exact ⟨rfl, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
#print axioms witnessBodyPre

theorem witnessScalarPre :
    scalarAtContract.pre witnessScalarInput witnessScalarState := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  exact ⟨rfl, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
#print axioms witnessScalarPre

def witnessBodyRep : BodyWorldRep witnessBodyInput witnessWorld where
  quote := rfl
  close := rfl
  n := rfl

def witnessScalarRep : ScalarWorldRep witnessScalarInput witnessWorld where
  n := rfl
  p := rfl
  k := rfl
  ixLen := rfl

/-! ## Golden argument values -/

#guard (evalArgs witnessWorld.env (callExprs .validateBody308 false)) ==
  [100, 0, 4, 400, 200, 2, 208, 216]
#guard (evalArgs witnessWorld.env (callExprs .bodyScan319 false)) ==
  [101, 3, 224, 232]
#guard (evalArgs witnessWorld.env (callExprs .stringBody347 false)) ==
  [100, 6, 101, 3, 500, 240, 400, 200, 2, 248]
#guard (evalArgs witnessWorld.env (callExprs .bodyScan366 false)) ==
  [500, 2, 256, 264]
#guard (evalArgs witnessWorld.env (callExprs .sourceOffset373 false)) ==
  [100, 0, 4, 1]
#guard (evalArgs witnessWorld.env (callExprs .bodyScan391 true)) ==
  [101, 3, 272, 280]
#guard (evalArgs witnessWorld.env (callExprs .bodyScan391 false)) ==
  [500, 2, 272, 280]
#guard (evalArgs witnessWorld.env (callExprs .gapRecover707 false)) ==
  [900, 6, 700, 18446744073709551615, 0, 0, 288, 296]
#guard (evalArgs witnessWorld.env (callExprs .gapRecover735 false)) ==
  [900, 6, 700, 18446744073709551615, 0, 0, 304, 312]
#guard (evalArgs witnessWorld.env (callExprs .gapRecover744 false)) ==
  [900, 6, 700, 18446744073709551615, 0, 0, 320, 328]
#guard (callExprs .validateBody308 false).length == 8
#guard (callExprs .bodyScan319 false).length == 4
#guard (callExprs .stringBody347 false).length == 10
#guard (callExprs .sourceOffset373 false).length == 4
#guard (callExprs .gapRecover707 false).length == 8
#guard (sourceOffsetArg witnessWorld.env).decodedLen == 2
#guard (sourceOffsetArg witnessWorld.env).sourceOf 1 == 2
#guard (World.mem witnessWorld).word64 200 == 0
#guard (World.mem witnessWorld).word32 400 == 1
#guard (World.mem witnessWorld).word32 404 == 2
#guard (World.mem witnessWorld).word32 700 == 1
#guard (evalArgs witnessWorldForm1.env (callExprs .bodyScan391 true)) ==
  [101, 3, 272, 280]

/-! ## Instantiated model theorems -/

theorem witness_validateBody_outcome (hA : ExternalAssumptions) :
    ∃ m o, ValidateBodyOutcome (World.mem witnessWorld) m
      (validateBodyArg witnessWorld.env) o :=
  validateBody_model_outcome hA witnessWorld witnessBodyInput
    witnessBodyRep witnessWorldWF witnessBodyPre
#print axioms witness_validateBody_outcome

theorem witness_gapRecover_outcome (hA : ExternalAssumptions) :
    ∃ m o, GapRecoverOutcome (World.mem witnessWorld) m
      (gapRecover707Arg witnessWorld.env) o :=
  gapRecover707_model_outcome hA witnessWorld witnessScalarInput
    witnessScalarRep witnessWorldWF witnessScalarPre
#print axioms witness_gapRecover_outcome

end Zjson.ParserProof.SourceModel
