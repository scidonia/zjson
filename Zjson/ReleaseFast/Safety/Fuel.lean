/-
# ReleaseFast safety: the termination measure and the root fuel bound

The ReleaseFast walk's row is the staged entry `StageRun a (.staged st)`'s
`stagedBase st` and `stagedState st`. `machineFuel (stagedBase st)` is
`2 * (st.n + 9) + 4` because `machineFuel base = 2 * (ep.length + 1) + 4` and
the staged entry array has `n + 8` slots. That root fuel is the value frame's
threshold at the staged array, `valueFuelAt (st.n + 8) 1`, and the value
frame's threshold falls strictly at each entry, so the pinned fuel never
truncates the parse and the cursor strictly advances at every staged entry.

Anchors: `Zjson/ParserProof/ModelFull/Numbers.lean:63` (`machineFuel`),
`Zjson/ParserProof/ReferenceFull/FuelAdequacy.lean:49` (`valueFuelAt`),
`:703` (`walkFull_fuel_adequate`), `Zjson/ReleaseFast/Staging/Entry.lean:54-68`
(`StagedReadable`), `Zjson/ParserProof/Stage1/Defs.lean:66` (`StagingLink`).
-/
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ParserProof.ReferenceFull.FuelAdequacy

set_option autoImplicit false

namespace Zjson.ReleaseFast.Safety

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging

theorem staged_machineFuel {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) :
    machineFuel (stagedBase st) = 2 * (st.n + 9) + 4 := by
  unfold machineFuel
  have hep : (stagedBase st).ep.length = st.n + 8 := (staged_readable h).epLength
  omega

theorem staged_root_threshold {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) :
    machineFuel (stagedBase st) = valueFuelAt (st.n + 8) 1 := by
  have hep : (stagedBase st).ep.length = st.n + 8 := (staged_readable h).epLength
  have hlen : 2 ≤ (stagedBase st).ep.length := by
    rw [hep]
    omega
  rw [machineFuel_eq_valueFuelAt_one (stagedBase st) hlen, hep]

theorem valueFuelAt_step_dec (L k : Nat) (hk : k + 1 < L) :
    valueFuelAt L (k + 1) < valueFuelAt L k := by
  unfold valueFuelAt
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  omega

theorem staged_walkFuel_adequate {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) (cfg : WalkConfig) (m : Nat) :
    walkFull (stagedEntryInput cfg st) (stagedState st) =
      walkFuel (2 * (st.n + 9) + 4 + m)
        (stagedEntryInput cfg st) (stagedState st) := by
  rw [walkFull_fuel_adequate (stagedEntryInput cfg st) (stagedState st) m]
  have hm : machineFuel (stagedEntryInput cfg st).base = 2 * (st.n + 9) + 4 :=
    staged_machineFuel h
  rw [hm]

theorem staged_entry_step {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) {k : Nat}
    (hk : k + 1 < st.n + 8) (hlt : st.ep.getD k 0 < st.n) :
    st.ep.getD k 0 < st.ep.getD (k + 1) 0 := by
  have hlen : k + 1 < st.ep.length := by
    rw [(staged_readable h).epLength]
    exact hk
  have hlink := (staged_readable h).epLink k hlen
  unfold StagingLink at hlink
  obtain ⟨_, _, hcases⟩ := hlink
  rcases hcases with hgrow | hle
  · exact hgrow
  · omega

/-! ## Witness fixtures -/

/-- The two-byte object document `{}`. -/
def objData : List Nat := [0x7B, 0x7D]

/-- The adapter input carrying `objData` under the default limits. -/
def aObj : AdapterInput :=
  { data := objData, maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth,
    maxTokens := Limits.default.maxTokens }

/-- The staged geometry of `{}`: `n = 2`, the entry array `[0, 1] ++ replicate 8 2`,
and the empty escape list. -/
def stObj : Staged :=
  { n := 2, doc := objData, win := paddedWindow objData 2,
    ep := entryArray objData 2, xp := [], nxp := 0,
    asciiOk := true, noncharHi := true, anyHi := false,
    capacity := Limits.default.maxTokens,
    depthLimit := Limits.default.maxDepth }

theorem aObj_pre : AdapterPre aObj := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  intro j hj
  have hl : aObj.data.length = 2 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | k + 2, hk => omega

theorem stObj_run : StageRun aObj (.staged stObj) := by
  have h1 : adapterCheckPasses aObj := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aObj := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aObj := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aObj := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aObj.data.take aObj.n)) = false := by
    with_unfolding_all decide
  have h6 : allocPasses aObj := by unfold allocPasses; decide
  have h7 : Zjson.ParserProof.StringBytes.utf8Ok (aObj.data.take aObj.n) = true := by
    with_unfolding_all decide
  refine StageRun.staged stObj h1 h2 h3 h4 h5 h6 h7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [aObj, stObj, objData, AdapterInput.n]
  · simp [aObj, stObj, objData, AdapterInput.n]
  · simp [aObj, stObj, objData, AdapterInput.n]
  · exact Nat.le_refl _
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · rfl

end Zjson.ReleaseFast.Safety
