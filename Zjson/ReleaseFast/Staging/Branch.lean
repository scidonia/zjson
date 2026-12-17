import Zjson.ReleaseFast.Staging.Entry
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.ReferenceFull.Agreement

set_option autoImplicit false

namespace Zjson.ReleaseFast.Staging

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Pin

set_option linter.unusedVariables false in
theorem staging_to_walk_empty {a : AdapterInput} {st : Staged} (hpre : AdapterPre a)
    (hrun : StageRun a (.staged st)) (hz : st.nxp = 0) (hhi : st.anyHi = false)
    (hbody : BodyOracle ⟨cfgCovered, stagedBase st⟩ (stagedState st)) :
    (walkFull (stagedEntryInput stagedCfgEmpty st) (stagedState st)).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape := by
  simpa [stagedEntryInput, stagedBase] using
    scored_accepts_iff (staged_scoredPre stagedCfgEmpty hpre hrun) hbody

def trueData : List Nat := [0x74, 0x72, 0x75, 0x65]

def aTrue : AdapterInput :=
  { data := trueData, maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth,
    maxTokens := Limits.default.maxTokens }

def stTrue : Staged :=
  { n := 4, doc := trueData, win := paddedWindow trueData 4,
    ep := entryArray trueData 4, xp := [], nxp := 0,
    asciiOk := true, noncharHi := true, anyHi := false,
    capacity := Limits.default.maxTokens,
    depthLimit := Limits.default.maxDepth }

theorem aTrue_pre : AdapterPre aTrue := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  intro j hj
  have hl : aTrue.data.length = 4 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | k + 4, hk => omega

theorem stTrue_run : StageRun aTrue (.staged stTrue) := by
  have h1 : adapterCheckPasses aTrue := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aTrue := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aTrue := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aTrue := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aTrue.data.take aTrue.n)) = false := by
    with_unfolding_all decide
  have h6 : allocPasses aTrue := by unfold allocPasses; decide
  have h7 : Zjson.ParserProof.StringBytes.utf8Ok (aTrue.data.take aTrue.n) = true := by
    with_unfolding_all decide
  refine StageRun.staged stTrue h1 h2 h3 h4 h5 h6 h7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [aTrue, stTrue, trueData, AdapterInput.n]
  · simp [aTrue, stTrue, trueData, AdapterInput.n]
  · simp [aTrue, stTrue, trueData, AdapterInput.n]
  · exact Nat.le_refl _
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · rfl

theorem stTrue_docBytes :
    docBytes (stagedState stTrue) stTrue.n = docBytes wTrueState wTrueInput.base.n := by
  rfl

theorem stTrue_body : BodyOracle ⟨cfgCovered, stagedBase stTrue⟩ (stagedState stTrue) := by
  refine ReferenceFull.bodyOracle_of_no_quote (i := ⟨cfgCovered, stagedBase stTrue⟩)
    (s := stagedState stTrue) ?_
  intro j
  exact ReferenceFull.getD_ne_quote_of_all (doc := trueData) (by decide) j

set_option maxRecDepth 1000000 in
theorem stTrue_model :
    (walkFull (stagedEntryInput stagedCfgEmpty stTrue) (stagedState stTrue)).res = .ok := by
  with_unfolding_all rfl

theorem stTrue_ref :
    ∃ tape, parseBytes Limits.default (docBytes (stagedState stTrue) stTrue.n) = .ok tape := by
  rw [stTrue_docBytes]
  exact ⟨_, ReferenceFull.wTrue_ref⟩

theorem staging_to_walk_empty_true_iff :
    (walkFull (stagedEntryInput stagedCfgEmpty stTrue) (stagedState stTrue)).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes (stagedState stTrue) stTrue.n) = .ok tape := by
  exact staging_to_walk_empty aTrue_pre stTrue_run rfl rfl stTrue_body

theorem staging_to_walk_empty_true :
    (walkFull (stagedEntryInput stagedCfgEmpty stTrue) (stagedState stTrue)).res = .ok ∧
      ∃ tape, parseBytes Limits.default (docBytes (stagedState stTrue) stTrue.n) = .ok tape := by
  exact ⟨stTrue_model, stTrue_ref⟩

def bomData : List Nat := [0xEF, 0xBB, 0xBF]

def aBom : AdapterInput :=
  { data := bomData, maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth,
    maxTokens := Limits.default.maxTokens }

theorem aBom_pre : AdapterPre aBom := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  intro j hj
  have hl : aBom.data.length = 3 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, hk => omega

theorem bom_run : StageRun aBom .byteOrderMark := by
  have h1 : adapterCheckPasses aBom := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aBom := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aBom := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aBom := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aBom.data.take aBom.n)) = true := by
    with_unfolding_all decide
  exact StageRun.byteOrderMark h1 h2 h3 h4 h5

theorem bom_refuses :
    parseBytes Limits.default (bytesOf bomData) = .error (.invalid .byteOrderMark) := by
  have h := byteOrderMark_refuses aBom_pre bom_run
  simpa [aBom, bomData, AdapterInput.n] using h

def badUtf8Data : List Nat := [0x22, 0x80, 0x22]

def aBadUtf8 : AdapterInput :=
  { data := badUtf8Data, maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth,
    maxTokens := Limits.default.maxTokens }

theorem aBadUtf8_pre : AdapterPre aBadUtf8 := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  intro j hj
  have hl : aBadUtf8.data.length = 3 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, hk => omega

theorem badUtf8_run : StageRun aBadUtf8 (.badUtf8 3) := by
  have h1 : adapterCheckPasses aBadUtf8 := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aBadUtf8 := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aBadUtf8 := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aBadUtf8 := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aBadUtf8.data.take aBadUtf8.n)) = false := by
    with_unfolding_all decide
  have h6 : allocPasses aBadUtf8 := by unfold allocPasses; decide
  have h7 : Zjson.ParserProof.StringBytes.utf8Ok (aBadUtf8.data.take aBadUtf8.n) = false := by
    with_unfolding_all decide
  exact StageRun.badUtf8 h1 h2 h3 h4 h5 h6 h7

theorem badUtf8_refuses :
    parseBytes Limits.default (bytesOf badUtf8Data) = .error (.invalid (.badUTF8 1)) := by
  have h := ReferenceFull.bodyRefute_parse_error
  simpa [bytesOf, badUtf8Data, docBytes, bodyRefuteDoc, bodyRefuteState, bodyRefuteInput,
    AdapterInput.n] using h

inductive RemainBranch where
  | pol
  | nopol
deriving Repr, DecidableEq

structure BranchObligation where
  branch : RemainBranch
  obligation : String
  roadmapItem : String
deriving Repr, DecidableEq

/-- The two staging-to-walk branches not proved here. The empty branch is
proved above; these rows name the remaining work and the roadmap record that
answers for it. -/
def remainingBranches : List BranchObligation :=
  [ { branch := .pol,
      obligation :=
        "any_hi selection; native noncharacter abort channel; BodyOracle at cfgCovered",
      roadmapItem := "R3" }
  , { branch := .nopol,
      obligation :=
        "nxp ≠ 0 selection; escape-list body validation; fast-num prefix; padded literal compare; BodyOracle at cfgCovered",
      roadmapItem := "R3" } ]

theorem remainingBranches_complete (b : RemainBranch) :
    b ∈ remainingBranches.map (fun r => r.branch) := by
  cases b <;> decide

theorem remainingBranches_named :
    remainingBranches.all (fun r => decide (r.obligation ≠ "")) = true := by
  decide

end Zjson.ReleaseFast.Staging
