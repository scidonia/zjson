import Zjson.ReleaseFast.Staging.Run
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ParserProof.ReferenceFull.Defs

set_option autoImplicit false

namespace Zjson.ReleaseFast.Staging

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Pin

/-- The walk's input geometry from the staged values. -/
def stagedBase (st : Staged) : PhaseInput :=
  { n := st.n, ep := st.ep, xp := st.xp, nxp := st.nxp,
    depthLimit := st.depthLimit }

/-- The walk's initial state from the staged values: empty tape and count, no
error or refusal, the token limit as capacity, and the staged `any_hi`. -/
def stagedState (st : Staged) : PhaseState :=
  { doc := st.doc, win := st.win, scratch := [], tape := [], count := 0,
    capacity := st.capacity, anyHi := st.anyHi, error := none,
    refusal := none }

def stagedEntryInput (cfg : WalkConfig) (st : Staged) : EntryInput :=
  { cfg := cfg, base := stagedBase st }

/-- The no-policy export's configuration (`walk_matched.zig:10-15`). -/
def stagedCfgNopol : WalkConfig :=
  { validateOnly := true, «empty» := false, policy := true,
    paddedBase := true, fastNum := true }

/-- The policy export's configuration (the same `Val` instance). -/
def stagedCfgPol : WalkConfig :=
  { validateOnly := true, «empty» := false, policy := true,
    paddedBase := true, fastNum := true }

/-- The empty-escape export's configuration (`walk_matched.zig:17-23`). -/
def stagedCfgEmpty : WalkConfig :=
  { validateOnly := true, «empty» := true, policy := false,
    paddedBase := true, fastNum := true }

def armConfig : WalkArm → WalkConfig
  | .nopol => stagedCfgNopol
  | .pol => stagedCfgPol
  | .empty => stagedCfgEmpty

/-- The readable-range package the staging run initializes. -/
structure StagedReadable (st : Staged) : Prop where
  docLength : st.doc.length = st.n
  epLength : st.ep.length = st.n + 8
  epLink : ∀ k, k + 1 < st.ep.length → StagingLink st.n st.ep k
  epSentinel : ∀ k,
    (stage1Positions (docU8 st.doc st.n)).length ≤ k → k < st.n + 8 →
      st.ep.getD k 0 = st.n
  winLength : st.win.length = st.n + padAfter
  winAgree : ∀ j, j < st.n → st.win.getD j 0 = st.doc.getD j 0
  winPad : ∀ j, st.n ≤ j → j < st.n + padAfter → st.win.getD j 0 = 0
  surface : st.doc.take st.n = st.win.take st.n
  xpLength : st.nxp ≤ st.xp.length

theorem scoredExports_armConfig :
    scoredExports.map (fun e => (e.arm, e.cfg)) =
      [(.nopol, stagedCfgNopol), (.pol, stagedCfgPol), (.empty, stagedCfgEmpty)] := by
  rfl

theorem staged_doc_length {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    st.doc.length = st.n := by
  have hs := staged_fields h
  rw [hs.docEq, hs.nEq]
  simp [AdapterInput.n]

theorem staged_ep_spec {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    Spec st.doc st.n st.ep := by
  have hs := staged_fields h
  unfold Spec
  rw [hs.epEq, ← hs.docEq, ← hs.nEq]

theorem staged_root_skip {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    st.ep.getD 0 0 = skipFrom (ByteString.literal (docU8 st.doc st.n)) 0 := by
  have hspec : Spec st.doc st.n st.ep := staged_ep_spec h
  unfold Spec at hspec
  rw [hspec]
  exact entryArray_getD_zero_eq_skipFrom st.doc st.n (by
    rw [staged_doc_length h]
    exact Nat.le_refl _)

theorem staged_readable {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    StagedReadable st := by
  have hs := staged_fields h
  have hep : st.ep = entryArray st.doc st.n := by
    rw [hs.epEq, ← hs.docEq, ← hs.nEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact staged_doc_length h
  · rw [hep, entryArray_length]
  · intro k hk
    rw [hep] at hk ⊢
    exact entryArray_stagingLink st.doc st.n k hk
  · intro k hk hkn
    rw [hep]
    exact entryArray_sentinel st.doc st.n k hk hkn
  · rw [hs.winEq,
      paddedWindow_length (data := a.data) (n := a.n) (by simp [AdapterInput.n])]
    rw [hs.nEq]
  · intro j hj
    have hjn : j < a.n := by rw [← hs.nEq]; exact hj
    have hlen : (a.data.take a.n).length = a.n := by simp [AdapterInput.n]
    rw [hs.winEq, hs.docEq, paddedWindow, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlen]; exact hjn)]
    rw [List.getD_eq_getElem?_getD]
  · intro j h1 h2
    rw [hs.winEq]
    exact paddedWindow_getD_pad (show a.n ≤ j by rw [← hs.nEq]; exact h1)
      (show j < a.n + padAfter by rw [← hs.nEq]; exact h2)
  · rw [hs.nEq, hs.docEq, hs.winEq,
        paddedWindow_take (data := a.data) (n := a.n) (by simp [AdapterInput.n])]
    simp [List.take_take]
  · exact hs.xpLen

theorem staged_docBytes_length {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    (docBytes (stagedState st) st.n).length = st.n := by
  have hd := staged_doc_length h
  simp [docBytes, bytesOf, stagedState, hd]

theorem staged_capacity_depth {a : AdapterInput} {st : Staged} (hpre : AdapterPre a)
    (h : StageRun a (.staged st)) :
    st.capacity = Limits.default.maxTokens ∧ st.depthLimit = Limits.default.maxDepth := by
  have hs := staged_fields h
  exact ⟨by rw [hs.capEq, hpre.maxTokensEq], by rw [hs.depthEq, hpre.maxDepthEq]⟩

theorem staged_depth_clamp {a : AdapterInput} {st : Staged} (hpre : AdapterPre a)
    (h : StageRun a (.staged st)) : min st.depthLimit maxDepthBound = st.depthLimit := by
  have hd := (staged_capacity_depth hpre h).2
  rw [hd]
  decide

theorem staged_phasePre {a : AdapterInput} {st : Staged} (hpre : AdapterPre a)
    (h : StageRun a (.staged st)) : PhasePre (stagedBase st) (stagedState st) := by
  have hr := staged_readable h
  have hcd := staged_capacity_depth hpre h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [stagedBase, stagedState]
  · rfl
  · rw [hcd.1]; decide
  · rw [staged_doc_length h]; exact Nat.le_refl _
  · rw [hr.winLength]; show st.n ≤ st.n + 128; omega
  · exact hr.surface
  · rw [hr.epLength]; exact Nat.le_refl _
  · exact hr.xpLength
  · rw [hcd.2]; show Limits.default.maxDepth ≤ maxDepthBound; decide

theorem staged_scoredPre {a : AdapterInput} {st : Staged} (cfg : WalkConfig)
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) :
    ScoredPre (stagedEntryInput cfg st) (stagedState st) := by
  have hs := staged_fields h
  have hcd := staged_capacity_depth hpre h
  unfold ScoredPre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨staged_phasePre hpre h, rfl, rfl, rfl, rfl⟩
  · exact staged_ep_spec h
  · simpa [stagedEntryInput, stagedBase] using hcd.2
  · simp only [stagedEntryInput, stagedBase]
    rw [hs.nEq, ← hpre.maxInputEq]
    exact hpre.fits
  · simp only [stagedState]
    rw [hcd.1]
    exact Nat.le_refl _
  · intro j hj
    simp only [stagedEntryInput, stagedBase, stagedState] at hj ⊢
    have hn : st.n = a.n := hs.nEq
    have hjn : j < a.n := by omega
    rw [hs.docEq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hjn,
      ← List.getD_eq_getElem?_getD]
    exact hpre.bytesWf j hjn

theorem staged_anyHi_of_ascii {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st))
    (hasc : st.asciiOk = true) : st.anyHi = false := by
  have hs := staged_fields h
  rw [hs.anyHiEq, hasc]
  rfl

theorem staged_pol_nonascii {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st))
    (hhi : st.anyHi = true) : st.asciiOk = false := by
  have hs := staged_fields h
  cases hb : st.asciiOk with
  | false => rfl
  | true =>
      have h1 : st.anyHi = false := by rw [hs.anyHiEq, hb]; rfl
      rw [h1] at hhi
      exact absurd hhi (by decide)

set_option linter.unusedVariables false in
theorem staged_arm_cases {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    (st.nxp = 0 ∧ st.anyHi = false) ∨ st.anyHi = true ∨
      (st.nxp ≠ 0 ∧ st.anyHi = false) := by
  by_cases hhi : st.anyHi = true
  · exact Or.inr (Or.inl hhi)
  · have hf : st.anyHi = false := by
      cases hb : st.anyHi with
      | false => rfl
      | true => exact absurd hb hhi
    by_cases hz : st.nxp = 0
    · exact Or.inl ⟨hz, hf⟩
    · exact Or.inr (Or.inr ⟨hz, hf⟩)

set_option linter.unusedVariables false in
theorem staged_dispatch_empty {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st))
    (hz : st.nxp = 0) (hhi : st.anyHi = false) : dispatchArm st.nxp st.anyHi = .empty := by
  rw [hz, hhi]
  exact dispatchArm_false_zero

set_option linter.unusedVariables false in
theorem staged_dispatch_pol {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st))
    (hhi : st.anyHi = true) : dispatchArm st.nxp st.anyHi = .pol := by
  rw [hhi]
  exact dispatchArm_true st.nxp

set_option linter.unusedVariables false in
theorem staged_dispatch_nopol {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st))
    (hz : st.nxp ≠ 0) (hhi : st.anyHi = false) : dispatchArm st.nxp st.anyHi = .nopol := by
  rw [hhi]
  exact dispatchArm_false_pos hz

end Zjson.ReleaseFast.Staging
