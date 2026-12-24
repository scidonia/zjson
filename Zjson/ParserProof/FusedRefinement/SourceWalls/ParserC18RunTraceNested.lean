/-
Concrete `Parser.run` trace witness for the C18 nested document `[[{}]]`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-- A value denotation with a cleared pending-failure slot points at a concrete
object cell. -/
private theorem ParserValueDenotes.cell_of_pending_none {S : Singletons}
    {m : Mem} {st : FusedDomState} {slot : Option ObjId}
    {v : LeanLLVM.JSON.Value}
    (h : ParserValueDenotes S m st slot v)
    (hpend : st.base.pending = none) :
    ∃ o py, slot = some o ∧ CellIs st.base.refs.inv o py := by
  cases h with
  | null hp => exact absurd hpend hp.pending_ne_none
  | nullObject o _ hcell => exact ⟨o, .none, rfl, hcell⟩
  | string o ps cs hcell _ => exact ⟨o, .str ps, rfl, hcell⟩
  | number o lex py hcell _ => exact ⟨o, py, rfl, hcell⟩
  | bool o b _ hcell => exact ⟨o, .bool b, rfl, hcell⟩
  | array o ids vs hcell _ => exact ⟨o, .list ids, rfl, hcell⟩
  | object o entries ms hcell _ => exact ⟨o, .dict entries, rfl, hcell⟩

private theorem mem_heap_objects_of_cell {inv : Invocation} {o : ObjId}
    {py : PyObject} (h : CellIs inv o py) : o ∈ inv.heap.objects := by
  rcases h with ⟨c, hl, -⟩
  exact List.mem_map_of_mem (f := fun p : ObjId × HeapObject => p.1)
    (Heap.mem_of_lookup hl)

/-- The state fields produced by a successful array close with at least one
enclosing frame: the closed frame is popped, the new list is pushed onto the
remaining stack and the enclosing frame remains open. -/
private theorem FusedEndDenotes_listOk_ok_state {S : Singletons}
    {A : AllocOp} {E : Env} {m : Mem} {st : FusedDomState}
    {out : FusedEndResult} {rest : List FusedFrame} {f : FusedFrame}
    (hden : FusedEndDenotes S A E m st false out)
    (hsucc : FusedEndSuccessResult out)
    (hf : st.base.frames = rest ++ [f]) (hobj : f.isObject = false)
    (hfailed : f.failed = false) (hstart : f.start = 0)
    (hrest : rest ≠ [])
    (hroot : st.base.refs.root = none)
    (hpend : st.base.pending = none)
    (hcap : st.base.stackCap = fusedInlineNodes) :
    ∃ (st' : FusedDomState) (m' : Mem) (l : ObjId),
      out = .ok st' m' ∧
      st'.base.frames = rest ∧
      st'.base.refs.stack = [some l] ∧
      st'.base.refs.root = none ∧
      st'.base.pending = none ∧
      st'.base.stackCap = fusedInlineNodes := by
  classical
  cases hden with
  | depthBad hf0 =>
      have hlen := congrArg List.length (hf0.symm.trans hf)
      simp only [List.length_nil, List.length_append, List.length_singleton]
        at hlen
      have hne : (0 : Nat) ≠ rest.length + 1 := by omega
      exact absurd hlen hne
  | frameMismatch rest' f' hf' hne =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      exact (hne hobj).elim
  | oddObject rest' f' hf' hmatch hisObj hfailed' hodd =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hisObj
      cases hisObj
  | frameFailed rest' f' hf' hmatch hfailed' hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hfailed] at hfailed'
      cases hfailed'
  | listOk rest' f' l t hf' hobj' hisObj' hfailed' hbuild =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      cases hpush : FusedPushDenotes A E m
          (fusedBuildPre (popLastFrame st) t f.start) (some l) with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hfr_pre : (fusedBuildPre (popLastFrame st) t f.start).base.frames =
              rest := by
            simp [fusedBuildPre, popLastFrame_of_split hf]
          have hne_pre : (fusedBuildPre (popLastFrame st) t f.start).base.frames ≠ [] := by
            rw [hfr_pre]
            exact hrest
          have hstack_pre :
              (fusedBuildPre (popLastFrame st) t f.start).base.refs.stack = [] := by
            simp [fusedBuildPre, hstart]
          have hcap_pre :
              (fusedBuildPre (popLastFrame st) t f.start).base.stackCap =
                fusedInlineNodes := by
            simp [fusedBuildPre, popLastFrame, hcap]
          have hlt_pre :
              (fusedBuildPre (popLastFrame st) t f.start).base.refs.stack.length <
                (fusedBuildPre (popLastFrame st) t f.start).base.stackCap := by
            rw [hstack_pre, hcap_pre]
            decide
          obtain ⟨hst0, hm0⟩ :=
            FusedPushDenotes_some_of_frames_ne hpush hne_pre hlt_pre
          refine ⟨st0, m0, l, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [FusedEndResult.ofPush, hpush]
          · rw [hst0]
            simp [FusedDomState.pushStack, fusedBuildPre,
              popLastFrame_of_split hf]
          · rw [hst0]
            simp [FusedDomState.pushStack, fusedBuildPre, hstart]
          · rw [hst0]
            simp [FusedDomState.pushStack, fusedBuildPre,
              popLastFrame_of_split hf, hroot]
          · rw [hst0]
            simp [FusedDomState.pushStack, fusedBuildPre,
              popLastFrame_of_split hf, hpend]
          · rw [hst0]
            simp [FusedDomState.pushStack, fusedBuildPre,
              popLastFrame_of_split hf, hcap]
  | listFail rest' f' t hf' hobj' hisObj' hfailed' hbuild hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      have hrel_stack : (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.refs.stack = [] := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedListFailNote, popLastFrame,
          popLast, hstart, hroot]
      have hrel_root : (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.refs.root = none := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedListFailNote, FusedDomState.noteInvDom,
          popLastFrame, popLast, hroot]
      have hrel_cap : 0 < (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.stackCap := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedListFailNote, FusedDomState.noteInvDom,
          popLastFrame, popLast, hcap]
        decide
      cases hpush : FusedPushDenotes A E m
          (fusedReleaseTruncate (fusedListFailNote st t) f.start
            (st.base.refs.stack.length - f.start)) none with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs : FusedEndSuccessResult (.ok st0 m0) := by
            simpa [FusedEndResult.ofPush] using hsucc
          have hnot := FusedPushDenotes_none_ok_not_success'
            (st := fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)) hpush
            hrel_stack hrel_root hrel_cap
          exact (hnot hs).elim
  | dictOk rest' f' d t outSlots hf' hobj' hisObj' hfailed' heven hden houtlen =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'
  | dictFail rest' f' t outSlots hf' hobj' hisObj' hfailed' heven hden houtlen hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'

/-- Concrete run acceptance of the nested document `[[{}]]`. -/
theorem witness_c18_run_accept_nested :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x5B, 0x5B, 0x7B, 0x7D, 0x5D, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.array [.array [.object []]]) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc : Bytes := ByteString.literal
    [0x5B, 0x5B, 0x7B, 0x7D, 0x5D, 0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  have hinv0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hle : doc.size ≤ keyCacheDocLimit := by decide
  have hnw : Zjson.ParserProof.Core.isWsSpace
      ((doc[0]?).getD 0).toNat = false := by decide
  have hs3eq : s3 = { s0 with cacheOn := true, keyCache := initialKeyCache } :=
    parserRunInitInv_witnessState_eq doc hle hnw
  have hinv3 : ParserInv sampleSingletons s3 :=
    (parserRunInitInv_parserInv (S := sampleSingletons) hinv0).1
  have hs3doc : s3.doc = doc := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3n : s3.n = 6 := by
    rw [hs3eq]; simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  let s1 : ParserState := { s3 with i := 1 }
  have hopen_outer : openState s3 = s1 := by
    have hshape : s3.n = s3.doc.size := by rw [hs3n, hs3doc]; rfl
    have hpos : s3.i + 1 < s3.n := by rw [hs3i, hs3n]; omega
    have hnonws : Zjson.ParserProof.Core.isWsSpace
        ((s3.doc[s3.i + 1]?).getD 0).toNat = false := by
      rw [hs3doc, hs3i]; decide
    rw [show s1 = { s3 with i := 1 } from rfl]
    rw [openState_nonws_of_sample hshape hpos hnonws]
    simp [hs3i]
  have hinv_s1 : ParserInv sampleSingletons s1 := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s3) (i := 1)
      hinv3 (by rw [hs3n]; decide)
    simpa [s1] using h
  let s_outer : ParserState :=
    { s1 with snk := c18EndSink sampleInvocation [] false }
  have hbegin_outer : sinkBeginCall false s1 = (s_outer, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : s1.snk.base.frames.length ≠ maxFrames := by
      simp [s1, s3, hs3snk, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s_outer, c18EndSink, c18Sink, c18ArrayFrame, s1, s3, hs3i,
      hs3snk, witnessRootSink, witnessSink]
  have hinv_outer : ParserInv sampleSingletons s_outer := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_s1 false).1
    rw [hbegin_outer] at h
    exact h
  have hsouter_doc : s_outer.doc = doc := by
    simp [s_outer, s1, s3, hs3doc]
  have hsouter_n : s_outer.n = 6 := by
    simp [s_outer, s1, s3, hs3n]
  have hsouter_i : s_outer.i = 1 := rfl
  have hsouter_snk : s_outer.snk = c18EndSink sampleInvocation [] false := rfl
  have hsouter_mem : s_outer.mem = Mem.empty := by
    simp [s_outer, s1, s3, hs3mem]
  have hsouter_ref : s_outer.refusal = s0.refusal := by
    simp [s_outer, s1, s3, hs3eq]
  have hsouter_frames : s_outer.snk.base.frames = [c18ArrayFrame] := by
    simp [s_outer, hsouter_snk, c18EndSink, c18Sink, witnessSink,
      c18ArrayFrame]
  have hsouter_stack : s_outer.snk.base.refs.stack = [] := by
    simp [s_outer, hsouter_snk, c18EndSink, c18Sink, witnessSink]
  have hsouter_root : s_outer.snk.base.refs.root = none := by
    simp [s_outer, hsouter_snk, c18EndSink, c18Sink, witnessSink]
  have hsouter_pending : s_outer.snk.base.pending = none := by
    simp [s_outer, hsouter_snk, c18EndSink, c18Sink, witnessSink]
  have hsouter_cap : s_outer.snk.base.stackCap = fusedInlineNodes := by
    simp [s_outer, hsouter_snk, c18EndSink, c18Sink, witnessSink]
  have hsouter_stackPtr : s_outer.snk.stackPtr = none := by
    simp [s_outer, hsouter_snk, c18EndSink, c18Sink, witnessSink]
  let s1b : ParserState := { s_outer with i := 2 }
  have hopen_inner : openState s_outer = s1b := by
    have hshape : s_outer.n = s_outer.doc.size := by
      rw [hsouter_n, hsouter_doc]; rfl
    have hpos : s_outer.i + 1 < s_outer.n := by
      rw [hsouter_i, hsouter_n]; omega
    have hnonws : Zjson.ParserProof.Core.isWsSpace
        ((s_outer.doc[s_outer.i + 1]?).getD 0).toNat = false := by
      rw [hsouter_doc, hsouter_i]; decide
    rw [show s1b = { s_outer with i := 2 } from rfl]
    rw [openState_nonws_of_sample hshape hpos hnonws]
  have hs1b_doc : s1b.doc = doc := by simp [s1b, hsouter_doc]
  have hs1b_n : s1b.n = 6 := by simp [s1b, hsouter_n]
  have hs1b_i : s1b.i = 2 := rfl
  have hs1b_frames : s1b.snk.base.frames = [c18ArrayFrame] := by
    simp [s1b, hsouter_frames]
  have hs1b_stack : s1b.snk.base.refs.stack = [] := by
    simp [s1b, hsouter_stack]
  have hs1b_root : s1b.snk.base.refs.root = none := by
    simp [s1b, hsouter_root]
  have hs1b_pending : s1b.snk.base.pending = none := by
    simp [s1b, hsouter_pending]
  have hs1b_cap : s1b.snk.base.stackCap = fusedInlineNodes := by
    simp [s1b, hsouter_cap]
  have hs1b_stackPtr : s1b.snk.stackPtr = none := by
    simp [s1b, hsouter_stackPtr]
  let s_innerLoop : ParserState :=
    { s1b with snk := { s1b.snk with base := { s1b.snk.base with
        frames := s1b.snk.base.frames ++ [c18ArrayFrame] } } }
  have hbegin_inner : sinkBeginCall false s1b = (s_innerLoop, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : s1b.snk.base.frames.length ≠ maxFrames := by
      simp [s1b, s_outer, c18EndSink, c18Sink, c18ArrayFrame, s1, s3,
        hs3snk, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s_innerLoop, c18ArrayFrame, s1b, s_outer, c18EndSink, c18Sink,
      s1, s3, hs3i, hs3snk, witnessRootSink, witnessSink]
  have hinv_s1b : ParserInv sampleSingletons s1b := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s_outer) (i := 2)
      hinv_outer (by rw [hsouter_n]; decide)
    simpa [s1b] using h
  have hinv_innerLoop : ParserInv sampleSingletons s_innerLoop := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_s1b false).1
    rw [hbegin_inner] at h
    exact h
  have hs_inner_doc : s_innerLoop.doc = doc := by simp [s_innerLoop, hs1b_doc]
  have hs_inner_n : s_innerLoop.n = 6 := by simp [s_innerLoop, hs1b_n]
  have hs_inner_i : s_innerLoop.i = 2 := by simp [s_innerLoop, hs1b_i]
  have hs_inner_mem : s_innerLoop.mem = Mem.empty := by
    simp [s_innerLoop, s1b, s_outer, s1, hs3mem]
  have hs_inner_frames : s_innerLoop.snk.base.frames =
      [c18ArrayFrame, c18ArrayFrame] := by
    simp [s_innerLoop, hs1b_frames, c18ArrayFrame]
  have hs_inner_stack : s_innerLoop.snk.base.refs.stack = [] := by
    simp [s_innerLoop, hs1b_stack]
  have hs_inner_root : s_innerLoop.snk.base.refs.root = none := by
    simp [s_innerLoop, hs1b_root]
  have hs_inner_pending : s_innerLoop.snk.base.pending = none := by
    simp [s_innerLoop, hs1b_pending]
  have hs_inner_cap : s_innerLoop.snk.base.stackCap = fusedInlineNodes := by
    simp [s_innerLoop, hs1b_cap]
  have hs_inner_stackPtr : s_innerLoop.snk.stackPtr = none := by
    simp [s_innerLoop, hs1b_stackPtr]
  have hs_inner_ref : s_innerLoop.refusal = s0.refusal := by
    simp [s_innerLoop, s1b, hsouter_ref]
  let s_emptyStart : ParserState := { s_innerLoop with i := 4 }
  have hs_empty_i : s_emptyStart.i = 4 := rfl
  have hs_empty_doc : s_emptyStart.doc = doc := by
    simp [s_emptyStart, hs_inner_doc]
  have hs_empty_n : s_emptyStart.n = 6 := by
    simp [s_emptyStart, hs_inner_n]
  have hs_empty_mem : s_emptyStart.mem = Mem.empty := by
    simp [s_emptyStart, hs_inner_mem]
  have hs_empty_frames : s_emptyStart.snk.base.frames =
      [c18ArrayFrame, c18ArrayFrame] := by
    simp [s_emptyStart, hs_inner_frames]
  have hs_empty_stack : s_emptyStart.snk.base.refs.stack = [] := by
    simp [s_emptyStart, hs_inner_stack]
  have hs_empty_root : s_emptyStart.snk.base.refs.root = none := by
    simp [s_emptyStart, hs_inner_root]
  have hs_empty_pending : s_emptyStart.snk.base.pending = none := by
    simp [s_emptyStart, hs_inner_pending]
  have hs_empty_cap : s_emptyStart.snk.base.stackCap = fusedInlineNodes := by
    simp [s_emptyStart, hs_inner_cap]
  have hinv_emptyStart : ParserInv sampleSingletons s_emptyStart := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s_innerLoop)
      (i := 4) hinv_innerLoop (by rw [hs_inner_n]; decide)
    simpa [s_emptyStart] using h
  have hsimple_emptyStart : C18SimpleState s_emptyStart := by
    refine ⟨hs_empty_mem, ?_⟩
    simp [C18SimpleSink, s_emptyStart, s_innerLoop, s1b, s_outer,
      c18EndSink, c18Sink, c18ArrayFrame, s1, s3, hs3snk,
      witnessRootSink, witnessSink]
  have hstacklt_emptyStart : s_emptyStart.snk.base.frames = [] ∨
      s_emptyStart.snk.base.refs.stack.length < s_emptyStart.snk.base.stackCap := by
    right
    rw [hs_empty_stack, hs_empty_cap]
    decide
  obtain ⟨t_obj, slot_obj, hpush_empty, hinv_obj, hdoc_obj, hn_obj, hi_obj,
    href_obj, hrootSlot_obj, hval_obj, hpending_obj, hcap_obj, hframes_obj,
    hrootImp_obj, hstackImp_obj, hrootNon_obj⟩ :=
    pushBuiltDom_emptyDict_simple (s := s_emptyStart) hinv_emptyStart
      hsimple_emptyStart hstacklt_emptyStart
  have hpush_emptyH :
      pushBuiltDom H.ops H.A H.E true s_emptyStart = (t_obj, .ok ()) := by
    simpa [H, sourceFullInvOps, sourceFullOps] using hpush_empty
  have ht_obj_i : t_obj.i = 4 := by
    have h := hi_obj
    simpa [hs_empty_i] using h
  have ht_obj_n : t_obj.n = 6 := by
    have h := hn_obj
    simpa [hs_empty_n] using h
  have ht_obj_doc : t_obj.doc = doc := by
    have h := hdoc_obj
    simpa [hs_empty_doc] using h
  have ht_obj_frames : t_obj.snk.base.frames =
      [c18ArrayFrame, c18ArrayFrame] := by
    have h := hframes_obj
    simpa [hs_empty_frames] using h
  have hs_empty_frames_ne : s_emptyStart.snk.base.frames ≠ [] := by
    rw [hs_empty_frames]
    decide
  have ht_obj_frames_ne : t_obj.snk.base.frames ≠ [] := by
    rw [ht_obj_frames]
    decide
  have ht_obj_stack : t_obj.snk.base.refs.stack = [slot_obj] := by
    have h := hstackImp_obj hs_empty_frames_ne
    simpa [hs_empty_stack] using h
  have ht_obj_root : t_obj.snk.base.refs.root = none := by
    have h := hrootNon_obj hs_empty_frames_ne
    simpa [hs_empty_root] using h
  have ht_obj_pending : t_obj.snk.base.pending = none := by
    have h := hpending_obj
    simpa [hs_empty_pending] using h
  have ht_obj_cap : t_obj.snk.base.stackCap = fusedInlineNodes := by
    have h := hcap_obj
    simpa [hs_empty_cap] using h
  obtain ⟨o_obj, py_obj, hslot_obj, hcell_obj⟩ :=
    ParserValueDenotes.cell_of_pending_none hval_obj ht_obj_pending
  have hmem_obj : o_obj ∈ t_obj.snk.base.refs.inv.heap.objects :=
    mem_heap_objects_of_cell hcell_obj
  have ht_obj_stack_o : t_obj.snk.base.refs.stack = [some o_obj] := by
    rw [ht_obj_stack, hslot_obj]
  let preInnerEnd : ParserState := { t_obj with i := 5 }
  have hHend : H.ops.endArray =
      sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv := by
    simp [H, sourceFullInvOps, sourceFullOps]
  have htail_inner : arrayTailChoiceInv H t_obj =
      .finish (applyEndResult preInnerEnd
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preInnerEnd)) := by
    unfold arrayTailChoiceInv
    dsimp only
    have hcond : t_obj.i < t_obj.n ∧ t_obj.doc[t_obj.i]? = some 0x5D := by
      rw [ht_obj_i, ht_obj_n, ht_obj_doc]; decide
    rw [if_pos hcond]
    have hs2 : ({ t_obj with i := t_obj.i + 1 } : ParserState) = preInnerEnd := by
      rw [ht_obj_i]
    rw [hs2, hHend]
  have hdomain_inner : ∀ x ∈ listSlotChildren ([some o_obj] : List (Option ObjId)),
      x ∈ preInnerEnd.snk.base.refs.inv.heap.objects := by
    intro x hx
    simp [listSlotChildren] at hx
    subst hx
    simpa [preInnerEnd] using hmem_obj
  have hval_obj_pre : ParserValueDenotes sampleSingletons preInnerEnd.mem
      preInnerEnd.snk (some o_obj) (.object []) := by
    simpa [preInnerEnd, hslot_obj] using hval_obj
  have hv_inner : ParserValuesDenote sampleSingletons preInnerEnd.mem
      preInnerEnd.snk (listSlotChildren ([some o_obj] : List (Option ObjId)))
      [.object []] := by
    simp [listSlotChildren]
    exact ParserValuesDenote.cons hval_obj_pre ParserValuesDenote.nil
  have hf_inner : preInnerEnd.snk.base.frames =
      [c18ArrayFrame] ++ [c18ArrayFrame] := by
    simp [preInnerEnd, ht_obj_frames]
  have hstack_inner : preInnerEnd.snk.base.refs.stack = [some o_obj] := by
    simp [preInnerEnd, ht_obj_stack_o]
  have hroot_inner : preInnerEnd.snk.base.refs.root = none := by
    simp [preInnerEnd, ht_obj_root]
  have hpend_inner : preInnerEnd.snk.base.pending = none := by
    simp [preInnerEnd, ht_obj_pending]
  have hcap_inner : preInnerEnd.snk.base.stackCap = fusedInlineNodes := by
    simp [preInnerEnd, ht_obj_cap]
  have hstartLe_inner : c18ArrayFrame.start ≤
      preInnerEnd.snk.base.refs.stack.length := by
    rw [hstack_inner]
    simp [c18ArrayFrame]
  have hslice_inner :
      (preInnerEnd.snk.base.refs.stack.drop c18ArrayFrame.start).take
        (preInnerEnd.snk.base.refs.stack.length - c18ArrayFrame.start) =
        [some o_obj] := by
    rw [hstack_inner]
    simp [c18ArrayFrame]
  have hspace_inner : (popLastFrame preInnerEnd.snk).base.frames = [] ∨
      ((popLastFrame preInnerEnd.snk).base.refs.stack.take
          c18ArrayFrame.start).length <
        (popLastFrame preInnerEnd.snk).base.stackCap := by
    right
    simp [popLastFrame_of_split hf_inner, hstack_inner, hcap_inner,
      c18ArrayFrame, fusedInlineNodes]
  have hsucc_inner_exist : ∃ out : FusedEndResult,
      FusedEndDenotes sampleSingletons m1Alloc dictEnv preInnerEnd.mem
          preInnerEnd.snk false out ∧
        FusedEndSuccessResult out :=
    FusedEndDenotes_listOk_exists (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := preInnerEnd.mem) (st := preInnerEnd.snk)
      (rest := [c18ArrayFrame]) (f := c18ArrayFrame)
      (slots := [some o_obj]) hf_inner rfl rfl hstartLe_inner hslice_inner
      hpend_inner hdomain_inner hspace_inner
  have hpriority_inner := sourceEndAdapter_success_priority
    (S := sampleSingletons) (A := m1Alloc) (E := dictEnv) false preInnerEnd
    hsucc_inner_exist
  have hdenEnd_inner : FusedEndDenotes sampleSingletons m1Alloc dictEnv
      preInnerEnd.mem preInnerEnd.snk false
      (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preInnerEnd) := by
    simpa [sourceEndArrayAdapter] using hpriority_inner.1
  have hsuccEnd_inner : FusedEndSuccessResult
      (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preInnerEnd) := by
    simpa [sourceEndArrayAdapter] using hpriority_inner.2
  obtain ⟨st_innerV, m_innerV, l_innerV, hout_innerV, hrootSlot_innerV,
    hval_innerV⟩ :=
    FusedEndDenotes_listOk_value (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := preInnerEnd.mem) (st := preInnerEnd.snk)
      (out := sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preInnerEnd)
      (rest := [c18ArrayFrame]) (f := c18ArrayFrame)
      (slots := [some o_obj]) (vs := [.object []])
      hdenEnd_inner hsuccEnd_inner hf_inner rfl rfl rfl hstack_inner
      hroot_inner hpend_inner hcap_inner hv_inner
  obtain ⟨st_innerS, m_innerS, l_innerS, hout_innerS, hframes_innerS,
    hstack_innerS, hroot_innerS, hpend_innerS, hcap_innerS⟩ :=
    FusedEndDenotes_listOk_ok_state (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := preInnerEnd.mem) (st := preInnerEnd.snk)
      (out := sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preInnerEnd)
      (rest := [c18ArrayFrame]) (f := c18ArrayFrame)
      hdenEnd_inner hsuccEnd_inner hf_inner rfl rfl rfl
      (by intro h; cases h)
      hroot_inner hpend_inner hcap_inner
  have hEqInner : st_innerS = st_innerV ∧ m_innerS = m_innerV := by
    have h := hout_innerS.symm.trans hout_innerV
    injection h with hst hm
    exact ⟨hst, hm⟩
  obtain ⟨hst_innerEq, hm_innerEq⟩ := hEqInner
  have hframes_innerV : st_innerV.base.frames = [c18ArrayFrame] := by
    rw [← hst_innerEq]
    exact hframes_innerS
  have hstack_innerV : st_innerV.base.refs.stack = [some l_innerS] := by
    rw [← hst_innerEq]
    exact hstack_innerS
  have hroot_innerV : st_innerV.base.refs.root = none := by
    rw [← hst_innerEq]
    exact hroot_innerS
  have hpend_innerV : st_innerV.base.pending = none := by
    rw [← hst_innerEq]
    exact hpend_innerS
  have hcap_innerV : st_innerV.base.stackCap = fusedInlineNodes := by
    rw [← hst_innerEq]
    exact hcap_innerS
  have hframes_innerV_ne : st_innerV.base.frames ≠ [] := by
    rw [hframes_innerV]
    decide
  have hlast_innerV :=
    (ParserRootSlot.stack (st := st_innerV) (slot := some l_innerV)
      hframes_innerV_ne).mp hrootSlot_innerV
  have hlast_innerS : st_innerV.base.refs.stack.getLast? =
      some (some l_innerS) := by
    rw [hstack_innerV]
    rfl
  rw [hlast_innerS] at hlast_innerV
  injection hlast_innerV with hsome
  injection hsome with hlS
  have hl_inner : l_innerV = l_innerS := hlS.symm
  have hval_innerV' : ParserValueDenotes sampleSingletons m_innerV st_innerV
      (some l_innerS) (.array [.object []]) := by
    simpa [hl_inner] using hval_innerV
  let t_after_inner : ParserState :=
    { preInnerEnd with snk := st_innerV, mem := m_innerV }
  have hafter_inner_out : arrayAfterValueInv H 10 1 s_innerLoop 0x7B =
      .ok t_obj := by
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x74 ∨
      (0x7B : UInt8) = 0x66 ∨ (0x7B : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x2D))]
    rw [if_neg (by decide : ¬ (0x30 ≤ (0x7B : UInt8) ∧
      (0x7B : UInt8) ≤ 0x39))]
    rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x22))]
    rw [if_pos rfl]
    rw [if_neg (by decide : ¬ (1 + 1 ≥ sinkMaxDepth))]
    have hcond : s_innerLoop.i + 1 < s_innerLoop.n ∧
        s_innerLoop.doc[s_innerLoop.i + 1]? = some 0x7D := by
      rw [hs_inner_i, hs_inner_n, hs_inner_doc]
      decide
    rw [if_pos hcond]
    have hs : ({ s_innerLoop with i := s_innerLoop.i + 2 } : ParserState) =
        s_emptyStart := by
      rw [hs_inner_i]
    rw [hs, hpush_emptyH]
    simp [failCallOutcome]
  have hinnerLoop : parseArrayLoopInv H 11 1 s_innerLoop = .ok t_after_inner := by
    rw [show (11 : Nat) = 10 + 1 from rfl]
    rw [parseArrayLoopInv_step (H := H) (f := 10) (depth := 1)
      (s := s_innerLoop) (lead := 0x7B)
      (by rw [hs_inner_i, hs_inner_n]; omega)
      (by rw [hs_inner_doc, hs_inner_i]; decide)]
    rw [hafter_inner_out]
    dsimp only
    rw [htail_inner]
    dsimp only
    have happly : applyEndResult preInnerEnd
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preInnerEnd) =
        .ok t_after_inner := by
      rw [hout_innerV]
      simp [applyEndResult, t_after_inner]
    exact happly
  have hnotempty_inner : ¬ (s1b.i < s1b.n ∧
      s1b.doc[s1b.i]? = some 0x5D) := by
    intro h
    have hb : s1b.doc[s1b.i]? = some 0x7B := by
      rw [hs1b_i, hs1b_doc]; decide
    rw [hb] at h
    exact absurd h.2 (by decide)
  have hinnerAux : parseArrayAuxInv H 12 1 s_outer = .ok t_after_inner := by
    rw [show (12 : Nat) = 11 + 1 from rfl]
    rw [parseArrayAuxInv_step (H := H) (f := 11) (depth := 1)
      (s := s_outer) (s1 := s1b) (s2 := s_innerLoop)
      hopen_inner hnotempty_inner hbegin_inner]
    exact hinnerLoop
  let preOuterEnd : ParserState := { t_after_inner with i := 6 }
  have hafter_inner_i : t_after_inner.i = 5 := rfl
  have hafter_inner_n : t_after_inner.n = 6 := by
    simp [t_after_inner, preInnerEnd, ht_obj_n]
  have hafter_inner_doc : t_after_inner.doc = doc := by
    simp [t_after_inner, preInnerEnd, ht_obj_doc]
  have htail_outer : arrayTailChoiceInv H t_after_inner =
      .finish (applyEndResult preOuterEnd
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preOuterEnd)) := by
    unfold arrayTailChoiceInv
    dsimp only
    have hcond : t_after_inner.i < t_after_inner.n ∧
        t_after_inner.doc[t_after_inner.i]? = some 0x5D := by
      rw [hafter_inner_i, hafter_inner_n, hafter_inner_doc]; decide
    rw [if_pos hcond]
    have hs2 : ({ t_after_inner with i := t_after_inner.i + 1 } : ParserState) =
        preOuterEnd := by
      rw [hafter_inner_i]
    rw [hs2, hHend]
  have hafter_outer : arrayAfterValueInv H 12 0 s_outer 0x5B =
      .ok t_after_inner := by
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
      (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
    rw [if_neg (by decide : ¬ (0x30 ≤ (0x5B : UInt8) ∧
      (0x5B : UInt8) ≤ 0x39))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
    rw [if_pos rfl]
    rw [if_neg (by decide : ¬ (0 + 1 ≥ sinkMaxDepth))]
    have hcond : ¬ (s_outer.i + 1 < s_outer.n ∧
        s_outer.doc[s_outer.i + 1]? = some 0x5D) := by
      intro h
      have hb : s_outer.doc[s_outer.i + 1]? = some 0x7B := by
        rw [hsouter_i, hsouter_doc]; decide
      rw [hb] at h
      exact absurd h.2 (by decide)
    rw [if_neg hcond]
    exact hinnerAux
  have hpreOuter_doc : preOuterEnd.doc = doc := by
    simp [preOuterEnd, hafter_inner_doc]
  have hpreOuter_n : preOuterEnd.n = 6 := by
    simp [preOuterEnd, hafter_inner_n]
  have hpreOuter_i : preOuterEnd.i = 6 := rfl
  have hpreOuter_frames : preOuterEnd.snk.base.frames = [c18ArrayFrame] := by
    simp [preOuterEnd, t_after_inner, preInnerEnd, hframes_innerV]
  have hpreOuter_stack : preOuterEnd.snk.base.refs.stack = [some l_innerS] := by
    simp [preOuterEnd, t_after_inner, preInnerEnd, hstack_innerV]
  have hpreOuter_root : preOuterEnd.snk.base.refs.root = none := by
    simp [preOuterEnd, t_after_inner, preInnerEnd, hroot_innerV]
  have hpreOuter_pending : preOuterEnd.snk.base.pending = none := by
    simp [preOuterEnd, t_after_inner, preInnerEnd, hpend_innerV]
  have hpreOuter_cap : preOuterEnd.snk.base.stackCap = fusedInlineNodes := by
    simp [preOuterEnd, t_after_inner, preInnerEnd, hcap_innerV]
  have hval_inner_preOuter : ParserValueDenotes sampleSingletons
      preOuterEnd.mem preOuterEnd.snk (some l_innerS) (.array [.object []]) := by
    simpa [preOuterEnd, t_after_inner, preInnerEnd] using hval_innerV'
  obtain ⟨o_inner, py_inner, hslot_inner, hcell_inner⟩ :=
    ParserValueDenotes.cell_of_pending_none hval_inner_preOuter
      hpreOuter_pending
  have hslot_inner_eq : some l_innerS = some o_inner := hslot_inner
  injection hslot_inner_eq with hl_eq
  have hmem_inner : l_innerS ∈ preOuterEnd.snk.base.refs.inv.heap.objects := by
    rw [hl_eq]
    exact mem_heap_objects_of_cell hcell_inner
  have hchildren_outer : ∀ x ∈ listSlotChildren
      ([some l_innerS] : List (Option ObjId)),
      x ∈ preOuterEnd.snk.base.refs.inv.heap.objects := by
    intro x hx
    simp [listSlotChildren] at hx
    subst hx
    exact hmem_inner
  have hv_outer : ParserValuesDenote sampleSingletons preOuterEnd.mem
      preOuterEnd.snk (listSlotChildren ([some l_innerS] : List (Option ObjId)))
      [.array [.object []]] := by
    simp [listSlotChildren]
    exact ParserValuesDenote.cons hval_inner_preOuter ParserValuesDenote.nil
  have hf_outer : preOuterEnd.snk.base.frames = [] ++ [c18ArrayFrame] := by
    simp [hpreOuter_frames]
  have hstartLe_outer : c18ArrayFrame.start ≤
      preOuterEnd.snk.base.refs.stack.length := by
    rw [hpreOuter_stack]
    simp [c18ArrayFrame]
  have hslice_outer :
      (preOuterEnd.snk.base.refs.stack.drop c18ArrayFrame.start).take
        (preOuterEnd.snk.base.refs.stack.length - c18ArrayFrame.start) =
        [some l_innerS] := by
    rw [hpreOuter_stack]
    simp [c18ArrayFrame]
  have hspace_outer : (popLastFrame preOuterEnd.snk).base.frames = [] ∨
      ((popLastFrame preOuterEnd.snk).base.refs.stack.take
          c18ArrayFrame.start).length <
        (popLastFrame preOuterEnd.snk).base.stackCap := by
    left
    rw [popLastFrame_of_split hf_outer]
  obtain ⟨stOuter, mOuter, lOuter, hout_outer, hrootOuter, hvalOuter⟩ :=
    sourceEndArrayAdapter_ok_value (pre := preOuterEnd) (rest := [])
      (f := c18ArrayFrame) (slots := [some l_innerS])
      (vs := [.array [.object []]])
      hf_outer rfl rfl hstartLe_outer hslice_outer rfl hpreOuter_stack
      hpreOuter_root hpreOuter_pending hpreOuter_cap hchildren_outer
      hspace_outer hv_outer
  let t_final : ParserState :=
    { preOuterEnd with snk := stOuter, mem := mOuter }
  have houterLoop : parseArrayLoopInv H 13 0 s_outer = .ok t_final := by
    rw [show (13 : Nat) = 12 + 1 from rfl]
    rw [parseArrayLoopInv_step (H := H) (f := 12) (depth := 0)
      (s := s_outer) (lead := 0x5B)
      (by rw [hsouter_i, hsouter_n]; omega)
      (by rw [hsouter_doc, hsouter_i]; decide)]
    rw [hafter_outer]
    dsimp only
    rw [htail_outer]
    dsimp only
    rw [hout_outer]
    simp [applyEndResult, t_final]
  have houterAux : parseArrayAuxInv H 14 0 s3 = .ok t_final := by
    rw [show (14 : Nat) = 13 + 1 from rfl]
    rw [parseArrayAuxInv_step (H := H) (f := 13) (depth := 0)
      (s := s3) (s1 := s1) (s2 := s_outer)
      hopen_outer (by
        intro h
        have hb : s1.doc[1]? = some 0x5B := by
          simp [s1, hs3doc]
          decide
        have hsi : s1.i = 1 := rfl
        rw [hsi, hb] at h
        exact absurd h.2 (by decide))
      hbegin_outer]
    exact houterLoop
  have hvalue : parseValueHereSourceInv H 0 s3 = .ok t_final := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 14 + 1 by
      rw [hs3n, hs3i]]
    refine parseValueHereAuxInv_array_step (H := H) (f := 14) (depth := 0)
      (s := s3) (out := .ok t_final)
      (by rw [hs3i, hs3n]; omega) ?_ ?_ ?_ houterAux
    · rw [hs3doc, hs3i]; decide
    · intro h
      rw [hs3doc, hs3i, hs3n] at h
      exact absurd h (by decide)
    · decide
  have hfinal_doc : t_final.doc = doc := by
    simp [t_final, preOuterEnd, hafter_inner_doc]
  have hfinal_n : t_final.n = 6 := by
    simp [t_final, preOuterEnd, hafter_inner_n]
  have hfinal_i : t_final.i = 6 := rfl
  have hnot : ¬ t_final.i < t_final.n := by
    rw [hfinal_i, hfinal_n]
    omega
  have hskip : parserSkipWs t_final = t_final := by
    unfold parserSkipWs
    simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok t_final := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    rw [hskip]
    simp [hnot]
  have hinvFinal : ParserInv sampleSingletons t_final := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state, t_final] using h
  refine ⟨t_final, some lOuter, hrun, hinvFinal, ?_, ?_⟩
  · change ParserRootSlot t_final.snk (some lOuter)
    change ParserRootSlot stOuter (some lOuter)
    exact hrootOuter
  · change ParserValueDenotes sampleSingletons t_final.mem t_final.snk
      (some lOuter) (.array [.array [.object []]])
    change ParserValueDenotes sampleSingletons mOuter stOuter
      (some lOuter) (.array [.array [.object []]])
    exact hvalOuter

end Zjson.ParserProof.FusedRefinement
