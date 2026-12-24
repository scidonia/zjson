/-
Concrete `Parser.run` trace helpers for the C18 non-vacuity witnesses.

Base helpers and number/array/object-free witnesses. The string and depth
witness modules import this module; `ParserC18RunTrace` imports all split
modules as the umbrella.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18WitnessLemmas
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntryFrameLemmas
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.ModelFused.Fused
import Zjson.ParserProof.ModelFused.Exact
import Zjson.ParserProof.ModelFused.Entry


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

/-! ## Generic simple-sink helper predicates -/

/-- The inline receiver shape used by every concrete run trace in this file:
no heap-backed stack or cache, no lazy key cache slot, and the empty scratch
state. -/
def C18SimpleSink (st : FusedDomState) : Prop :=
  st.stackPtr = none ∧ st.cachePtr = none ∧ st.cacheElemSize = 0 ∧
    st.base.keyCache = none ∧ st.base.onHeap = false ∧
    st.base.stackCap = fusedInlineNodes ∧ st.base.scratch = ScratchState.empty

/-- A parser state with the empty M1 memory and the inline receiver shape. -/
def C18SimpleState (s : ParserState) : Prop :=
  s.mem = Mem.empty ∧ C18SimpleSink s.snk

private theorem c18_occurs_le_cons (a x : ObjId) (l : List ObjId) :
    l.occurs x ≤ (a :: l).occurs x := by
  rw [List.occurs_cons]
  by_cases h : a = x
  · simp [h]
  · simp [h]

private theorem c18_memOverlayWF (m : Mem) (id : AllocId) (c : Cell)
    (hm : m.WF) : (parserMemOverlayCell m id c).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold parserMemOverlayCell
    exact List.nodup_filter (fun j => decide (j ≠ id)) hm.freeList_nodup
  · intro j hj
    unfold parserMemOverlayCell at hj ⊢
    rcases List.mem_filter.mp hj with ⟨hmem, hp⟩
    have hne : j ≠ id := decide_eq_true_eq.mp hp
    have hnone := hm.freeList_dead j hmem
    simp [hne, hnone]
  · intro j cj hc
    unfold parserMemOverlayCell at hc ⊢
    by_cases hji : j = id
    · rw [hji] at hc ⊢
      simp only [if_true] at hc ⊢
      injection hc with hcEq
      subst hcEq
      rfl
    · simp only [if_neg hji] at hc ⊢
      exact hm.live_gen j cj hc
  · intro j hj
    unfold parserMemOverlayCell at hj ⊢
    rcases List.mem_filter.mp hj with ⟨hmem, _⟩
    have hlt := hm.freeList_lt j hmem
    exact Nat.lt_of_lt_of_le hlt (Nat.le_max_left _ _)
  · intro j hne
    unfold parserMemOverlayCell at hne ⊢
    by_cases hji : j = id
    · rw [hji] at hne ⊢
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self id) (Nat.le_max_right _ _)
    · simp only [if_neg hji] at hne ⊢
      exact Nat.lt_of_lt_of_le (hm.live_lt j hne) (Nat.le_max_left _ _)
  · intro j hge
    unfold parserMemOverlayCell at hge ⊢
    by_cases hji : j = id
    · rw [hji] at hge ⊢
      have hle : id + 1 ≤ Nat.max m.nextId (id + 1) := Nat.le_max_right _ _
      have hbad : id + 1 ≤ id := Nat.le_trans hle (by simpa [hji] using hge)
      exact False.elim ((Nat.not_succ_le_self id) hbad)
    · have hge' : Nat.max m.nextId (id + 1) ≤ j := by
        simpa [parserMemOverlayCell] using hge
      simp only [if_neg hji]
      exact hm.beyond j (Nat.le_trans (Nat.le_max_left _ _) hge')

private theorem c18_alloc_lookup_self {s : Invocation} {o : ObjId}
    {obj : PyObject} (hfresh : o ∉ s.heap.objects) :
    (s.alloc o obj).heap.lookup o =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp

private theorem c18_errRefs_alloc (s : Invocation) (o : ObjId)
    (obj : PyObject) :
    (s.alloc o obj).errRefs = s.errRefs := by
  simp [Invocation.alloc, Invocation.errRefs]

private theorem c18_not_mem_errRefs_of_fresh {S : Singletons}
    {inv : Invocation} (hms : Invocation.MultiSafe S inv) {o : ObjId}
    (hfresh : o ∉ inv.heap.objects) : o ∉ inv.errRefs := by
  intro hmem
  have hlive := Invocation.errRefs_live_of_exceptionRefsLive hms.2.1 o hmem
  unfold Heap.live at hlive
  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
  simp at hlive

private theorem c18_not_mem_keyCache_ids_of_fresh {S : Singletons}
    {inv : Invocation} {kc : GlobalKeyCache} (hv : KeyCacheValid S kc inv)
    {o : ObjId} (hfresh : o ∉ inv.heap.objects) : o ∉ kc.ids := by
  intro hmem
  have hlive := hv.live o hmem
  unfold Heap.live at hlive
  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
  simp at hlive

private theorem c18_trackedOccurs_inv_eq {st1 st2 : FusedDomState}
    (hstack : st2.base.refs.stack = st1.base.refs.stack)
    (hroot : st2.base.refs.root = st1.base.refs.root)
    (hkey : st2.base.keyCache = st1.base.keyCache) (x : ObjId) :
    st2.trackedOccurs x = st1.trackedOccurs x :=
  parserDom_trackedOccurs_eq_of_stack_root_key hstack hroot hkey

/-- Re-prove `ParserInv` when only the receiver invocation and the M1 memory
are replaced by a fresh allocation and its parser-framed overlay cell. -/
theorem parserInv_of_alloc_overlay {S : Singletons} {s : ParserState}
    {o : ObjId} {obj : PyObject} {cell : Cell}
    (hinv : ParserInv S s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hmemWF : (parserMemOverlayCell s.mem o cell).WF)
    (hms : Invocation.MultiSafe S (s.snk.base.refs.inv.alloc o obj)) :
    let t : Invocation := s.snk.base.refs.inv.alloc o obj
    let s' : ParserState :=
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with inv := t } } },
          mem := parserMemOverlayCell s.mem o cell }
    ParserInv S s' := by
  intro t s'
  have hownedMono : ∀ x, s.snk.base.refs.inv.owned.occurs x ≤ t.owned.occurs x := by
    intro x
    change s.snk.base.refs.inv.owned.occurs x ≤
      (o :: s.snk.base.refs.inv.owned).occurs x
    exact c18_occurs_le_cons o x s.snk.base.refs.inv.owned
  have herrEq : t.errRefs = s.snk.base.refs.inv.errRefs :=
    c18_errRefs_alloc s.snk.base.refs.inv o obj
  have herrDisj : ∀ x ∈ s.keyCache.ids, x ∉ t.errRefs := by
    intro x hx hmem
    rw [herrEq] at hmem
    exact hinv.keyCacheValid.err_disjoint x hx hmem
  have htrEq : ∀ x, s'.snk.trackedOccurs x = s.snk.trackedOccurs x := by
    intro x
    exact c18_trackedOccurs_inv_eq (st1 := s.snk) (st2 := s'.snk)
      rfl rfl rfl x
  have hdom : FusedDomInv S s'.mem s'.snk := by
    refine ⟨hmemWF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hinv.dom.valid with ⟨hrefsValid, hstackLe, hcapLe, hframesLe,
        hstarts, hscratchOld, hkcOld⟩
      rcases hrefsValid with ⟨hmOld, hboundOld⟩
      refine ⟨⟨hms, ?_⟩, hstackLe, hcapLe, hframesLe, hstarts, ?_, ?_⟩
      · intro x
        exact Nat.le_trans (hboundOld x) (hownedMono x)
      · show s.snk.base.scratch.WF s'.mem
        rw [hscratch]
        simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.framesOrdered
    · intro hon
      have hon' : s.snk.base.onHeap = true := by
        rw [show s'.snk.base.onHeap = s.snk.base.onHeap from rfl] at hon
        exact hon
      rw [honHeap] at hon'
      cases hon'
    · intro hon
      have hon' : s.snk.base.onHeap = false := hon
      obtain ⟨hnone, hcap⟩ := hinv.dom.inlineStack hon'
      exact ⟨hnone, hcap⟩
    · refine ⟨?_, ?_⟩
      · constructor
        · intro _
          have := hinv.dom.cachePtrInv.1.mp hkcNone
          exact this
        · intro _
          exact hkcNone
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.refsCacheEmpty
    · intro x
      rw [htrEq x]
      exact Nat.le_trans (hinv.dom.trackedBound x) (hownedMono x)
    · intro sp cp hsp hcp
      exact hinv.dom.stackCacheDistinct sp cp hsp hcp
    · intro sp q hsp hq
      exact hinv.dom.stackScratchDistinct sp q hsp hq
    · intro cp q hcp hq
      exact hinv.dom.cacheScratchDistinct cp q hcp hq
  have hkcv : KeyCacheValid S s.keyCache t :=
    parserDom_keyCacheValid_congr_inv hinv.keyCacheValid hms
      (fun x => Nat.le_trans (hinv.keyCacheValid.owned_bound x) (hownedMono x))
      herrDisj
  refine ⟨?_, ?_, ?_, hdom, hkcv, ?_⟩
  · simpa [s'] using hinv.docShape
  · simpa [s'] using hinv.cursorBound
  · simpa [s', ParserRefusalWellFormed] using hinv.refusalWellFormed
  · intro x
    rw [htrEq x]
    exact Nat.le_trans (hinv.combinedOwned x) (hownedMono x)

/-- Re-prove `ParserInv` when only the receiver invocation is replaced by a
fresh allocation (the M1 memory is unchanged). -/
theorem parserInv_of_alloc_only {S : Singletons} {s : ParserState}
    {o : ObjId} {obj : PyObject}
    (hinv : ParserInv S s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hms : Invocation.MultiSafe S (s.snk.base.refs.inv.alloc o obj)) :
    let t : Invocation := s.snk.base.refs.inv.alloc o obj
    let s' : ParserState :=
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with inv := t } } } }
    ParserInv S s' := by
  intro t s'
  have hownedMono : ∀ x, s.snk.base.refs.inv.owned.occurs x ≤ t.owned.occurs x := by
    intro x
    change s.snk.base.refs.inv.owned.occurs x ≤
      (o :: s.snk.base.refs.inv.owned).occurs x
    exact c18_occurs_le_cons o x s.snk.base.refs.inv.owned
  have herrEq : t.errRefs = s.snk.base.refs.inv.errRefs :=
    c18_errRefs_alloc s.snk.base.refs.inv o obj
  have herrDisj : ∀ x ∈ s.keyCache.ids, x ∉ t.errRefs := by
    intro x hx hmem
    rw [herrEq] at hmem
    exact hinv.keyCacheValid.err_disjoint x hx hmem
  have htrEq : ∀ x, s'.snk.trackedOccurs x = s.snk.trackedOccurs x := by
    intro x
    exact c18_trackedOccurs_inv_eq (st1 := s.snk) (st2 := s'.snk)
      rfl rfl rfl x
  have hdom : FusedDomInv S s'.mem s'.snk := by
    refine ⟨hinv.dom.wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hinv.dom.valid with ⟨hrefsValid, hstackLe, hcapLe, hframesLe,
        hstarts, hscratchOld, hkcOld⟩
      rcases hrefsValid with ⟨hmOld, hboundOld⟩
      refine ⟨⟨hms, ?_⟩, hstackLe, hcapLe, hframesLe, hstarts, ?_, ?_⟩
      · intro x
        exact Nat.le_trans (hboundOld x) (hownedMono x)
      · show s.snk.base.scratch.WF s'.mem
        rw [hscratch]
        simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.framesOrdered
    · intro hon
      have hon' : s.snk.base.onHeap = true := hon
      rw [honHeap] at hon'
      cases hon'
    · intro hon
      have hon' : s.snk.base.onHeap = false := hon
      obtain ⟨hnone, hcap⟩ := hinv.dom.inlineStack hon'
      exact ⟨hnone, hcap⟩
    · refine ⟨?_, ?_⟩
      · constructor
        · intro _
          have := hinv.dom.cachePtrInv.1.mp hkcNone
          exact this
        · intro _
          exact hkcNone
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.refsCacheEmpty
    · intro x
      rw [htrEq x]
      exact Nat.le_trans (hinv.dom.trackedBound x) (hownedMono x)
    · intro sp cp hsp hcp
      exact hinv.dom.stackCacheDistinct sp cp hsp hcp
    · intro sp q hsp hq
      exact hinv.dom.stackScratchDistinct sp q hsp hq
    · intro cp q hcp hq
      exact hinv.dom.cacheScratchDistinct cp q hcp hq
  have hkcv : KeyCacheValid S s.keyCache t :=
    parserDom_keyCacheValid_congr_inv hinv.keyCacheValid hms
      (fun x => Nat.le_trans (hinv.keyCacheValid.owned_bound x) (hownedMono x))
      herrDisj
  refine ⟨?_, ?_, ?_, hdom, hkcv, ?_⟩
  · simpa [s'] using hinv.docShape
  · simpa [s'] using hinv.cursorBound
  · simpa [s', ParserRefusalWellFormed] using hinv.refusalWellFormed
  · intro x
    rw [htrEq x]
    exact Nat.le_trans (hinv.combinedOwned x) (hownedMono x)

/-! ## Simple push helpers -/

theorem FusedPushDenotes_simple_root {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {o : ObjId} (hfr : st.base.frames = []) :
    FusedPushDenotes A E m st (some o) = .ok (st.setRoot (some o)) m := by
  unfold FusedPushDenotes
  rw [if_pos hfr]

private theorem FusedPushDenotes_simple_stack {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {o : ObjId} (hfr : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap)
    (hptr : st.stackPtr = none) :
    FusedPushDenotes A E m st (some o) = .ok (st.pushStack (some o)) m := by
  unfold FusedPushDenotes
  rw [if_neg hfr, if_pos hlt]
  simp [writeStackSlotMem, hptr]

private theorem FusedPushDenotes_some_rootSlot {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {o : ObjId}
    (hfr : st.base.frames = [])
    (hpush : FusedPushDenotes A E m st (some o) = .ok st' m') :
    ParserRootSlot st' (some o) := by
  have h := hpush
  rw [FusedPushDenotes_simple_root (A := A) (E := E) (m := m) (st := st)
    (o := o) hfr] at h
  injection h with hEq _
  subst hEq
  rw [ParserRootSlot.root (by simp [FusedDomState.setRoot, hfr])]
  simp [FusedDomState.setRoot]

private theorem FusedPushDenotes_some_stackRootSlot {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {o : ObjId}
    (hfr : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap)
    (hptr : st.stackPtr = none)
    (hpush : FusedPushDenotes A E m st (some o) = .ok st' m') :
    ParserRootSlot st' (some o) := by
  have h := hpush
  rw [FusedPushDenotes_simple_stack (A := A) (E := E) (m := m) (st := st)
    (o := o) hfr hlt hptr] at h
  injection h with hEq _
  subst hEq
  have hfr' : (st.pushStack (some o)).base.frames ≠ [] := by
    simpa [FusedDomState.pushStack] using hfr
  rw [ParserRootSlot.stack hfr']
  simp [FusedDomState.pushStack, List.getLast?_append]

private theorem FusedPushCachedDenotes_simple_root {A : AllocOp} {m : Mem}
    {st : FusedDomState} {o : ObjId} (hfr : st.base.frames = []) :
    FusedPushCachedDenotes A m st o = .ok (retainRootState st o) m := by
  unfold FusedPushCachedDenotes
  rw [if_pos hfr]

private theorem FusedPushCachedDenotes_simple_stack {A : AllocOp} {m : Mem}
    {st : FusedDomState} {o : ObjId} (hfr : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap)
    (hptr : st.stackPtr = none) :
    FusedPushCachedDenotes A m st o =
      .ok (retainPushStackState st o) m := by
  unfold FusedPushCachedDenotes
  rw [if_neg hfr, if_pos hlt]
  simp [retainPushStackState, writeStackSlotMem, hptr]

/-! ## Source-number constructor existence on simple states -/

theorem parserNewSignedOk_exists_simple {s : ParserState} {v : Int}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s) :
    ∃ s' o, ParserNewSignedOk sampleSingletons dictEnv s s' o v := by
  obtain ⟨hmemEmpty, hfalse, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let obj : PyObject := .int (PyLong.ofInt v)
  let inv' : Invocation := s.snk.base.refs.inv.alloc o obj
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } } }
  have hden : newSignedDenotes dictEnv s.snk.base.refs.inv v (.newRef o) inv' := by
    left
    refine ⟨[], ?_⟩
    unfold longFromLongLong
    refine ⟨?_, rfl⟩
    exact ⟨o, rfl, hfresh, hown, hbor, rfl⟩
  have hm := newSigned_denotation_multiSafe (S := sampleSingletons)
    (E := dictEnv) hinv.dom.valid.1.1 hden
  have hms : Invocation.MultiSafe sampleSingletons inv' := hm.1
  have hcell : CellIs inv' o (.int (PyLong.ofInt v)) := by
    refine ⟨{ obj := obj, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact c18_alloc_lookup_self hfresh
  have hownedEq : inv'.owned = o :: s.snk.base.refs.inv.owned := rfl
  have herr : o ∉ inv'.errRefs := by
    rw [c18_errRefs_alloc]
    exact c18_not_mem_errRefs_of_fresh hinv.dom.valid.1.1 hfresh
  have hkFresh : o ∉ s.keyCache.ids :=
    c18_not_mem_keyCache_ids_of_fresh hinv.keyCacheValid hfresh
  have hkFresh' : o ∉ s'.keyCache.ids := by
    simpa [s'] using hkFresh
  have hslack : s'.snk.trackedOccurs o + 1 ≤ inv'.owned.occurs o := by
    have htr : s'.snk.trackedOccurs o = s.snk.trackedOccurs o := by
      exact c18_trackedOccurs_inv_eq (st1 := s.snk) (st2 := s'.snk)
        rfl rfl rfl o
    have hzero := List.occurs_eq_zero_of_not_mem hkFresh
    have hcomb := hinv.combinedOwned o
    change s.snk.trackedOccurs o + 1 ≤
      (o :: s.snk.base.refs.inv.owned).occurs o
    rw [List.occurs_cons, if_pos rfl]
    omega
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_only (S := sampleSingletons) (s := s) (o := o)
      (obj := obj) hinv hscratch hkcNone honHeap hms
  have hframe : DomNewCallFrame s s' inv' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hheapPres : ParserHeapPreserved s.snk.base.refs.inv inv' := by
    intro x c hx
    refine ⟨c, ?_, rfl⟩
    change (Invocation.alloc s.snk.base.refs.inv o obj).heap.lookup x = some c
    unfold Invocation.alloc
    exact Heap.lookup_append_of_some hx
      (o, { obj := obj, refcnt := 1, immortal := false })
  refine ⟨s', o, ?_⟩
  exact ⟨hden, hms, hcell, hownedEq, herr, by simpa [s'] using hslack,
    hkFresh', hinv', hframe, hfresh, hheapPres⟩

theorem parserNewFloatOk_exists_simple {s : ParserState} {bits : UInt64}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s) :
    ∃ s' o, ParserNewFloatOk sampleSingletons dictEnv s s' o bits := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let obj : PyObject := .float (Float.ofBits bits)
  let inv' : Invocation := s.snk.base.refs.inv.alloc o obj
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } } }
  have hbits : UInt64.ofNat (Int.ofNat bits.toNat).toNat = bits := by
    simp [Int.toNat_natCast, UInt64.ofNat_toNat]
  have hden : newFloatDenotes dictEnv s.snk.base.refs.inv
      (Int.ofNat bits.toNat) (.newRef o) inv' := by
    left
    refine ⟨[], ?_⟩
    unfold floatFromDouble
    refine ⟨?_, rfl⟩
    exact ⟨o, rfl, hfresh, hown, hbor, by simp [hbits, inv', obj, Invocation.alloc]⟩
  have hm := newFloat_denotation_multiSafe (S := sampleSingletons)
    (E := dictEnv) hinv.dom.valid.1.1 hden
  have hms : Invocation.MultiSafe sampleSingletons inv' := hm.1
  have hcell : CellIs inv' o (.float (Float.ofBits bits)) := by
    refine ⟨{ obj := obj, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact c18_alloc_lookup_self hfresh
  have hlook : ∃ c : HeapObject, inv'.heap.lookup o = some c ∧
      c.obj = .float (Float.ofBits bits) :=
    ⟨{ obj := obj, refcnt := 1, immortal := false },
      c18_alloc_lookup_self hfresh, rfl⟩
  have hownedEq : inv'.owned = o :: s.snk.base.refs.inv.owned := rfl
  have herr : o ∉ inv'.errRefs := by
    rw [c18_errRefs_alloc]
    exact c18_not_mem_errRefs_of_fresh hinv.dom.valid.1.1 hfresh
  have hkFresh : o ∉ s.keyCache.ids :=
    c18_not_mem_keyCache_ids_of_fresh hinv.keyCacheValid hfresh
  have hslack : s'.snk.trackedOccurs o + 1 ≤ inv'.owned.occurs o := by
    have htr : s'.snk.trackedOccurs o = s.snk.trackedOccurs o := by
      exact c18_trackedOccurs_inv_eq (st1 := s.snk) (st2 := s'.snk)
        rfl rfl rfl o
    have hzero := List.occurs_eq_zero_of_not_mem hkFresh
    have hcomb := hinv.combinedOwned o
    change s.snk.trackedOccurs o + 1 ≤
      (o :: s.snk.base.refs.inv.owned).occurs o
    rw [List.occurs_cons, if_pos rfl]
    omega
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_only (S := sampleSingletons) (s := s) (o := o)
      (obj := obj) hinv hscratch hkcNone honHeap hms
  have hframe : DomNewCallFrame s s' inv' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hheapPres : ParserHeapPreserved s.snk.base.refs.inv inv' := by
    intro x c hx
    refine ⟨c, ?_, rfl⟩
    change (Invocation.alloc s.snk.base.refs.inv o obj).heap.lookup x = some c
    unfold Invocation.alloc
    exact Heap.lookup_append_of_some hx
      (o, { obj := obj, refcnt := 1, immortal := false })
  have hkFresh' : o ∉ s'.keyCache.ids := by simpa [s'] using hkFresh
  refine ⟨s', o, ?_⟩
  exact ⟨hden, hms, hcell, hlook, hownedEq, herr, by simpa [s'] using hslack,
    hkFresh', hinv', hframe, hfresh, hheapPres⟩

/-! ## Source-string constructor existence on simple states -/

/-- Parser-framed compact ASCII cell storing one code point. -/
def c18AsciiCell (L : PyUnicodeLayout) (cp : Nat) : Cell :=
  { gen := 0
    extent := L.asciiHeaderSize + 1
    bytes := fun j => if j = L.asciiHeaderSize then
      Zjson.Semantics.Model.wordByte cp 0 else 0
    init := fun j => decide (j < L.asciiHeaderSize + 1)
    refs := 1
    borrows := 0
    owner := .cpython }

/-- Parser-framed Latin-1 cell storing one code point. -/
def c18Latin1Cell (L : PyUnicodeLayout) (cp : Nat) : Cell :=
  { gen := 0
    extent := L.compactHeaderSize + 1
    bytes := fun j =>
      if j = L.compactHeaderSize then Zjson.Semantics.Model.wordByte cp 0
      else 0
    init := fun j => decide (j < L.compactHeaderSize + 1)
    refs := 1
    borrows := 0
    owner := .cpython }

private theorem c18AsciiCell_storage (L : PyUnicodeLayout) (s : ParserState)
    (o : ObjId) (cp : Nat) :
    UnicodeStorageAt L (parserMemOverlayCell s.mem o (c18AsciiCell L cp))
      (unicodeAllocPtr o) (unicodeDataOffset L .ascii)
      (unicodeUnitSize .ascii) 1 := by
  refine ⟨c18AsciiCell L cp, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [parserMemOverlayCell, unicodeAllocPtr]
  · simp [c18AsciiCell, unicodeDataOffset, unicodeUnitSize]

private theorem c18AsciiCell_content (L : PyUnicodeLayout) (s : ParserState)
    (o : ObjId) (cp : Nat) :
    UnicodeStorageContent L (parserMemOverlayCell s.mem o (c18AsciiCell L cp))
      o ⟨.ascii, [cp]⟩ := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  have hcell : (parserMemOverlayCell s.mem o (c18AsciiCell L cp)).cells
      o = some (c18AsciiCell L cp) := by
    simp [parserMemOverlayCell]
  have hbytes : ∀ j, j < 1 →
      (c18AsciiCell L cp).bytes (0 + L.asciiHeaderSize + 0 * 1 + j) =
      Zjson.Semantics.Model.wordByte cp j := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [c18AsciiCell]
  have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (c18AsciiCell L cp).toAlloc (0 + L.asciiHeaderSize + 0 * 1) cp 1 hbytes
  simpa [memNat, hcell, Cell.bytesNat, unicodeAllocPtr, unicodeDataOffset,
    unicodeUnitSize] using hbn

private theorem c18Latin1Cell_storage (L : PyUnicodeLayout)
    (s : ParserState) (o : ObjId) (cp : Nat) :
    UnicodeStorageAt L (parserMemOverlayCell s.mem o (c18Latin1Cell L cp))
      (unicodeAllocPtr o) (unicodeDataOffset L .latin1)
      (unicodeUnitSize .latin1) 1 := by
  refine ⟨c18Latin1Cell L cp, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [parserMemOverlayCell, unicodeAllocPtr]
  · simp [c18Latin1Cell, unicodeDataOffset, unicodeUnitSize]

private theorem c18Latin1Cell_content (L : PyUnicodeLayout)
    (s : ParserState) (o : ObjId) (cp : Nat) :
    UnicodeStorageContent L
      (parserMemOverlayCell s.mem o (c18Latin1Cell L cp)) o
      ⟨.latin1, [cp]⟩ := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  have hcell : (parserMemOverlayCell s.mem o (c18Latin1Cell L cp)).cells
      o = some (c18Latin1Cell L cp) := by
    simp [parserMemOverlayCell]
  have hbytes : ∀ j, j < 1 →
      (c18Latin1Cell L cp).bytes (0 + L.compactHeaderSize + 0 * 1 + j) =
      Zjson.Semantics.Model.wordByte cp j := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [c18Latin1Cell]
  have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (c18Latin1Cell L cp).toAlloc (0 + L.compactHeaderSize + 0 * 1) cp 1 hbytes
  simpa [memNat, hcell, Cell.bytesNat, unicodeAllocPtr, unicodeDataOffset,
    unicodeUnitSize] using hbn

theorem parserNewAsciiStringOk_exists_simple {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s) :
    ∃ s' o, ParserNewAsciiStringOk sampleSingletons dictEnv s s' [0x61] o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let st : PyStr := ⟨.ascii, [0x61]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let mem' : Mem := parserMemOverlayCell s.mem o (c18AsciiCell dictEnv.layout.unicode 0x61)
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]
    rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact c18_memOverlayWF Mem.empty o (c18AsciiCell dictEnv.layout.unicode 0x61)
      Mem.empty_WF
  let hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (0x7F : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, [0x61], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0x61 := by simpa [st] using hc
      subst hc'; decide
    · simp [inv', st, StrKind.ofMaxChar]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (0x7F : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, StrKind.ofMaxChar]
      bound := by
        intro c hc
        have hc' : c = 0x61 := by simpa [st] using hc
        subst hc'; decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew (by decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact c18_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨c18AsciiCell dictEnv.layout.unicode 0x61, ?_, ?_, hmemWF, ?_,
      rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', st] using c18AsciiCell_storage dictEnv.layout.unicode s o 0x61
    · simpa [s', mem', st] using
        c18AsciiCell_content dictEnv.layout.unicode s o 0x61
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := c18AsciiCell dictEnv.layout.unicode 0x61)
      hinv hscratch hkcNone honHeap hmemWF hms
  refine ⟨s', o, ?_⟩
  refine ⟨.newRef o, [], st, hnew, rfl, rfl, by simp [st], by simp [st],
    ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro b hb
    have hb' : b = 0x61 := by simpa using hb
    subst hb'; decide
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parserNewUnicodeKnownOk_exists_simple {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s) :
    ∃ s' o, ParserNewUnicodeKnownOk sampleSingletons dictEnv s s'
      [0xC3, 0xA9] 1 0xE9 o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let st : PyStr := ⟨.latin1, [0xE9]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let mem' : Mem := parserMemOverlayCell s.mem o (c18Latin1Cell dictEnv.layout.unicode 0xE9)
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]
    rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact c18_memOverlayWF Mem.empty o (c18Latin1Cell dictEnv.layout.unicode 0xE9)
      Mem.empty_WF
  have hwidth : unicodeWidthC 0xE9 = 0xE9 := by decide
  have hkind : StrKind.ofMaxChar (unicodeWidthC 0xE9) = .latin1 := by decide
  let hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (unicodeWidthC 0xE9 : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, [0xE9], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0xE9 := by simpa [st] using hc
      subst hc'; decide
    · simp [inv', st, hkind]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (unicodeWidthC 0xE9 : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, hkind]
      bound := by
        intro c hc
        have hc' : c = 0xE9 := by simpa [st] using hc
        subst hc'; decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew
      (by unfold unicodeWidthC; decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact c18_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨c18Latin1Cell dictEnv.layout.unicode 0xE9, ?_, ?_, hmemWF, ?_,
      rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', st] using c18Latin1Cell_storage dictEnv.layout.unicode s o 0xE9
    · simpa [s', mem', st] using
        c18Latin1Cell_content dictEnv.layout.unicode s o 0xE9
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := c18Latin1Cell dictEnv.layout.unicode 0xE9)
      hinv hscratch hkcNone honHeap hmemWF hms
  have hdecode : ModelFused.decodeBody (ByteString.literal [0xC3, 0xA9]) 0 2
      = some [0xE9] := by decide
  have hmax : parserMaxCodePoint [0xE9] = 0xE9 := by decide
  refine ⟨s', o, ?_⟩
  refine ⟨.newRef o, [], st, [0xE9], hnew, rfl, hdecode, by simp [st],
    ?_, ?_, ?_, ?_, ?_, ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl,
    rfl, rfl, rfl, ?_⟩
  · simp [hmax]
  · decide
  · intro c hc
    have hc' : c = 0xE9 := by simpa [st] using hc
    subst hc'; decide
  · simp [st, hkind]
  · simp [st]
  · simp [st]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parserNewUnicodeFromCodesOk_exists_simple {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s) :
    ∃ s' o, ParserNewUnicodeFromCodesOk sampleSingletons dictEnv s s'
      [0x41] 1 0 o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let st : PyStr := ⟨.ascii, [0x41]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let mem' : Mem := parserMemOverlayCell s.mem o (c18AsciiCell dictEnv.layout.unicode 0x41)
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]
    rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact c18_memOverlayWF Mem.empty o (c18AsciiCell dictEnv.layout.unicode 0x41)
      Mem.empty_WF
  have hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (unicodeCallMaxchar 0 : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, [0x41], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0x41 := by simpa [st] using hc
      subst hc'; decide
    · simp [inv', st, StrKind.ofMaxChar, unicodeCallMaxchar, unicodeWidthC]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (unicodeCallMaxchar 0 : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, StrKind.ofMaxChar, unicodeCallMaxchar, unicodeWidthC]
      bound := by
        intro c hc
        have hc' : c = 0x41 := by simpa [st] using hc
        subst hc'; decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew
      (by unfold unicodeCallMaxchar unicodeWidthC; decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact c18_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨c18AsciiCell dictEnv.layout.unicode 0x41, ?_, ?_, hmemWF, ?_,
      rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', st] using c18AsciiCell_storage dictEnv.layout.unicode s o 0x41
    · simpa [s', mem', st] using
        c18AsciiCell_content dictEnv.layout.unicode s o 0x41
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := c18AsciiCell dictEnv.layout.unicode 0x41)
      hinv hscratch hkcNone honHeap hmemWF hms
  let q : ObjId := o + 1
  let codeCell : Cell :=
    { gen := 0, extent := 4
      bytes := fun j => if j < 4 then Zjson.Semantics.Model.wordByte 0x41 j else 0
      init := fun j => decide (j < 4)
      refs := 1, borrows := 0, owner := .zig }
  let mCode : Mem := parserMemOverlayCell s.mem q codeCell
  let codes : Ptr :=
    { prov := { id := q, gen := 0 }, offset := 0, width := 4,
      isConst := false, borrowed := false }
  have hqne : q ≠ o := by
    intro h
    exact Nat.succ_ne_self o (by simpa [q] using h)
  have hmCodeWF : mCode.WF := by
    dsimp only [mCode]
    rw [hmemEmpty]
    exact c18_memOverlayWF Mem.empty q codeCell Mem.empty_WF
  have hcodeCell : mCode.cells q = some codeCell := by
    simp [mCode, parserMemOverlayCell]
  have hread : ∀ q', q' < 1 → codes.Readable mCode q' := by
    intro q' hq'
    have hq0 : q' = 0 := by omega
    subst hq0
    refine ⟨codeCell, ?_, rfl, ?_, ?_⟩
    · simpa [codes] using hcodeCell
    · simp [codes, codeCell]
    · intro k hk
      have hk4 : k < 4 := by simpa [codes] using hk
      simp [codes, codeCell, hk4]
  have hload : codes.load? mCode 0 = .ok 0x41 := by
    have hbytes : ∀ j, j < 4 →
        codeCell.bytes (0 + j) = Zjson.Semantics.Model.wordByte 0x41 j := by
      intro j hj
      simp [codeCell, hj]
    have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
      codeCell.toAlloc 0 0x41 4 hbytes
    unfold Ptr.load?
    have hcellq : mCode.cells codes.prov.id = some codeCell := by
      simp [mCode, codes, parserMemOverlayCell]
    rw [hcellq]
    simp [codes, codeCell]
    change codeCell.bytesNat 0 4 = (0x41 : Nat)
    unfold Cell.bytesNat
    rw [hbn]
  have hcodesVal : unicodeFromCodesValues mCode codes 1 (unicodeWidthC 0) = [0x41] := by
    unfold unicodeFromCodesValues unicodeCodeWord
    simp [hload, unicodeWidthC, unicodeFromCodesMask]
  have hkind : StrKind.ofMaxChar (unicodeCallMaxchar 0) = .ascii := by
    decide
  refine ⟨s', o, ?_⟩
  refine ⟨codes, mCode, .newRef o, [], st, hnew, rfl, by simp [st],
    by simp [st], ?_, by simp [st], hkind, by decide, rfl, hqne, hread,
    hmCodeWF, ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl, rfl, rfl,
    rfl, ?_⟩
  · simpa using hcodesVal.symm
  · intro id hido hidq
    have hidq' : id ≠ q := by simpa [codes] using hidq
    simp [mCode, parserMemOverlayCell, hidq']
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Parser-state helpers for concrete run traces -/

theorem parserInv_of_set_i {S : Singletons} {s : ParserState} {i : Nat}
    (hinv : ParserInv S s) (hi : i ≤ s.n) :
    ParserInv S { s with i := i } := by
  refine ⟨hinv.docShape, ?_, hinv.refusalWellFormed, hinv.dom,
    hinv.keyCacheValid, hinv.combinedOwned⟩
  simpa using hi

private theorem c18SimpleState_set_i {s : ParserState} {i : Nat}
    (h : C18SimpleState s) : C18SimpleState { s with i := i } := by
  exact ⟨h.1, h.2⟩

/-- `sinkPushBuiltCall` on a fresh value from a simple inline state: the push
is `setRoot` at the root or an inline stack append inside a frame. -/
private theorem sinkPushBuiltCall_simple_ok {s : ParserState} {o : ObjId}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleSink s.snk)
    (hstacklt : s.snk.base.frames = [] ∨
      s.snk.base.refs.stack.length < s.snk.base.stackCap)
    (herr : o ∉ s.snk.base.refs.inv.errRefs)
    (hslack : s.snk.trackedOccurs o + 1 ≤
      s.snk.base.refs.inv.owned.occurs o)
    (hkc : o ∉ s.keyCache.ids) :
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).2 = .ok () ∧
    ParserInv sampleSingletons (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1 ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.doc = s.doc ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.n = s.n ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.i = s.i ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.refusal = s.refusal ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.sawHigh = s.sawHigh ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.pending =
      s.snk.base.pending ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.cacheOn = s.cacheOn ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.keyCache = s.keyCache ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.refs.inv =
      s.snk.base.refs.inv ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.frames =
      s.snk.base.frames ∧
    ParserRootSlot (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk (some o) ∧
    (s.snk.base.frames = [] →
      (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.refs.root =
        some o) ∧
    (s.snk.base.frames ≠ [] →
      (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.refs.root =
        s.snk.base.refs.root) ∧
    (s.snk.base.frames ≠ [] →
      (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.refs.stack =
        s.snk.base.refs.stack ++ [some o]) ∧
    (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1.snk.base.stackCap =
      s.snk.base.stackCap := by
  have hsp : s.snk.stackPtr = none := hsimple.1
  have herr' : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      x ∉ s.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    rw [← hEq]; exact herr
  have hslack' : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      s.snk.trackedOccurs x + 1 ≤
        s.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    rw [← hEq]; exact hslack
  have hkc' : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      x ∉ s.keyCache.ids := by
    intro x hx
    injection hx with hEq
    rw [← hEq]; exact hkc
  have hpushInv := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinv (.ok o)
    herr' hslack' hkc'
  rcases hpushInv with ⟨hpinv, hdoc, hn, hi, href, hsaw, hco, hkey, hres⟩
  by_cases hfrEq : s.snk.base.frames = []
  · let sout : ParserState := { s with snk := s.snk.setRoot (some o) }
    have hcall : sinkPushBuiltCall m1Alloc dictEnv s (.ok o) =
        (sout, .ok ()) := by
      unfold sinkPushBuiltCall FusedPushBuiltDenotes
      dsimp only
      rw [FusedPushDenotes_simple_root (A := m1Alloc) (E := dictEnv)
        (m := s.mem) (st := s.snk) (o := o) hfrEq]
    have hsout : (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1 = sout := by
      rw [hcall]
    have hres' : (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).2 = .ok () := by
      rw [hcall]
    have hrootSlot : ParserRootSlot sout.snk (some o) := by
      rw [ParserRootSlot.root (by simp [sout, FusedDomState.setRoot, hfrEq])]
      simp [sout, FusedDomState.setRoot]
    have hrootEq : sout.snk.base.refs.root = some o := by
      simp [sout, FusedDomState.setRoot]
    refine ⟨hres', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hsout] using hpinv
    · simpa [hsout] using hdoc
    · simpa [hsout] using hn
    · simpa [hsout] using hi
    · simpa [hsout] using href
    · simpa [hsout] using hsaw
    · rw [hsout]; simp [sout, FusedDomState.setRoot]
    · simpa [hsout] using hco
    · simpa [hsout] using hkey
    · rw [hsout]; simp [sout, FusedDomState.setRoot]
    · rw [hsout]; simp [sout, FusedDomState.setRoot]
    · rw [hsout]; exact hrootSlot
    · intro _; rw [hsout]; exact hrootEq
    · intro hne; exact absurd hfrEq hne
    · intro hne; exact absurd hfrEq hne
    · rw [hsout]; simp [sout, FusedDomState.setRoot]
  · have hlt : s.snk.base.refs.stack.length < s.snk.base.stackCap := by
      rcases hstacklt with h | h
      · exact absurd h hfrEq
      · exact h
    let sout : ParserState := { s with snk := s.snk.pushStack (some o) }
    have hcall : sinkPushBuiltCall m1Alloc dictEnv s (.ok o) =
        (sout, .ok ()) := by
      unfold sinkPushBuiltCall FusedPushBuiltDenotes
      dsimp only
      rw [FusedPushDenotes_simple_stack (A := m1Alloc) (E := dictEnv)
        (m := s.mem) (st := s.snk) (o := o) hfrEq hlt hsp]
    have hsout : (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).1 = sout := by
      rw [hcall]
    have hres' : (sinkPushBuiltCall m1Alloc dictEnv s (.ok o)).2 = .ok () := by
      rw [hcall]
    have hfr' : sout.snk.base.frames ≠ [] := by
      simpa [sout, FusedDomState.pushStack] using hfrEq
    have hrootSlot : ParserRootSlot sout.snk (some o) := by
      rw [ParserRootSlot.stack hfr']
      simp [sout, FusedDomState.pushStack, List.getLast?_append]
    refine ⟨hres', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hsout] using hpinv
    · simpa [hsout] using hdoc
    · simpa [hsout] using hn
    · simpa [hsout] using hi
    · simpa [hsout] using href
    · simpa [hsout] using hsaw
    · rw [hsout]; simp [sout, FusedDomState.pushStack]
    · simpa [hsout] using hco
    · simpa [hsout] using hkey
    · rw [hsout]; simp [sout, FusedDomState.pushStack]
    · rw [hsout]; simp [sout, FusedDomState.pushStack]
    · rw [hsout]; exact hrootSlot
    · intro hgen; exact absurd hgen hfrEq
    · intro _; rw [hsout]; simp [sout, FusedDomState.pushStack]
    · intro _; simp [hsout, sout, FusedDomState.pushStack]
    · rw [hsout]; simp [sout, FusedDomState.pushStack]

/-- Generic fast integer number trace on a simple inline state. -/
theorem parseNumberSource_fast_signed_ok {s : ParserState}
    {lex : Bytes} {v : Int} {stop : Nat}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s)
    (hstacklt : s.snk.base.frames = [] ∨
      s.snk.base.refs.stack.length < s.snk.base.stackCap)
    (hfastKind : (fastNumberAtSource s.doc s.n s.i).kind = .integer)
    (hfastEnd : (fastNumberAtSource s.doc s.n s.i).end = stop)
    (hfastVal : (fastNumberAtSource s.doc s.n s.i).ival = v)
    (hstop : stop ≤ s.n)
    (hnum : ParserNumberObjectDenotes (.number lex) (.int (PyLong.ofInt v))) :
    ∃ (t : ParserState) (slot : Option ObjId),
      (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
          .ok t ∧
      ParserInv sampleSingletons t ∧
      t.i = stop ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.refusal = s.refusal ∧
      t.snk.base.pending = s.snk.base.pending ∧
      t.snk.base.stackCap = s.snk.base.stackCap ∧
      t.snk.base.frames = s.snk.base.frames ∧
      (s.snk.base.frames = [] → t.snk.base.refs.root = slot) ∧
      (s.snk.base.frames ≠ [] →
        t.snk.base.refs.stack = s.snk.base.refs.stack ++ [slot]) ∧
      (s.snk.base.frames ≠ [] → t.snk.base.refs.root = s.snk.base.refs.root) ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.number lex) := by
  have hsimple' : C18SimpleState { s with i := stop } :=
    c18SimpleState_set_i hsimple
  have hinv1 : ParserInv sampleSingletons { s with i := stop } :=
    parserInv_of_set_i hinv hstop
  obtain ⟨s0w, o0w, hOk0⟩ :=
    parserNewSignedOk_exists_simple (s := { s with i := stop })
      (v := v) hinv1 hsimple'
  have hex : ∃ p : ParserState × ObjId,
      ParserNewSignedOk sampleSingletons dictEnv { s with i := stop }
        p.1 p.2 v :=
    ⟨(s0w, o0w), hOk0⟩
  let p := Classical.choose hex
  have hp : ParserNewSignedOk sampleSingletons dictEnv { s with i := stop }
      p.1 p.2 v := Classical.choose_spec hex
  have hsel : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
      { s with i := stop } v = .ok (p.1, p.2) := by
    change selectNewSigned sampleSingletons dictEnv { s with i := stop } v =
      .ok (p.1, p.2)
    unfold selectNewSigned
    rw [dif_pos hex]
  rcases hp with ⟨hden, hms, hcell, howned, herrO, hslackO, hkcO, hinvP,
    hframe, _, _⟩
  have hpMem : p.1.mem = Mem.empty := by
    rw [hframe.mem_eq]
    exact hsimple.1
  have hpSink : C18SimpleSink p.1.snk := by
    rcases hsimple with ⟨-, hstackPtr, hcachePtr, hcacheElem, hkcNone,
      honHeap, hcap, hscratch⟩
    exact ⟨by rw [hframe.stackPtr_eq]; exact hstackPtr,
      by rw [hframe.cachePtr_eq]; exact hcachePtr,
      by rw [hframe.cacheElemSize_eq]; exact hcacheElem,
      by rw [hframe.keyCacheSlot_eq]; exact hkcNone,
      by rw [hframe.onHeap_eq]; exact honHeap,
      by rw [hframe.stackCap_eq]; exact hcap,
      by rw [hframe.scratch_eq]; exact hscratch⟩
  have hpSimple : C18SimpleState p.1 := ⟨hpMem, hpSink⟩
  have hpStacklt : p.1.snk.base.frames = [] ∨
      p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rcases hstacklt with h | h
    · left
      rw [hframe.frames_eq]
      exact h
    · right
      rw [hframe.refsStack_eq, hframe.stackCap_eq]
      exact h
  obtain ⟨houtRes, houtInv, houtDoc, houtN, houtI, houtRef, houtSaw,
    houtPend, houtCo, houtKey, houtInvEq, houtFrames, houtRoot,
    houtRootImp, houtRootNon, houtStackImp, houtCap⟩ :=
    sinkPushBuiltCall_simple_ok (s := p.1) (o := p.2) hinvP hpSink
      hpStacklt herrO hslackO hkcO
  let t : ParserState := (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
  have hparse : (sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
      .ok t := by
    simp only [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter]
    unfold parseNumberSource
    dsimp only
    rw [hfastKind]
    dsimp only
    rw [hfastEnd, hfastVal]
    change parserNumberFinishConstruction
      (sourceNumberEffects sampleSingletons m1Alloc dictEnv)
      { s with i := stop }
      ((sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
        { s with i := stop } v) = .ok t
    rw [hsel]
    unfold parserNumberFinishConstruction parserNumberPushBuiltOutcome
    change (match (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).2 with
      | Except.ok () => ScanOutcome.ok t
      | Except.error err =>
          ScanOutcome.error (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
            (ScanError.ofFail err)) = ScanOutcome.ok t
    rw [houtRes]
  have hcellT : CellIs t.snk.base.refs.inv p.2 (.int (PyLong.ofInt v)) := by
    change CellIs (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1.snk.base.refs.inv
      p.2 (.int (PyLong.ofInt v))
    rw [houtInvEq]
    exact hcell
  refine ⟨t, some p.2, hparse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    houtRoot, ?_⟩
  · exact houtInv
  · change t.i = stop
    rw [houtI]
    exact hframe.i_eq.trans rfl
  · change t.doc = s.doc
    rw [houtDoc]
    exact hframe.doc_eq.trans rfl
  · change t.n = s.n
    rw [houtN]
    exact hframe.n_eq.trans rfl
  · change t.refusal = s.refusal
    rw [houtRef]
    exact hframe.refusal_eq.trans rfl
  · change t.snk.base.pending = s.snk.base.pending
    rw [houtPend, hframe.pending_eq]
  · change t.snk.base.stackCap = s.snk.base.stackCap
    rw [houtCap, hframe.stackCap_eq]
  · change t.snk.base.frames = s.snk.base.frames
    rw [houtFrames, hframe.frames_eq]
  · intro hfr
    have hfrp : p.1.snk.base.frames = [] := by
      rw [hframe.frames_eq]; exact hfr
    exact houtRootImp hfrp
  · intro hfr
    have hfrp' : p.1.snk.base.frames ≠ [] := by
      rw [hframe.frames_eq]; exact hfr
    rw [houtStackImp hfrp', hframe.refsStack_eq]
  · intro hfr
    have hfrp' : p.1.snk.base.frames ≠ [] := by
      rw [hframe.frames_eq]; exact hfr
    rw [houtRootNon hfrp', hframe.refsRoot_eq]
  · exact ParserValueDenotes.number (S := sampleSingletons) (m := t.mem)
      (st := t.snk) (o := p.2) (lex := lex) (py := .int (PyLong.ofInt v))
      hcellT hnum

/-- Generic fast floating number trace on a simple inline state. -/
private theorem parseNumberSource_fast_floating_ok {s : ParserState}
    {lex : Bytes} {stop : Nat} {bits : UInt64}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s)
    (hstacklt : s.snk.base.frames = [] ∨
      s.snk.base.refs.stack.length < s.snk.base.stackCap)
    (hfastKind : (fastNumberAtSource s.doc s.n s.i).kind = .floating)
    (hfastEnd : (fastNumberAtSource s.doc s.n s.i).end = stop)
    (hfastBits : Float.toBits (fastNumberAtSource s.doc s.n s.i).fval = bits)
    (hstop : stop ≤ s.n)
    (hnum : ParserNumberObjectDenotes (.number lex) (.float (Float.ofBits bits))) :
    ∃ (t : ParserState) (slot : Option ObjId),
      (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
          .ok t ∧
      ParserInv sampleSingletons t ∧
      t.i = stop ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.refusal = s.refusal ∧
      t.snk.base.pending = s.snk.base.pending ∧
      t.snk.base.stackCap = s.snk.base.stackCap ∧
      t.snk.base.frames = s.snk.base.frames ∧
      (s.snk.base.frames = [] → t.snk.base.refs.root = slot) ∧
      (s.snk.base.frames ≠ [] →
        t.snk.base.refs.stack = s.snk.base.refs.stack ++ [slot]) ∧
      (s.snk.base.frames ≠ [] → t.snk.base.refs.root = s.snk.base.refs.root) ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.number lex) := by
  have hsimple' : C18SimpleState { s with i := stop } :=
    c18SimpleState_set_i hsimple
  have hinv1 : ParserInv sampleSingletons { s with i := stop } :=
    parserInv_of_set_i hinv hstop
  obtain ⟨s0w, o0w, hOk0⟩ :=
    parserNewFloatOk_exists_simple (s := { s with i := stop })
      (bits := bits) hinv1 hsimple'
  have hex : ∃ p : ParserState × ObjId,
      ParserNewFloatOk sampleSingletons dictEnv { s with i := stop }
        p.1 p.2 bits :=
    ⟨(s0w, o0w), hOk0⟩
  let p := Classical.choose hex
  have hp : ParserNewFloatOk sampleSingletons dictEnv { s with i := stop }
      p.1 p.2 bits := Classical.choose_spec hex
  have hsel : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newFloat
      { s with i := stop } bits = .ok (p.1, p.2) := by
    change selectNewFloat sampleSingletons dictEnv { s with i := stop } bits =
      .ok (p.1, p.2)
    unfold selectNewFloat
    rw [dif_pos hex]
  rcases hp with ⟨hden, hms, hcell, hlook, howned, herrO, hslackO, hkcO,
    hinvP, hframe, _, _⟩
  have hpMem : p.1.mem = Mem.empty := by
    rw [hframe.mem_eq]
    exact hsimple.1
  have hpSink : C18SimpleSink p.1.snk := by
    rcases hsimple with ⟨-, hstackPtr, hcachePtr, hcacheElem, hkcNone,
      honHeap, hcap, hscratch⟩
    exact ⟨by rw [hframe.stackPtr_eq]; exact hstackPtr,
      by rw [hframe.cachePtr_eq]; exact hcachePtr,
      by rw [hframe.cacheElemSize_eq]; exact hcacheElem,
      by rw [hframe.keyCacheSlot_eq]; exact hkcNone,
      by rw [hframe.onHeap_eq]; exact honHeap,
      by rw [hframe.stackCap_eq]; exact hcap,
      by rw [hframe.scratch_eq]; exact hscratch⟩
  have hpStacklt : p.1.snk.base.frames = [] ∨
      p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rcases hstacklt with h | h
    · left
      rw [hframe.frames_eq]
      exact h
    · right
      rw [hframe.refsStack_eq, hframe.stackCap_eq]
      exact h
  obtain ⟨houtRes, houtInv, houtDoc, houtN, houtI, houtRef, houtSaw,
    houtPend, houtCo, houtKey, houtInvEq, houtFrames, houtRoot,
    houtRootImp, houtRootNon, houtStackImp, houtCap⟩ :=
    sinkPushBuiltCall_simple_ok (s := p.1) (o := p.2) hinvP hpSink
      hpStacklt herrO hslackO hkcO
  let t : ParserState := (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
  have hparse : (sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
      .ok t := by
    simp only [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter]
    unfold parseNumberSource
    dsimp only
    rw [hfastKind]
    dsimp only
    rw [hfastEnd, hfastBits]
    change parserNumberFinishConstruction
      (sourceNumberEffects sampleSingletons m1Alloc dictEnv)
      { s with i := stop }
      ((sourceNumberEffects sampleSingletons m1Alloc dictEnv).newFloat
        { s with i := stop } bits) = .ok t
    rw [hsel]
    unfold parserNumberFinishConstruction parserNumberPushBuiltOutcome
    change (match (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).2 with
      | Except.ok () => ScanOutcome.ok t
      | Except.error err =>
          ScanOutcome.error (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
            (ScanError.ofFail err)) = ScanOutcome.ok t
    rw [houtRes]
  have hcellT : CellIs t.snk.base.refs.inv p.2 (.float (Float.ofBits bits)) := by
    change CellIs (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1.snk.base.refs.inv
      p.2 (.float (Float.ofBits bits))
    rw [houtInvEq]
    exact hcell
  refine ⟨t, some p.2, hparse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    houtRoot, ?_⟩
  · exact houtInv
  · change t.i = stop
    rw [houtI]
    exact hframe.i_eq.trans rfl
  · change t.doc = s.doc
    rw [houtDoc]
    exact hframe.doc_eq.trans rfl
  · change t.n = s.n
    rw [houtN]
    exact hframe.n_eq.trans rfl
  · change t.refusal = s.refusal
    rw [houtRef]
    exact hframe.refusal_eq.trans rfl
  · change t.snk.base.pending = s.snk.base.pending
    rw [houtPend, hframe.pending_eq]
  · change t.snk.base.stackCap = s.snk.base.stackCap
    rw [houtCap, hframe.stackCap_eq]
  · change t.snk.base.frames = s.snk.base.frames
    rw [houtFrames, hframe.frames_eq]
  · intro hfr
    have hfrp : p.1.snk.base.frames = [] := by
      rw [hframe.frames_eq]; exact hfr
    exact houtRootImp hfrp
  · intro hfr
    have hfrp' : p.1.snk.base.frames ≠ [] := by
      rw [hframe.frames_eq]; exact hfr
    rw [houtStackImp hfrp', hframe.refsStack_eq]
  · intro hfr
    have hfrp' : p.1.snk.base.frames ≠ [] := by
      rw [hframe.frames_eq]; exact hfr
    rw [houtRootNon hfrp', hframe.refsRoot_eq]
  · exact ParserValueDenotes.number (S := sampleSingletons) (m := t.mem)
      (st := t.snk) (o := p.2) (lex := lex) (py := .float (Float.ofBits bits))
      hcellT hnum

/-! ## Run initialization on witness states -/

theorem parserRunInitInv_witnessState_eq (doc : Bytes)
    (hle : doc.size ≤ keyCacheDocLimit)
    (hnw : Zjson.ParserProof.Core.isWsSpace
      ((doc[0]?).getD 0).toNat = false) :
    parserRunInitInv (witnessState doc 0 witnessRootSink) =
      { witnessState doc 0 witnessRootSink with
        cacheOn := true, keyCache := initialKeyCache } := by
  unfold parserRunInitInv
  dsimp only
  have hcache : parserCacheUsable (witnessState doc 0 witnessRootSink) = true := by
    simp [parserCacheUsable, FusedCacheUsableDenote, witnessState,
      witnessRootSink, witnessSink]
  have hkb : keyCacheBegin initialKeyCache doc.size = initialKeyCache := by
    unfold keyCacheBegin
    have htd : initialKeyCache.tornDown = false := rfl
    rw [if_neg (by simp [htd])]
    have hle' : decide (doc.size ≤ keyCacheDocLimit) = true := decide_eq_true hle
    simp [initialKeyCache, hle']
  rw [show parserCacheUsable (witnessState doc 0 witnessRootSink) = true
    from hcache]
  rw [show (witnessState doc 0 witnessRootSink).keyCache = initialKeyCache
      from rfl,
    show (witnessState doc 0 witnessRootSink).n = doc.size from rfl, hkb]
  by_cases hzero : doc.size = 0
  · have hnot : ¬ ((witnessState doc 0 witnessRootSink).i <
        ByteArray.size doc) := by
      simp [witnessState, hzero]
    unfold parserSkipWs
    rw [if_neg hnot]
  · have hi : (witnessState doc 0 witnessRootSink).i <
        (witnessState doc 0 witnessRootSink).n := by
      simp [witnessState]
      omega
    have hshape : (witnessState doc 0 witnessRootSink).n =
        (witnessState doc 0 witnessRootSink).doc.size := rfl
    exact parserSkipWs_eq_of_nonws_state hi hshape hnw

private theorem c18SimpleState_witnessRootSink (doc : Bytes) (i : Nat) :
    C18SimpleState (witnessState doc i witnessRootSink) := by
  refine ⟨rfl, ?_⟩
  simp [C18SimpleSink, witnessState, witnessRootSink, witnessSink]

private theorem c18_keyCacheBegin_initial_of_le {n : Nat}
    (hn : n ≤ keyCacheDocLimit) :
    keyCacheBegin initialKeyCache n = initialKeyCache := by
  unfold keyCacheBegin
  have htd : initialKeyCache.tornDown = false := rfl
  rw [if_neg (by simp [htd])]
  have hle : decide (n ≤ keyCacheDocLimit) = true := decide_eq_true hn
  simp [initialKeyCache, hle]

private theorem c18_number_123_numDen :
    ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31, 0x32, 0x33]))
      (.int (PyLong.ofInt 123)) := by
  refine ParserNumberObjectDenotes.signed
    (lex := ByteString.literal [0x31, 0x32, 0x33]) (v := 123) ?_ ?_ ?_
  · intro hEq
    have hlen : (ByteString.literal [0x31, 0x32, 0x33]).length = 3 := by decide
    rw [hEq] at hlen
    have hzero : (ByteString.empty : Bytes).length = 0 := rfl
    rw [hzero] at hlen
    omega
  · have hparse : parseDecimalLong ([0x31, 0x32, 0x33] ++ [0]) = .ok 123 := by
      decide
    simpa [ByteString.literal_toList] using hparse
  · decide

private theorem c18_floatOfDecimal_1_5 :
    floatOfDecimalBytes
      ((ByteString.literal [0x31, 0x2E, 0x35]).toList ++ [0]) =
      some (1.5 : Float) := by
  have h : floatOfDecimalBytes ((([0x31, 0x2E, 0x35] : List UInt8) ++ [0])) =
      some (Float.ofModel (Float.Model.ofScientific 15 (-1))) := by
    simp [floatOfDecimalBytes, cStringBytes, parseDecimalFloatList,
      takeDigits, takeDigitsAux]
  have hfl : (Float.ofModel (Float.Model.ofScientific 15 (-1))) =
      (1.5 : Float) := by decide
  simpa [ByteString.literal_toList, hfl] using h

private theorem c18_number_1_5_numDen :
    ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31, 0x2E, 0x35]))
      (.float (Float.ofBits (Float.toBits (1.5 : Float)))) := by
  refine ParserNumberObjectDenotes.floating
    (lex := ByteString.literal [0x31, 0x2E, 0x35])
    (bits := Float.toBits (1.5 : Float)) (f := (1.5 : Float)) ?_ ?_ rfl
  · intro hEq
    have hlen : (ByteString.literal [0x31, 0x2E, 0x35]).length = 3 := by decide
    rw [hEq] at hlen
    have hzero : (ByteString.empty : Bytes).length = 0 := rfl
    rw [hzero] at hlen
    omega
  · exact c18_floatOfDecimal_1_5

private theorem parseValueHereAuxInv_number_step {H : ParserInvOps sampleSingletons}
    {f depth : Nat} {s t : ParserState} {b : UInt8}
    (hi : s.i < s.n) (hb : s.doc[s.i]? = some b)
    (hnumBranch : b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39))
    (hnum : H.ops.parseNumber s = .ok t) :
    parseValueHereAuxInv H (f + 1) depth s = .ok t := by
  unfold parseValueHereAuxInv
  dsimp only
  rw [if_neg (by omega)]
  rw [hb]
  dsimp only
  rcases hnumBranch with rfl | ⟨hlo, hhi⟩
  · have hne7b : (0x2D : UInt8) ≠ 0x7B := by decide
    have hne5b : (0x2D : UInt8) ≠ 0x5B := by decide
    have hne22 : (0x2D : UInt8) ≠ 0x22 := by decide
    rw [if_neg hne7b, if_neg hne5b, if_neg hne22, if_pos rfl]
    exact hnum
  · have hne7b : b ≠ 0x7B := by
      intro he; rw [he] at hhi; exact absurd hhi (by decide)
    have hne5b : b ≠ 0x5B := by
      intro he; rw [he] at hhi; exact absurd hhi (by decide)
    have hne22 : b ≠ 0x22 := by
      intro he; rw [he] at hlo; exact absurd hlo (by decide)
    have hne2d : b ≠ 0x2D := by
      intro he; rw [he] at hlo; exact absurd hlo (by decide)
    rw [if_neg hne7b, if_neg hne5b, if_neg hne22, if_neg hne2d,
      if_pos ⟨hlo, hhi⟩]
    exact hnum

/-- Concrete run acceptance of the integer document `123`. -/
theorem witness_c18_run_accept_number_123 :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x31, 0x32, 0x33]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.number (ByteString.literal [0x31, 0x32, 0x33])) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x31, 0x32, 0x33]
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
    rw [hs3eq]
    simp [s0, witnessState]
  have hs3n : s3.n = 3 := by
    rw [hs3eq]
    simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by
    rw [hs3eq]
    simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]
    simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]
    simp [s0, witnessState]
  have hs3simple : C18SimpleState s3 := by
    refine ⟨hs3mem, ?_⟩
    rw [hs3snk]
    simp [C18SimpleSink, witnessRootSink, witnessSink]
  have hsimple : C18SimpleState ({ s3 with i := 3 }) := by
    rw [hs3eq]
    simp [C18SimpleState, C18SimpleSink, s0, witnessState, witnessRootSink,
      witnessSink]
  have hfast := witness_fastNumberAt_123
  dsimp only at hfast
  obtain ⟨hkind0, hend0, hival0⟩ := hfast
  have hfastKind : (fastNumberAtSource s3.doc s3.n s3.i).kind = .integer := by
    rw [hs3doc, hs3n, hs3i]
    exact hkind0
  have hfastEnd : (fastNumberAtSource s3.doc s3.n s3.i).end = 3 := by
    rw [hs3doc, hs3n, hs3i]
    exact hend0
  have hfastVal : (fastNumberAtSource s3.doc s3.n s3.i).ival = 123 := by
    rw [hs3doc, hs3n, hs3i]
    exact hival0
  have hstacklt : s3.snk.base.frames = [] ∨
      s3.snk.base.refs.stack.length < s3.snk.base.stackCap := by
    left
    rw [hs3snk]
    simp [witnessRootSink, witnessSink]
  obtain ⟨t, slot, hnum, hinvT, hti, htdoc, htn, htref, htPending,
    htCap, htFrames, htRootImp, htStackImp, htRootPres, hroot, hval⟩ :=
    parseNumberSource_fast_signed_ok (s := s3) (lex := doc) (v := 123)
      (stop := 3) hinv3 hs3simple hstacklt hfastKind hfastEnd hfastVal
      (by omega) c18_number_123_numDen
  have hnumH : H.ops.parseNumber s3 = .ok t := by
    simpa [H] using hnum
  have hvalue : parseValueHereSourceInv H 0 s3 = .ok t := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 8 + 1 by
      rw [hs3n, hs3i]]
    exact parseValueHereAuxInv_number_step (H := H) (f := 8) (depth := 0)
      (s := s3) (t := t) (b := 0x31)
      (by rw [hs3i, hs3n]; omega)
      (by rw [hs3doc, hs3i]; decide)
      (by right; decide) hnumH
  have hskip : parserSkipWs t = t := by
    have hnot : ¬ t.i < t.n := by
      rw [hti, htn, hs3n]
      omega
    unfold parserSkipWs
    simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok t := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    rw [hskip]
    have hnot : ¬ t.i < t.n := by
      rw [hti, htn, hs3n]
      omega
    simp [hnot]
  exact ⟨t, slot, hrun, hinvT, hroot, hval⟩

/-- Concrete run acceptance of the floating document `1.5`. -/
theorem witness_c18_run_accept_float_1_5 :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x31, 0x2E, 0x35]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.number (ByteString.literal [0x31, 0x2E, 0x35])) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x31, 0x2E, 0x35]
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
  have hs3n : s3.n = 3 := by
    rw [hs3eq]; simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3simple : C18SimpleState s3 := by
    refine ⟨hs3mem, ?_⟩
    rw [hs3snk]
    simp [C18SimpleSink, witnessRootSink, witnessSink]
  have hfast := witness_fastNumberAt_1_5
  dsimp only at hfast
  obtain ⟨hkind0, hend0, hval0⟩ := hfast
  have hfastKind : (fastNumberAtSource s3.doc s3.n s3.i).kind = .floating := by
    rw [hs3doc, hs3n, hs3i]; exact hkind0
  have hfastEnd : (fastNumberAtSource s3.doc s3.n s3.i).end = 3 := by
    rw [hs3doc, hs3n, hs3i]; exact hend0
  have hfastFval : (fastNumberAtSource s3.doc s3.n s3.i).fval = (1.5 : Float) := by
    rw [hs3doc, hs3n, hs3i]; exact hval0
  have hfastBits : Float.toBits (fastNumberAtSource s3.doc s3.n s3.i).fval =
      Float.toBits (1.5 : Float) := by rw [hfastFval]
  have hstacklt : s3.snk.base.frames = [] ∨
      s3.snk.base.refs.stack.length < s3.snk.base.stackCap := by
    left
    rw [hs3snk]
    simp [witnessRootSink, witnessSink]
  obtain ⟨t, slot, hnum, hinvT, hti, htdoc, htn, htref, htPending,
    htCap, htFrames, htRootImp, htStackImp, htRootPres, hroot, hval⟩ :=
    parseNumberSource_fast_floating_ok (s := s3) (lex := doc)
      (stop := 3) (bits := Float.toBits (1.5 : Float)) hinv3 hs3simple
      hstacklt hfastKind hfastEnd hfastBits (by omega) c18_number_1_5_numDen
  have hnumH : H.ops.parseNumber s3 = .ok t := by
    simpa [H] using hnum
  have hvalue : parseValueHereSourceInv H 0 s3 = .ok t := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 8 + 1 by
      rw [hs3n, hs3i]]
    exact parseValueHereAuxInv_number_step (H := H) (f := 8) (depth := 0)
      (s := s3) (t := t) (b := 0x31)
      (by rw [hs3i, hs3n]; omega)
      (by rw [hs3doc, hs3i]; decide)
      (by right; decide) hnumH
  have hskip : parserSkipWs t = t := by
    have hnot : ¬ t.i < t.n := by
      rw [hti, htn, hs3n]; omega
    unfold parserSkipWs
    simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok t := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    rw [hskip]
    have hnot : ¬ t.i < t.n := by
      rw [hti, htn, hs3n]; omega
    simp [hnot]
  exact ⟨t, slot, hrun, hinvT, hroot, hval⟩

/-! ## Empty DOM constructor existence and simple push -/

private theorem c18NewEmptyListCall_exists (s : ParserState) :
    ∃ s' o, NewEmptyListCall dictEnv s s' (.ok o) := by
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.list [])
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } } }
  refine ⟨s', o, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · left
    refine ⟨[], ?_⟩
    unfold listNew
    refine ⟨?_, rfl⟩
    exact ⟨o, rfl, hfresh, hown, hbor, rfl⟩

private theorem c18NewEmptyDictCall_exists (s : ParserState) :
    ∃ s' o, NewEmptyDictCall dictEnv s s' (.ok o) := by
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.dict [])
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } } }
  refine ⟨s', o, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · left
    refine ⟨[], ?_⟩
    unfold dictNew
    refine ⟨?_, rfl⟩
    exact ⟨o, rfl, hfresh, hown, hbor, rfl⟩

private theorem pushBuiltDom_emptyList_simple {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s)
    (hstacklt : s.snk.base.frames = [] ∨
      s.snk.base.refs.stack.length < s.snk.base.stackCap) :
    ∃ (t : ParserState) (slot : Option ObjId),
      pushBuiltDom (sourceFullOps sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)) m1Alloc dictEnv
        false s = (t, .ok ()) ∧
      ParserInv sampleSingletons t ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧ t.refusal = s.refusal ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.array []) := by
  obtain ⟨s', o, hcall⟩ := c18NewEmptyListCall_exists s
  have hok : ∃ p : ParserState × ObjId,
      NewEmptyListCall dictEnv s p.1 (.ok p.2) := ⟨(s', o), hcall⟩
  let p := Classical.choose hok
  have hp : NewEmptyListCall dictEnv s p.1 (.ok p.2) :=
    Classical.choose_spec hok
  have hadapter : sourceEmptyListAdapter dictEnv s = (p.1, .ok p.2) := by
    unfold sourceEmptyListAdapter
    rw [dif_pos hok]
  obtain ⟨hpInv, hpDoc, hpN, hpI, hpSaw, hpRef, hpCo, hpKey,
    hpFacts, -⟩ := NewEmptyListCall.inv_and_facts (S := sampleSingletons)
      (E := dictEnv) hp hinv
  obtain ⟨-, -, -, hpErrFresh, hpSlack, hpKcFresh, hpCell, hpOwnEq⟩ :=
    hpFacts p.2 rfl
  have hpFrame := hp.1
  have hpMem : p.1.mem = Mem.empty := by
    rw [hpFrame.mem_eq]
    exact hsimple.1
  have hpSink : C18SimpleSink p.1.snk := by
    rcases hsimple with ⟨-, hstackPtr, hcachePtr, hcacheElem, hkcNone,
      honHeap, hcap, hscratch⟩
    exact ⟨by rw [hpFrame.stackPtr_eq]; exact hstackPtr,
      by rw [hpFrame.cachePtr_eq]; exact hcachePtr,
      by rw [hpFrame.cacheElemSize_eq]; exact hcacheElem,
      by rw [hpFrame.keyCacheSlot_eq]; exact hkcNone,
      by rw [hpFrame.onHeap_eq]; exact honHeap,
      by rw [hpFrame.stackCap_eq]; exact hcap,
      by rw [hpFrame.scratch_eq]; exact hscratch⟩
  have hpStacklt : p.1.snk.base.frames = [] ∨
      p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rcases hstacklt with h | h
    · left
      rw [hpFrame.frames_eq]
      exact h
    · right
      rw [hpFrame.refsStack_eq, hpFrame.stackCap_eq]
      exact h
  have hpErr : p.2 ∉ p.1.snk.base.refs.inv.errRefs := by
    have heq := NewEmptyListCall_ok_errRefs_eq hp
    rw [show p.2 = p.2 from rfl] at hpErrFresh
    rw [heq]
    exact hpErrFresh
  have hpKc : p.2 ∉ p.1.keyCache.ids := by
    rw [hpKey]
    exact hpKcFresh
  obtain ⟨houtRes, houtInv, houtDoc, houtN, houtI, houtRef, houtSaw,
    houtPend, houtCo, houtKey, houtInvEq, houtFrames, houtRoot,
    houtRootImp, houtRootNon, houtStackImp, houtCap⟩ :=
    sinkPushBuiltCall_simple_ok (s := p.1) (o := p.2) hpInv hpSink
      hpStacklt hpErr hpSlack hpKc
  let t : ParserState := (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
  have hdom : pushBuiltDom (sourceFullOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)) m1Alloc dictEnv
      false s = (t, .ok ()) := by
    unfold pushBuiltDom
    dsimp only
    have hnew : (sourceFullOps sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)).newEmptyList =
        sourceEmptyListAdapter dictEnv := rfl
    rw [hnew, hadapter]
    exact Prod.ext rfl houtRes
  have hcellT : CellIs t.snk.base.refs.inv p.2 (.list []) := by
    change CellIs (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1.snk.base.refs.inv
      p.2 (.list [])
    rw [houtInvEq]
    exact hpCell
  have hval : ParserValueDenotes sampleSingletons t.mem t.snk (some p.2)
      (.array []) :=
    ParserValueDenotes.array_nil (S := sampleSingletons) (m := t.mem)
      (st := t.snk) (o := p.2) hcellT
  refine ⟨t, some p.2, hdom, houtInv, ?_, ?_, ?_, ?_, houtRoot, hval⟩
  · change t.doc = s.doc
    rw [houtDoc, hpDoc]
  · change t.n = s.n
    rw [houtN, hpN]
  · change t.i = s.i
    rw [houtI, hpI]
  · change t.refusal = s.refusal
    rw [houtRef, hpRef]

theorem pushBuiltDom_emptyDict_simple {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s)
    (hstacklt : s.snk.base.frames = [] ∨
      s.snk.base.refs.stack.length < s.snk.base.stackCap) :
    ∃ (t : ParserState) (slot : Option ObjId),
      pushBuiltDom (sourceFullOps sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)) m1Alloc dictEnv
        true s = (t, .ok ()) ∧
      ParserInv sampleSingletons t ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧ t.refusal = s.refusal ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.object []) ∧
      t.snk.base.pending = s.snk.base.pending ∧
      t.snk.base.stackCap = s.snk.base.stackCap ∧
      t.snk.base.frames = s.snk.base.frames ∧
      (s.snk.base.frames = [] -> t.snk.base.refs.root = slot) ∧
      (s.snk.base.frames ≠ [] ->
        t.snk.base.refs.stack = s.snk.base.refs.stack ++ [slot]) ∧
      (s.snk.base.frames ≠ [] ->
        t.snk.base.refs.root = s.snk.base.refs.root) := by
  obtain ⟨s', o, hcall⟩ := c18NewEmptyDictCall_exists s
  have hok : ∃ p : ParserState × ObjId,
      NewEmptyDictCall dictEnv s p.1 (.ok p.2) := ⟨(s', o), hcall⟩
  let p := Classical.choose hok
  have hp : NewEmptyDictCall dictEnv s p.1 (.ok p.2) :=
    Classical.choose_spec hok
  have hadapter : sourceEmptyDictAdapter dictEnv s = (p.1, .ok p.2) := by
    unfold sourceEmptyDictAdapter
    rw [dif_pos hok]
  obtain ⟨hpInv, hpDoc, hpN, hpI, hpSaw, hpRef, hpCo, hpKey,
    hpFacts, -⟩ := NewEmptyDictCall.inv_and_facts (S := sampleSingletons)
      (E := dictEnv) hp hinv
  obtain ⟨-, -, -, hpErrFresh, hpSlack, hpKcFresh, hpCell, hpOwnEq⟩ :=
    hpFacts p.2 rfl
  have hpFrame := hp.1
  have hpMem : p.1.mem = Mem.empty := by
    rw [hpFrame.mem_eq]
    exact hsimple.1
  have hpSink : C18SimpleSink p.1.snk := by
    rcases hsimple with ⟨-, hstackPtr, hcachePtr, hcacheElem, hkcNone,
      honHeap, hcap, hscratch⟩
    exact ⟨by rw [hpFrame.stackPtr_eq]; exact hstackPtr,
      by rw [hpFrame.cachePtr_eq]; exact hcachePtr,
      by rw [hpFrame.cacheElemSize_eq]; exact hcacheElem,
      by rw [hpFrame.keyCacheSlot_eq]; exact hkcNone,
      by rw [hpFrame.onHeap_eq]; exact honHeap,
      by rw [hpFrame.stackCap_eq]; exact hcap,
      by rw [hpFrame.scratch_eq]; exact hscratch⟩
  have hpStacklt : p.1.snk.base.frames = [] ∨
      p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rcases hstacklt with h | h
    · left
      rw [hpFrame.frames_eq]
      exact h
    · right
      rw [hpFrame.refsStack_eq, hpFrame.stackCap_eq]
      exact h
  have hpErr : p.2 ∉ p.1.snk.base.refs.inv.errRefs := by
    have heq := NewEmptyDictCall_ok_errRefs_eq hp
    rw [heq]
    exact hpErrFresh
  have hpKc : p.2 ∉ p.1.keyCache.ids := by
    rw [hpKey]
    exact hpKcFresh
  obtain ⟨houtRes, houtInv, houtDoc, houtN, houtI, houtRef, houtSaw,
    houtPend, houtCo, houtKey, houtInvEq, houtFrames, houtRoot,
    houtRootImp, houtRootNon, houtStackImp, houtCap⟩ :=
    sinkPushBuiltCall_simple_ok (s := p.1) (o := p.2) hpInv hpSink
      hpStacklt hpErr hpSlack hpKc
  let t : ParserState := (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
  have hdom : pushBuiltDom (sourceFullOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)) m1Alloc dictEnv
      true s = (t, .ok ()) := by
    unfold pushBuiltDom
    dsimp only
    have hnew : (sourceFullOps sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)).newEmptyDict =
        sourceEmptyDictAdapter dictEnv := rfl
    rw [hnew, hadapter]
    exact Prod.ext rfl houtRes
  have hcellT : CellIs t.snk.base.refs.inv p.2 (.dict []) := by
    change CellIs (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1.snk.base.refs.inv
      p.2 (.dict [])
    rw [houtInvEq]
    exact hpCell
  have hval : ParserValueDenotes sampleSingletons t.mem t.snk (some p.2)
      (.object []) :=
    ParserValueDenotes.object_nil (S := sampleSingletons) (m := t.mem)
      (st := t.snk) (o := p.2) hcellT
  refine ⟨t, some p.2, hdom, houtInv, ?_, ?_, ?_, ?_, houtRoot, hval,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change t.doc = s.doc
    rw [houtDoc, hpDoc]
  · change t.n = s.n
    rw [houtN, hpN]
  · change t.i = s.i
    rw [houtI, hpI]
  · change t.refusal = s.refusal
    rw [houtRef, hpRef]
  · change t.snk.base.pending = s.snk.base.pending
    rw [houtPend, hpFrame.pending_eq]
  · change t.snk.base.stackCap = s.snk.base.stackCap
    rw [houtCap, hpFrame.stackCap_eq]
  · change t.snk.base.frames = s.snk.base.frames
    rw [houtFrames, hpFrame.frames_eq]
  · intro hfr
    change t.snk.base.refs.root = some p.2
    have hfrp : p.1.snk.base.frames = [] := by
      rw [hpFrame.frames_eq]; exact hfr
    exact houtRootImp hfrp
  · intro hfr
    change t.snk.base.refs.stack = s.snk.base.refs.stack ++ [some p.2]
    have hfrp : p.1.snk.base.frames ≠ [] := by
      rw [hpFrame.frames_eq]; exact hfr
    rw [houtStackImp hfrp, hpFrame.refsStack_eq]
  · intro hfr
    change t.snk.base.refs.root = s.snk.base.refs.root
    have hfrp : p.1.snk.base.frames ≠ [] := by
      rw [hpFrame.frames_eq]; exact hfr
    rw [houtRootNon hfrp, hpFrame.refsRoot_eq]

/-! ## Fast empty-container value traces -/

private theorem parseValueHereSourceInv_fast_empty_array {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : C18SimpleState s)
    (hstacklt : s.snk.base.frames = [] ∨
      s.snk.base.refs.stack.length < s.snk.base.stackCap)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n)
    (hb : s.doc[s.i]? = some 0x5B)
    (hnext : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D) :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseValueHereSourceInv (sourceFullInvOps sampleSingletons m1Alloc
        dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)) 0 s = .ok t ∧
      ParserInv sampleSingletons t ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i + 2 ∧
      t.refusal = s.refusal ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.array []) := by
  let s4 : ParserState := { s with i := s.i + 2 }
  have hsimple4 : C18SimpleState s4 := by
    exact ⟨hsimple.1, hsimple.2⟩
  have hinv4 : ParserInv sampleSingletons s4 :=
    parserInv_of_set_i hinv (by omega)
  have hstacklt4 : s4.snk.base.frames = [] ∨
      s4.snk.base.refs.stack.length < s4.snk.base.stackCap := hstacklt
  obtain ⟨t, slot, hpush, hinvT, htdoc, htn, hti, htref, hroot, hval⟩ :=
    pushBuiltDom_emptyList_simple (s := s4) hinv4 hsimple4 hstacklt4
  have hvalue : parseValueHereSourceInv (sourceFullInvOps sampleSingletons
      m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)) 0 s = .ok t := by
    unfold parseValueHereSourceInv parseValueHereAuxInv
    dsimp only
    have hge : ¬ s.i ≥ s.n := by omega
    rw [if_neg hge]
    rw [hb]
    dsimp only
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
    rw [if_pos rfl]
    rw [if_neg (by decide : ¬ (0 : Nat) ≥ sinkMaxDepth)]
    have hcond : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D := hnext
    rw [if_pos hcond]
    have hpush' : pushBuiltDom (sourceFullOps sampleSingletons m1Alloc
        dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)) m1Alloc dictEnv
        false s4 = (t, .ok ()) := by
      simpa [sourceFullInvOps] using hpush
    change failCallOutcome (pushBuiltDom (sourceFullOps sampleSingletons
      m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)) m1Alloc dictEnv
        false s4) = .ok t
    rw [hpush']
    rfl
  refine ⟨t, slot, hvalue, hinvT, ?_, ?_, ?_, ?_, hroot, hval⟩
  · rw [htdoc]
  · rw [htn]
  · rw [hti]
  · rw [htref]

/-! ## Composed loop and value step helpers -/

theorem parseValueHereAuxInv_string_step {H : ParserInvOps sampleSingletons}
    {f depth : Nat} {s t : ParserState}
    (hi : s.i < s.n) (hb : s.doc[s.i]? = some 0x22)
    (hstr : H.ops.parseString s false = .ok t) :
    parseValueHereAuxInv H (f + 1) depth s = .ok t := by
  unfold parseValueHereAuxInv
  dsimp only
  rw [if_neg (by omega)]
  rw [hb]
  dsimp only
  rw [if_neg (by decide : (0x22 : UInt8) ≠ 0x7B),
    if_neg (by decide : (0x22 : UInt8) ≠ 0x5B), if_pos rfl]
  exact hstr

theorem parseArrayAuxInv_step {H : ParserInvOps sampleSingletons}
    {f depth : Nat} {s s1 s2 : ParserState}
    (hopen : openState s = s1)
    (hnotempty : ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D))
    (hbegin : sinkBeginCall false s1 = (s2, .ok ())) :
    parseArrayAuxInv H (f + 1) depth s =
      parseArrayLoopInv H f depth s2 := by
  unfold parseArrayAuxInv
  dsimp only
  rw [hopen]
  rw [if_neg hnotempty]
  exact tryFailCall_ok (sinkBeginCall false)
    (fun s => parseArrayLoopInv H f depth s) hbegin

theorem parseArrayLoopInv_step {H : ParserInvOps sampleSingletons}
    {f depth : Nat} {s : ParserState} {lead : UInt8}
    (hi : s.i < s.n) (hlead : s.doc[s.i]? = some lead) :
    parseArrayLoopInv H (f + 1) depth s =
      match arrayAfterValueInv H f depth s lead with
      | .ok s1 =>
          match arrayTailChoiceInv H s1 with
          | .cont s2 => parseArrayLoopInv H f depth s2
          | .finish out => out
      | .error s1 e => .error s1 e
      | .outOfFuel s1 => .outOfFuel s1 := by
  conv => lhs; unfold parseArrayLoopInv; dsimp only
  rw [if_neg (by omega)]
  rw [hlead]
  conv => lhs; dsimp only
  unfold arrayAfterValueInv
  rfl

/-- Concrete run acceptance of the empty array document `[]`. -/
theorem witness_c18_run_accept_empty :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x5B, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.array []) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x5B, 0x5D]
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
  have hs3doc : s3.doc = doc := by rw [hs3eq]; simp [s0, witnessState]
  have hs3n : s3.n = 2 := by
    rw [hs3eq]; simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3simple : C18SimpleState s3 := by
    refine ⟨hs3mem, ?_⟩
    rw [hs3snk]
    simp [C18SimpleSink, witnessRootSink, witnessSink]
  have hshape : s3.n = s3.doc.size := by rw [hs3n, hs3doc]; rfl
  have hlt : s3.i < s3.n := by rw [hs3i, hs3n]; omega
  have hb : s3.doc[s3.i]? = some 0x5B := by
    rw [hs3doc, hs3i]; decide
  have hnext : s3.i + 1 < s3.n ∧ s3.doc[s3.i + 1]? = some 0x5D := by
    rw [hs3i, hs3n, hs3doc]; decide
  have hstacklt : s3.snk.base.frames = [] ∨
      s3.snk.base.refs.stack.length < s3.snk.base.stackCap := by
    left
    rw [hs3snk]; simp [witnessRootSink, witnessSink]
  obtain ⟨t, slot, hvalue, hinvT, htdoc, htn, hti, htref, hroot, hval⟩ :=
    parseValueHereSourceInv_fast_empty_array (s := s3) hinv3 hs3simple
      hstacklt hshape hlt hb hnext
  have hrun : parserRunSourceInv H s0 = .ok t := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    have hnot : ¬ t.i < t.n := by
      rw [hti, htn, hs3n, hs3i]; omega
    have hskip : parserSkipWs t = t := by
      unfold parserSkipWs
      simp [hnot]
    rw [hskip]
    simp [hnot]
  exact ⟨t, slot, hrun, hinvT, hroot, hval⟩

/-- Concrete run refusal for trailing data on the empty array document `[]x`. -/
theorem witness_c18_run_refuse_trailing :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x5B, 0x5D, 0x78]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ t : ParserState,
      parserRunSourceInv H s0 = .error t .refused ∧
      t.refusal.reason = sinkReasonTrailingData ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x5B, 0x5D, 0x78]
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
  have hs3doc : s3.doc = doc := by rw [hs3eq]; simp [s0, witnessState]
  have hs3n : s3.n = 3 := by
    rw [hs3eq]; simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3simple : C18SimpleState s3 := by
    refine ⟨hs3mem, ?_⟩
    rw [hs3snk]
    simp [C18SimpleSink, witnessRootSink, witnessSink]
  have hshape : s3.n = s3.doc.size := by rw [hs3n, hs3doc]; rfl
  have hlt : s3.i < s3.n := by rw [hs3i, hs3n]; omega
  have hb : s3.doc[s3.i]? = some 0x5B := by
    rw [hs3doc, hs3i]; decide
  have hnext : s3.i + 1 < s3.n ∧ s3.doc[s3.i + 1]? = some 0x5D := by
    rw [hs3i, hs3n, hs3doc]; decide
  have hstacklt : s3.snk.base.frames = [] ∨
      s3.snk.base.refs.stack.length < s3.snk.base.stackCap := by
    left
    rw [hs3snk]; simp [witnessRootSink, witnessSink]
  obtain ⟨t, slot, hvalue, hinvT, htdoc, htn, hti, htref, hroot, hval⟩ :=
    parseValueHereSourceInv_fast_empty_array (s := s3) hinv3 hs3simple
      hstacklt hshape hlt hb hnext
  have hlt2 : t.i < t.n := by
    rw [hti, htn, hs3n, hs3i]; omega
  have hshapeT : t.n = t.doc.size := by
    rw [htn, htdoc, hs3n, hs3doc]; rfl
  have hnwT : Zjson.ParserProof.Core.isWsSpace
      ((t.doc[t.i]?).getD 0).toNat = false := by
    rw [htdoc, hti, hs3doc]; decide
  have hskip : parserSkipWs t = t :=
    parserSkipWs_eq_of_nonws_state hlt2 hshapeT hnwT
  let e : ParserState :=
    { t with refusal :=
        { reason := sinkReasonTrailingData, offset := t.i, depth := false } }
  have hrun : parserRunSourceInv H s0 = .error e .refused := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    rw [hskip]
    simp [hlt2, returnErrorOutcome, parserFailSource, e]
  have hinvE : ParserInv sampleSingletons e := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state, e] using h
  refine ⟨e, hrun, ?_, hinvE⟩
  rfl

theorem parseValueHereAuxInv_array_step {H : ParserInvOps sampleSingletons}
    {f depth : Nat} {s : ParserState} {out : ScanOutcome ParserState}
    (hi : s.i < s.n) (hb : s.doc[s.i]? = some 0x5B)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D))
    (hdepth : ¬ depth ≥ sinkMaxDepth)
    (harr : parseArrayAuxInv H f depth s = out) :
    parseValueHereAuxInv H (f + 1) depth s = out := by
  unfold parseValueHereAuxInv
  dsimp only
  rw [if_neg (by omega)]
  rw [hb]
  dsimp only
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
  rw [if_pos rfl]
  rw [if_neg hdepth]
  rw [if_neg hnotempty]
  exact harr

private theorem c18_number_1_numDen :
    ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31])) (.int (PyLong.ofInt 1)) := by
  refine ParserNumberObjectDenotes.signed
    (lex := ByteString.literal [0x31]) (v := 1) ?_ ?_ ?_
  · intro hEq
    have hlen : (ByteString.literal [0x31]).length = 1 := by decide
    rw [hEq] at hlen
    have hzero : (ByteString.empty : Bytes).length = 0 := rfl
    rw [hzero] at hlen
    omega
  · have hparse : parseDecimalLong ([0x31] ++ [0]) = .ok 1 := by decide
    simpa [ByteString.literal_toList] using hparse
  · decide

/-- Concrete run refusal for expected comma on `[1 2]`. -/
theorem witness_c18_run_refuse_expected_comma :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x5B, 0x31, 0x20, 0x32, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ t : ParserState,
      parserRunSourceInv H s0 = .error t .refused ∧
      t.refusal.reason = sinkReasonExpectedComma ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x5B, 0x31, 0x20, 0x32, 0x5D]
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
  have hs3doc : s3.doc = doc := by rw [hs3eq]; simp [s0, witnessState]
  have hs3n : s3.n = 5 := by
    rw [hs3eq]; simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  let s_open : ParserState := { s3 with i := 1 }
  have hopen : openState s3 = s_open := by
    have hshape : s3.n = s3.doc.size := by rw [hs3n, hs3doc]; rfl
    have hpos : s3.i + 1 < s3.n := by rw [hs3i, hs3n]; omega
    have hnonws : Zjson.ParserProof.Core.isWsSpace
        ((s3.doc[s3.i + 1]?).getD 0).toNat = false := by
      rw [hs3doc, hs3i]; decide
    change openState s3 = { s3 with i := 1 }
    rw [openState_nonws_of_sample hshape hpos hnonws]
    simp [hs3i]
  have hsopen_doc : s_open.doc = doc := by simp [s_open, hs3doc]
  have hsopen_n : s_open.n = 5 := by simp [s_open, hs3n]
  have hsopen_i : s_open.i = 1 := rfl
  have hsopen_snk : s_open.snk = witnessRootSink := by
    simp [s_open, hs3snk]
  have hsopen_mem : s_open.mem = Mem.empty := by
    simp [s_open, hs3mem]
  have hinv_open : ParserInv sampleSingletons s_open := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s3) (i := 1)
      hinv3 (by rw [hs3n]; decide)
    simpa [s_open] using h
  let s_loop : ParserState :=
    { s_open with
        snk := { s_open.snk with
          base := { s_open.snk.base with frames := [c18ArrayFrame] } } }
  have hlead1 : s_open.doc[s_open.i]? = some 0x31 := by
    rw [hsopen_doc, hsopen_i]; decide
  have hnotempty : ¬ (s_open.i < s_open.n ∧
      s_open.doc[s_open.i]? = some 0x5D) := by
    intro h
    rw [hlead1] at h
    exact absurd h.2 (by decide)
  have hbegin : sinkBeginCall false s_open = (s_loop, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : s_open.snk.base.frames.length ≠ maxFrames := by
      simp [s_open, s3, hs3snk, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s_loop, c18ArrayFrame, s_open, s3, hs3snk, hs3i,
      witnessRootSink, witnessSink]
  have hinv_loop : ParserInv sampleSingletons s_loop := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_open false).1
    rw [hbegin] at h
    exact h
  have hsloop_doc : s_loop.doc = doc := by simp [s_loop, hsopen_doc]
  have hsloop_n : s_loop.n = 5 := by simp [s_loop, hsopen_n]
  have hsloop_i : s_loop.i = 1 := by simp [s_loop, hsopen_i]
  have hsloop_mem : s_loop.mem = Mem.empty := by
    simp [s_loop, hsopen_mem]
  have hsloop_snk : C18SimpleSink s_loop.snk := by
    simp [C18SimpleSink, s_loop, s_open, hs3snk, hs3i, witnessRootSink,
      witnessSink]
  have hsloop_simple : C18SimpleState s_loop := ⟨hsloop_mem, hsloop_snk⟩
  have hsloop_stacklt : s_loop.snk.base.frames = [] ∨
      s_loop.snk.base.refs.stack.length < s_loop.snk.base.stackCap := by
    right
    simp [s_loop, s_open, hs3snk, hs3i, witnessRootSink, witnessSink,
      fusedInlineNodes]
  have hfastKind : (fastNumberAtSource s_loop.doc s_loop.n s_loop.i).kind =
      .integer := by
    rw [hsloop_doc, hsloop_n, hsloop_i]; decide
  have hfastEnd : (fastNumberAtSource s_loop.doc s_loop.n s_loop.i).end = 2 := by
    rw [hsloop_doc, hsloop_n, hsloop_i]; decide
  have hfastVal : (fastNumberAtSource s_loop.doc s_loop.n s_loop.i).ival = 1 := by
    rw [hsloop_doc, hsloop_n, hsloop_i]; decide
  obtain ⟨t, slot, hnum, hinvT, hti, htdoc, htn, htref, htPending,
    htCap, htFrames, htRootImp, htStackImp, htRootPres, hroot, hval⟩ :=
    parseNumberSource_fast_signed_ok (s := s_loop)
      (lex := ByteString.literal [0x31]) (v := 1) (stop := 2)
      hinv_loop hsloop_simple hsloop_stacklt hfastKind hfastEnd hfastVal
      (by rw [hsloop_n]; omega) c18_number_1_numDen
  have hnumH : H.ops.parseNumber s_loop = .ok t := by
    simpa [H] using hnum
  have htdoc' : t.doc = doc := by rw [htdoc, hsloop_doc]
  have htn' : t.n = 5 := by rw [htn, hsloop_n]
  have hti' : t.i = 2 := hti
  have hlt2 : t.i < t.n := by rw [hti', htn']; omega
  have hws : wsScanFrom doc 2 = 3 := by decide
  have hskip : parserSkipWs t = { t with i := 3 } := by
    unfold parserSkipWs
    rw [if_pos hlt2]
    simp [hti', htdoc', hws]
  let s_err : ParserState :=
    { t with
        i := 3
        refusal :=
          { reason := sinkReasonExpectedComma, offset := 3, depth := false } }
  have htail : arrayTailChoiceInv H t = .finish (.error s_err .refused) := by
    unfold arrayTailChoiceInv arraySlowTailInv
    dsimp only
    rw [hti', htn', htdoc']
    have hb2 : doc[2]? = some 0x20 := by decide
    have hb3 : doc[3]? = some 0x32 := by decide
    have hskip' : parserSkipWs t = { t with i := 3 } := hskip
    simp [hti', htn', htdoc', hb2, hb3, hskip', returnErrorOutcome,
      parserFailSource, s_err]
  have hafter : arrayAfterValueInv H 10 0 s_loop 0x31 = .ok t := by
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x74 ∨
      (0x31 : UInt8) = 0x66 ∨ (0x31 : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x2D))]
    rw [if_pos (by decide : (0x30 : UInt8) ≤ 0x31 ∧
      (0x31 : UInt8) ≤ 0x39)]
    exact hnumH
  have hloop : parseArrayLoopInv H 11 0 s_loop =
      .error s_err .refused := by
    have hstep := parseArrayLoopInv_step (H := H) (f := 10) (depth := 0)
      (s := s_loop) (lead := 0x31)
      (by rw [hsloop_i, hsloop_n]; omega)
      (by rw [hsloop_doc, hsloop_i]; decide)
    rw [show (11 : Nat) = 10 + 1 from rfl, hstep]
    rw [hafter]
    dsimp only
    rw [htail]
  have harr : parseArrayAuxInv H 12 0 s3 = .error s_err .refused := by
    have hstep := parseArrayAuxInv_step (H := H) (f := 11) (depth := 0)
      (s := s3) (s1 := s_open) (s2 := s_loop) hopen hnotempty hbegin
    rw [show (12 : Nat) = 11 + 1 from rfl, hstep, hloop]
  have hvalue : parseValueHereSourceInv H 0 s3 = .error s_err .refused := by
    unfold parseValueHereSourceInv
    change parseValueHereAuxInv H (2 * (s3.n - s3.i + 1) + 1) 0 s3 =
      .error s_err .refused
    rw [hs3n, hs3i]
    change parseValueHereAuxInv H (12 + 1) 0 s3 = .error s_err .refused
    have hb0 : s3.doc[s3.i]? = some 0x5B := by
      rw [hs3doc, hs3i]; decide
    have hnotempty3 : ¬ (s3.i + 1 < s3.n ∧
        s3.doc[s3.i + 1]? = some 0x5D) := by
      intro h
      rw [hs3i, hs3n] at h
      have hb1 : s3.doc[0 + 1]? = some 0x31 := by
        rw [hs3doc]; decide
      rw [hb1] at h
      exact absurd h.2 (by decide)
    exact parseValueHereAuxInv_array_step (H := H) (f := 12) (depth := 0)
      (s := s3) (out := .error s_err .refused)
      (by rw [hs3i, hs3n]; omega) hb0 hnotempty3
      (by decide : ¬ (0 : Nat) ≥ sinkMaxDepth) harr
  have hrun : parserRunSourceInv H s0 = .error s_err .refused := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
  have hinvE : ParserInv sampleSingletons s_err := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state, s_err] using h
  refine ⟨s_err, hrun, ?_, hinvE⟩
  rfl

/-- Extract the successful array-close state, root slot and array denotation
from `sourceEndArrayAdapter`. -/
theorem sourceEndArrayAdapter_ok_value {pre : ParserState}
    {rest : List FusedFrame} {f : FusedFrame}
    {slots : List (Option ObjId)} {vs : List LeanLLVM.JSON.Value}
    (hf : pre.snk.base.frames = rest ++ [f]) (hobj : f.isObject = false)
    (hfailed : f.failed = false)
    (hstartLe : f.start ≤ pre.snk.base.refs.stack.length)
    (hslice : (pre.snk.base.refs.stack.drop f.start).take
        (pre.snk.base.refs.stack.length - f.start) = slots)
    (hstart : f.start = 0) (hstack : pre.snk.base.refs.stack = slots)
    (hroot : pre.snk.base.refs.root = none)
    (hpend : pre.snk.base.pending = none)
    (hcap : pre.snk.base.stackCap = fusedInlineNodes)
    (hchildren : ∀ o ∈ listSlotChildren slots,
      o ∈ pre.snk.base.refs.inv.heap.objects)
    (hspace : (popLastFrame pre.snk).base.frames = [] ∨
      ((popLastFrame pre.snk).base.refs.stack.take f.start).length <
        (popLastFrame pre.snk).base.stackCap)
    (hv : ParserValuesDenote sampleSingletons pre.mem pre.snk
      (listSlotChildren slots) vs) :
    ∃ st' m' l,
      sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv pre =
          .ok st' m' ∧
      ParserRootSlot st' (some l) ∧
      ParserValueDenotes sampleSingletons m' st' (some l) (.array vs) := by
  classical
  obtain ⟨out, hden, hsucc⟩ :=
    FusedEndDenotes_listOk_exists (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := pre.mem) (st := pre.snk) (rest := rest)
      (f := f) (slots := slots) hf hobj hfailed hstartLe hslice hpend
      hchildren hspace
  have hsucc' : ∃ out : FusedEndResult,
      FusedEndDenotes sampleSingletons m1Alloc dictEnv pre.mem pre.snk
          false out ∧ FusedEndSuccessResult out :=
    ⟨out, hden, hsucc⟩
  have hprio := sourceEndAdapter_success_priority (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) false pre hsucc'
  have hdenEnd : FusedEndDenotes sampleSingletons m1Alloc dictEnv pre.mem
      pre.snk false (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv pre) := by
    simpa [sourceEndArrayAdapter] using hprio.1
  have hsuccEnd : FusedEndSuccessResult
      (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv pre) := by
    simpa [sourceEndArrayAdapter] using hprio.2
  obtain ⟨st', m', l, hout, hrootSlot, hval⟩ :=
    FusedEndDenotes_listOk_value (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := pre.mem) (st := pre.snk)
      (out := sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv pre)
      (rest := rest) (f := f) (slots := slots) (vs := vs)
      hdenEnd hsuccEnd hf hobj hfailed hstart hstack hroot hpend hcap hv
  exact ⟨st', m', l, hout, hrootSlot, hval⟩

/-- Concrete run acceptance of the single-number array document `[1]`. -/
theorem witness_c18_run_accept_one :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x5B, 0x31, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.array [.number (ByteString.literal [0x31])]) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x5B, 0x31, 0x5D]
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
  have hs3doc : s3.doc = doc := by rw [hs3eq]; simp [s0, witnessState]
  have hs3n : s3.n = 3 := by
    rw [hs3eq]; simp [s0, doc, witnessState, ByteString.size_literal]
  have hs3i : s3.i = 0 := by rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  let s_open : ParserState := { s3 with i := 1 }
  have hopen : openState s3 = s_open := by
    have hshape : s3.n = s3.doc.size := by rw [hs3n, hs3doc]; rfl
    have hpos : s3.i + 1 < s3.n := by rw [hs3i, hs3n]; omega
    have hnonws : Zjson.ParserProof.Core.isWsSpace
        ((s3.doc[s3.i + 1]?).getD 0).toNat = false := by
      rw [hs3doc, hs3i]; decide
    rw [show s_open = { s3 with i := 1 } from rfl]
    rw [openState_nonws_of_sample hshape hpos hnonws]
    simp [hs3i]
  have hsopen_doc : s_open.doc = doc := by simp [s_open, hs3doc]
  have hsopen_n : s_open.n = 3 := by simp [s_open, hs3n]
  have hsopen_i : s_open.i = 1 := rfl
  have hinv_open : ParserInv sampleSingletons s_open := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s3) (i := 1)
      hinv3 (by rw [hs3n]; decide)
    simpa [s_open] using h
  let s_loop : ParserState :=
    { s_open with
        snk := { s_open.snk with
          base := { s_open.snk.base with frames := [c18ArrayFrame] } } }
  have hlead1 : s_open.doc[s_open.i]? = some 0x31 := by
    rw [hsopen_doc, hsopen_i]; decide
  have hnotempty : ¬ (s_open.i < s_open.n ∧
      s_open.doc[s_open.i]? = some 0x5D) := by
    intro h
    rw [hlead1] at h
    exact absurd h.2 (by decide)
  have hbegin : sinkBeginCall false s_open = (s_loop, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : s_open.snk.base.frames.length ≠ maxFrames := by
      simp [s_open, s3, hs3snk, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s_loop, c18ArrayFrame, s_open, s3, hs3snk, hs3i,
      witnessRootSink, witnessSink]
  have hinv_loop : ParserInv sampleSingletons s_loop := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_open false).1
    rw [hbegin] at h
    exact h
  have hsloop_doc : s_loop.doc = doc := by simp [s_loop, hsopen_doc]
  have hsloop_n : s_loop.n = 3 := by simp [s_loop, hsopen_n]
  have hsloop_i : s_loop.i = 1 := by simp [s_loop, hsopen_i]
  have hsloop_mem : s_loop.mem = Mem.empty := by
    simp [s_loop, s_open, hs3mem]
  have hsloop_frames : s_loop.snk.base.frames = [c18ArrayFrame] := rfl
  have hsloop_stack : s_loop.snk.base.refs.stack = [] := by
    simp [s_loop, s_open, hs3snk, witnessRootSink, witnessSink]
  have hsloop_root : s_loop.snk.base.refs.root = none := by
    simp [s_loop, s_open, hs3snk, witnessRootSink, witnessSink]
  have hsloop_pending : s_loop.snk.base.pending = none := by
    simp [s_loop, s_open, hs3snk, witnessRootSink, witnessSink]
  have hsloop_cap : s_loop.snk.base.stackCap = fusedInlineNodes := by
    simp [s_loop, s_open, hs3snk, witnessRootSink, witnessSink]
  have hsloop_sink : C18SimpleSink s_loop.snk := by
    simp [C18SimpleSink, s_loop, s_open, hs3snk, hs3i, witnessRootSink,
      witnessSink]
  have hsloop_simple : C18SimpleState s_loop := ⟨hsloop_mem, hsloop_sink⟩
  have hsloop_stacklt : s_loop.snk.base.frames = [] ∨
      s_loop.snk.base.refs.stack.length < s_loop.snk.base.stackCap := by
    right
    simp [hsloop_stack, hsloop_cap, fusedInlineNodes]
  have hfastKind : (fastNumberAtSource s_loop.doc s_loop.n s_loop.i).kind =
      .integer := by
    rw [hsloop_doc, hsloop_n, hsloop_i]; decide
  have hfastEnd : (fastNumberAtSource s_loop.doc s_loop.n s_loop.i).end = 2 := by
    rw [hsloop_doc, hsloop_n, hsloop_i]; decide
  have hfastVal : (fastNumberAtSource s_loop.doc s_loop.n s_loop.i).ival = 1 := by
    rw [hsloop_doc, hsloop_n, hsloop_i]; decide
  obtain ⟨t, slot, hnum, hinvT, hti, htdoc, htn, htref, htPending,
    htCap, htFrames, htRootImp, htStackImp, htRootPres, hroot, hval⟩ :=
    parseNumberSource_fast_signed_ok (s := s_loop)
      (lex := ByteString.literal [0x31]) (v := 1) (stop := 2)
      hinv_loop hsloop_simple hsloop_stacklt hfastKind hfastEnd hfastVal
      (by rw [hsloop_n]; omega) c18_number_1_numDen
  have hnumH : H.ops.parseNumber s_loop = .ok t := by simpa [H] using hnum
  have hti2 : t.i = 2 := hti
  have htn3 : t.n = 3 := by rw [htn, hsloop_n]
  have htdoc1 : t.doc = doc := by rw [htdoc, hsloop_doc]
  let preEnd : ParserState := { t with i := 3 }
  have hfr_ne : s_loop.snk.base.frames ≠ [] := by
    rw [hsloop_frames]; simp
  have ht_stack : t.snk.base.refs.stack = [slot] := by
    have h := htStackImp hfr_ne
    rw [h, hsloop_stack]; rfl
  have ht_frames : t.snk.base.frames = [c18ArrayFrame] := by
    rw [htFrames, hsloop_frames]
  have ht_root : t.snk.base.refs.root = none := by
    rw [htRootPres hfr_ne, hsloop_root]
  have ht_pend : t.snk.base.pending = none := by
    rw [htPending, hsloop_pending]
  have ht_cap : t.snk.base.stackCap = fusedInlineNodes := by
    rw [htCap, hsloop_cap]
  have hHend : H.ops.endArray = sourceEndArrayAdapter sampleSingletons
      m1Alloc dictEnv := by
    simp [H, sourceFullInvOps, sourceFullOps]
  have htail : arrayTailChoiceInv H t =
      .finish (applyEndResult preEnd
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preEnd)) := by
    unfold arrayTailChoiceInv
    dsimp only
    rw [hti2, htn3, htdoc1]
    have hb2 : doc[2]? = some 0x5D := by decide
    simp [hb2, hHend, preEnd, hti2, htdoc1, htn3]
  have hafter : arrayAfterValueInv H 6 0 s_loop 0x31 = .ok t := by
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x74 ∨
      (0x31 : UInt8) = 0x66 ∨ (0x31 : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x2D))]
    rw [if_pos (by decide : (0x30 : UInt8) ≤ 0x31 ∧
      (0x31 : UInt8) ≤ 0x39)]
    exact hnumH
  have hpre_frames : preEnd.snk.base.frames = [c18ArrayFrame] := ht_frames
  have hpre_stack : preEnd.snk.base.refs.stack = [slot] := ht_stack
  have hpre_root : preEnd.snk.base.refs.root = none := ht_root
  have hpre_pend : preEnd.snk.base.pending = none := ht_pend
  have hpre_cap : preEnd.snk.base.stackCap = fusedInlineNodes := ht_cap
  have hchildren : ∀ x ∈ listSlotChildren ([slot] : List (Option ObjId)),
      x ∈ preEnd.snk.base.refs.inv.heap.objects := by
    obtain ⟨o, py, hslot, hcellV, hnumV⟩ := ParserValueDenotes.number_cell hval
    intro x hx
    rw [hslot] at hx
    simp [listSlotChildren] at hx
    subst hx
    unfold CellIs at hcellV
    obtain ⟨cellV, hlookV, -⟩ := hcellV
    exact List.mem_map_of_mem (f := fun p : ObjId × HeapObject => p.1)
      (Heap.mem_of_lookup hlookV)
  have hvs : ParserValuesDenote sampleSingletons preEnd.mem preEnd.snk
      (listSlotChildren ([slot] : List (Option ObjId)))
      [.number (ByteString.literal [0x31])] := by
    obtain ⟨o, py, hslot, hcellV, hnumV⟩ := ParserValueDenotes.number_cell hval
    have hvalSome : ParserValueDenotes sampleSingletons t.mem t.snk (some o)
        (.number (ByteString.literal [0x31])) := by
      simpa [hslot] using hval
    rw [hslot]
    simp [listSlotChildren]
    exact ParserValuesDenote.cons hvalSome ParserValuesDenote.nil
  have hpFrames : preEnd.snk.base.frames = [] ++ [c18ArrayFrame] := by
    simpa [hpre_frames]
  have hspace : (popLastFrame preEnd.snk).base.frames = [] ∨
      ((popLastFrame preEnd.snk).base.refs.stack.take
        (c18ArrayFrame.start)).length <
        (popLastFrame preEnd.snk).base.stackCap := by
    left
    unfold popLastFrame
    rw [hpre_frames]
    rfl
  obtain ⟨st', m', l, houtEnd, hrootEnd, hvalEnd⟩ :=
    sourceEndArrayAdapter_ok_value (pre := preEnd) (rest := [])
      (f := c18ArrayFrame) (slots := [slot])
      (vs := [.number (ByteString.literal [0x31])])
      hpFrames rfl rfl (by rw [hpre_stack]; simp)
      (by rw [hpre_stack]; simp) rfl (by rw [hpre_stack])
      hpre_root hpre_pend hpre_cap hchildren hspace hvs
  let final : ParserState := { preEnd with snk := st', mem := m' }
  have hloop : parseArrayLoopInv H 7 0 s_loop = .ok final := by
    have hstep := parseArrayLoopInv_step (H := H) (f := 6) (depth := 0)
      (s := s_loop) (lead := 0x31)
      (by rw [hsloop_i, hsloop_n]; omega)
      (by rw [hsloop_doc, hsloop_i]; decide)
    rw [show (7 : Nat) = 6 + 1 from rfl, hstep]
    rw [hafter]
    dsimp only
    rw [htail]
    dsimp only
    rw [houtEnd]
    unfold applyEndResult
    rfl
  have harr : parseArrayAuxInv H 8 0 s3 = .ok final := by
    have hstep := parseArrayAuxInv_step (H := H) (f := 7) (depth := 0)
      (s := s3) (s1 := s_open) (s2 := s_loop) hopen hnotempty hbegin
    rw [show (8 : Nat) = 7 + 1 from rfl, hstep, hloop]
  have hb0 : s3.doc[s3.i]? = some 0x5B := by
    rw [hs3doc, hs3i]; decide
  have hnotempty3 : ¬ (s3.i + 1 < s3.n ∧
      s3.doc[s3.i + 1]? = some 0x5D) := by
    intro h
    rw [hs3i, hs3n] at h
    have hb1 : s3.doc[0 + 1]? = some 0x31 := by
      rw [hs3doc]; decide
    rw [hb1] at h
    exact absurd h.2 (by decide)
  have hvalue : parseValueHereSourceInv H 0 s3 = .ok final := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 8 + 1 by
      rw [hs3n, hs3i]]
    exact parseValueHereAuxInv_array_step (H := H) (f := 8) (depth := 0)
      (s := s3) (out := .ok final)
      (by rw [hs3i, hs3n]; omega) hb0 hnotempty3
      (by decide : ¬ (0 : Nat) ≥ sinkMaxDepth) harr
  have hfinalI : final.i = 3 := rfl
  have hfinalN : final.n = 3 := by change t.n = 3; exact htn3
  have hnot : ¬ final.i < final.n := by rw [hfinalI, hfinalN]; omega
  have hskip : parserSkipWs final = final := by
    unfold parserSkipWs; simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok final := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    rw [hskip]
    simp [hnot]
  have hinvFinal : ParserInv sampleSingletons final := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state, final] using h
  refine ⟨final, some l, hrun, hinvFinal, ?_, ?_⟩
  · change ParserRootSlot final.snk (some l)
    change ParserRootSlot st' (some l)
    exact hrootEnd
  · change ParserValueDenotes sampleSingletons final.mem final.snk (some l)
      (.array [.number (ByteString.literal [0x31])])
    change ParserValueDenotes sampleSingletons m' st' (some l)
      (.array [.number (ByteString.literal [0x31])])
    exact hvalEnd

private theorem c18_cell_true_multiSafe {inv : Invocation}
    (hm : Invocation.MultiSafe sampleSingletons inv) :
    CellIs inv 1 (.bool true) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_true
  exact ⟨e, hl, hk⟩

private theorem c18_cell_false_multiSafe {inv : Invocation}
    (hm : Invocation.MultiSafe sampleSingletons inv) :
    CellIs inv 2 (.bool false) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_false
  exact ⟨e, hl, hk⟩

/-- Concrete run acceptance of the two-boolean array document
`[true,false]`. -/
theorem witness_c18_run_accept_true_false :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal
      [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
       0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.array [.bool true, .bool false]) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc : Bytes := ByteString.literal
    [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x5D]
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
  have hs3doc : s3.doc = c18TrueFalseDoc := by rw [hs3eq]; simp [s0, doc, witnessState, c18TrueFalseDoc]
  have hs3n : s3.n = 12 := by
    rw [hs3eq]; simp [s0, doc, witnessState, c18TrueFalseDoc, ByteString.size_literal]
  have hs3i : s3.i = 0 := by rw [hs3eq]; simp [s0, witnessState]
  have hs3snk : s3.snk = witnessRootSink := by
    rw [hs3eq]; simp [s0, witnessState]
  have hs3mem : s3.mem = Mem.empty := by
    rw [hs3eq]; simp [s0, witnessState]
  let s_open : ParserState := { s3 with i := 1 }
  have hopen : openState s3 = s_open := by
    have hshape : s3.n = s3.doc.size := by rw [hs3n, hs3doc]; rfl
    have hpos : s3.i + 1 < s3.n := by rw [hs3i, hs3n]; omega
    have hnonws : Zjson.ParserProof.Core.isWsSpace
        ((s3.doc[s3.i + 1]?).getD 0).toNat = false := by
      rw [hs3doc, hs3i]; decide
    rw [show s_open = { s3 with i := 1 } from rfl]
    rw [openState_nonws_of_sample hshape hpos hnonws]
    simp [hs3i]
  have hsopen_doc : s_open.doc = c18TrueFalseDoc := by simp [s_open, hs3doc]
  have hsopen_n : s_open.n = 12 := by simp [s_open, hs3n]
  have hsopen_i : s_open.i = 1 := rfl
  have hsopen_ref : s_open.refusal = openArrayFrameState.refusal := by
    have h3 : s3.refusal = s0.refusal := by rw [hs3eq]
    exact h3.trans rfl
  have hsopen_snk : s_open.snk = witnessRootSink := by simp [s_open, hs3snk]
  have hsopen_mem : s_open.mem = Mem.empty := by simp [s_open, hs3mem]
  have hinv_open : ParserInv sampleSingletons s_open := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s3) (i := 1)
      hinv3 (by rw [hs3n]; decide)
    simpa [s_open] using h
  let s_loop : ParserState :=
    { s_open with snk := c18EndSink sampleInvocation [] false }
  have hlead1 : s_open.doc[s_open.i]? = some 0x74 := by
    rw [hsopen_doc, hsopen_i]; decide
  have hnotempty : ¬ (s_open.i < s_open.n ∧
      s_open.doc[s_open.i]? = some 0x5D) := by
    intro h
    rw [hlead1] at h
    exact absurd h.2 (by decide)
  have hbegin : sinkBeginCall false s_open = (s_loop, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : s_open.snk.base.frames.length ≠ maxFrames := by
      simp [s_open, s3, hs3snk, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s_loop, c18ArrayFrame, c18EndSink, c18Sink, s_open, s3,
      hs3snk, hs3i, witnessRootSink, witnessSink]
  have hinv_loop : ParserInv sampleSingletons s_loop := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_open false).1
    rw [hbegin] at h
    exact h
  have hsloop_doc : s_loop.doc = c18TrueFalseDoc := by simp [s_loop, hsopen_doc]
  have hsloop_n : s_loop.n = 12 := by simp [s_loop, hsopen_n]
  have hsloop_i : s_loop.i = 1 := by simp [s_loop, hsopen_i]
  have hsloop_snk : s_loop.snk = openArrayFrameState.snk := by
    simp [s_loop, openArrayFrameState, witnessState, c18TrueFalseDoc,
      c18EndSink, c18Sink, witnessRootSink, witnessSink]
  have hsloop_mem : s_loop.mem = Mem.empty := by simp [s_loop, hsopen_mem]
  have hsloop_ref : s_loop.refusal = openArrayFrameState.refusal := by
    simp [s_loop, hsopen_ref]
  have hframesOpen : s_loop.snk.base.frames ≠ [] := by
    rw [hsloop_snk]
    simp [openArrayFrameState, c18EndSink, c18Sink, witnessState, witnessSink]
  have hstartOpen : s_loop.i < s_loop.n := by rw [hsloop_i, hsloop_n]; omega
  have hspecLit := parseLiteralRunAdapter_singletons (S := sampleSingletons)
    (A := m1Alloc) m1Alloc_admissible hinv_loop hstartOpen hframesOpen
  have hsrc := witness_c18_parseLiteralRun_true_false
  obtain ⟨hsrcEq, hstackEq, hframesEq, hrootEq, hpendEq⟩ := hsrc
  have hsrc' : parseLiteralRunSource m1Alloc s_loop.doc s_loop.i
      s_loop.snk s_loop.mem s_loop.refusal sampleSingletons.true
      sampleSingletons.false sampleSingletons.none =
      .ok 11 c18TF_postLitSink Mem.empty openArrayFrameState.refusal := by
    rw [hsloop_doc, hsloop_i, hsloop_snk, hsloop_mem, hsloop_ref]
    exact hsrcEq
  let t_lit : ParserState :=
    { s_loop with i := 11, snk := c18TF_postLitSink, mem := Mem.empty }
  have hadapter : parseLiteralRunAdapter m1Alloc sampleSingletons.true
      sampleSingletons.false sampleSingletons.none s_loop =
      .ok t_lit := by
    rw [← parseLiteralRunSourceFull_eq_adapter]
    unfold parseLiteralRunSourceFull
    rw [hsrc']
    simp [adaptParseMethodOutcome, t_lit, hsloop_ref]
  have hinv_postLit : ParserInv sampleSingletons t_lit := by
    have h := hspecLit.composed.inv
    simpa [hadapter, ScanOutcome.state, t_lit] using h
  have hHops : H.ops = sourceFullOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) := rfl
  have hEq := sourceFullOps_parseLiteralRun_eq_source_of_frames_nonempty
    (S := sampleSingletons) (A := m1Alloc) (E := dictEnv)
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions)
    (s := s_loop) hframesOpen
  have hparseLit : H.ops.parseLiteralRun s_loop = .ok t_lit := by
    rw [hHops, hEq]
    exact hadapter
  let preEnd : ParserState := { t_lit with i := 12 }
  have hinv_preEnd : ParserInv sampleSingletons preEnd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hinv_postLit.docShape
    · have hi : preEnd.i = 12 := rfl
      have hn : preEnd.n = 12 := by
        change s_loop.n = 12
        exact hsloop_n
      rw [hi, hn]
      exact Nat.le_refl 12
    · simpa [ParserRefusalWellFormed, preEnd] using
        hinv_postLit.refusalWellFormed
    · simpa [preEnd] using hinv_postLit.dom
    · simpa [preEnd] using hinv_postLit.keyCacheValid
    · simpa [preEnd] using hinv_postLit.combinedOwned
  have hmsPre : Invocation.MultiSafe sampleSingletons
      preEnd.snk.base.refs.inv := hinv_preEnd.dom.valid.1.1
  have hcell1 : CellIs preEnd.snk.base.refs.inv 1 (.bool true) :=
    c18_cell_true_multiSafe hmsPre
  have hcell2 : CellIs preEnd.snk.base.refs.inv 2 (.bool false) :=
    c18_cell_false_multiSafe hmsPre
  have hv1 : ParserValueDenotes sampleSingletons preEnd.mem preEnd.snk
      (some 1) (.bool true) :=
    ParserValueDenotes.bool (S := sampleSingletons) (m := preEnd.mem)
      (st := preEnd.snk) (o := 1) (b := true) rfl hcell1
  have hv2 : ParserValueDenotes sampleSingletons preEnd.mem preEnd.snk
      (some 2) (.bool false) :=
    ParserValueDenotes.bool (S := sampleSingletons) (m := preEnd.mem)
      (st := preEnd.snk) (o := 2) (b := false) rfl hcell2
  have hstack : preEnd.snk.base.refs.stack = [some 1, some 2] := by
    have h : c18TF_postLitSink.base.refs.stack = [some 1, some 2] := by
      simpa [c18TF_postLitSink] using hstackEq
    simpa [preEnd, t_lit] using h
  have hf : preEnd.snk.base.frames = [] ++ [c18ArrayFrame] := by
    have h : c18TF_postLitSink.base.frames = openArrayFrameState.snk.base.frames := hframesEq
    have hframe : openArrayFrameState.snk.base.frames = [c18ArrayFrame] := by
      simp [openArrayFrameState, c18EndSink, c18Sink, witnessState, witnessSink,
        c18ArrayFrame]
    simpa [preEnd, t_lit, h, hframe]
  have hroot : preEnd.snk.base.refs.root = none := by
    have h : c18TF_postLitSink.base.refs.root = none := hrootEq
    simpa [preEnd, t_lit] using h
  have hpend : preEnd.snk.base.pending = none := by
    have h : c18TF_postLitSink.base.pending = none := hpendEq
    simpa [preEnd, t_lit] using h
  have hcap : preEnd.snk.base.stackCap = fusedInlineNodes := by
    simp [preEnd, t_lit, c18TF_postLitSink, retainPushStackState,
      s_loop, openArrayFrameState, c18EndSink, c18Sink, witnessState,
      witnessSink]
  have hchildren : ∀ o ∈ listSlotChildren
      ([some 1, some 2] : List (Option ObjId)),
      o ∈ preEnd.snk.base.refs.inv.heap.objects := by
    intro o ho
    simp [listSlotChildren] at ho
    rcases ho with rfl | rfl
    · rcases hcell1 with ⟨e, hl, _⟩
      exact List.mem_map_of_mem (f := fun p : ObjId × HeapObject => p.1)
        (Heap.mem_of_lookup hl)
    · rcases hcell2 with ⟨e, hl, _⟩
      exact List.mem_map_of_mem (f := fun p : ObjId × HeapObject => p.1)
        (Heap.mem_of_lookup hl)
  have hvs : ParserValuesDenote sampleSingletons preEnd.mem preEnd.snk
      (listSlotChildren [some 1, some 2]) [.bool true, .bool false] := by
    simp [listSlotChildren]
    exact ParserValuesDenote.cons hv1 (ParserValuesDenote.cons hv2 ParserValuesDenote.nil)
  have hstartLe : c18ArrayFrame.start ≤ preEnd.snk.base.refs.stack.length := by
    simp [c18ArrayFrame, hstack]
  have hslice : (preEnd.snk.base.refs.stack.drop c18ArrayFrame.start).take
      (preEnd.snk.base.refs.stack.length - c18ArrayFrame.start) =
      [some 1, some 2] := by
    simp [c18ArrayFrame, hstack]
  have hspace : (popLastFrame preEnd.snk).base.frames = [] ∨
      ((popLastFrame preEnd.snk).base.refs.stack.take
        c18ArrayFrame.start).length <
        (popLastFrame preEnd.snk).base.stackCap := by
    left
    rw [popLastFrame_of_split hf]
  obtain ⟨stEnd, mEnd, l, houtEnd, hrootEnd, hvalEnd⟩ :=
    sourceEndArrayAdapter_ok_value (pre := preEnd) (rest := [])
      (f := c18ArrayFrame) (slots := [some 1, some 2])
      (vs := [.bool true, .bool false])
      hf rfl rfl hstartLe hslice rfl hstack hroot hpend hcap hchildren hspace hvs
  let final : ParserState := { preEnd with snk := stEnd, mem := mEnd }
  have hHend : H.ops.endArray = sourceEndArrayAdapter sampleSingletons
      m1Alloc dictEnv := by
    simp [H, sourceFullInvOps, sourceFullOps]
  have htail : arrayTailChoiceInv H t_lit =
      .finish (applyEndResult preEnd
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preEnd)) := by
    unfold arrayTailChoiceInv
    dsimp only
    have hti : t_lit.i = 11 := rfl
    have htn : t_lit.n = 12 := by
      change s_loop.n = 12; exact hsloop_n
    have htdoc : t_lit.doc = c18TrueFalseDoc := by
      change s_loop.doc = c18TrueFalseDoc; exact hsloop_doc
    rw [hti, htn, htdoc]
    have hb : c18TrueFalseDoc[11]? = some 0x5D := by decide
    have hb' : c18TrueFalseDoc[11] = 0x5D := by decide
    simp [hb, hb', hHend, preEnd, t_lit, hti, htn, htdoc,
      hsloop_n, hsloop_doc]
  have hafter : arrayAfterValueInv H 24 0 s_loop 0x74 =
      .ok t_lit := by
    unfold arrayAfterValueInv
    rw [if_pos (by decide : (0x74 : UInt8) = 0x74 ∨
      (0x74 : UInt8) = 0x66 ∨ (0x74 : UInt8) = 0x6E)]
    exact hparseLit
  have hloop : parseArrayLoopInv H 25 0 s_loop = .ok final := by
    have hstep := parseArrayLoopInv_step (H := H) (f := 24) (depth := 0)
      (s := s_loop) (lead := 0x74)
      (by rw [hsloop_i, hsloop_n]; omega)
      (by rw [hsloop_doc, hsloop_i]; decide)
    rw [show (25 : Nat) = 24 + 1 from rfl, hstep]
    rw [hafter]
    dsimp only
    rw [htail]
    dsimp only
    rw [houtEnd]
    unfold applyEndResult
    rfl
  have harr : parseArrayAuxInv H 26 0 s3 = .ok final := by
    have hstep := parseArrayAuxInv_step (H := H) (f := 25) (depth := 0)
      (s := s3) (s1 := s_open) (s2 := s_loop) hopen hnotempty hbegin
    rw [show (26 : Nat) = 25 + 1 from rfl, hstep, hloop]
  have hb0 : s3.doc[s3.i]? = some 0x5B := by
    rw [hs3doc, hs3i]; decide
  have hnotempty3 : ¬ (s3.i + 1 < s3.n ∧
      s3.doc[s3.i + 1]? = some 0x5D) := by
    intro h
    rw [hs3i, hs3n] at h
    have hb1 : s3.doc[0 + 1]? = some 0x74 := by
      rw [hs3doc]; decide
    rw [hb1] at h
    exact absurd h.2 (by decide)
  have hvalue : parseValueHereSourceInv H 0 s3 = .ok final := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 26 + 1 by
      rw [hs3n, hs3i]]
    exact parseValueHereAuxInv_array_step (H := H) (f := 26) (depth := 0)
      (s := s3) (out := .ok final)
      (by rw [hs3i, hs3n]; omega) hb0 hnotempty3
      (by decide : ¬ (0 : Nat) ≥ sinkMaxDepth) harr
  have hfinalN : final.n = 12 := by
    change s_loop.n = 12
    exact hsloop_n
  have hfinalI : final.i = 12 := rfl
  have hnot : ¬ final.i < final.n := by rw [hfinalI, hfinalN]; omega
  have hskip : parserSkipWs final = final := by
    unfold parserSkipWs; simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok final := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalue]
    dsimp only
    rw [hskip]
    simp [hnot]
  have hinvFinal : ParserInv sampleSingletons final := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state, final] using h
  refine ⟨final, some l, hrun, hinvFinal, ?_, ?_⟩
  · change ParserRootSlot final.snk (some l)
    change ParserRootSlot stEnd (some l)
    exact hrootEnd
  · change ParserValueDenotes sampleSingletons final.mem final.snk (some l)
      (.array [.bool true, .bool false])
    change ParserValueDenotes sampleSingletons mEnd stEnd (some l)
      (.array [.bool true, .bool false])
    exact hvalEnd

/-! ## Empty global key-cache content for concrete trace states -/
theorem parserKeyCacheContent_empty_of_single_table {s : ParserState}
    (hsingle : s.keyCache.single = List.replicate keyCacheSingleLen none)
    (htable : s.keyCache.table = List.replicate keyCacheSlots emptyKeyCacheSlot)
    (hbase : s.snk.base.keyCache = none) :
    ParserKeyCacheContent s := by
  refine ⟨?_, ?_, ?_⟩
  · intro i o h
    rw [hsingle, List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
    split at h <;> simp at h
  · intro slot hmem o ho
    rw [htable] at hmem
    have hslot : slot = emptyKeyCacheSlot := List.eq_of_mem_replicate hmem
    rw [hslot] at ho
    simp [emptyKeyCacheSlot] at ho
  · rw [hbase]
    trivial

theorem parserKeyCacheContent_initial {s : ParserState}
    (hkc : s.keyCache = initialKeyCache)
    (hbase : s.snk.base.keyCache = none) :
    ParserKeyCacheContent s := by
  refine parserKeyCacheContent_empty_of_single_table ?_ ?_ hbase
  · rw [hkc]; rfl
  · rw [hkc]; rfl

theorem parserKeyCacheContent_miss {s : ParserState}
    (hkc : s.keyCache = recordKeyCacheMiss initialKeyCache)
    (hbase : s.snk.base.keyCache = none) :
    ParserKeyCacheContent s := by
  refine parserKeyCacheContent_empty_of_single_table ?_ ?_ hbase
  · rw [hkc]; rfl
  · rw [hkc]; rfl

theorem parserKeyCacheContent_witnessState (doc : Bytes) (i : Nat) :
    ParserKeyCacheContent (witnessState doc i witnessRootSink) := by
  refine parserKeyCacheContent_initial ?_ ?_
  · simp [witnessState]
  · simp [witnessState, witnessRootSink, witnessSink]

end Zjson.ParserProof.FusedRefinement
