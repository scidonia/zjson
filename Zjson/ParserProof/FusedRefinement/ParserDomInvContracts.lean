/-
DOM, sink, and container-close invariant composition for the fused parser.

Extends `ParserInvariants` with parser-state invariant preservation for the
whitespace scan, the refusal writers, the DOM constructors, `begin`,
`pushBuilt`, `pushCached`, and `applyEndResult`.
-/
import Zjson.ParserProof.FusedRefinement.ParserInvariants

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Occurrence helpers -/

theorem parserDom_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

theorem parserDom_occurs_nil (o : ObjId) :
    ([] : List ObjId).occurs o = 0 := rfl

theorem parserDom_occurs_singleton (a o : ObjId) :
    ([a] : List ObjId).occurs o = if a = o then 1 else 0 := by
  rw [List.occurs_cons a [] o, parserDom_occurs_nil, Nat.add_zero]

theorem parserDom_occurs_pos_mem {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hmem : o ∈ l
  · exact hmem
  · have hz := List.occurs_eq_zero_of_not_mem hmem
    omega

theorem parserDom_option_toList_occurs_none (x : ObjId) :
    (none : Option ObjId).toList.occurs x = 0 := rfl

theorem parserDom_option_toList_occurs_some (a x : ObjId) :
    (some a : Option ObjId).toList.occurs x = if a = x then 1 else 0 := by
  change ([a] : List ObjId).occurs x = _
  exact parserDom_occurs_singleton a x

theorem parserDom_trackedOccurs_eq_components (st : FusedDomState) (x : ObjId) :
    st.trackedOccurs x =
      st.base.refs.stackIds.occurs x + st.base.refs.root.toList.occurs x +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs x) := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
  rw [parserDom_occurs_append, parserDom_occurs_append]
  cases st.base.keyCache with
  | none =>
      have hnil : ([] : List ObjId).occurs x = 0 := rfl
      simp only [hnil, Nat.add_zero, Nat.add_assoc]
  | some kc =>
      simp only [Nat.add_assoc]

theorem parserDom_trackedOccurs_eq_of_stack_root_key {st₁ st₂ : FusedDomState}
    {x : ObjId}
    (hstack : st₁.base.refs.stack = st₂.base.refs.stack)
    (hroot : st₁.base.refs.root = st₂.base.refs.root)
    (hkey : st₁.base.keyCache = st₂.base.keyCache) :
    st₁.trackedOccurs x = st₂.trackedOccurs x := by
  rw [parserDom_trackedOccurs_eq_components st₁ x,
      parserDom_trackedOccurs_eq_components st₂ x]
  simp only [FusedRefs.stackIds]
  rw [hstack, hroot, hkey]

theorem parserDom_trackedOccurs_eq_of_refs_keyCache {st₁ st₂ : FusedDomState}
    {x : ObjId} (hrefs : st₁.base.refs = st₂.base.refs)
    (hkey : st₁.base.keyCache = st₂.base.keyCache) :
    st₁.trackedOccurs x = st₂.trackedOccurs x := by
  apply parserDom_trackedOccurs_eq_of_stack_root_key
  · rw [hrefs]
  · rw [hrefs]
  · exact hkey

/-- The per-push tracked-occurrence increment written with the queried id on
the left, matching the `trackedOccurs` lemmas below. -/
def parserPushTrackedIncX (value : Option ObjId) (x : ObjId) : Nat :=
  match value with
  | none => 0
  | some a => if x = a then 1 else 0

theorem parserDom_setRoot_base_refs_inv_eq (st : FusedDomState) (value : Option ObjId) :
    (st.setRoot value).base.refs.inv = st.base.refs.inv := by
  simp [FusedDomState.setRoot]

theorem parserDom_setRoot_keyCache_eq (st : FusedDomState) (value : Option ObjId) :
    (st.setRoot value).base.keyCache = st.base.keyCache := by
  simp [FusedDomState.setRoot]

theorem parserDom_pushStack_base_refs_inv_eq (st : FusedDomState) (value : Option ObjId) :
    (st.pushStack value).base.refs.inv = st.base.refs.inv := by
  simp [FusedDomState.pushStack]

theorem parserDom_pushStack_keyCache_eq (st : FusedDomState) (value : Option ObjId) :
    (st.pushStack value).base.keyCache = st.base.keyCache := by
  simp [FusedDomState.pushStack]

theorem parserDom_trackedOccurs_setRoot_none (st : FusedDomState) (x : ObjId) :
    (st.setRoot none).trackedOccurs x ≤ st.trackedOccurs x := by
  rw [parserDom_trackedOccurs_eq_components (st.setRoot none) x,
      parserDom_trackedOccurs_eq_components st x]
  have hstack : (st.setRoot none).base.refs.stackIds = st.base.refs.stackIds := by
    simp [FusedDomState.setRoot, FusedRefs.stackIds]
  have hroot : (st.setRoot none).base.refs.root = none := by
    simp [FusedDomState.setRoot]
  have hkey : (st.setRoot none).base.keyCache = st.base.keyCache := by
    simp [FusedDomState.setRoot]
  rw [hstack, hroot, hkey, parserDom_option_toList_occurs_none x]
  cases hro : st.base.refs.root with
  | none =>
      rw [parserDom_option_toList_occurs_none x]
      omega
  | some a =>
      rw [parserDom_option_toList_occurs_some a x]
      by_cases h : a = x <;> simp [h] <;> omega

theorem parserDom_trackedOccurs_setRoot_some_le (st : FusedDomState)
    (a x : ObjId) :
    (st.setRoot (some a)).trackedOccurs x ≤
      st.trackedOccurs x + (if x = a then 1 else 0) := by
  rw [parserDom_trackedOccurs_eq_components (st.setRoot (some a)) x,
      parserDom_trackedOccurs_eq_components st x]
  have hstack : (st.setRoot (some a)).base.refs.stackIds = st.base.refs.stackIds := by
    simp [FusedDomState.setRoot, FusedRefs.stackIds]
  have hroot : (st.setRoot (some a)).base.refs.root = some a := by
    simp [FusedDomState.setRoot]
  have hkey : (st.setRoot (some a)).base.keyCache = st.base.keyCache := by
    simp [FusedDomState.setRoot]
  rw [hstack, hroot, hkey, parserDom_option_toList_occurs_some a x]
  have hsym : (if a = x then (1 : Nat) else 0) = (if x = a then 1 else 0) := by
    by_cases h : a = x
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  rw [hsym]
  cases hro : st.base.refs.root with
  | none =>
      rw [parserDom_option_toList_occurs_none x]
      by_cases hxa : x = a
      · simp [hxa]; omega
      · simp [hxa]
  | some b =>
      rw [parserDom_option_toList_occurs_some b x]
      by_cases hba : b = x <;> by_cases hxa : x = a <;>
        simp [hba, hxa] <;> omega

theorem parserDom_trackedOccurs_setRoot_le (st : FusedDomState)
    (value : Option ObjId) (x : ObjId) :
    (st.setRoot value).trackedOccurs x ≤
      st.trackedOccurs x + parserPushTrackedIncX value x := by
  cases value with
  | none =>
      have h := parserDom_trackedOccurs_setRoot_none st x
      simpa [parserPushTrackedIncX] using h
  | some a =>
      have h := parserDom_trackedOccurs_setRoot_some_le st a x
      simpa [parserPushTrackedIncX] using h

theorem parserDom_trackedOccurs_pushStack_none (st : FusedDomState) (x : ObjId) :
    (st.pushStack none).trackedOccurs x = st.trackedOccurs x := by
  rw [parserDom_trackedOccurs_eq_components (st.pushStack none) x,
      parserDom_trackedOccurs_eq_components st x]
  have hstack : (st.pushStack none).base.refs.stackIds = st.base.refs.stackIds := by
    unfold FusedDomState.pushStack FusedRefs.stackIds
    simp [List.filterMap_append]
  have hroot : (st.pushStack none).base.refs.root = st.base.refs.root := by
    simp [FusedDomState.pushStack]
  have hkey : (st.pushStack none).base.keyCache = st.base.keyCache := by
    simp [FusedDomState.pushStack]
  rw [hstack, hroot, hkey]

theorem parserDom_trackedOccurs_pushStack_some (st : FusedDomState)
    (a x : ObjId) :
    (st.pushStack (some a)).trackedOccurs x =
      st.trackedOccurs x + (if x = a then 1 else 0) := by
  rw [parserDom_trackedOccurs_eq_components (st.pushStack (some a)) x,
      parserDom_trackedOccurs_eq_components st x]
  have hstack : (st.pushStack (some a)).base.refs.stackIds =
      st.base.refs.stackIds ++ [a] := by
    unfold FusedDomState.pushStack FusedRefs.stackIds
    simp [List.filterMap_append]
  have hroot : (st.pushStack (some a)).base.refs.root = st.base.refs.root := by
    simp [FusedDomState.pushStack]
  have hkey : (st.pushStack (some a)).base.keyCache = st.base.keyCache := by
    simp [FusedDomState.pushStack]
  rw [hstack, hroot, hkey, parserDom_occurs_append,
      parserDom_occurs_singleton]
  have hsym : (if a = x then (1 : Nat) else 0) = (if x = a then 1 else 0) := by
    by_cases h : a = x
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  rw [hsym]
  by_cases hx : x = a <;> simp [hx] <;> omega

theorem parserDom_trackedOccurs_pushStack_le (st : FusedDomState)
    (value : Option ObjId) (x : ObjId) :
    (st.pushStack value).trackedOccurs x ≤
      st.trackedOccurs x + parserPushTrackedIncX value x := by
  cases value with
  | none =>
      rw [parserDom_trackedOccurs_pushStack_none]
      show st.trackedOccurs x ≤ st.trackedOccurs x + 0
      omega
  | some a =>
      rw [parserDom_trackedOccurs_pushStack_some st a x]
      exact Nat.le_refl _

theorem parserDom_trackedOccurs_retainRoot_le (st : FusedDomState)
    (obj x : ObjId) :
    (retainRootState st obj).trackedOccurs x ≤
      st.trackedOccurs x + (if x = obj then 1 else 0) := by
  have hEq : (retainRootState st obj).trackedOccurs x =
      (st.setRoot (some obj)).trackedOccurs x := by
    apply parserDom_trackedOccurs_eq_of_stack_root_key
    · simp [retainRootState, FusedDomState.setRoot]
    · simp [retainRootState, FusedDomState.setRoot]
    · simp [retainRootState, FusedDomState.setRoot]
  rw [hEq]
  exact parserDom_trackedOccurs_setRoot_some_le st obj x

theorem parserDom_trackedOccurs_retainPushStack (st : FusedDomState)
    (obj x : ObjId) :
    (retainPushStackState st obj).trackedOccurs x =
      st.trackedOccurs x + (if x = obj then 1 else 0) := by
  have hEq : (retainPushStackState st obj).trackedOccurs x =
      (st.pushStack (some obj)).trackedOccurs x := by
    apply parserDom_trackedOccurs_eq_of_stack_root_key
    · simp [retainPushStackState, FusedDomState.pushStack]
    · simp [retainPushStackState, FusedDomState.pushStack]
    · simp [retainPushStackState, FusedDomState.pushStack]
  rw [hEq]
  exact parserDom_trackedOccurs_pushStack_some st obj x

/-! ## Release-one state and builder-invariant helpers -/

/-- The receiver state after a failed `push` releases the pending object. -/
def parserReleaseOneState (st : FusedDomState) (o : ObjId) : FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with
        inv := st.base.refs.inv.releaseOne o } } }

theorem parserDom_owned_occurs_releaseOne {s : Invocation} {a x : ObjId}
    (ha : a ∈ s.owned) :
    (s.releaseOne a).owned.occurs x =
      s.owned.occurs x - (if a = x then 1 else 0) := by
  change (s.owned.removeFirstOwned a).occurs x = _
  by_cases h : a = x
  · rw [← h, if_pos rfl]
    exact List.occurs_removeFirstOwned ha
  · have hne : x ≠ a := fun hh => h hh.symm
    rw [List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := a) (x := x) hne]
    simp [h]

theorem parserDom_trackedOccurs_releaseOneState (st : FusedDomState)
    (o x : ObjId) :
    (parserReleaseOneState st o).trackedOccurs x = st.trackedOccurs x := by
  apply parserDom_trackedOccurs_eq_of_stack_root_key <;>
    simp [parserReleaseOneState]

theorem parserDom_releaseOneState_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} (h : FusedDomInv S m st) {o : ObjId}
    (herr : o ∉ st.base.refs.inv.errRefs)
    (hslack : st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o) :
    FusedDomInv S m (parserReleaseOneState st o) := by
  have hown : o ∈ st.base.refs.inv.owned := by
    have hpos : 0 < st.base.refs.inv.owned.occurs o := by omega
    exact parserDom_occurs_pos_mem hpos
  have hrel := parserDom_owned_occurs_releaseOne (s := st.base.refs.inv)
    (a := o) (x := o) hown
  have hrelNe : ∀ x, x ≠ o →
      (parserReleaseOneState st o).base.refs.inv.owned.occurs x =
        st.base.refs.inv.owned.occurs x := by
    intro x hx
    have h1 := parserDom_owned_occurs_releaseOne (s := st.base.refs.inv)
      (a := o) (x := x) hown
    have hox : ¬ (o = x) := fun hh => hx hh.symm
    have h' := h1
    rw [if_neg hox, Nat.sub_zero] at h'
    exact h'
  have hmulti : Invocation.MultiSafe S (st.base.refs.inv.releaseOne o) :=
    Invocation.releaseOne_multiSafe h.valid.1.1 hown herr
  have hOwnedBound' :
      (parserReleaseOneState st o).base.refs.OwnedBound := by
    intro x
    change st.base.refs.cache.occurs x + st.base.refs.stackIds.occurs x +
        st.base.refs.root.toList.occurs x ≤
      (st.base.refs.inv.releaseOne o).owned.occurs x
    by_cases hx : x = o
    · have htr := parserDom_trackedOccurs_eq_components st x
      have hkcNonneg : 0 ≤
          (match st.base.keyCache with
           | none => 0
           | some kc => kc.ids.occurs x) := Nat.zero_le _
      have hbase : st.base.refs.stackIds.occurs x +
          st.base.refs.root.toList.occurs x ≤ st.trackedOccurs x := by
        rw [htr]; omega
      have hslx : st.trackedOccurs x + 1 ≤
          st.base.refs.inv.owned.occurs x := by
        rw [hx]; exact hslack
      have hcache0 : st.base.refs.cache.occurs x = 0 := by
        rw [h.refsCacheEmpty]; rfl
      have hoccx := parserDom_owned_occurs_releaseOne (s := st.base.refs.inv)
        (a := o) (x := x) hown
      rw [hoccx]
      have hif : (if o = x then (1 : Nat) else 0) = 1 := by
        rw [if_pos hx.symm]
      rw [hif, hcache0]
      omega
    · have hne : ¬ (o = x) := fun hh => hx hh.symm
      have hoccx := parserDom_owned_occurs_releaseOne (s := st.base.refs.inv)
        (a := o) (x := x) hown
      rw [hoccx, if_neg hne, Nat.sub_zero]
      exact h.valid.1.2 x
  have hvalid' : FusedBuilderValid S m (parserReleaseOneState st o).base := by
    rcases h.valid with ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstarts,
      hscratch, hkcInv⟩
    refine ⟨⟨hmulti, hOwnedBound'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show st.base.refs.stack.length ≤ st.base.stackCap
      exact hstackLe
    · show st.base.stackCap ≤ maxUsize
      exact hcapLe
    · show st.base.frames.length ≤ maxFrames
      exact hframesLe
    · intro f hf
      exact hstarts f hf
    · show st.base.scratch.WF m
      exact hscratch
    · intro kc hkc
      have hkcsome : st.base.keyCache = some kc := by
        simpa [parserReleaseOneState] using hkc
      have hkcInv' := hkcInv kc hkcsome
      rcases hkcInv' with ⟨hslots, hused, hle, hoccK, hOwnK⟩
      refine ⟨hslots, hused, hle, hoccK, ?_⟩
      intro x
      change kc.ids.occurs x ≤
        (st.base.refs.inv.releaseOne o).owned.occurs x
      have hoccx := parserDom_owned_occurs_releaseOne (s := st.base.refs.inv)
        (a := o) (x := x) hown
      rw [hoccx]
      by_cases hx : x = o
      · have hcomp := parserDom_trackedOccurs_eq_components st x
        have hkcsome' : st.base.keyCache = some kc := hkcsome
        rw [hkcsome'] at hcomp
        dsimp only at hcomp
        have hkcLeTracked : kc.ids.occurs x ≤ st.trackedOccurs x := by
          rw [hcomp]; omega
        have hslx : st.trackedOccurs x + 1 ≤
            st.base.refs.inv.owned.occurs x := by
          rw [hx]; exact hslack
        have hox : o = x := hx.symm
        rw [if_pos hox]
        omega
      · have hne : ¬ (o = x) := fun hh => hx hh.symm
        rw [if_neg hne, Nat.sub_zero]
        exact hOwnK x
  have htrNew : ∀ x, (parserReleaseOneState st o).trackedOccurs x =
      st.trackedOccurs x := fun x => parserDom_trackedOccurs_releaseOneState st o x
  refine ⟨h.wf, hvalid', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((parserReleaseOneState st o).base.frames.map FusedFrame.start).Pairwise
      (· ≤ ·)
    have hframesEq : (parserReleaseOneState st o).base.frames = st.base.frames := by
      simp [parserReleaseOneState]
    rw [hframesEq]
    exact h.framesOrdered
  · intro hon
    have hon' : st.base.onHeap = true := by
      simpa [parserReleaseOneState] using hon
    obtain ⟨hpos, p, hptr, hcell⟩ := h.heapStack hon'
    refine ⟨by simpa [parserReleaseOneState] using hpos, p,
      by simpa [parserReleaseOneState] using hptr, ?_⟩
    unfold FusedDomStackCell at hcell ⊢
    simpa [parserReleaseOneState] using hcell
  · intro hon
    have hon' : st.base.onHeap = false := by
      simpa [parserReleaseOneState] using hon
    obtain ⟨hnone, hcap⟩ := h.inlineStack hon'
    refine ⟨by simpa [parserReleaseOneState] using hnone, ?_⟩
    simpa [parserReleaseOneState] using hcap
  · refine ⟨?_, ?_⟩
    · constructor
      · intro hk
        have hk' : st.base.keyCache = none := by
          simpa [parserReleaseOneState] using hk
        have hc : st.cachePtr = none := h.cachePtrInv.1.mp hk'
        simpa [parserReleaseOneState] using hc
      · intro hc
        have hc' : st.cachePtr = none := by
          simpa [parserReleaseOneState] using hc
        have hk : st.base.keyCache = none := h.cachePtrInv.1.mpr hc'
        simpa [parserReleaseOneState] using hk
    · intro kc hkc
      have hkcsome : st.base.keyCache = some kc := by
        simpa [parserReleaseOneState] using hkc
      obtain ⟨cp, hcp, hcell⟩ := h.cachePtrInv.2 kc hkcsome
      refine ⟨cp, by simpa [parserReleaseOneState] using hcp, ?_⟩
      unfold FusedDomCacheCell at hcell ⊢
      simpa [parserReleaseOneState] using hcell
  · simpa [parserReleaseOneState] using h.refsCacheEmpty
  · intro x
    rw [htrNew x]
    change st.trackedOccurs x ≤
      (st.base.refs.inv.releaseOne o).owned.occurs x
    have hoccx := parserDom_owned_occurs_releaseOne (s := st.base.refs.inv)
      (a := o) (x := x) hown
    rw [hoccx]
    by_cases hx : x = o
    · have hslx : st.trackedOccurs x + 1 ≤
          st.base.refs.inv.owned.occurs x := by
        rw [hx]; exact hslack
      have hox : o = x := hx.symm
      rw [if_pos hox]
      omega
    · have hne : ¬ (o = x) := fun hh => hx hh.symm
      rw [if_neg hne, Nat.sub_zero]
      exact h.trackedBound x
  · intro sp cp hsp hcp
    exact h.stackCacheDistinct sp cp
      (by simpa [parserReleaseOneState] using hsp)
      (by simpa [parserReleaseOneState] using hcp)
  · intro sp q hsp hq
    exact h.stackScratchDistinct sp q
      (by simpa [parserReleaseOneState] using hsp)
      (by simpa [parserReleaseOneState] using hq)
  · intro cp q hcp hq
    exact h.cacheScratchDistinct cp q
      (by simpa [parserReleaseOneState] using hcp)
      (by simpa [parserReleaseOneState] using hq)

/-- Updating the receiver base under a valid builder state that agrees on the
fields `FusedDomInv` observes preserves the DOM invariant. -/
theorem parserDom_fusedDomInv_base_update {S : Singletons} {m : Mem}
    {st : FusedDomState} {b : FusedBuilderState}
    (h : FusedDomInv S m st) (hvalid : FusedBuilderValid S m b)
    (hrefs : b.refs = st.base.refs)
    (hstackCap : b.stackCap = st.base.stackCap)
    (honHeap : b.onHeap = st.base.onHeap)
    (hkeyCache : b.keyCache = st.base.keyCache)
    (hscratch : b.scratch = st.base.scratch)
    (hframesOrd : (b.frames.map FusedFrame.start).Pairwise (· ≤ ·)) :
    FusedDomInv S m { st with base := b } := by
  refine ⟨h.wf, hvalid, hframesOrd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hon
    have hon' : st.base.onHeap = true := by
      rw [← honHeap]; exact hon
    obtain ⟨hpos, p, hptr, hcell⟩ := h.heapStack hon'
    refine ⟨?_, p, ?_, ?_⟩
    · show 0 < b.stackCap
      rw [hstackCap]
      exact hpos
    · show st.stackPtr = some p
      exact hptr
    · unfold FusedDomStackCell at hcell ⊢
      simpa [hstackCap, hrefs] using hcell
  · intro hon
    have hon' : st.base.onHeap = false := by
      rw [← honHeap]; exact hon
    obtain ⟨hnone, hcap⟩ := h.inlineStack hon'
    refine ⟨?_, ?_⟩
    · show st.stackPtr = none
      exact hnone
    · show b.stackCap = 0 ∨ b.stackCap = fusedInlineNodes
      rw [hstackCap]
      exact hcap
  · refine ⟨?_, ?_⟩
    · constructor
      · intro hk
        have hk' : st.base.keyCache = none := by
          rw [← hkeyCache]; exact hk
        exact h.cachePtrInv.1.mp hk'
      · intro hp
        have hk : st.base.keyCache = none := h.cachePtrInv.1.mpr hp
        exact hkeyCache.trans hk
    · intro kc hkc
      have hkc' : st.base.keyCache = some kc := by
        rw [← hkeyCache]; exact hkc
      obtain ⟨cp, hcp, hcell⟩ := h.cachePtrInv.2 kc hkc'
      refine ⟨cp, ?_, ?_⟩
      · show st.cachePtr = some cp
        exact hcp
      · show FusedDomCacheCell st cp m
        exact hcell
  · show b.refs.cache = []
    rw [hrefs]
    exact h.refsCacheEmpty
  · intro o
    have htr : ({ st with base := b } : FusedDomState).trackedOccurs o =
        st.trackedOccurs o := by
      apply parserDom_trackedOccurs_eq_of_stack_root_key
      · show b.refs.stack = st.base.refs.stack
        rw [hrefs]
      · show b.refs.root = st.base.refs.root
        rw [hrefs]
      · exact hkeyCache
    rw [htr]
    show st.trackedOccurs o ≤ b.refs.inv.owned.occurs o
    rw [hrefs]
    exact h.trackedBound o
  · intro sp cp hsp hcp
    exact h.stackCacheDistinct sp cp (by simpa using hsp) (by simpa using hcp)
  · intro sp q hsp hq
    have hq' : st.base.scratch.ptr = some q := by
      rw [← hscratch]; exact hq
    exact h.stackScratchDistinct sp q (by simpa using hsp) hq'
  · intro cp q hcp hq
    have hq' : st.base.scratch.ptr = some q := by
      rw [← hscratch]; exact hq
    exact h.cacheScratchDistinct cp q (by simpa using hcp) hq'

theorem parserDom_pairwise_le_append_single {l : List Nat} {a : Nat}
    (h : l.Pairwise (· ≤ ·)) (hall : ∀ x ∈ l, x ≤ a) :
    (l ++ [a]).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      rw [List.pairwise_cons] at h
      obtain ⟨hhead, htail⟩ := h
      have hall' : ∀ x ∈ bs, x ≤ a :=
        fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))
      have hb : b ≤ a := hall b (by simp)
      rw [show (b :: bs) ++ [a] = b :: (bs ++ [a]) by simp]
      rw [List.pairwise_cons]
      refine ⟨?_, ih htail hall'⟩
      intro x hx
      rcases List.mem_append.mp hx with hxbs | hxa
      · exact hhead x hxbs
      · rw [List.mem_singleton] at hxa
        subst x
        exact hb

/-! ## Key-cache validity helpers -/

theorem parserDom_keyCacheValid_congr_inv {S : Singletons} {kc : GlobalKeyCache}
    {inv inv' : Invocation}
    (hv : KeyCacheValid S kc inv)
    (hsafe : Invocation.MultiSafe S inv')
    (howned : ∀ o, kc.ids.occurs o ≤ inv'.owned.occurs o)
    (herr : ∀ o ∈ kc.ids, o ∉ inv'.errRefs) :
    KeyCacheValid S kc inv' := by
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len,
    hv.hash_bound, hv.misses_bound, hv.miss_disable, hv.torn_down_disabled,
    howned, herr, ?_, hsafe⟩
  intro o ho
  have hpos := List.occurs_pos_of_mem ho
  have hownpos : 0 < inv'.owned.occurs o := by
    have := howned o
    omega
  have hmem : o ∈ inv'.owned := parserDom_occurs_pos_mem hownpos
  exact List.all_eq_true.mp hsafe.2.2.1 o hmem

/-! ## DOM constructor call invariant helper -/

private theorem parserDom_domNewCall_inv {S : Singletons}
    {s s' : ParserState} {t : Invocation}
    (h : ParserInv S s) (hf : DomNewCallFrame s s' t)
    (hsafe : Invocation.MultiSafe S t)
    (hownedMono : ∀ x, s.snk.base.refs.inv.owned.occurs x ≤ t.owned.occurs x)
    (herrDisj : ∀ x ∈ s.keyCache.ids, x ∉ t.errRefs) :
    ParserInv S s' := by
  have hstackIdsEq : s'.snk.base.refs.stackIds = s.snk.base.refs.stackIds := by
    simp [FusedRefs.stackIds, hf.refsStack_eq]
  have hrefsSum : ∀ x,
      s'.snk.base.refs.cache.occurs x + s'.snk.base.refs.stackIds.occurs x +
          rootOccurs s'.snk.base.refs.root x =
        s.snk.base.refs.cache.occurs x + s.snk.base.refs.stackIds.occurs x +
          rootOccurs s.snk.base.refs.root x := by
    intro x
    unfold rootOccurs FusedRefs.stackIds
    rw [hf.refsCache_eq, hf.refsStack_eq, hf.refsRoot_eq]
  have htrEq : ∀ x, s'.snk.trackedOccurs x = s.snk.trackedOccurs x := by
    intro x
    apply parserDom_trackedOccurs_eq_of_stack_root_key
    · exact hf.refsStack_eq
    · exact hf.refsRoot_eq
    · exact hf.keyCacheSlot_eq
  have hvalid' : FusedBuilderValid S s'.mem s'.snk.base := by
    rcases h.dom.valid with ⟨hrefsValid, hstackLe, hcapLe, hframesLe,
      hstarts, hscratch, hkcInv⟩
    refine ⟨⟨by rw [hf.inv_eq]; exact hsafe, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hsum := hrefsSum x
      have hle := hrefsValid.2 x
      have hmono := hownedMono x
      rw [hf.inv_eq]
      omega
    · show s'.snk.base.refs.stack.length ≤ s'.snk.base.stackCap
      rw [hf.refsStack_eq, hf.stackCap_eq]
      exact hstackLe
    · show s'.snk.base.stackCap ≤ maxUsize
      rw [hf.stackCap_eq]
      exact hcapLe
    · show s'.snk.base.frames.length ≤ maxFrames
      rw [hf.frames_eq]
      exact hframesLe
    · intro f hfmem
      have hfmem' : f ∈ s.snk.base.frames := by
        rwa [hf.frames_eq] at hfmem
      have hle := hstarts f hfmem'
      show f.start ≤ s'.snk.base.refs.stack.length
      rw [hf.refsStack_eq]
      exact hle
    · show s'.snk.base.scratch.WF s'.mem
      rw [hf.scratch_eq, hf.mem_eq]
      exact hscratch
    · intro kc hkcsome
      have hkcsome' : s.snk.base.keyCache = some kc := by
        rwa [hf.keyCacheSlot_eq] at hkcsome
      have hkcInv' := hkcInv kc hkcsome'
      rcases hkcInv' with ⟨hslots, hused, hle, hoccK, hOwnK⟩
      refine ⟨hslots, hused, hle, hoccK, ?_⟩
      intro x
      rw [hf.inv_eq]
      exact Nat.le_trans (hOwnK x) (hownedMono x)
  have hdom' : FusedDomInv S s'.mem s'.snk := by
    refine ⟨?_, hvalid', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf.mem_eq]
      exact h.dom.wf
    · show (s'.snk.base.frames.map FusedFrame.start).Pairwise (· ≤ ·)
      rw [hf.frames_eq]
      exact h.dom.framesOrdered
    · intro hon
      have hon' : s.snk.base.onHeap = true := by
        rwa [hf.onHeap_eq] at hon
      obtain ⟨hpos, p, hptr, hcell⟩ := h.dom.heapStack hon'
      refine ⟨by rw [hf.stackCap_eq]; exact hpos, p,
        by rw [hf.stackPtr_eq]; exact hptr, ?_⟩
      unfold FusedDomStackCell at hcell ⊢
      simpa [hf.mem_eq, hf.stackCap_eq, hf.refsStack_eq] using hcell
    · intro hon
      have hon' : s.snk.base.onHeap = false := by
        rwa [hf.onHeap_eq] at hon
      obtain ⟨hnone, hcap⟩ := h.dom.inlineStack hon'
      refine ⟨by rw [hf.stackPtr_eq]; exact hnone, ?_⟩
      rw [hf.stackCap_eq]
      exact hcap
    · refine ⟨?_, ?_⟩
      · constructor
        · intro hk
          have hk' : s.snk.base.keyCache = none := by
            rwa [hf.keyCacheSlot_eq] at hk
          have hc := h.dom.cachePtrInv.1.mp hk'
          rw [hf.cachePtr_eq]
          exact hc
        · intro hc
          have hc' : s.snk.cachePtr = none := by
            rwa [hf.cachePtr_eq] at hc
          have hk := h.dom.cachePtrInv.1.mpr hc'
          rw [hf.keyCacheSlot_eq]
          exact hk
      · intro kc hkcsome
        have hkcsome' : s.snk.base.keyCache = some kc := by
          rwa [hf.keyCacheSlot_eq] at hkcsome
        obtain ⟨cp, hcp, hcell⟩ := h.dom.cachePtrInv.2 kc hkcsome'
        refine ⟨cp, by rw [hf.cachePtr_eq]; exact hcp, ?_⟩
        unfold FusedDomCacheCell at hcell ⊢
        simpa [hf.mem_eq, hf.cacheElemSize_eq] using hcell
    · show s'.snk.base.refs.cache = []
      rw [hf.refsCache_eq]
      exact h.dom.refsCacheEmpty
    · intro x
      rw [htrEq x, hf.inv_eq]
      exact Nat.le_trans (h.dom.trackedBound x) (hownedMono x)
    · intro sp cp hsp hcp
      have hsp' : s.snk.stackPtr = some sp := by
        rwa [hf.stackPtr_eq] at hsp
      have hcp' : s.snk.cachePtr = some cp := by
        rwa [hf.cachePtr_eq] at hcp
      exact h.dom.stackCacheDistinct sp cp hsp' hcp'
    · intro sp q hsp hq
      have hsp' : s.snk.stackPtr = some sp := by
        rwa [hf.stackPtr_eq] at hsp
      have hq' : s.snk.base.scratch.ptr = some q := by
        rwa [hf.scratch_eq] at hq
      exact h.dom.stackScratchDistinct sp q hsp' hq'
    · intro cp q hcp hq
      have hcp' : s.snk.cachePtr = some cp := by
        rwa [hf.cachePtr_eq] at hcp
      have hq' : s.snk.base.scratch.ptr = some q := by
        rwa [hf.scratch_eq] at hq
      exact h.dom.cacheScratchDistinct cp q hcp' hq'
  have hkcv : KeyCacheValid S s'.keyCache s'.snk.base.refs.inv := by
    rw [hf.keyCache_eq, hf.inv_eq]
    exact parserDom_keyCacheValid_congr_inv h.keyCacheValid hsafe
      (fun x => by
        have hb := h.keyCacheValid.owned_bound x
        have hm := hownedMono x
        omega) herrDisj
  refine ⟨?_, ?_, ?_, hdom', hkcv, ?_⟩
  · rw [hf.n_eq, hf.doc_eq]
    exact h.docShape
  · rw [hf.i_eq, hf.n_eq]
    exact h.cursorBound
  · unfold ParserRefusalWellFormed
    rw [hf.refusal_eq, hf.n_eq]
    exact h.refusalWellFormed
  · intro x
    rw [htrEq x, hf.keyCache_eq, hf.inv_eq]
    exact Nat.le_trans (h.combinedOwned x) (hownedMono x)

private theorem parserDom_releaseOne_parserInv {S : Singletons}
    {s : ParserState} (h : ParserInv S s) {o : ObjId}
    (herr : o ∉ s.snk.base.refs.inv.errRefs)
    (hslack : s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o)
    (hkcFresh : o ∉ s.keyCache.ids) :
    ParserInv S { s with snk := parserReleaseOneState s.snk o, mem := s.mem } := by
  have hdomOops : FusedDomInv S s.mem
      (parserReleaseOneState s.snk o) :=
    parserDom_releaseOneState_inv h.dom herr hslack
  have hownOld : o ∈ s.snk.base.refs.inv.owned := by
    have hpos : 0 < s.snk.base.refs.inv.owned.occurs o := by omega
    exact parserDom_occurs_pos_mem hpos
  have htr : ∀ x, (parserReleaseOneState s.snk o).trackedOccurs x =
      s.snk.trackedOccurs x :=
    fun x => parserDom_trackedOccurs_releaseOneState s.snk o x
  have hkcv : KeyCacheValid S s.keyCache
      (parserReleaseOneState s.snk o).base.refs.inv := by
    apply parserDom_keyCacheValid_congr_inv h.keyCacheValid hdomOops.valid.1.1 ?_ ?_
    · intro x
      have hb := h.keyCacheValid.owned_bound x
      have hoccx := parserDom_owned_occurs_releaseOne
        (s := s.snk.base.refs.inv) (a := o) (x := x) hownOld
      change s.keyCache.ids.occurs x ≤
        (s.snk.base.refs.inv.releaseOne o).owned.occurs x
      rw [hoccx]
      by_cases hx : x = o
      · have hmem : x ∉ s.keyCache.ids := by rwa [hx]
        have hkc0 : s.keyCache.ids.occurs x = 0 :=
          List.occurs_eq_zero_of_not_mem hmem
        have hox : o = x := hx.symm
        rw [if_pos hox, hkc0]
        exact Nat.zero_le _
      · have hne : ¬ (o = x) := fun hh => hx hh.symm
        rw [if_neg hne, Nat.sub_zero]
        exact hb
    · intro x hx hmem
      have hErrEq : (parserReleaseOneState s.snk o).base.refs.inv.errRefs =
          s.snk.base.refs.inv.errRefs := by
        simp [parserReleaseOneState, Invocation.errRefs, Invocation.releaseOne]
      rw [hErrEq] at hmem
      exact h.keyCacheValid.err_disjoint x hx hmem
  refine ⟨?_, ?_, ?_, ?_, hkcv, ?_⟩
  · simpa using h.docShape
  · simpa using h.cursorBound
  · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
  · simpa using hdomOops
  · intro x
    show (parserReleaseOneState s.snk o).trackedOccurs x +
        s.keyCache.ids.occurs x ≤
      (parserReleaseOneState s.snk o).base.refs.inv.owned.occurs x
    rw [htr x]
    change s.snk.trackedOccurs x + s.keyCache.ids.occurs x ≤
      (s.snk.base.refs.inv.releaseOne o).owned.occurs x
    have hoccx := parserDom_owned_occurs_releaseOne
      (s := s.snk.base.refs.inv) (a := o) (x := x) hownOld
    rw [hoccx]
    by_cases hx : x = o
    · have hkc0 : s.keyCache.ids.occurs x = 0 := by
        have hmem : x ∉ s.keyCache.ids := by rwa [hx]
        exact List.occurs_eq_zero_of_not_mem hmem
      have hsl : s.snk.trackedOccurs x + 1 ≤
          s.snk.base.refs.inv.owned.occurs x := by
        rw [hx]
        exact hslack
      have hox : o = x := hx.symm
      rw [if_pos hox, hkc0]
      omega
    · have hne : ¬ (o = x) := fun hh => hx hh.symm
      rw [if_neg hne, Nat.sub_zero]
      exact h.combinedOwned x

/-! ## `parserSkipWs` -/

theorem parserSkipWsInv {S : Singletons} {s : ParserState}
    (h : ParserInv S s) :
    ParserInv S (parserSkipWs s) ∧
    ParserSawHighFrame s (parserSkipWs s) ∧
    (parserSkipWs s).refusal = s.refusal ∧
    s.i ≤ (parserSkipWs s).i ∧
    (parserSkipWs s).i ≤ s.n ∧
    (parserSkipWs s).doc = s.doc ∧
    (parserSkipWs s).n = s.n ∧
    (parserSkipWs s).cacheOn = s.cacheOn := by
  obtain ⟨hdoc, hn, hsnk, hmem, hsaw, href, hcacheOn, hkey⟩ :=
    parserSkipWs_frame s
  have hiGe := parserSkipWs_i_ge s
  have hiLe : (parserSkipWs s).i ≤ s.n :=
    parserSkipWs_i_le_n h.docShape h.cursorBound
  have hwf : ParserRefusalWellFormed (parserSkipWs s) := by
    unfold ParserRefusalWellFormed
    rw [href, hn]
    exact h.refusalWellFormed
  have hinv : ParserInv S (parserSkipWs s) := by
    refine ⟨?_, ?_, hwf, ?_, ?_, ?_⟩
    · rw [hn, hdoc]
      exact h.docShape
    · rw [hn]
      exact hiLe
    · rw [hmem, hsnk]
      exact h.dom
    · rw [hkey, hsnk]
      exact h.keyCacheValid
    · intro o
      rw [hsnk, hkey]
      exact h.combinedOwned o
  exact ⟨hinv, hsaw, href, hiGe, hiLe, hdoc, hn, hcacheOn⟩

/-! ## Refusal writers -/

theorem parserFailSource_composed {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {reason offset : Nat} (hoff : offset ≤ s.n) :
    ParserComposedOutcome S s
        (returnErrorOutcome (parserFailSource s reason offset)) ∧
    (returnErrorOutcome (parserFailSource s reason offset)).state =
      { s with refusal :=
          { reason := reason, offset := offset, depth := false } } ∧
    (returnErrorOutcome (parserFailSource s reason offset)).state.refusal =
      { reason := reason, offset := offset, depth := false } ∧
    (returnErrorOutcome (parserFailSource s reason offset)).state.refusal.depth =
      false ∧
    (returnErrorOutcome (parserFailSource s reason offset)).state.refusal.reason =
      reason ∧
    (returnErrorOutcome (parserFailSource s reason offset)).state.refusal.offset =
      offset ∧
    offset ≤
      (returnErrorOutcome (parserFailSource s reason offset)).state.n := by
  have hwf : ParserRefusalWellFormed
      { s with refusal :=
          { reason := reason, offset := offset, depth := false } } := by
    refine ⟨?_, ?_⟩
    · show offset ≤ s.n
      exact hoff
    · intro hd
      cases hd
  have hinv : ParserInv S
      { s with refusal :=
          { reason := reason, offset := offset, depth := false } } :=
    { docShape := by simpa using h.docShape
      cursorBound := by simpa using h.cursorBound
      refusalWellFormed := hwf
      dom := by simpa using h.dom
      keyCacheValid := by simpa using h.keyCacheValid
      combinedOwned := by simpa using h.combinedOwned }
  have hcomp : ParserComposedOutcome S s
      (returnErrorOutcome (parserFailSource s reason offset)) :=
    { doc_frame := rfl
      n_frame := rfl
      cacheOn_frame := rfl
      cursor_lower := Nat.le_refl s.i
      cursor_upper := h.cursorBound
      inv := hinv
      refusal_thread := ParserRefusalThread.of_error_refused hwf
      sawHigh_mono := fun hs => hs }
  exact ⟨hcomp, rfl, rfl, rfl, rfl, rfl, show offset ≤ s.n from hoff⟩

theorem parserFailDepthSource_composed {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {offset : Nat} (hoff : offset ≤ s.n) :
    ParserComposedOutcome S s
        (returnErrorOutcome (parserFailDepthSource s offset)) ∧
    (returnErrorOutcome (parserFailDepthSource s offset)).state =
      { s with refusal :=
          { reason := sinkReasonDepthExceeded, offset := offset,
            depth := true } } ∧
    (returnErrorOutcome (parserFailDepthSource s offset)).state.refusal =
      { reason := sinkReasonDepthExceeded, offset := offset, depth := true } ∧
    (returnErrorOutcome (parserFailDepthSource s offset)).state.refusal.depth =
      true ∧
    (returnErrorOutcome (parserFailDepthSource s offset)).state.refusal.reason =
      sinkReasonDepthExceeded ∧
    (returnErrorOutcome (parserFailDepthSource s offset)).state.refusal.offset =
      offset ∧
    offset ≤
      (returnErrorOutcome (parserFailDepthSource s offset)).state.n := by
  have hwf : ParserRefusalWellFormed
      { s with refusal :=
          { reason := sinkReasonDepthExceeded, offset := offset,
            depth := true } } := by
    refine ⟨?_, ?_⟩
    · show offset ≤ s.n
      exact hoff
    · intro _; rfl
  have hinv : ParserInv S
      { s with refusal :=
          { reason := sinkReasonDepthExceeded, offset := offset,
            depth := true } } :=
    { docShape := by simpa using h.docShape
      cursorBound := by simpa using h.cursorBound
      refusalWellFormed := hwf
      dom := by simpa using h.dom
      keyCacheValid := by simpa using h.keyCacheValid
      combinedOwned := by simpa using h.combinedOwned }
  have hcomp : ParserComposedOutcome S s
      (returnErrorOutcome (parserFailDepthSource s offset)) :=
    { doc_frame := rfl
      n_frame := rfl
      cacheOn_frame := rfl
      cursor_lower := Nat.le_refl s.i
      cursor_upper := h.cursorBound
      inv := hinv
      refusal_thread := ParserRefusalThread.of_error_refused hwf
      sawHigh_mono := fun hs => hs }
  exact ⟨hcomp, rfl, rfl, rfl, rfl, rfl, show offset ≤ s.n from hoff⟩

/-! ## DOM empty constructors -/

private theorem parserDom_nofresh_errRef {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {o : ObjId}
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects) :
    o ∉ s.snk.base.refs.inv.errRefs := by
  intro hmem
  have hlive := Invocation.errRefs_live_of_exceptionRefsLive
    h.dom.valid.1.1.2.1 o hmem
  unfold Heap.live at hlive
  cases hl : s.snk.base.refs.inv.heap.lookup o with
  | none =>
      rw [hl] at hlive
      cases hlive
  | some c =>
      have hmemObj : o ∈ s.snk.base.refs.inv.heap.objects :=
        List.mem_map_of_mem (f := fun e : ObjId × HeapObject => e.1)
          (Heap.mem_of_lookup hl)
      exact hfresh hmemObj

private theorem parserDom_keyCache_fresh {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {o : ObjId}
    (hfreshOwned : o ∉ s.snk.base.refs.inv.owned) :
    o ∉ s.keyCache.ids := by
  intro hmem
  have hpos := List.occurs_pos_of_mem hmem
  have hown0 : s.snk.base.refs.inv.owned.occurs o = 0 :=
    List.occurs_eq_zero_of_not_mem hfreshOwned
  have hcomb := h.combinedOwned o
  omega

theorem NewEmptyListCall.inv_and_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyListCall E s s' built) (hinv : ParserInv S s) :
    ParserInv S s' ∧
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.sawHigh = s.sawHigh ∧ s'.refusal = s.refusal ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    (∀ o, built = .ok o →
      o ∉ s.snk.base.refs.inv.heap.objects ∧
      o ∉ s.snk.base.refs.inv.owned ∧
      o ∉ s.snk.base.refs.inv.borrowed ∧
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s'.snk.trackedOccurs o + 1 ≤
        s'.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids ∧
      CellIs s'.snk.base.refs.inv o (.list []) ∧
      s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
    (∀ e, built = .error e →
      e = .pyError ∧
      ∃ err, err = ⟨.memory, "PyList_New", none, none⟩ ∧
        s'.snk.base.refs.inv = s.snk.base.refs.inv.raise err ∧
        s'.snk.base.refs.inv.errRefs = []) := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | ok o =>
      have hcall' : NewEmptyListCall E s s' (.ok o) := ⟨hframe, hden⟩
      have hfacts := NewEmptyListCall.facts hcall' hinv.dom.valid.1.1
      unfold DomNewEmptyListCall at hden
      unfold newEmptyListDenotes at hden
      rcases hden with ⟨out, hok⟩ | ⟨out, eerr, herr⟩
      · unfold listNew at hok
        obtain ⟨hpost, -⟩ := hok
        obtain ⟨o0, hr, hfreshHeap, hfreshOwned, hfreshBorrowed, ht⟩ := hpost
        injection hr with hEq
        rw [← hEq] at hfreshHeap hfreshOwned hfreshBorrowed ht
        have hownedMono : ∀ x,
            s.snk.base.refs.inv.owned.occurs x ≤
              s'.snk.base.refs.inv.owned.occurs x := by
          intro x
          have hownEq : s'.snk.base.refs.inv.owned =
              o :: s.snk.base.refs.inv.owned := by
            rw [ht]; rfl
          rw [hownEq, List.occurs_cons]
          split <;> omega
        have hErrEq : s'.snk.base.refs.inv.errRefs =
            s.snk.base.refs.inv.errRefs := by
          rw [ht]; rfl
        have herrDisj : ∀ x ∈ s.keyCache.ids,
            x ∉ s'.snk.base.refs.inv.errRefs := by
          intro x hx hmem
          rw [hErrEq] at hmem
          exact hinv.keyCacheValid.err_disjoint x hx hmem
        have hinv' := parserDom_domNewCall_inv hinv hframe hfacts.1
          hownedMono herrDisj
        have htrEq : s'.snk.trackedOccurs o = s.snk.trackedOccurs o :=
          parserDom_trackedOccurs_eq_of_stack_root_key
            hframe.refsStack_eq hframe.refsRoot_eq hframe.keyCacheSlot_eq
        have hownOldZero : s.snk.base.refs.inv.owned.occurs o = 0 :=
          List.occurs_eq_zero_of_not_mem hfreshOwned
        have hownNew : s'.snk.base.refs.inv.owned.occurs o = 1 := by
          have hownEq : s'.snk.base.refs.inv.owned =
              o :: s.snk.base.refs.inv.owned := by
            rw [ht]; rfl
          rw [hownEq, List.occurs_cons, if_pos rfl, hownOldZero]
        have htrOldLe : s.snk.trackedOccurs o ≤
            s.snk.base.refs.inv.owned.occurs o := hinv.dom.trackedBound o
        have hslack : s'.snk.trackedOccurs o + 1 ≤
            s'.snk.base.refs.inv.owned.occurs o := by
          rw [htrEq, hownNew]
          omega
        have hfreshErr : o ∉ s.snk.base.refs.inv.errRefs :=
          parserDom_nofresh_errRef hinv hfreshHeap
        have hkcFresh : o ∉ s.keyCache.ids :=
          parserDom_keyCache_fresh hinv hfreshOwned
        have hcell := hfacts.2.1 o rfl
        refine ⟨hinv', hframe.doc_eq, hframe.n_eq, hframe.i_eq,
          hframe.sawHigh_eq, hframe.refusal_eq, hframe.cacheOn_eq,
          hframe.keyCache_eq, ?_, ?_⟩
        · intro o' ho'
          injection ho' with hEq'
          rw [← hEq']
          exact ⟨hfreshHeap, hfreshOwned, hfreshBorrowed, hfreshErr,
            hslack, hkcFresh, hcell.1, hcell.2⟩
        · intro e he
          cases he
      · unfold listNew at herr
        obtain ⟨hrnull, -, heq, ht⟩ := herr
        cases hrnull
  | error e =>
      have hcall' : NewEmptyListCall E s s' (.error e) := ⟨hframe, hden⟩
      have hfacts := NewEmptyListCall.facts hcall' hinv.dom.valid.1.1
      have herrFacts := hfacts.2.2 e rfl
      obtain ⟨he, err, herrEq, hraise⟩ := herrFacts
      have hownedMono : ∀ x,
          s.snk.base.refs.inv.owned.occurs x ≤
            s'.snk.base.refs.inv.owned.occurs x := by
        intro x
        have hownEq : s'.snk.base.refs.inv.owned =
            s.snk.base.refs.inv.owned := by
          rw [hraise]; rfl
        rw [hownEq]
        exact Nat.le_refl _
      have herrEmpty : s'.snk.base.refs.inv.errRefs = [] := by
        rw [hraise, herrEq]
        simp [Invocation.errRefs, Invocation.raise]
      have herrDisj : ∀ x ∈ s.keyCache.ids,
          x ∉ s'.snk.base.refs.inv.errRefs := by
        intro x hx hmem
        rw [herrEmpty] at hmem
        cases hmem
      have hinv' := parserDom_domNewCall_inv hinv hframe hfacts.1
        hownedMono herrDisj
      refine ⟨hinv', hframe.doc_eq, hframe.n_eq, hframe.i_eq,
        hframe.sawHigh_eq, hframe.refusal_eq, hframe.cacheOn_eq,
        hframe.keyCache_eq, ?_, ?_⟩
      · intro o ho
        cases ho
      · intro e' he'
        injection he' with hEq'
        rw [← hEq']
        exact ⟨he, err, herrEq, hraise, herrEmpty⟩

theorem NewEmptyDictCall.inv_and_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyDictCall E s s' built) (hinv : ParserInv S s) :
    ParserInv S s' ∧
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.sawHigh = s.sawHigh ∧ s'.refusal = s.refusal ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    (∀ o, built = .ok o →
      o ∉ s.snk.base.refs.inv.heap.objects ∧
      o ∉ s.snk.base.refs.inv.owned ∧
      o ∉ s.snk.base.refs.inv.borrowed ∧
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s'.snk.trackedOccurs o + 1 ≤
        s'.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids ∧
      CellIs s'.snk.base.refs.inv o (.dict []) ∧
      s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
    (∀ e, built = .error e →
      e = .pyError ∧
      ∃ err, err = ⟨.memory, "PyDict_New", none, none⟩ ∧
        s'.snk.base.refs.inv = s.snk.base.refs.inv.raise err ∧
        s'.snk.base.refs.inv.errRefs = []) := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | ok o =>
      have hcall' : NewEmptyDictCall E s s' (.ok o) := ⟨hframe, hden⟩
      have hfacts := NewEmptyDictCall.facts hcall' hinv.dom.valid.1.1
      unfold DomNewEmptyDictCall at hden
      unfold newEmptyDictDenotes at hden
      rcases hden with ⟨out, hok⟩ | ⟨out, eerr, herr⟩
      · unfold dictNew at hok
        obtain ⟨hpost, -⟩ := hok
        obtain ⟨o0, hr, hfreshHeap, hfreshOwned, hfreshBorrowed, ht⟩ := hpost
        injection hr with hEq
        rw [← hEq] at hfreshHeap hfreshOwned hfreshBorrowed ht
        have hownedMono : ∀ x,
            s.snk.base.refs.inv.owned.occurs x ≤
              s'.snk.base.refs.inv.owned.occurs x := by
          intro x
          have hownEq : s'.snk.base.refs.inv.owned =
              o :: s.snk.base.refs.inv.owned := by
            rw [ht]; rfl
          rw [hownEq, List.occurs_cons]
          split <;> omega
        have hErrEq : s'.snk.base.refs.inv.errRefs =
            s.snk.base.refs.inv.errRefs := by
          rw [ht]; rfl
        have herrDisj : ∀ x ∈ s.keyCache.ids,
            x ∉ s'.snk.base.refs.inv.errRefs := by
          intro x hx hmem
          rw [hErrEq] at hmem
          exact hinv.keyCacheValid.err_disjoint x hx hmem
        have hinv' := parserDom_domNewCall_inv hinv hframe hfacts.1
          hownedMono herrDisj
        have htrEq : s'.snk.trackedOccurs o = s.snk.trackedOccurs o :=
          parserDom_trackedOccurs_eq_of_stack_root_key
            hframe.refsStack_eq hframe.refsRoot_eq hframe.keyCacheSlot_eq
        have hownOldZero : s.snk.base.refs.inv.owned.occurs o = 0 :=
          List.occurs_eq_zero_of_not_mem hfreshOwned
        have hownNew : s'.snk.base.refs.inv.owned.occurs o = 1 := by
          have hownEq : s'.snk.base.refs.inv.owned =
              o :: s.snk.base.refs.inv.owned := by
            rw [ht]; rfl
          rw [hownEq, List.occurs_cons, if_pos rfl, hownOldZero]
        have htrOldLe : s.snk.trackedOccurs o ≤
            s.snk.base.refs.inv.owned.occurs o := hinv.dom.trackedBound o
        have hslack : s'.snk.trackedOccurs o + 1 ≤
            s'.snk.base.refs.inv.owned.occurs o := by
          rw [htrEq, hownNew]
          omega
        have hfreshErr : o ∉ s.snk.base.refs.inv.errRefs :=
          parserDom_nofresh_errRef hinv hfreshHeap
        have hkcFresh : o ∉ s.keyCache.ids :=
          parserDom_keyCache_fresh hinv hfreshOwned
        have hcell := hfacts.2.1 o rfl
        refine ⟨hinv', hframe.doc_eq, hframe.n_eq, hframe.i_eq,
          hframe.sawHigh_eq, hframe.refusal_eq, hframe.cacheOn_eq,
          hframe.keyCache_eq, ?_, ?_⟩
        · intro o' ho'
          injection ho' with hEq'
          rw [← hEq']
          exact ⟨hfreshHeap, hfreshOwned, hfreshBorrowed, hfreshErr,
            hslack, hkcFresh, hcell.1, hcell.2⟩
        · intro e he
          cases he
      · unfold dictNew at herr
        obtain ⟨hrnull, -, heq, ht⟩ := herr
        cases hrnull
  | error e =>
      have hcall' : NewEmptyDictCall E s s' (.error e) := ⟨hframe, hden⟩
      have hfacts := NewEmptyDictCall.facts hcall' hinv.dom.valid.1.1
      have herrFacts := hfacts.2.2 e rfl
      obtain ⟨he, err, herrEq, hraise⟩ := herrFacts
      have hownedMono : ∀ x,
          s.snk.base.refs.inv.owned.occurs x ≤
            s'.snk.base.refs.inv.owned.occurs x := by
        intro x
        have hownEq : s'.snk.base.refs.inv.owned =
            s.snk.base.refs.inv.owned := by
          rw [hraise]; rfl
        rw [hownEq]
        exact Nat.le_refl _
      have herrEmpty : s'.snk.base.refs.inv.errRefs = [] := by
        rw [hraise, herrEq]
        simp [Invocation.errRefs, Invocation.raise]
      have herrDisj : ∀ x ∈ s.keyCache.ids,
          x ∉ s'.snk.base.refs.inv.errRefs := by
        intro x hx hmem
        rw [herrEmpty] at hmem
        cases hmem
      have hinv' := parserDom_domNewCall_inv hinv hframe hfacts.1
        hownedMono herrDisj
      refine ⟨hinv', hframe.doc_eq, hframe.n_eq, hframe.i_eq,
        hframe.sawHigh_eq, hframe.refusal_eq, hframe.cacheOn_eq,
        hframe.keyCache_eq, ?_, ?_⟩
      · intro o ho
        cases ho
      · intro e' he'
        injection he' with hEq'
        rw [← hEq']
        exact ⟨he, err, herrEq, hraise, herrEmpty⟩

/-! ## `sinkBeginCall` -/

theorem sinkBeginCallInv {S : Singletons} {s : ParserState}
    (h : ParserInv S s) (isObject : Bool) :
    ParserInv S (sinkBeginCall isObject s).1 ∧
    (sinkBeginCall isObject s).1.doc = s.doc ∧
    (sinkBeginCall isObject s).1.n = s.n ∧
    (sinkBeginCall isObject s).1.i = s.i ∧
    (sinkBeginCall isObject s).1.refusal = s.refusal ∧
    (sinkBeginCall isObject s).1.sawHigh = s.sawHigh ∧
    (sinkBeginCall isObject s).1.cacheOn = s.cacheOn ∧
    (sinkBeginCall isObject s).1.keyCache = s.keyCache ∧
    match sinkBeginCall isObject s with
    | (s', .ok ()) =>
        s'.snk.base.frames =
          s.snk.base.frames ++
            [{ isObject := isObject,
               start := s.snk.base.refs.stack.length,
               failed := false }] ∧
        s'.snk.base.frames.length = s.snk.base.frames.length + 1 ∧
        s'.snk.base.refs = s.snk.base.refs ∧
        s'.snk.base.stackCap = s.snk.base.stackCap ∧
        s'.snk.base.onHeap = s.snk.base.onHeap ∧
        s'.snk.base.pending = s.snk.base.pending ∧
        s'.snk.base.scratch = s.snk.base.scratch ∧
        s'.snk.base.keyCache = s.snk.base.keyCache ∧
        s'.snk.base.cacheEnabled = s.snk.base.cacheEnabled ∧
        s'.snk.stackPtr = s.snk.stackPtr ∧
        s'.snk.cachePtr = s.snk.cachePtr ∧
        s'.snk.cacheElemSize = s.snk.cacheElemSize ∧
        s'.mem = s.mem
    | (s', .error e) =>
        e = .badTape ∧ s' = s := by
  have hcontract := sinkBeginCall_contract (S := S) h.dom.valid isObject s rfl rfl
  by_cases hlt : s.snk.base.frames.length < maxFrames
  · obtain ⟨b, hcall0, hbValid, hbrefs, hbcap, hbon, hbpending, hbsc,
      hbkey, hbcacheEn, hbframes, hbframesLen⟩ := hcontract.2 hlt
    have hframesOrd : (b.frames.map FusedFrame.start).Pairwise (· ≤ ·) := by
      have hlist :
          ([{ isObject := isObject,
              start := s.snk.base.refs.stack.length,
              failed := false }] : List FusedFrame).map FusedFrame.start =
            [s.snk.base.refs.stack.length] := rfl
      rw [hbframes, List.map_append, hlist]
      apply parserDom_pairwise_le_append_single h.dom.framesOrdered
      intro x hx
      rcases List.mem_map.mp hx with ⟨f, hfm, rfl⟩
      exact h.dom.valid.2.2.2.2.1 f hfm
    have hdom' : FusedDomInv S s.mem { s.snk with base := b } :=
      parserDom_fusedDomInv_base_update h.dom hbValid hbrefs hbcap hbon
        hbkey hbsc hframesOrd
    have hinv' : ParserInv S { s with snk := { s.snk with base := b } } := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using h.docShape
      · simpa using h.cursorBound
      · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
      · simpa using hdom'
      · show KeyCacheValid S s.keyCache b.refs.inv
        rw [hbrefs]
        exact h.keyCacheValid
      · intro o
        have htr : ({ s with snk := { s.snk with base := b } } : ParserState).snk.trackedOccurs o =
            s.snk.trackedOccurs o := by
          apply parserDom_trackedOccurs_eq_of_stack_root_key
          · show b.refs.stack = s.snk.base.refs.stack
            rw [hbrefs]
          · show b.refs.root = s.snk.base.refs.root
            rw [hbrefs]
          · exact hbkey
        rw [htr]
        show s.snk.trackedOccurs o + s.keyCache.ids.occurs o ≤
          b.refs.inv.owned.occurs o
        rw [hbrefs]
        exact h.combinedOwned o
    rw [hcall0]
    dsimp only
    refine ⟨hinv', rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hbframes, hbframesLen, hbrefs, hbcap, hbon, hbpending, hbsc, hbkey,
      hbcacheEn, rfl, rfl, rfl, rfl⟩
  · have heq : s.snk.base.frames.length = maxFrames := by
      have hle := h.dom.valid.2.2.2.1
      omega
    have hcall0 := hcontract.1 heq
    rw [hcall0]
    dsimp only
    refine ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `Fused.push` shape helpers -/

theorem parserDom_fusedPush_error_none_state {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {e : Fail} {st' : FusedDomState} {m' : Mem}
    (h : FusedPushDenotes A E m st none = .error e st' m') :
    e = .noMemory ∧ st' = st := by
  unfold FusedPushDenotes at h
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases hEns : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hEns] at h
          dsimp only at h
          cases h
      | fail mf =>
          rw [hEns] at h
          dsimp only at h
          cases h
          exact ⟨rfl, rfl⟩

theorem parserDom_fusedPush_error_some_state {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {a : ObjId} {e : Fail}
    {st' : FusedDomState} {m' : Mem}
    (h : FusedPushDenotes A E m st (some a) = .error e st' m') :
    e = .noMemory ∧ st' = parserReleaseOneState st a := by
  unfold FusedPushDenotes at h
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases hEns : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hEns] at h
          dsimp only at h
          cases h
      | fail mf =>
          rw [hEns] at h
          dsimp only at h
          cases h
          exact ⟨rfl, rfl⟩

theorem parserDom_fusedPush_ok_facts {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (value : Option ObjId)
    {st' : FusedDomState} {m' : Mem}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.refs.inv = st.base.refs.inv ∧
    st'.base.keyCache = st.base.keyCache ∧
    ∀ x, st'.trackedOccurs x ≤
      st.trackedOccurs x + parserPushTrackedIncX value x := by
  unfold FusedPushDenotes at h
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
    refine ⟨?_, ?_, ?_⟩
    · exact parserDom_setRoot_base_refs_inv_eq st value
    · exact parserDom_setRoot_keyCache_eq st value
    · intro x
      exact parserDom_trackedOccurs_setRoot_le st value x
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      refine ⟨?_, ?_, ?_⟩
      · exact parserDom_pushStack_base_refs_inv_eq st value
      · exact parserDom_pushStack_keyCache_eq st value
      · intro x
        exact parserDom_trackedOccurs_pushStack_le st value x
    · rw [if_neg hlt] at h
      cases hEns : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hEns] at h
          dsimp only at h
          cases h
          have hEnsC := Fused_ensure_contract (S := S) hA hst.wf hst
            (st.base.refs.stack.length + 1)
          rw [hEns] at hEnsC
          dsimp only at hEnsC
          obtain ⟨-, -, hrefsE, -, -, -, hkeyE, -, -, -, -⟩ := hEnsC
          refine ⟨?_, ?_, ?_⟩
          · rw [parserDom_pushStack_base_refs_inv_eq es value, hrefsE]
          · rw [parserDom_pushStack_keyCache_eq es value, hkeyE]
          · intro x
            have hle := parserDom_trackedOccurs_pushStack_le es value x
            have htr := parserDom_trackedOccurs_eq_of_refs_keyCache
              (st₁ := es) (st₂ := st) hrefsE hkeyE (x := x)
            rw [htr] at hle
            exact hle
      | fail mf =>
          rw [hEns] at h
          dsimp only at h
          cases value with
          | none =>
              dsimp only at h
              cases h
          | some a =>
              dsimp only at h
              cases h

/-! ## `sinkPushBuiltCall` -/

theorem parserDom_sinkPushBuiltCall_ok_eq (A : AllocOp) (E : Env)
    (s : ParserState) (o : ObjId) :
    sinkPushBuiltCall A E s (.ok o) =
      match FusedPushDenotes A E s.mem s.snk (some o) with
      | .ok st' m' => ({ s with snk := st', mem := m' }, .ok ())
      | .error e st' m' => ({ s with snk := st', mem := m' }, .error e) := by
  unfold sinkPushBuiltCall FusedPushBuiltDenotes
  dsimp only; rfl

theorem parserDom_sinkPushBuiltCall_errorBuilt_eq (A : AllocOp) (E : Env)
    (s : ParserState) (e : Fail) :
    sinkPushBuiltCall A E s (.error e) =
      match FusedPushDenotes A E s.mem
        ({ s.snk with base := FusedNoteState s.snk.base e }) none with
      | .ok st' m' => ({ s with snk := st', mem := m' }, .ok ())
      | .error e' st' m' => ({ s with snk := st', mem := m' }, .error e') := by
  unfold sinkPushBuiltCall FusedPushBuiltDenotes
  dsimp only; rfl

theorem parserDom_sinkPushBuiltCall_errorBuilt_ok (A : AllocOp) (E : Env)
    (s : ParserState) (e : Fail) (st' : FusedDomState) (m' : Mem)
    (hres : FusedPushDenotes A E s.mem
      ({ s.snk with base := FusedNoteState s.snk.base e }) none = .ok st' m') :
    sinkPushBuiltCall A E s (.error e) =
      ({ s with snk := st', mem := m' }, .ok ()) := by
  rw [parserDom_sinkPushBuiltCall_errorBuilt_eq]
  simp [hres]

theorem parserDom_sinkPushBuiltCall_errorBuilt_error (A : AllocOp) (E : Env)
    (s : ParserState) (e : Fail) (e2 : Fail) (st' : FusedDomState)
    (m' : Mem)
    (hres : FusedPushDenotes A E s.mem
      ({ s.snk with base := FusedNoteState s.snk.base e }) none =
        .error e2 st' m') :
    sinkPushBuiltCall A E s (.error e) =
      ({ s with snk := st', mem := m' }, .error e2) := by
  rw [parserDom_sinkPushBuiltCall_errorBuilt_eq]
  simp [hres]

theorem sinkPushBuiltCallInv {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) {s : ParserState} (h : ParserInv S s)
    (built : Except Fail ObjId)
    (herr : ∀ o, built = .ok o → o ∉ s.snk.base.refs.inv.errRefs)
    (hslack : ∀ o, built = .ok o →
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o)
    (hkc : ∀ o, built = .ok o → o ∉ s.keyCache.ids) :
    ParserInv S (sinkPushBuiltCall A E s built).1 ∧
    (sinkPushBuiltCall A E s built).1.doc = s.doc ∧
    (sinkPushBuiltCall A E s built).1.n = s.n ∧
    (sinkPushBuiltCall A E s built).1.i = s.i ∧
    (sinkPushBuiltCall A E s built).1.refusal = s.refusal ∧
    (sinkPushBuiltCall A E s built).1.sawHigh = s.sawHigh ∧
    (sinkPushBuiltCall A E s built).1.cacheOn = s.cacheOn ∧
    (sinkPushBuiltCall A E s built).1.keyCache = s.keyCache ∧
    (match sinkPushBuiltCall A E s built with
     | (_, .ok ()) => True
     | (s', .error e) => e = .noMemory ∧ s'.mem = s.mem) := by
  cases built with
  | ok o =>
      have herrO : o ∉ s.snk.base.refs.inv.errRefs := herr o rfl
      have hslackO : s.snk.trackedOccurs o + 1 ≤
          s.snk.base.refs.inv.owned.occurs o := hslack o rfl
      have hkcO : o ∉ s.keyCache.ids := hkc o rfl
      have herrV : ∀ x, (some o : Option ObjId) = some x →
          x ∉ s.snk.base.refs.inv.errRefs := by
        intro x hx
        injection hx with hEq
        rw [← hEq]
        exact herrO
      have hslackV : ∀ x, (some o : Option ObjId) = some x →
          s.snk.trackedOccurs x + 1 ≤
            s.snk.base.refs.inv.owned.occurs x := by
        intro x hx
        injection hx with hEq
        rw [← hEq]
        exact hslackO
      have hpush := Fused_push_contract (S := S) (A := A) (E := E)
        hA h.dom (some o) herrV hslackV
      obtain ⟨-, -, -, hpushOk, hpushErr⟩ := hpush
      cases hres : FusedPushDenotes A E s.mem s.snk (some o) with
      | ok st' m' =>
          have hcall : sinkPushBuiltCall A E s (.ok o) =
              ({ s with snk := st', mem := m' }, .ok ()) := by
            rw [parserDom_sinkPushBuiltCall_ok_eq, hres]
          obtain ⟨hwf, hdomInv, hmulti, hownEqAll, htrackedBoundNew⟩ :=
            hpushOk st' m' hres
          obtain ⟨hinvEq, hkeyEq, htrLe⟩ :=
            parserDom_fusedPush_ok_facts hA h.dom (some o) hres
          have hkcv : KeyCacheValid S s.keyCache st'.base.refs.inv := by
            rw [hinvEq]
            exact h.keyCacheValid
          have hcombNew : ∀ x, st'.trackedOccurs x + s.keyCache.ids.occurs x ≤
              st'.base.refs.inv.owned.occurs x := by
            intro x
            have htr := htrLe x
            have htrIf : st'.trackedOccurs x ≤
                s.snk.trackedOccurs x + (if x = o then 1 else 0) := by
              simpa [parserPushTrackedIncX] using htr
            have hcomb := h.combinedOwned x
            have hown := hownEqAll x
            by_cases hx : x = o
            · have hslx : s.snk.trackedOccurs x + 1 ≤
                  s.snk.base.refs.inv.owned.occurs x := by
                rw [hx]
                exact hslackO
              have hmem : x ∉ s.keyCache.ids := by rwa [hx]
              have hkc0 : s.keyCache.ids.occurs x = 0 :=
                List.occurs_eq_zero_of_not_mem hmem
              have htr' : st'.trackedOccurs x ≤
                  s.snk.trackedOccurs x + 1 := by
                have := htrIf
                rw [if_pos hx] at this
                exact this
              rw [hown]
              omega
            · have htr' : st'.trackedOccurs x ≤
                  s.snk.trackedOccurs x := by
                have := htrIf
                rw [if_neg hx] at this
                omega
              rw [hown]
              omega
          have hinv' : ParserInv S { s with snk := st', mem := m' } := by
            refine ⟨by simpa using h.docShape, by simpa using h.cursorBound,
              by simpa [ParserRefusalWellFormed] using h.refusalWellFormed, ?_, ?_, ?_⟩
            · simpa using hdomInv
            · show KeyCacheValid S s.keyCache st'.base.refs.inv
              exact hkcv
            · intro x
              show st'.trackedOccurs x + s.keyCache.ids.occurs x ≤
                st'.base.refs.inv.owned.occurs x
              exact hcombNew x
          rw [hcall]
          dsimp only
          exact ⟨hinv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      | error e st' m' =>
          have hcall : sinkPushBuiltCall A E s (.ok o) =
              ({ s with snk := st', mem := m' }, .error e) := by
            rw [parserDom_sinkPushBuiltCall_ok_eq, hres]
          have herrRes := hpushErr e st' m' hres
          obtain ⟨heNoMem, hmEq, hdisj⟩ := herrRes
          obtain ⟨heShape, hstShape⟩ :=
            parserDom_fusedPush_error_some_state (A := A) (E := E)
              (m := s.mem) (st := s.snk) (a := o) hres
          have hmemEq : m' = s.mem := hmEq
          have hinvRel : ParserInv S
              { s with snk := st', mem := m' } := by
            rw [hstShape, hmemEq]
            exact parserDom_releaseOne_parserInv h herrO hslackO hkcO
          rw [hcall]
          dsimp only
          refine ⟨hinvRel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · refine ⟨heShape, ?_⟩
            show m' = s.mem
            exact hmEq
  | error e0 =>
      have herrV : ∀ o, (Except.error e0 : Except Fail ObjId) = .ok o →
          o ∉ s.snk.base.refs.inv.errRefs := by
        intro o ho
        cases ho
      have hslackV : ∀ o, (Except.error e0 : Except Fail ObjId) = .ok o →
          s.snk.trackedOccurs o + 1 ≤
            s.snk.base.refs.inv.owned.occurs o := by
        intro o ho
        cases ho
      have hbErr := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
        hA h.dom (.error e0) herrV hslackV
      let stN : FusedDomState :=
        { s.snk with base := FusedNoteState s.snk.base e0 }
      obtain ⟨hdenEq, hpending, hinvN, hmultiN, hokP, herrP⟩ :=
        hbErr.2.1 e0 rfl
      have hrefsN : stN.base.refs = s.snk.base.refs := by
        show (FusedNoteState s.snk.base e0).refs = s.snk.base.refs
        exact FusedNoteState_refs s.snk.base e0
      have hkeyN : stN.base.keyCache = s.snk.base.keyCache := by
        have hf := FusedNoteState_frame s.snk.base e0
        show (FusedNoteState s.snk.base e0).keyCache = s.snk.base.keyCache
        exact hf.2.2.2.2.1
      have hInvSTN : stN.base.refs.inv = s.snk.base.refs.inv := by
        rw [hrefsN]
      have htrSTN : ∀ x, stN.trackedOccurs x = s.snk.trackedOccurs x := by
        intro x
        apply parserDom_trackedOccurs_eq_of_stack_root_key
        · rw [hrefsN]
        · rw [hrefsN]
        · exact hkeyN
      have hpushN := Fused_push_contract (S := S) (A := A) (E := E)
        hA hinvN none (by intro x hx; cases hx) (by intro x hx; cases hx)
      obtain ⟨-, -, -, hpushNOk, hpushNErr⟩ := hpushN
      cases hres : FusedPushDenotes A E s.mem stN none with
      | ok st' m' =>
          have hresN : FusedPushDenotes A E s.mem
              ({ s.snk with base := FusedNoteState s.snk.base e0 }) none =
              .ok st' m' := by
            exact hres
          have hcall : sinkPushBuiltCall A E s (.error e0) =
              ({ s with snk := st', mem := m' }, .ok ()) :=
            parserDom_sinkPushBuiltCall_errorBuilt_ok A E s e0 st' m' hresN
          obtain ⟨hwf, hdomInv, hmulti, hownEqAll, htrackedBoundNew⟩ :=
            hpushNOk st' m' hres
          obtain ⟨hinvEq, hkeyEq, htrLe⟩ :=
            parserDom_fusedPush_ok_facts hA hinvN none hres
          have htrLe' : ∀ x, st'.trackedOccurs x ≤
              s.snk.trackedOccurs x := by
            intro x
            have hx := htrLe x
            have hinc : parserPushTrackedIncX none x = 0 := rfl
            rw [hinc, Nat.add_zero, htrSTN x] at hx
            exact hx
          have hkcv : KeyCacheValid S s.keyCache st'.base.refs.inv := by
            rw [hinvEq, hInvSTN]
            exact h.keyCacheValid
          have hcombNew : ∀ x, st'.trackedOccurs x + s.keyCache.ids.occurs x ≤
              st'.base.refs.inv.owned.occurs x := by
            intro x
            have htr := htrLe' x
            have hcomb := h.combinedOwned x
            rw [hinvEq, hInvSTN]
            omega
          have hinv' : ParserInv S { s with snk := st', mem := m' } := by
            refine ⟨by simpa using h.docShape, by simpa using h.cursorBound,
              by simpa [ParserRefusalWellFormed] using h.refusalWellFormed, ?_, ?_, ?_⟩
            · simpa using hdomInv
            · show KeyCacheValid S s.keyCache st'.base.refs.inv
              exact hkcv
            · intro x
              show st'.trackedOccurs x + s.keyCache.ids.occurs x ≤
                st'.base.refs.inv.owned.occurs x
              exact hcombNew x
          rw [hcall]
          dsimp only
          exact ⟨hinv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      | error e2 st' m' =>
          have hresN : FusedPushDenotes A E s.mem
              ({ s.snk with base := FusedNoteState s.snk.base e0 }) none =
              .error e2 st' m' := by
            exact hres
          have hcall : sinkPushBuiltCall A E s (.error e0) =
              ({ s with snk := st', mem := m' }, .error e2) :=
            parserDom_sinkPushBuiltCall_errorBuilt_error A E s e0 e2 st' m' hresN
          obtain ⟨he2, hm2, hdisj⟩ := hpushNErr e2 st' m' hres
          have hstEqN : st' = stN := by
            rcases hdisj with ⟨-, -, hval, hst⟩ | ⟨o, hvo, -⟩
            · exact hst
            · cases hvo
          have hinvErr : ParserInv S { s with snk := st', mem := m' } := by
            rw [hstEqN, hm2]
            refine ⟨by simpa using h.docShape, by simpa using h.cursorBound,
              by simpa [ParserRefusalWellFormed] using h.refusalWellFormed, ?_, ?_, ?_⟩
            · simpa using hinvN
            · show KeyCacheValid S s.keyCache stN.base.refs.inv
              rw [hInvSTN]
              exact h.keyCacheValid
            · intro x
              show stN.trackedOccurs x + s.keyCache.ids.occurs x ≤
                stN.base.refs.inv.owned.occurs x
              rw [htrSTN x, hInvSTN]
              exact h.combinedOwned x
          rw [hcall]
          dsimp only
          refine ⟨hinvErr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · refine ⟨he2, ?_⟩
            show m' = s.mem
            exact hm2

/-! ## `sinkPushCachedCall` -/

theorem parserDom_retainCachedModel_err_eq {s : Invocation} {o : ObjId}
    (hlive : s.heap.live o = true) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      simp [hl]
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp only [himm, if_false]
        unfold Invocation.acquire; rfl

theorem parserDom_fusedPushCached_ok_facts {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) {obj : ObjId} {st' : FusedDomState}
    {m' : Mem}
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
    st'.base.keyCache = st.base.keyCache ∧
    ∀ x, st'.trackedOccurs x ≤
      st.trackedOccurs x + (if x = obj then 1 else 0) := by
  unfold FusedPushCachedDenotes at h
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
    refine ⟨?_, ?_, ?_⟩
    · simp [retainRootState]
    · simp [retainRootState]
    · intro x
      exact parserDom_trackedOccurs_retainRoot_le st obj x
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      refine ⟨?_, ?_, ?_⟩
      · simp [retainPushStackState]
      · simp [retainPushStackState]
      · intro x
        rw [parserDom_trackedOccurs_retainPushStack st obj x]
        exact Nat.le_refl _
    · rw [if_neg hlt] at h
      cases hEns : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hEns] at h
          dsimp only at h
          cases h
          have hEnsC := Fused_ensure_contract (S := S) hA hst.wf hst
            (st.base.refs.stack.length + 1)
          rw [hEns] at hEnsC
          dsimp only at hEnsC
          obtain ⟨-, -, hrefsE, -, -, -, hkeyE, -, -, -, -⟩ := hEnsC
          refine ⟨?_, ?_, ?_⟩
          · show es.base.refs.inv.retainCachedModel obj =
                st.base.refs.inv.retainCachedModel obj
            rw [hrefsE]
          · show es.base.keyCache = st.base.keyCache
            rw [hkeyE]
          · intro x
            rw [parserDom_trackedOccurs_retainPushStack es obj x,
                parserDom_trackedOccurs_eq_of_refs_keyCache
                  (st₁ := es) (st₂ := st) hrefsE hkeyE (x := x)]
            exact Nat.le_refl _
      | fail mf =>
          rw [hEns] at h
          dsimp only at h
          cases h

theorem parserDom_sinkPushCachedCall_eq (A : AllocOp) (s : ParserState)
    (obj : ObjId) :
    sinkPushCachedCall A s obj =
      match FusedPushCachedDenotes A s.mem s.snk obj with
      | .ok st' m' => ({ s with snk := st', mem := m' }, .ok ())
      | .error e st' m' => ({ s with snk := st', mem := m' }, .error e) := by
  unfold sinkPushCachedCall
  rfl

theorem sinkPushCachedCallInv {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (h : ParserInv S s)
    (obj : ObjId) (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    ParserInv S (sinkPushCachedCall A s obj).1 ∧
    (sinkPushCachedCall A s obj).1.doc = s.doc ∧
    (sinkPushCachedCall A s obj).1.n = s.n ∧
    (sinkPushCachedCall A s obj).1.i = s.i ∧
    (sinkPushCachedCall A s obj).1.refusal = s.refusal ∧
    (sinkPushCachedCall A s obj).1.sawHigh = s.sawHigh ∧
    (sinkPushCachedCall A s obj).1.cacheOn = s.cacheOn ∧
    (sinkPushCachedCall A s obj).1.keyCache = s.keyCache ∧
    match sinkPushCachedCall A s obj with
    | (s', .ok ()) =>
        s'.snk.base.refs.inv.owned.occurs obj =
          s.snk.base.refs.inv.owned.occurs obj + 1 ∧
        (∀ o, o ≠ obj →
          s'.snk.base.refs.inv.owned.occurs o =
            s.snk.base.refs.inv.owned.occurs o)
    | (s', .error e) =>
        e = .noMemory ∧ s' = s := by
  have hcontract := sinkPushCachedCall_contract (S := S) hA h.dom obj hlive
  obtain ⟨hok, herrC⟩ := hcontract
  cases hres : FusedPushCachedDenotes A s.mem s.snk obj with
  | ok st' m' =>
      have hcall : sinkPushCachedCall A s obj =
          ({ s with snk := st', mem := m' }, .ok ()) := by
        rw [parserDom_sinkPushCachedCall_eq, hres]
      obtain ⟨hwf, hdomInv, hmulti, hoccObj, hoccNe⟩ := hok st' m' hres
      obtain ⟨hinvEq, hkeyEq, htrLe⟩ :=
        parserDom_fusedPushCached_ok_facts hA h.dom hres
      have hownEq : ∀ x, st'.base.refs.inv.owned.occurs x =
          s.snk.base.refs.inv.owned.occurs x +
            (if x = obj then 1 else 0) := by
        intro x
        by_cases hx : x = obj
        · have hx' : x = obj := hx
          rw [if_pos hx']
          rw [hx']
          exact hoccObj
        · rw [if_neg hx]
          exact hoccNe x hx
      have herrEq : (s.snk.base.refs.inv.retainCachedModel obj).errRefs =
          s.snk.base.refs.inv.errRefs := by
        unfold Invocation.errRefs
        rw [parserDom_retainCachedModel_err_eq hlive]
      have hownEq' : ∀ x,
          (s.snk.base.refs.inv.retainCachedModel obj).owned.occurs x =
            s.snk.base.refs.inv.owned.occurs x +
              (if x = obj then 1 else 0) := by
        intro x
        rw [← hinvEq]
        exact hownEq x
      have hmultiOld := hmulti
      rw [hinvEq] at hmultiOld
      have hkcv : KeyCacheValid S s.keyCache st'.base.refs.inv := by
        rw [hinvEq]
        apply parserDom_keyCacheValid_congr_inv h.keyCacheValid hmultiOld ?_ ?_
        · intro x
          have hb := h.keyCacheValid.owned_bound x
          by_cases hx : x = obj
          · subst x
            have hown : (s.snk.base.refs.inv.retainCachedModel obj).owned.occurs obj =
                s.snk.base.refs.inv.owned.occurs obj + 1 := by
              have h := hownEq' obj
              rw [if_pos rfl] at h
              exact h
            have hbObj := h.keyCacheValid.owned_bound obj
            omega
          · have hown : (s.snk.base.refs.inv.retainCachedModel obj).owned.occurs x =
                s.snk.base.refs.inv.owned.occurs x := by
              have h := hownEq' x
              rw [if_neg hx, Nat.add_zero] at h
              exact h
            omega
        · intro x hx hmem
          rw [herrEq] at hmem
          exact h.keyCacheValid.err_disjoint x hx hmem
      have hcombNew : ∀ x, st'.trackedOccurs x + s.keyCache.ids.occurs x ≤
          st'.base.refs.inv.owned.occurs x := by
        intro x
        have htr := htrLe x
        have hcomb := h.combinedOwned x
        have hown := hownEq x
        by_cases hx : x = obj
        · subst x
          have htr' : st'.trackedOccurs obj ≤
              s.snk.trackedOccurs obj + 1 := by
            have h := htrLe obj
            rw [if_pos rfl] at h
            exact h
          have hown' : st'.base.refs.inv.owned.occurs obj =
              s.snk.base.refs.inv.owned.occurs obj + 1 := by
            have h := hownEq obj
            rw [if_pos rfl] at h
            exact h
          have hcombObj := h.combinedOwned obj
          omega
        · have htr' : st'.trackedOccurs x ≤
              s.snk.trackedOccurs x := by
            have h := htrLe x
            rw [if_neg hx, Nat.add_zero] at h
            exact h
          have hown' : st'.base.refs.inv.owned.occurs x =
              s.snk.base.refs.inv.owned.occurs x := by
            have h := hownEq x
            rw [if_neg hx, Nat.add_zero] at h
            exact h
          omega
      have hinv' : ParserInv S { s with snk := st', mem := m' } := by
        refine ⟨by simpa using h.docShape, by simpa using h.cursorBound,
          by simpa [ParserRefusalWellFormed] using h.refusalWellFormed, ?_, ?_, ?_⟩
        · simpa using hdomInv
        · show KeyCacheValid S s.keyCache st'.base.refs.inv
          exact hkcv
        · intro x
          show st'.trackedOccurs x + s.keyCache.ids.occurs x ≤
            st'.base.refs.inv.owned.occurs x
          exact hcombNew x
      rw [hcall]
      dsimp only
      refine ⟨hinv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact ⟨by simpa using hoccObj,
        fun o ho => by simpa using hoccNe o ho⟩
  | error e st' m' =>
      have hcall : sinkPushCachedCall A s obj =
          ({ s with snk := st', mem := m' }, .error e) := by
        rw [parserDom_sinkPushCachedCall_eq, hres]
      obtain ⟨he, hmEq, hstEq⟩ := herrC e st' m' hres
      have hstateEq : ({ s with snk := st', mem := m' } : ParserState) = s := by
        rw [hstEq, hmEq]
      have hinv' : ParserInv S { s with snk := st', mem := m' } := by
        rw [hstateEq]
        exact h
      rw [hcall]
      dsimp only
      refine ⟨hinv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact ⟨he, hstateEq⟩

/-! ## `applyEndResult` / `end` -/

/-- Post-state facts needed to lift a container close result to `ParserInv`:
the receiver invariant and multiplicity safety, the combined tracked and
key-cache ownership bound, and the key cache's disjointness from the error
frame. -/
def EndStatePostData (S : Singletons) (s : ParserState)
    (st' : FusedDomState) (m' : Mem) : Prop :=
  FusedDomInv S m' st' ∧
  Invocation.MultiSafe S st'.base.refs.inv ∧
  (∀ o, st'.trackedOccurs o + s.keyCache.ids.occurs o ≤
    st'.base.refs.inv.owned.occurs o) ∧
  (∀ o ∈ s.keyCache.ids, o ∉ st'.base.refs.inv.errRefs)

/-- Post-state data carried by an `Fused.end` result.  Only the
`.error .badTape` self state is discharged from the shipped `Fused.end`
contracts (`endPostData_badTape_self`); the `oddObject`, `frameFailed`,
`listOk`, `listFail`, `dictOk`, and `dictFail` outcomes still carry this as an
explicit obligation because the public `Fused_end_contract` exposes neither
success ownership accounting nor the error-branch receiver invariant. -/
def EndPostData (S : Singletons) (s : ParserState) (out : FusedEndResult) : Prop :=
  match out with
  | .ok st' m' => EndStatePostData S s st' m'
  | .error _ st' m' => EndStatePostData S s st' m'

theorem endPostData_badTape_self {S : Singletons} {s : ParserState}
    (h : ParserInv S s) :
    EndPostData S s (.error .badTape s.snk s.mem) := by
  show EndStatePostData S s s.snk s.mem
  unfold EndStatePostData
  exact ⟨h.dom, h.dom.valid.1.1, h.combinedOwned,
    h.keyCacheValid.err_disjoint⟩

theorem endCallInv_of_postData {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (h : ParserInv S s) (isObject : Bool)
    (out : FusedEndResult)
    (hcall : FusedEndDenotes S A E s.mem s.snk isObject out)
    (hpost : EndPostData S s out) :
    ParserInv S (applyEndResult s out).state ∧
    ParserComposedOutcome S s (applyEndResult s out) ∧
    (applyEndResult s out).state.doc = s.doc ∧
    (applyEndResult s out).state.n = s.n ∧
    (applyEndResult s out).state.i = s.i ∧
    (applyEndResult s out).state.cacheOn = s.cacheOn ∧
    (applyEndResult s out).state.refusal = s.refusal ∧
    (applyEndResult s out).state.sawHigh = s.sawHigh ∧
    (applyEndResult s out).state.keyCache = s.keyCache ∧
    match out with
    | .ok _ _ => True
    | .error f _ _ =>
        (f = .badTape ∨ f = .noMemory) ∧
        (ScanError.ofFail f = .badTape ∨ ScanError.ofFail f = .noMemory) := by
  cases out with
  | ok st' m' =>
      simp only [EndPostData, EndStatePostData] at hpost
      obtain ⟨hdom, hmulti, hcomb, herr⟩ := hpost
      have hkcv : KeyCacheValid S s.keyCache st'.base.refs.inv :=
        parserDom_keyCacheValid_congr_inv h.keyCacheValid hmulti
          (fun o => by
            have := hcomb o
            omega) herr
      have hinv' : ParserInv S { s with snk := st', mem := m' } := by
        refine ⟨by simpa using h.docShape, by simpa using h.cursorBound,
          by simpa [ParserRefusalWellFormed] using h.refusalWellFormed, ?_, ?_, ?_⟩
        · simpa using hdom
        · show KeyCacheValid S s.keyCache st'.base.refs.inv
          exact hkcv
        · intro o
          show st'.trackedOccurs o + s.keyCache.ids.occurs o ≤
            st'.base.refs.inv.owned.occurs o
          exact hcomb o
      have hcomp : ParserComposedOutcome S s
          (applyEndResult s (.ok st' m')) :=
        { doc_frame := rfl
          n_frame := rfl
          cacheOn_frame := rfl
          cursor_lower := Nat.le_refl s.i
          cursor_upper := h.cursorBound
          inv := hinv'
          refusal_thread := rfl
          sawHigh_mono := fun hs => hs }
      exact ⟨hinv', hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  | error f st' m' =>
      simp only [EndPostData, EndStatePostData] at hpost
      obtain ⟨hdom, hmulti, hcomb, herr⟩ := hpost
      have hend := Fused_end_contract isObject hA hL h.dom
        (.error f st' m') hcall
      dsimp only at hend
      obtain ⟨hfCases, hmEq, -⟩ := hend
      have hkcv : KeyCacheValid S s.keyCache st'.base.refs.inv :=
        parserDom_keyCacheValid_congr_inv h.keyCacheValid hmulti
          (fun o => by
            have := hcomb o
            omega) herr
      have hinv' : ParserInv S { s with snk := st', mem := m' } := by
        refine ⟨by simpa using h.docShape, by simpa using h.cursorBound,
          by simpa [ParserRefusalWellFormed] using h.refusalWellFormed, ?_, ?_, ?_⟩
        · simpa using hdom
        · show KeyCacheValid S s.keyCache st'.base.refs.inv
          exact hkcv
        · intro o
          show st'.trackedOccurs o + s.keyCache.ids.occurs o ≤
            st'.base.refs.inv.owned.occurs o
          exact hcomb o
      have hcomp : ParserComposedOutcome S s
          (applyEndResult s (.error f st' m')) :=
        { doc_frame := rfl
          n_frame := rfl
          cacheOn_frame := rfl
          cursor_lower := Nat.le_refl s.i
          cursor_upper := h.cursorBound
          inv := hinv'
          refusal_thread :=
            ParserRefusalThread.of_error (ScanError.ofFail_ne_refused f) rfl
          sawHigh_mono := fun hs => hs }
      have hfFail : ScanError.ofFail f = .badTape ∨
          ScanError.ofFail f = .noMemory := by
        rcases hfCases with hf | hf
        · left
          rw [hf]; rfl
        · right
          rw [hf]; rfl
      exact ⟨hinv', hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hfCases, hfFail⟩

theorem endCallInv {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (h : ParserInv S s) (isObject : Bool)
    (out : FusedEndResult)
    (hcall : FusedEndDenotes S A E s.mem s.snk isObject out)
    (hpost : EndPostData S s out) :
    ParserInv S (applyEndResult s out).state ∧
    ParserComposedOutcome S s (applyEndResult s out) := by
  obtain ⟨h1, h2, -⟩ := endCallInv_of_postData hA hL h isObject out hcall hpost
  exact ⟨h1, h2⟩

theorem endArrayInv {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (h : ParserInv S s)
    (out : FusedEndResult)
    (hcall : endArrayCall S A E s out)
    (hpost : EndPostData S s out) :
    ParserInv S (applyEndResult s out).state ∧
    ParserComposedOutcome S s (applyEndResult s out) ∧
    (applyEndResult s out).state.keyCache = s.keyCache := by
  obtain ⟨h1, h2, -, -, -, -, -, -, hkey, -⟩ :=
    endCallInv_of_postData hA hL h false out hcall hpost
  exact ⟨h1, h2, hkey⟩

theorem endObjectInv {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (h : ParserInv S s)
    (out : FusedEndResult)
    (hcall : endObjectCall S A E s out)
    (hpost : EndPostData S s out) :
    ParserInv S (applyEndResult s out).state ∧
    ParserComposedOutcome S s (applyEndResult s out) ∧
    (applyEndResult s out).state.keyCache = s.keyCache := by
  obtain ⟨h1, h2, -, -, -, -, -, -, hkey, -⟩ :=
    endCallInv_of_postData hA hL h true out hcall hpost
  exact ⟨h1, h2, hkey⟩

end Zjson.ParserProof.FusedRefinement
