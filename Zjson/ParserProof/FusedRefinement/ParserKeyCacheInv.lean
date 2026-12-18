/-
Key-cache refinement for the fused parser state.

This module supplies the allocation-aware `parserRememberKeyInv`, proves that
it agrees with `ParserPrereqDefs.parserRememberKey` on the builder base and
memory, and shows `ParserInv` is preserved across the local key-cache insertion
and the global `keyCacheBegin` / `keyCacheLookup` updates.
-/
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.MemoryBridge.FusedCacheContracts
import Zjson.MemoryBridge.LocalAlloc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Occurrence and cache-state helpers -/

private theorem if_obj_eq_comm (obj o : ObjId) :
    (if obj = o then (1 : Nat) else 0) = (if o = obj then 1 else 0) := by
  by_cases h : o = obj
  · subst h
    simp
  · have h' : obj ≠ o := fun hh => h hh.symm
    simp [h, h']

private theorem occurs_append_local (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem trackedOccurs_eq_parts (dom : FusedDomState) (o : ObjId) :
    dom.trackedOccurs o =
      dom.base.refs.stackIds.occurs o + rootOccurs dom.base.refs.root o +
        (match dom.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
    FusedRefs.stackIds rootOccurs
  cases h : dom.base.keyCache <;> simp [h, occurs_append_local] <;> omega

private theorem trackedOccurs_eq_base (dom : FusedDomState) (b : FusedBuilderState)
    (o : ObjId) (hb : dom.base = b) :
    dom.trackedOccurs o =
      b.refs.stackIds.occurs o + rootOccurs b.refs.root o +
        (match b.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) := by
  have h := trackedOccurs_eq_parts dom o
  rwa [hb] at h

private theorem FusedBuilderValid_keyCache_inv {S : Singletons} {m : Mem}
    {st : FusedBuilderState} {kc : KeyCacheState}
    (h : FusedBuilderValid S m st) (hkc : st.keyCache = some kc) :
    KeyCacheState.Inv st.refs.inv kc :=
  h.2.2.2.2.2.2 kc hkc

private theorem replicate_length_local {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem emptyKeyCacheState_slots_length :
    emptyKeyCacheState.slots.length = Zjson.MemoryBridge.keyCacheSlots := by
  unfold emptyKeyCacheState
  exact replicate_length_local Zjson.MemoryBridge.keyCacheSlots none

private theorem replicate_none_ids_local (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap
      (fun s => Option.map KeyEntry.obj s) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem emptyKeyCacheState_ids_local : emptyKeyCacheState.ids = [] := by
  unfold KeyCacheState.ids emptyKeyCacheState
  exact replicate_none_ids_local Zjson.MemoryBridge.keyCacheSlots

private theorem slotUpdate_filterMap_occurs_local {slots : List (Option KeyEntry)}
    {idx : Nat} {e : KeyEntry} {o : ObjId} (hidx : idx < slots.length)
    (hnone : slots.getD idx none = none) :
    ((((slotUpdate slots idx (some e)).filterMap id).map KeyEntry.obj).occurs o) =
      (((slots.filterMap id).map KeyEntry.obj).occurs o) +
        (if e.obj = o then 1 else 0) := by
  induction slots generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp [List.getD] at hnone
          subst x
          simp [slotUpdate, List.filterMap, List.occurs_cons, Nat.add_comm,
            Nat.add_left_comm, Nat.add_assoc]
      | succ n =>
          have hn : n < xs.length := by simpa using hidx
          have hnget : xs.getD n none = none := by
            simpa [List.getD] using hnone
          have ih' := ih hn hnget
          cases x with
          | none => simp [slotUpdate, List.filterMap, ih']
          | some e0 =>
              simp [slotUpdate, List.filterMap, List.occurs_cons, ih',
                Nat.add_left_comm, Nat.add_assoc]

private theorem keyCacheInsert_ids_occurs {kc : KeyCacheState} {slot : Nat}
    {entry : KeyEntry} {o : ObjId}
    (hslot : slot < kc.slots.length)
    (hnone : kc.slots.getD slot none = none) :
    (keyCacheInsert kc slot entry).ids.occurs o =
      kc.ids.occurs o + (if entry.obj = o then 1 else 0) := by
  have h := slotUpdate_filterMap_occurs_local (slots := kc.slots)
    (idx := slot) (e := entry) (o := o) hslot hnone
  rw [KeyCacheState.ids_eq_map (keyCacheInsert kc slot entry),
    KeyCacheState.ids_eq_map kc]
  simpa [keyCacheInsert] using h

/-! ## Invocation retention facts -/

private theorem retainCachedModel_owned_occurs_local {s : Invocation}
    {k o : ObjId} (hlive : s.heap.live k = true) :
    (s.retainCachedModel k).owned.occurs o =
      s.owned.occurs o + (if o = k then 1 else 0) := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none =>
      have hlive' : s.heap.live k = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hlive'] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega
      · simp only [himm, if_false]
        change (s.acquire k).owned.occurs o = _
        unfold Invocation.acquire
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega

private theorem retainCachedModel_err_local (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true <;> simp [himm, Invocation.acquire]

private theorem retainCachedModel_live_local (s : Invocation) (o x : ObjId) :
    (s.retainCachedModel o).heap.live x = s.heap.live x := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp [himm, Invocation.acquire, Heap.live_incRef]

theorem keyCacheValid_retainCached {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hlive : inv.heap.live obj = true) :
    KeyCacheValid S kc (inv.retainCachedModel obj) := by
  have hret := retainCachedModel_multiSafe (S := S) (s := inv) (o := obj)
    hv.multi_safe hlive
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len, hv.hash_bound,
    hv.misses_bound, hv.miss_disable, hv.torn_down_disabled, ?_, ?_, ?_, hret.1⟩
  · intro o
    have hocc := retainCachedModel_owned_occurs_local
      (s := inv) (k := obj) (o := o) hlive
    have hb := hv.owned_bound o
    rw [hocc]
    by_cases h : o = obj
    · simp only [h, if_true] at *
      omega
    · simp only [h, if_false, Nat.add_zero] at *
      exact hb
  · intro o ho herr
    have herrEq : (inv.retainCachedModel obj).errRefs = inv.errRefs := by
      simp [Invocation.errRefs, retainCachedModel_err_local]
    rw [herrEq] at herr
    exact hv.err_disjoint o ho herr
  · intro o ho
    rw [retainCachedModel_live_local inv obj o]
    exact hv.live o ho

/-! ## Slice allocation facts -/

private theorem sliceAlloc_ok_some_alloc_local {A : AllocOp} {m m' : Mem}
    {elemSize len : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize len = .ok (some p) len m') :
    A.alloc m (len * elemSize) = some (p, m') := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none =>
          simp only [ha] at h
          cases h
      | some pm =>
          cases pm with
          | mk q m1 =>
              simp only [ha] at h
              injection h with hptr hlen hm'
              have hq : p = q := (Option.some.inj hptr).symm
              have hm : m' = m1 := hm'.symm
              rw [hq, hm]

private theorem sliceAlloc_ok_fresh {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {elemSize len : Nat} {p : Ptr}
    (hwf : m.WF) (h : sliceAlloc A m elemSize len = .ok (some p) len m') :
    m.cells p.prov.id = none := by
  have halloc := sliceAlloc_ok_some_alloc_local h
  exact (hA m (len * elemSize) p m' hwf halloc).2.2.2.2.2.1

private theorem sliceAlloc_ok_elemSize_pos {A : AllocOp} {m m' : Mem}
    {elemSize len : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize len = .ok (some p) len m') :
    0 < elemSize := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      have hne : elemSize ≠ 0 := fun h0 => hov (Or.inl h0)
      exact Nat.pos_of_ne_zero hne

/-! ## Local `rememberKey` invariant composition -/

/-- The cache allocation pointer exposed by `sliceAlloc A m elemSize 1`. -/
def keyCacheAllocPtr (A : AllocOp) (m : Mem) (elemSize : Nat) : Option Ptr :=
  match sliceAlloc A m elemSize 1 with
  | .ok (some p) 1 _ => some p
  | _ => none

theorem keyCacheAllocPtr_eq_of_sliceAlloc {A : AllocOp} {m m' : Mem}
    {elemSize : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize 1 = .ok (some p) 1 m') :
    keyCacheAllocPtr A m elemSize = some p := by
  unfold keyCacheAllocPtr
  rw [h]
  rfl

/-- `rememberKey` with the receiver's cache pointer kept in step with the
lazily allocated local key-cache cell. -/
def parserRememberKeyInv (A : AllocOp) (s : ParserState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) : ParserState :=
  let out := FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
    bytes len obj
  let cachePtr :=
    match s.snk.base.keyCache, out.1.keyCache with
    | none, some _ => keyCacheAllocPtr A s.mem s.snk.cacheElemSize
    | _, _ => s.snk.cachePtr
  { doc := s.doc,
    n := s.n,
    i := s.i,
    snk := { base := out.1,
             stackPtr := s.snk.stackPtr,
             cachePtr := cachePtr,
             cacheElemSize := s.snk.cacheElemSize },
    mem := out.2,
    sawHigh := s.sawHigh,
    refusal := s.refusal,
    cacheOn := s.cacheOn,
    keyCache := s.keyCache }

private theorem parserRememberKeyInv_eq_self_of_out {A : AllocOp}
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hout : FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
      bytes len obj = (s.snk.base, s.mem)) :
    parserRememberKeyInv A s bytes len obj = s := by
  simp only [parserRememberKeyInv, hout]
  cases hkc : s.snk.base.keyCache <;> simp [hkc]

/-- Structural agreement of the corrected `rememberKey` with the original
prerequisite function on the builder base and memory. -/
theorem parserRememberKeyInv_base_mem (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (parserRememberKeyInv A s bytes len obj).snk.base =
      (parserRememberKey A s bytes len obj).snk.base ∧
    (parserRememberKeyInv A s bytes len obj).mem =
      (parserRememberKey A s bytes len obj).mem := by
  simp [parserRememberKeyInv, parserRememberKey]

/-- Frame lemmas for the corrected `rememberKey`. -/
theorem parserRememberKeyInv_frame (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (parserRememberKeyInv A s bytes len obj).doc = s.doc ∧
    (parserRememberKeyInv A s bytes len obj).n = s.n ∧
    (parserRememberKeyInv A s bytes len obj).i = s.i ∧
    (parserRememberKeyInv A s bytes len obj).sawHigh = s.sawHigh ∧
    (parserRememberKeyInv A s bytes len obj).refusal = s.refusal ∧
    (parserRememberKeyInv A s bytes len obj).cacheOn = s.cacheOn ∧
    (parserRememberKeyInv A s bytes len obj).keyCache = s.keyCache ∧
    (parserRememberKeyInv A s bytes len obj).snk.stackPtr = s.snk.stackPtr ∧
    (parserRememberKeyInv A s bytes len obj).snk.cacheElemSize =
      s.snk.cacheElemSize := by
  simp [parserRememberKeyInv]

private theorem FusedDomInv_remember_insert {S : Singletons} {m m' : Mem}
    {dom dom' : FusedDomState} {b' : FusedBuilderState}
    {kc1 : KeyCacheState} {obj : ObjId}
    (hdom : FusedDomInv S m dom)
    (hm'wf : m'.WF)
    (hbase : dom'.base = b')
    (hb' : b' = fusedRememberInsertState dom.base kc1 obj)
    (hstackPtr : dom'.stackPtr = dom.stackPtr)
    (hcacheElem : dom'.cacheElemSize = dom.cacheElemSize)
    (hvalid : FusedBuilderValid S m' b')
    (hheapStack : dom'.base.onHeap = true →
      0 < dom'.base.stackCap ∧ ∃ p : Ptr, dom'.stackPtr = some p ∧
        FusedDomStackCell dom' p m')
    (hlive : dom.base.refs.inv.heap.live obj = true)
    (htrackedDelta : ∀ o, dom'.trackedOccurs o =
      dom.trackedOccurs o + (if o = obj then 1 else 0))
    (hcell : ∃ cp, dom'.cachePtr = some cp ∧ FusedDomCacheCell dom' cp m')
    (hstackCache : ∀ sp cp, dom'.stackPtr = some sp →
      dom'.cachePtr = some cp → sp.prov.id ≠ cp.prov.id)
    (hcacheScratch : ∀ cp q, dom'.cachePtr = some cp →
      dom'.base.scratch.ptr = some q → cp.prov.id ≠ q.prov.id) :
    FusedDomInv S m' dom' := by
  have hbase' : dom'.base = fusedRememberInsertState dom.base kc1 obj :=
    hbase.trans hb'
  have hkey : dom'.base.keyCache = some kc1 := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  have hframes : dom'.base.frames = dom.base.frames := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  have honheap : dom'.base.onHeap = dom.base.onHeap := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  have hstackCapEq : dom'.base.stackCap = dom.base.stackCap := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  have hscratchEq : dom'.base.scratch = dom.base.scratch := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  have hrefsCacheEq : dom'.base.refs.cache = dom.base.refs.cache := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  have hinvEq : dom'.base.refs.inv = dom.base.refs.inv.retainCachedModel obj := by
    rw [hbase']; simp [fusedRememberInsertState, FusedSetKeyCache]
  refine ⟨hm'wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstackCache, ?_, hcacheScratch⟩
  · rwa [hbase]
  · rw [hframes]
    exact hdom.framesOrdered
  · exact hheapStack
  · intro hfalse
    have hfalseOld : dom.base.onHeap = false := by
      rw [honheap] at hfalse
      exact hfalse
    obtain ⟨hsp, hcap⟩ := hdom.inlineStack hfalseOld
    refine ⟨?_, ?_⟩
    · rw [hstackPtr]
      exact hsp
    · rw [hstackCapEq]
      exact hcap
  · refine ⟨?_, ?_⟩
    · obtain ⟨cp, hcp, _⟩ := hcell
      constructor
      · intro hnone
        rw [hkey] at hnone
        cases hnone
      · intro hcpNone
        rw [hcp] at hcpNone
        cases hcpNone
    · intro kc hsome
      exact hcell
  · rw [hrefsCacheEq]
    exact hdom.refsCacheEmpty
  · intro o
    have hnew := htrackedDelta o
    have hownEq := retainCachedModel_owned_occurs_local
      (s := dom.base.refs.inv) (k := obj) (o := o) hlive
    rw [hnew, hinvEq, hownEq]
    have hb := hdom.trackedBound o
    by_cases h : o = obj
    · simp only [h, if_true] at *
      omega
    · simp only [h, if_false, Nat.add_zero] at *
      exact hb
  · intro sp q hsp hq
    apply hdom.stackScratchDistinct sp q
    · rw [← hstackPtr]
      exact hsp
    · rw [← hscratchEq]
      exact hq

theorem parserRememberKeyInv_preserves_ParserInv {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    ParserInv S (parserRememberKeyInv A s bytes len obj) := by
  let st := s.snk.base
  let m := s.mem
  let elemSize := s.snk.cacheElemSize
  let out := FusedRememberKeyDenotes A m st elemSize bytes len obj
  let cachePtr : Option Ptr :=
    match st.keyCache, out.1.keyCache with
    | none, some _ => keyCacheAllocPtr A m elemSize
    | _, _ => s.snk.cachePtr
  let pstate : ParserState :=
    { doc := s.doc,
      n := s.n,
      i := s.i,
      snk := { base := out.1,
               stackPtr := s.snk.stackPtr,
               cachePtr := cachePtr,
               cacheElemSize := s.snk.cacheElemSize },
      mem := out.2,
      sawHigh := s.sawHigh,
      refusal := s.refusal,
      cacheOn := s.cacheOn,
      keyCache := s.keyCache }
  have hpstate : parserRememberKeyInv A s bytes len obj = pstate := rfl
  change ParserInv S pstate
  have hwf : m.WF := hinv.dom.wf
  have hvalid : FusedBuilderValid S m st := hinv.dom.valid
  have hliveSt : st.refs.inv.heap.live obj = true := hlive
  have hcontract := Fused_rememberKey_contract (S := S) (A := A) hA hwf hvalid
    elemSize bytes len obj
  dsimp only at hcontract
  have hkeyContract := Fused_keyCache_contract (S := S) (A := A) hA hwf hvalid
    elemSize
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · have hout : out = (st, m) := hcontract.1 hgate
    have hcore := parserRememberKeyInv_eq_self_of_out
      (by simpa [out, st, m] using hout)
    have hps : pstate = s := hpstate.symm.trans hcore
    rw [hps]
    exact hinv
  · have henabled : st.cacheEnabled = true := by
      cases h : st.cacheEnabled <;> simp_all
    have hlenMax : len ≤ keyCacheMaxKey := by
      have hnot : ¬ keyCacheMaxKey < len := fun h => hgate (Or.inr h)
      omega
    have hbranch := hcontract.2 henabled hlenMax
    cases hkc : st.keyCache with
    | some kc0 =>
        have hden : FusedKeyCacheDenotes A m st elemSize = some (kc0, st, m) :=
          hkeyContract.1 kc0 hkc
        have hbi := hbranch.2 kc0 st m hden
        by_cases hblocked : kc0.disabled = true ∨ keyCacheMaxLoad ≤ kc0.used
        · have hout : out = (st, m) := hbi.1 hblocked
          have hcore := parserRememberKeyInv_eq_self_of_out
            (by simpa [out, st, m] using hout)
          have hps : pstate = s := hpstate.symm.trans hcore
          rw [hps]
          exact hinv
        · have hdis : kc0.disabled = false := by
            cases h : kc0.disabled with
            | true => exact absurd (Or.inl h) hblocked
            | false => rfl
          have hused : kc0.used < keyCacheMaxLoad := by
            have hnot : ¬ keyCacheMaxLoad ≤ kc0.used :=
              fun h => hblocked (Or.inr h)
            omega
          have hins := hbi.2 hdis hused hliveSt
          obtain ⟨slot, hfind, hslt, hnoneSlot, houtEq, hvalid2, hkey2,
            hinv2, hown2, hkcInv2⟩ := hins
          let kc1 := keyCacheInsert kc0 slot (rememberKeyEntry bytes len obj)
          let st2 := fusedRememberInsertState st kc1 obj
          have houtEq' : out = (st2, m) := by
            simpa [kc1, st2] using houtEq
          have hvalid2' : FusedBuilderValid S m st2 := by
            simpa [kc1, st2] using hvalid2
          have hkey2' : st2.keyCache = some kc1 := by
            simpa [kc1, st2] using hkey2
          have hinv2' : st2.refs.inv = st.refs.inv.retainCachedModel obj := by
            simpa [kc1, st2] using hinv2
          have houtBase : out.1 = st2 := congrArg Prod.fst houtEq'
          have houtMem : out.2 = m := congrArg Prod.snd houtEq'
          have hkeyOut : out.1.keyCache = some kc1 := by
            rw [houtBase]
            exact hkey2'
          have hcp : cachePtr = s.snk.cachePtr := by
            change (match st.keyCache, out.1.keyCache with
              | none, some _ => keyCacheAllocPtr A m elemSize
              | _, _ => s.snk.cachePtr) = s.snk.cachePtr
            rw [hkc, hkeyOut]
          have hbase : pstate.snk.base = st2 := by
            simp [pstate, houtBase]
          have hstackPtr : pstate.snk.stackPtr = s.snk.stackPtr := rfl
          have hcacheElem : pstate.snk.cacheElemSize = s.snk.cacheElemSize := rfl
          have hb' : st2 = fusedRememberInsertState s.snk.base kc1 obj := by
            simp [st2, st]
          have hstackEqS : st2.refs.stack = s.snk.base.refs.stack := by
            simp [st2, st, fusedRememberInsertState, FusedSetKeyCache]
          have hrootEqS : st2.refs.root = s.snk.base.refs.root := by
            simp [st2, st, fusedRememberInsertState, FusedSetKeyCache]
          have htrackedDelta : ∀ o, pstate.snk.trackedOccurs o =
              s.snk.trackedOccurs o + (if o = obj then 1 else 0) := by
            intro o
            have hnew0 := trackedOccurs_eq_base pstate.snk st2 o hbase
            have hnew : pstate.snk.trackedOccurs o =
                s.snk.base.refs.stackIds.occurs o +
                  rootOccurs s.snk.base.refs.root o + kc1.ids.occurs o := by
              rw [hnew0]
              simp [FusedRefs.stackIds, rootOccurs, hstackEqS, hrootEqS, hkey2']
            have hold0 := trackedOccurs_eq_parts s.snk o
            have hkcSt : s.snk.base.keyCache = some kc0 := by
              simpa [st] using hkc
            have hold : s.snk.trackedOccurs o =
                s.snk.base.refs.stackIds.occurs o +
                  rootOccurs s.snk.base.refs.root o + kc0.ids.occurs o := by
              rw [hold0]
              simp [hkcSt]
            have hslotsLen : kc0.slots.length = Zjson.MemoryBridge.keyCacheSlots :=
              (FusedBuilderValid_keyCache_inv hinv.dom.valid hkcSt).1
            have hslotLen : slot < kc0.slots.length := by
              rw [hslotsLen]
              exact hslt
            have hinc := keyCacheInsert_ids_occurs (kc := kc0) (slot := slot)
              (entry := rememberKeyEntry bytes len obj) (o := o) hslotLen hnoneSlot
            have hinc' : kc1.ids.occurs o =
                kc0.ids.occurs o + (if obj = o then 1 else 0) := by
              have hraw : (keyCacheInsert kc0 slot (rememberKeyEntry bytes len obj)).ids.occurs o =
                  kc0.ids.occurs o +
                    (if (rememberKeyEntry bytes len obj).obj = o then 1 else 0) := hinc
              dsimp only [kc1, rememberKeyEntry] at hraw ⊢
              exact hraw
            rw [hnew, hold, hinc', if_obj_eq_comm obj o]
            omega
          have hcellData := hinv.dom.cachePtrInv.2 kc0
            (by simpa [st] using hkc)
          obtain ⟨cp, hcpOldSome, hcellOld⟩ := hcellData
          have hcellNew : ∃ cp, pstate.snk.cachePtr = some cp ∧
              FusedDomCacheCell pstate.snk cp m := by
            refine ⟨cp, ?_, ?_⟩
            · simp [pstate, hcp, hcpOldSome]
            · simpa [FusedDomCacheCell, pstate] using hcellOld
          have hheapStackNew : pstate.snk.base.onHeap = true →
              0 < pstate.snk.base.stackCap ∧ ∃ p : Ptr,
                pstate.snk.stackPtr = some p ∧ FusedDomStackCell pstate.snk p m := by
            intro hon
            have honOld : s.snk.base.onHeap = true := by
              have h1 : st2.onHeap = true := by simpa [hbase] using hon
              simpa [st2, st, fusedRememberInsertState, FusedSetKeyCache] using h1
            obtain ⟨hpos, p, hsp, hcellStack⟩ := hinv.dom.heapStack honOld
            refine ⟨?_, p, ?_, ?_⟩
            · have hcapEq : pstate.snk.base.stackCap = s.snk.base.stackCap := by
                simp [pstate, houtBase, st2, st, fusedRememberInsertState,
                  FusedSetKeyCache]
              rw [hcapEq]
              exact hpos
            · simpa [pstate] using hsp
            · have hcapEq : pstate.snk.base.stackCap = s.snk.base.stackCap := by
                simp [pstate, houtBase, st2, st, fusedRememberInsertState,
                  FusedSetKeyCache]
              have hlenEq : pstate.snk.base.refs.stack.length =
                  s.snk.base.refs.stack.length := by
                simp [pstate, houtBase, st2, st, fusedRememberInsertState,
                  FusedSetKeyCache]
              unfold FusedDomStackCell at hcellStack ⊢
              rw [hcapEq, hlenEq]
              exact hcellStack
          have hstackCacheNew : ∀ sp cp, pstate.snk.stackPtr = some sp →
              pstate.snk.cachePtr = some cp → sp.prov.id ≠ cp.prov.id := by
            intro sp cp hsp hcp'
            apply hinv.dom.stackCacheDistinct sp cp
            · simpa [pstate] using hsp
            · simpa [pstate, hcp] using hcp'
          have hcacheScratchNew : ∀ cp q, pstate.snk.cachePtr = some cp →
              pstate.snk.base.scratch.ptr = some q → cp.prov.id ≠ q.prov.id := by
            intro cp q hcp' hq
            apply hinv.dom.cacheScratchDistinct cp q
            · simpa [pstate, hcp] using hcp'
            · have hscratch : pstate.snk.base.scratch = s.snk.base.scratch := by
                simp [pstate, houtBase, st2, st, fusedRememberInsertState,
                  FusedSetKeyCache]
              rw [hscratch] at hq
              exact hq
          have hdomNew : FusedDomInv S m pstate.snk :=
            FusedDomInv_remember_insert (S := S) (m := m) (m' := m)
              (dom := s.snk) (dom' := pstate.snk) (b' := st2)
              (kc1 := kc1) (obj := obj)
              hinv.dom hwf hbase hb' hstackPtr hcacheElem hvalid2'
              hheapStackNew hlive htrackedDelta hcellNew hstackCacheNew
              hcacheScratchNew
          have hpinv : pstate.snk.base.refs.inv =
              st.refs.inv.retainCachedModel obj := by
            simp [pstate, houtBase, hinv2']
          have hkeyValidNew := keyCacheValid_retainCached (S := S)
            (by simpa [st] using hinv.keyCacheValid) hlive
          refine ⟨hinv.docShape, hinv.cursorBound, hinv.refusalWellFormed,
            ?_, ?_, ?_⟩
          · have hmemEq : pstate.mem = m := by simp [pstate, houtMem]
            rw [hmemEq]
            exact hdomNew
          · rw [show pstate.keyCache = s.keyCache from rfl]
            rw [hpinv]
            simpa [st] using hkeyValidNew
          · intro o
            have htr := htrackedDelta o
            have hown := retainCachedModel_owned_occurs_local
              (s := st.refs.inv) (k := obj) (o := o)
              (by simpa [st] using hlive)
            rw [htr]
            rw [show pstate.keyCache = s.keyCache from rfl]
            rw [show pstate.snk.base.refs.inv =
                st.refs.inv.retainCachedModel obj from hpinv]
            rw [hown]
            have hc : s.snk.trackedOccurs o + s.keyCache.ids.occurs o ≤
                st.refs.inv.owned.occurs o := by
              simpa [st] using hinv.combinedOwned o
            by_cases h : o = obj
            · simp only [h, if_true] at *
              omega
            · simp only [h, if_false, Nat.add_zero]
              exact hc
    | none =>
        have hdm := hkeyContract.2 hkc
        cases hs : sliceAlloc A m elemSize 1 with
        | ok ptr n m1 =>
            cases ptr with
            | none =>
                simp only [hs] at hdm
                have hout : out = (st, m) := hbranch.1 hdm
                have hcore := parserRememberKeyInv_eq_self_of_out
                  (by simpa [out, st, m] using hout)
                have hps : pstate = s := hpstate.symm.trans hcore
                rw [hps]
                exact hinv
            | some p =>
                simp only [hs] at hdm
                obtain ⟨hn1, hdenSome, hm1wf, hvalid1, hother,
                  hcellAlloc⟩ := hdm
                subst n
                have hbi := hbranch.2 emptyKeyCacheState
                  (FusedSetKeyCache st emptyKeyCacheState) m1 hdenSome
                by_cases hblocked : emptyKeyCacheState.disabled = true ∨
                    keyCacheMaxLoad ≤ emptyKeyCacheState.used
                · simp [emptyKeyCacheState, keyCacheMaxLoad] at hblocked
                · have hdis : emptyKeyCacheState.disabled = false := by
                    simp [emptyKeyCacheState]
                  have hused : emptyKeyCacheState.used < keyCacheMaxLoad := by
                    simp [emptyKeyCacheState, keyCacheMaxLoad]
                  have hlive1 : (FusedSetKeyCache st emptyKeyCacheState).refs.inv.heap.live
                      obj = true := by
                    simpa [FusedSetKeyCache] using hlive
                  have hins := hbi.2 hdis hused hlive1
                  obtain ⟨slot, hfind, hslt, hnoneSlot, houtEq, hvalid2,
                    hkey2, hinv2, hown2, hkcInv2⟩ := hins
                  let entry := rememberKeyEntry bytes len obj
                  let kc1 := keyCacheInsert emptyKeyCacheState slot entry
                  let st1 := FusedSetKeyCache st emptyKeyCacheState
                  let st2 := fusedRememberInsertState st1 kc1 obj
                  have houtEq' : out = (st2, m1) := by
                    simpa [kc1, st1, st2, entry] using houtEq
                  have hvalid2' : FusedBuilderValid S m1 st2 := by
                    simpa [kc1, st1, st2, entry] using hvalid2
                  have hkey2' : st2.keyCache = some kc1 := by
                    simpa [kc1, st1, st2, entry] using hkey2
                  have hinv2' : st2.refs.inv =
                      st1.refs.inv.retainCachedModel obj := by
                    simpa [kc1, st1, st2, entry] using hinv2
                  have hinv2'' : st2.refs.inv =
                      st.refs.inv.retainCachedModel obj := by
                    simpa [st1, FusedSetKeyCache] using hinv2'
                  have houtBase : out.1 = st2 := congrArg Prod.fst houtEq'
                  have houtMem : out.2 = m1 := congrArg Prod.snd houtEq'
                  have hkeyOut : out.1.keyCache = some kc1 := by
                    rw [houtBase]
                    exact hkey2'
                  have hkalloc : keyCacheAllocPtr A m elemSize = some p := by
                    apply keyCacheAllocPtr_eq_of_sliceAlloc (m' := m1)
                    exact hs
                  have hcpNew : cachePtr = some p := by
                    change (match st.keyCache, out.1.keyCache with
                      | none, some _ => keyCacheAllocPtr A m elemSize
                      | _, _ => s.snk.cachePtr) = some p
                    rw [hkc, hkeyOut]
                    exact hkalloc
                  have hposElem : 0 < elemSize :=
                    sliceAlloc_ok_elemSize_pos (A := A) (m := m) (m' := m1)
                      (elemSize := elemSize) (len := 1) (p := p) hs
                  have hfresh : m.cells p.prov.id = none :=
                    sliceAlloc_ok_fresh (A := A) hA (m := m) (m' := m1)
                      (elemSize := elemSize) (len := 1) (p := p) hwf hs
                  have hspecAll := sliceAlloc_ok_spec (A := A) hA
                    (m := m) (m' := m1) (elemSize := elemSize) (len := 1)
                    (ptr := some p) hwf hs
                  obtain ⟨hm1wf', -, hspecp⟩ := hspecAll
                  obtain ⟨hoff, hwid, hcon, hbor, hcellSlice,
                    hotherSpec⟩ := hspecp p rfl
                  have hbase : pstate.snk.base = st2 := by
                    simp [pstate, houtBase]
                  have hstackPtr : pstate.snk.stackPtr = s.snk.stackPtr := rfl
                  have hcacheElem : pstate.snk.cacheElemSize =
                      s.snk.cacheElemSize := rfl
                  have hb' : st2 = fusedRememberInsertState s.snk.base kc1 obj := by
                    simp [st2, st1, st, fusedRememberInsertState, FusedSetKeyCache]
                  have hcellDomP : FusedDomCacheCell pstate.snk p m1 := by
                    unfold FusedDomCacheCell
                    refine ⟨hoff, hwid, hcon, hbor, ?_, ?_⟩
                    · simpa [pstate, elemSize] using hposElem
                    · obtain ⟨c, hc, hgen, hown, hext, hrefs, hbors⟩ :=
                        hcellSlice
                      exact ⟨c, hc, hgen, hown,
                        by simpa [pstate, elemSize] using hext, hrefs, hbors⟩
                  have hcellNew : ∃ cp, pstate.snk.cachePtr = some cp ∧
                      FusedDomCacheCell pstate.snk cp m1 := by
                    refine ⟨p, ?_, hcellDomP⟩
                    simp [pstate, hcpNew]
                  have hstackEqS : st2.refs.stack = s.snk.base.refs.stack := by
                    simp [st2, st1, st, fusedRememberInsertState, FusedSetKeyCache]
                  have hrootEqS : st2.refs.root = s.snk.base.refs.root := by
                    simp [st2, st1, st, fusedRememberInsertState, FusedSetKeyCache]
                  have htrackedDelta : ∀ o, pstate.snk.trackedOccurs o =
                      s.snk.trackedOccurs o + (if o = obj then 1 else 0) := by
                    intro o
                    have hnew0 := trackedOccurs_eq_base pstate.snk st2 o hbase
                    have hnew : pstate.snk.trackedOccurs o =
                        s.snk.base.refs.stackIds.occurs o +
                          rootOccurs s.snk.base.refs.root o +
                            kc1.ids.occurs o := by
                      rw [hnew0]
                      simp [FusedRefs.stackIds, rootOccurs, hstackEqS, hrootEqS,
                        hkey2']
                    have hold0 := trackedOccurs_eq_parts s.snk o
                    have hkcNone' : s.snk.base.keyCache = none := by
                      simpa [st] using hkc
                    have hold : s.snk.trackedOccurs o =
                        s.snk.base.refs.stackIds.occurs o +
                          rootOccurs s.snk.base.refs.root o := by
                      rw [hold0]
                      simp [hkcNone']
                    have hslotLen : slot < emptyKeyCacheState.slots.length := by
                      rw [emptyKeyCacheState_slots_length]
                      exact hslt
                    have hinc := keyCacheInsert_ids_occurs
                      (kc := emptyKeyCacheState) (slot := slot)
                      (entry := entry) (o := o) hslotLen hnoneSlot
                    have hinc' : kc1.ids.occurs o =
                        (if obj = o then 1 else 0) := by
                      dsimp only [kc1]
                      have h := hinc
                      have hnil : ([] : List ObjId).occurs o = 0 := rfl
                      rw [emptyKeyCacheState_ids_local, hnil,
                        Nat.zero_add] at h
                      simpa [entry, rememberKeyEntry] using h
                    rw [hnew, hold, hinc', if_obj_eq_comm obj o]
                  have hheapStackNew : pstate.snk.base.onHeap = true →
                      0 < pstate.snk.base.stackCap ∧ ∃ q : Ptr,
                        pstate.snk.stackPtr = some q ∧
                          FusedDomStackCell pstate.snk q m1 := by
                    intro hon
                    have honOld : s.snk.base.onHeap = true := by
                      have h1 : st2.onHeap = true := by
                        simpa [hbase] using hon
                      simpa [hb', fusedRememberInsertState,
                        FusedSetKeyCache] using h1
                    obtain ⟨hpos, q, hsq, hcellStack⟩ :=
                      hinv.dom.heapStack honOld
                    refine ⟨?_, q, ?_, ?_⟩
                    · have hcapEq : pstate.snk.base.stackCap =
                          s.snk.base.stackCap := by
                        simp [pstate, houtBase, hb', fusedRememberInsertState,
                          FusedSetKeyCache]
                      rw [hcapEq]
                      exact hpos
                    · simpa [pstate] using hsq
                    · have hcapEq : pstate.snk.base.stackCap =
                          s.snk.base.stackCap := by
                        simp [pstate, houtBase, hb', fusedRememberInsertState,
                          FusedSetKeyCache]
                      have hlenEq : pstate.snk.base.refs.stack.length =
                          s.snk.base.refs.stack.length := by
                        simp [pstate, houtBase, hb', fusedRememberInsertState,
                          FusedSetKeyCache]
                      unfold FusedDomStackCell at hcellStack ⊢
                      rcases hcellStack with
                        ⟨hoffS, hwidS, hconS, hborS, c, hcS, hgenS, hownS,
                          hextS, hrefsS, hborsS, hreadS⟩
                      have hne : q.prov.id ≠ p.prov.id := by
                        intro hEq
                        have hsome : m.cells p.prov.id = some c := by
                          simpa [hEq] using hcS
                        rw [hfresh] at hsome
                        cases hsome
                      have hcellsEq : m1.cells q.prov.id = m.cells q.prov.id :=
                        hother q.prov.id hne
                      refine ⟨hoffS, hwidS, hconS, hborS, c, ?_, hgenS,
                        hownS, ?_, hrefsS, hborsS, ?_⟩
                      · rw [hcellsEq]
                        exact hcS
                      · rw [hcapEq]
                        exact hextS
                      · intro j hj
                        rw [hlenEq] at hj
                        exact Ptr.Readable.of_cells_eq hcellsEq (hreadS j hj)
                  have hstackCacheNew : ∀ sp cp,
                      pstate.snk.stackPtr = some sp →
                      pstate.snk.cachePtr = some cp → sp.prov.id ≠ cp.prov.id := by
                    intro sp cp hsp hcp'
                    have hspOld : s.snk.stackPtr = some sp := by
                      simpa [pstate] using hsp
                    have hcpEq : cp = p := by
                      have h1 : pstate.snk.cachePtr = some p := by
                        simp [pstate, hcpNew]
                      rw [hcp'] at h1
                      exact Option.some.inj h1
                    subst cp
                    have hon : s.snk.base.onHeap = true := by
                      cases h : s.snk.base.onHeap with
                      | true => rfl
                      | false =>
                          have hnone := (hinv.dom.inlineStack h).1
                          rw [hnone] at hspOld
                          cases hspOld
                    obtain ⟨_, q0, hsq0, hcell0⟩ := hinv.dom.heapStack hon
                    have hqEq : q0 = sp := by
                      rw [hspOld] at hsq0
                      exact (Option.some.inj hsq0).symm
                    rw [← hqEq]
                    unfold FusedDomStackCell at hcell0
                    rcases hcell0 with ⟨_, _, _, _, c, hc0, _⟩
                    intro hEq
                    have hsome : m.cells p.prov.id = some c := by
                      simpa [hEq] using hc0
                    rw [hfresh] at hsome
                    cases hsome
                  have hcacheScratchNew : ∀ cp q,
                      pstate.snk.cachePtr = some cp →
                      pstate.snk.base.scratch.ptr = some q →
                        cp.prov.id ≠ q.prov.id := by
                    intro cp q hcp' hq
                    have hcpEq : cp = p := by
                      have h1 : pstate.snk.cachePtr = some p := by
                        simp [pstate, hcpNew]
                      rw [hcp'] at h1
                      exact Option.some.inj h1
                    subst cp
                    have hscratch : pstate.snk.base.scratch =
                        s.snk.base.scratch := by
                      simp [pstate, houtBase, hb', fusedRememberInsertState,
                        FusedSetKeyCache]
                    have hqOld : s.snk.base.scratch.ptr = some q := by
                      rw [hscratch] at hq
                      exact hq
                    have hscratchWF : s.snk.base.scratch.WF m := by
                      simpa [m] using hinv.dom.valid.2.2.2.2.2.1
                    obtain ⟨_, _, _, _, _, _, c, hc, _⟩ :=
                      ScratchState.WF_some hscratchWF hqOld
                    intro hEq
                    have hsome : m.cells p.prov.id = some c := by
                      simpa [hEq] using hc
                    rw [hfresh] at hsome
                    cases hsome
                  have hdomNew : FusedDomInv S m1 pstate.snk :=
                    FusedDomInv_remember_insert (S := S) (m := m) (m' := m1)
                      (dom := s.snk) (dom' := pstate.snk) (b' := st2)
                      (kc1 := kc1) (obj := obj)
                      hinv.dom hm1wf hbase hb' hstackPtr hcacheElem hvalid2'
                      hheapStackNew hlive htrackedDelta hcellNew
                      hstackCacheNew hcacheScratchNew
                  have hpinv : pstate.snk.base.refs.inv =
                      st.refs.inv.retainCachedModel obj := by
                    simp [pstate, houtBase, hinv2'']
                  have hkeyValidNew := keyCacheValid_retainCached (S := S)
                    (by simpa [st] using hinv.keyCacheValid) hlive
                  refine ⟨hinv.docShape, hinv.cursorBound,
                    hinv.refusalWellFormed, ?_, ?_, ?_⟩
                  · have hmemEq : pstate.mem = m1 := by
                      simp [pstate, houtMem]
                    rw [hmemEq]
                    exact hdomNew
                  · rw [show pstate.keyCache = s.keyCache from rfl]
                    rw [hpinv]
                    simpa [st] using hkeyValidNew
                  · intro o
                    have htr := htrackedDelta o
                    have hown := retainCachedModel_owned_occurs_local
                      (s := st.refs.inv) (k := obj) (o := o)
                      (by simpa [st] using hlive)
                    rw [htr]
                    rw [show pstate.keyCache = s.keyCache from rfl]
                    rw [show pstate.snk.base.refs.inv =
                        st.refs.inv.retainCachedModel obj from hpinv]
                    rw [hown]
                    have hc : s.snk.trackedOccurs o + s.keyCache.ids.occurs o ≤
                        st.refs.inv.owned.occurs o := by
                      simpa [st] using hinv.combinedOwned o
                    by_cases h : o = obj
                    · simp only [h, if_true] at *
                      omega
                    · simp only [h, if_false, Nat.add_zero]
                      exact hc
        | fail m1 =>
            simp only [hs] at hdm
            obtain ⟨hm1eq, hdenNone⟩ := hdm
            have hout : out = (st, m) := hbranch.1 hdenNone
            have hcore := parserRememberKeyInv_eq_self_of_out
              (by simpa [out, st, m] using hout)
            have hps : pstate = s := hpstate.symm.trans hcore
            rw [hps]
            exact hinv

/-- The cache-pointer/cell consequence of a successful local cache allocation. -/
theorem parserRememberKeyInv_cachePtr_cell {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    {kc : KeyCacheState}
    (hkc : (parserRememberKeyInv A s bytes len obj).snk.base.keyCache = some kc) :
    ∃ p : Ptr, (parserRememberKeyInv A s bytes len obj).snk.cachePtr = some p ∧
      FusedDomCacheCell (parserRememberKeyInv A s bytes len obj).snk p
        (parserRememberKeyInv A s bytes len obj).mem := by
  have hinv' := parserRememberKeyInv_preserves_ParserInv hA hinv bytes len obj hlive
  exact hinv'.dom.cachePtrInv.2 kc hkc

theorem parserRememberKeyInv_base (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (parserRememberKeyInv A s bytes len obj).snk.base =
      (parserRememberKey A s bytes len obj).snk.base :=
  (parserRememberKeyInv_base_mem A s bytes len obj).1

theorem parserRememberKeyInv_mem (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (parserRememberKeyInv A s bytes len obj).mem =
      (parserRememberKey A s bytes len obj).mem :=
  (parserRememberKeyInv_base_mem A s bytes len obj).2

/-- Combined contract for the corrected `rememberKey`: invariant preservation,
base/memory agreement, field framing, and the cache pointer/cell consequence. -/
theorem parserRememberKeyInv_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    let out := parserRememberKeyInv A s bytes len obj
    ParserInv S out ∧
      out.snk.base = (parserRememberKey A s bytes len obj).snk.base ∧
      out.mem = (parserRememberKey A s bytes len obj).mem ∧
      out.doc = s.doc ∧ out.n = s.n ∧ out.i = s.i ∧
      out.sawHigh = s.sawHigh ∧ out.refusal = s.refusal ∧
      out.cacheOn = s.cacheOn ∧ out.keyCache = s.keyCache ∧
      (∀ kc : KeyCacheState, out.snk.base.keyCache = some kc →
        ∃ p : Ptr, out.snk.cachePtr = some p ∧
          FusedDomCacheCell out.snk p out.mem) := by
  have hinv' := parserRememberKeyInv_preserves_ParserInv hA hinv bytes len obj hlive
  have hbm := parserRememberKeyInv_base_mem A s bytes len obj
  have hfr := parserRememberKeyInv_frame A s bytes len obj
  refine ⟨hinv', hbm.1, hbm.2, hfr.1, hfr.2.1, hfr.2.2.1,
    hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, ?_, ?_⟩
  · exact hfr.2.2.2.2.2.2.1
  · intro kc hkc
    exact parserRememberKeyInv_cachePtr_cell hA hinv bytes len obj hlive hkc

/-! ## Global key-cache `begin` and `lookup` -/

/-- `keyCacheBegin` applied to the parser state's global cache. -/
def keyCacheBeginInv (s : ParserState) : ParserState :=
  { s with keyCache := keyCacheBegin s.keyCache s.n }

theorem keyCacheBeginInv_contract {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    let out := keyCacheBeginInv s
    ParserInv S out ∧
      out.keyCache.single = s.keyCache.single ∧
      out.keyCache.table = s.keyCache.table ∧
      out.keyCache.ids = s.keyCache.ids ∧
      out.keyCache.tornDown = s.keyCache.tornDown ∧
      out.keyCache.misses = 0 ∧
      (s.keyCache.tornDown = true → out.keyCache.enabled = false) ∧
      (s.keyCache.tornDown = false →
        out.keyCache.enabled = decide (s.n ≤ keyCacheDocLimit)) := by
  dsimp only [keyCacheBeginInv]
  have hb := keyCacheBegin_contract (S := S) hinv.keyCacheValid s.n
  dsimp only at hb
  refine ⟨?_, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩
  refine ⟨hinv.docShape, hinv.cursorBound, hinv.refusalWellFormed, ?_, hb.1, ?_⟩
  · exact hinv.dom
  · intro o
    have hids := hb.2.2.2.1
    rw [hids]
    exact hinv.combinedOwned o

theorem keyCacheBeginInv_preserves_ParserInv {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) : ParserInv S (keyCacheBeginInv s) :=
  (keyCacheBeginInv_contract hinv).1

/-- `keyCacheLookup` applied to the parser state's global cache, returning the
looked-up object and the updated parser state. -/
def keyCacheLookupInv (s : ParserState) (bytes : List UInt8) (len : Nat) :
    Option ObjId × ParserState :=
  let out := keyCacheLookup s.keyCache bytes len
  (out.1, { s with keyCache := out.2 })

theorem keyCacheLookupInv_contract {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (bytes : List UInt8) (len : Nat)
    (hlen : len ≤ bytes.length) :
    let out := keyCacheLookupInv s bytes len
    ParserInv S out.2 ∧
      out.2.keyCache.single = s.keyCache.single ∧
      out.2.keyCache.table = s.keyCache.table ∧
      out.2.keyCache.ids = s.keyCache.ids ∧
      out.2.keyCache.tornDown = s.keyCache.tornDown ∧
      (s.keyCache.enabled = false ∨ keyCacheMaxLen < len →
        out.1 = none ∧ out.2.keyCache = s.keyCache) ∧
      (s.keyCache.enabled = true → len ≤ keyCacheMaxLen →
        (∀ obj, out.1 = some obj →
          obj ∈ s.keyCache.ids ∧ out.2.keyCache.misses = 0 ∧
            out.2.keyCache.enabled = s.keyCache.enabled) ∧
        (out.1 = none →
          out.2.keyCache = recordKeyCacheMiss s.keyCache ∧
          out.2.keyCache.misses = s.keyCache.misses + 1 ∧
          (keyCacheMissBudget ≤ out.2.keyCache.misses →
            out.2.keyCache.enabled = false))) := by
  dsimp only [keyCacheLookupInv]
  have hl := keyCacheLookup_contract (S := S) hinv.keyCacheValid hlen
  dsimp only at hl
  refine ⟨?_, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1,
    hl.2.2.2.2.2.1, ?_, ?_⟩
  · refine ⟨hinv.docShape, hinv.cursorBound, hinv.refusalWellFormed,
      ?_, hl.1, ?_⟩
    · exact hinv.dom
    · intro o
      have hids := hl.2.2.2.2.1
      rw [hids]
      exact hinv.combinedOwned o
  · intro hg
    have h := hl.2.2.2.2.2.2.1 hg
    rw [h]
    exact ⟨rfl, rfl⟩
  · intro hen hlenMax
    exact hl.2.2.2.2.2.2.2 hen hlenMax

end Zjson.ParserProof.FusedRefinement
