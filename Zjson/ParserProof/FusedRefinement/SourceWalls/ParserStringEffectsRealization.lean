/-
Concrete realization theorem and non-vacuity witnesses for the
`ParserStringEffects` interface.

The concrete `sourceStringEffects` selector over the parser-framed lifted
constructor relations is defined in `ParserStringSource`; this module proves
its `Spec` realization and records concrete constructor and key-cache
witnesses.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringSource
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.ParserProof.FusedRefinement.KeyCacheSource
import Zjson.ParserProof.FusedRefinement.ParserKeyCacheInv
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Realization and non-vacuity witnesses -/

private theorem toList_some_occurs_local (a o : ObjId) :
    (some a : Option ObjId).toList.occurs o = if o = a then 1 else 0 := by
  change ([a] : List ObjId).occurs o = _
  rw [parserDom_occurs_singleton a o]
  by_cases h : a = o
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hh : o = a => h hh.symm)]

private theorem keyCache_diff_arith (O C old d : Nat)
    (hold : old ≤ C) (hCO : C ≤ O) :
    (O + d - old) - (C - old + d) = O - C := by
  omega

private theorem keyCacheTableCandidate_index_lt_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheSlotOfHash (keyCacheHash bytes len) < kc.table.length := by
  rw [htable]
  exact keyCacheSlotOfHash_lt _

private theorem keyCacheSetSingle_ids_occurs_local {kc : GlobalKeyCache}
    {b : Nat} {obj o : ObjId}
    (hlen : kc.single.length = keyCacheSingleLen) (hb : b < keyCacheSingleLen) :
    (keyCacheSetSingle kc b obj).ids.occurs o =
      kc.ids.occurs o - (kc.single.getD b none).toList.occurs o
        + (if o = obj then 1 else 0) := by
  have hbi : b < kc.single.length := by rw [hlen]; exact hb
  have hset := occurs_filterMap_setAt (f := id) (d := (none : Option ObjId))
    (xs := kc.single) (i := b) (v := some obj) (o := o) hbi
  have hset' : ((keyCacheSetAt kc.single b (some obj)).filterMap id).occurs o =
      (kc.single.filterMap id).occurs o -
        (kc.single.getD b none).toList.occurs o +
        ((some obj).toList).occurs o := hset
  have hnew := toList_some_occurs_local obj o
  simp only [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
    GlobalKeyCache.singleIds, keyCacheSetSingle] at hset' ⊢
  rw [parserDom_occurs_append, parserDom_occurs_append, hset', hnew]
  have hle := toList_occurs_filterMap_getD_le (f := id)
    (d := (none : Option ObjId)) (xs := kc.single) (i := b) (o := o) hbi
  have hle' : (kc.single.getD b none).toList.occurs o ≤
      (kc.single.filterMap id).occurs o := by simpa using hle
  omega

private theorem keyCacheStoreTableUpdate_ids_occurs_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj o : ObjId}
    (htable : kc.table.length = keyCacheSlots) :
    (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs o =
      kc.ids.occurs o -
          (keyCacheTableCandidate kc bytes len).obj.toList.occurs o
        + (if o = obj then 1 else 0) := by
  have hidx := keyCacheTableCandidate_index_lt_local
    (kc := kc) (bytes := bytes) (len := len) htable
  let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
  let slot := keyCacheTableSlot kc idx
  let newSlot : KeyCacheSlot :=
    { obj := some obj, len := len, hash := keyCacheHash bytes len,
      bytes := bytes.take len ++ slot.bytes.drop len }
  have hset := occurs_filterMap_setAt (f := KeyCacheSlot.objId)
    (d := emptyKeyCacheSlot) (xs := kc.table) (i := idx)
    (v := newSlot) (o := o) hidx
  have hnew : ((KeyCacheSlot.objId newSlot).toList).occurs o =
      if o = obj then 1 else 0 := by
    simpa [KeyCacheSlot.objId, newSlot] using toList_some_occurs_local obj o
  have hold : ((KeyCacheSlot.objId
      (kc.table.getD idx emptyKeyCacheSlot)).toList).occurs o =
      (keyCacheTableCandidate kc bytes len).obj.toList.occurs o := rfl
  have hgoal : (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs o =
      ((keyCacheSetAt kc.table idx newSlot).filterMap KeyCacheSlot.objId ++
        kc.single.filterMap id).occurs o := rfl
  have hright : kc.ids.occurs o =
      (kc.table.filterMap KeyCacheSlot.objId ++
        kc.single.filterMap id).occurs o := rfl
  rw [hgoal, hright, parserDom_occurs_append, parserDom_occurs_append,
    hset, hnew, hold]
  have hle := toList_occurs_filterMap_getD_le (f := KeyCacheSlot.objId)
    (d := emptyKeyCacheSlot) (xs := kc.table) (i := idx) (o := o) hidx
  have hle' : ((KeyCacheSlot.objId
      (kc.table.getD idx emptyKeyCacheSlot)).toList).occurs o ≤
      (kc.table.filterMap KeyCacheSlot.objId).occurs o := hle
  omega

private theorem keyCacheStoreOld_occurs_le_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {x : ObjId}
    (hsingleLen : kc.single.length = keyCacheSingleLen)
    (htableLen : kc.table.length = keyCacheSlots) :
    (keyCacheStoreOld kc bytes len).toList.occurs x ≤ kc.ids.occurs x := by
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hget : keyCacheStoreOld kc (b :: rest) 1 =
        kc.single.getD b.toNat none := by
      unfold keyCacheStoreOld
      simp [hb]
    rw [hget]
    have hbi : b.toNat < kc.single.length := by
      rw [hsingleLen]
      simpa [keyCacheSingleLen] using hb
    have hle := toList_occurs_filterMap_getD_le (f := id)
      (d := (none : Option ObjId)) (xs := kc.single)
      (i := b.toNat) (o := x) hbi
    have hle' : (kc.single.getD b.toNat none).toList.occurs x ≤
        (kc.single.filterMap id).occurs x := by simpa using hle
    have hids : kc.ids.occurs x =
        (kc.table.filterMap KeyCacheSlot.objId).occurs x +
          (kc.single.filterMap id).occurs x := by
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
      exact parserDom_occurs_append _ _ _
    rw [hids]
    omega
  · have hget : keyCacheStoreOld kc bytes len =
        (keyCacheTableCandidate kc bytes len).obj := by
      unfold keyCacheStoreOld
      cases len with
      | zero => rfl
      | succ n =>
          cases n with
          | zero =>
              cases bytes with
              | nil => rfl
              | cons b rest =>
                  have hb : ¬ b.toNat < 128 := by
                    intro hb
                    exact hsingle ⟨rfl, b, rest, rfl, hb⟩
                  simp [hb]
          | succ m => rfl
    rw [hget]
    have hidx := keyCacheTableCandidate_index_lt_local
      (kc := kc) (bytes := bytes) (len := len) htableLen
    let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
    have hle := toList_occurs_filterMap_getD_le
      (f := KeyCacheSlot.objId) (d := emptyKeyCacheSlot)
      (xs := kc.table) (i := idx) (o := x) hidx
    have hle' : ((keyCacheTableCandidate kc bytes len).obj.toList).occurs x ≤
        (kc.table.filterMap KeyCacheSlot.objId).occurs x := by
      have hle2 := hle
      simp [keyCacheTableCandidate, keyCacheTableSlot, KeyCacheSlot.objId,
        idx] at hle2
      exact hle2
    have hids : kc.ids.occurs x =
        (kc.table.filterMap KeyCacheSlot.objId).occurs x +
          (kc.single.filterMap id).occurs x := by
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
      exact parserDom_occurs_append _ _ _
    rw [hids]
    omega

private theorem single_getD_some_mem_filterMap_local (xs : List (Option ObjId)) :
    ∀ (b : Nat) (obj : ObjId), xs.getD b none = some obj →
      obj ∈ xs.filterMap id := by
  induction xs with
  | nil =>
      intro b obj h
      simp [List.getD] at h
  | cons x rest ih =>
      intro b obj h
      cases b with
      | zero =>
          simp [List.getD] at h
          have hx : x = some obj := h
          rw [hx]
          simp [List.filterMap]
      | succ n =>
          have h' : rest.getD n none = some obj := by
            simpa [List.getD] using h
          have hmem := ih n obj h'
          cases x with
          | none =>
              have hf : List.filterMap id (none :: rest) = rest.filterMap id := rfl
              rw [hf]
              exact hmem
          | some y =>
              have hf : List.filterMap id (some y :: rest) =
                  y :: rest.filterMap id := rfl
              rw [hf]
              exact List.mem_cons_of_mem y hmem

private theorem single_getD_some_mem_ids_local {kc : GlobalKeyCache} {b : Nat}
    {obj : ObjId} (h : kc.single.getD b none = some obj) :
    obj ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
  exact List.mem_append.mpr
    (Or.inr (single_getD_some_mem_filterMap_local kc.single b obj h))

private theorem keyCacheTableCandidate_mem_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheTableCandidate kc bytes len ∈ kc.table := by
  unfold keyCacheTableCandidate keyCacheTableSlot
  apply list_getD_mem
  rw [htable]
  exact keyCacheSlotOfHash_lt _

private theorem tableCandidate_obj_some_mem_ids_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (htable : kc.table.length = keyCacheSlots)
    (h : (keyCacheTableCandidate kc bytes len).obj = some obj) :
    obj ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
  apply List.mem_append.mpr
  apply Or.inl
  rw [List.mem_filterMap]
  refine ⟨keyCacheTableCandidate kc bytes len,
    keyCacheTableCandidate_mem_local htable, ?_⟩
  simp [KeyCacheSlot.objId, h]

private theorem keyCacheStoreOld_mem_ids_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {o : ObjId}
    (htable : kc.table.length = keyCacheSlots)
    (h : keyCacheStoreOld kc bytes len = some o) :
    o ∈ kc.ids := by
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hget : keyCacheStoreOld kc (b :: rest) 1 =
        kc.single.getD b.toNat none := by
      unfold keyCacheStoreOld
      simp [hb]
    rw [hget] at h
    exact single_getD_some_mem_ids_local h
  · have hget : keyCacheStoreOld kc bytes len =
        (keyCacheTableCandidate kc bytes len).obj := by
      unfold keyCacheStoreOld
      cases len with
      | zero => rfl
      | succ n =>
          cases n with
          | zero =>
              cases bytes with
              | nil => rfl
              | cons b rest =>
                  have hb : ¬ b.toNat < 128 := by
                    intro hb
                    exact hsingle ⟨rfl, b, rest, rfl, hb⟩
                  simp [hb]
          | succ m => rfl
    rw [hget] at h
    exact tableCandidate_obj_some_mem_ids_local htable h

private theorem parserInv_update_inv_kc {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {inv' : Invocation} {kc' : GlobalKeyCache}
    (hms : Invocation.MultiSafe S inv')
    (hkcValid : KeyCacheValid S kc' inv')
    (hcomb : ∀ x, s.snk.trackedOccurs x + kc'.ids.occurs x ≤
      inv'.owned.occurs x) :
    ParserInv S
      { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        keyCache := kc' } := by
  have htracked : ∀ x, s.snk.trackedOccurs x ≤ inv'.owned.occurs x := by
    intro x
    have := hcomb x
    omega
  have hcacheEmpty : s.snk.base.refs.cache = [] := h.dom.refsCacheEmpty
  have hsnkBound : ∀ x,
      s.snk.base.refs.cache.occurs x +
          s.snk.base.refs.stackIds.occurs x +
          rootOccurs s.snk.base.refs.root x ≤ inv'.owned.occurs x := by
    intro x
    have hcomp := parserDom_trackedOccurs_eq_components s.snk x
    have htr := htracked x
    have hc0 : s.snk.base.refs.cache.occurs x = 0 := by
      rw [hcacheEmpty]
      rfl
    rw [hc0, rootOccurs]
    cases hk : s.snk.base.keyCache <;>
      simp [hk] at hcomp
    · omega
    · omega
  have hkeyInv : ∀ kc, s.snk.base.keyCache = some kc →
      KeyCacheState.Inv inv' kc := by
    intro kc hkc
    have hold := h.dom.valid.2.2.2.2.2.2 kc hkc
    rcases hold with ⟨hslots, hused, hle, hocc, _⟩
    refine ⟨hslots, hused, hle, hocc, ?_⟩
    intro x
    have hcomp := parserDom_trackedOccurs_eq_components s.snk x
    simp only [hkc] at hcomp
    have htr := htracked x
    have hleT : kc.ids.occurs x ≤ s.snk.trackedOccurs x := by omega
    exact Nat.le_trans hleT htr
  have hdom' : FusedDomInv S s.mem
      { s.snk with
        base := { s.snk.base with
          refs := { s.snk.base.refs with inv := inv' } } } := by
    rcases h.dom with ⟨hwf, hvalid, hframes, hheap, hinl, hcptr, hrc, htb,
      hscd, hssd, hcsd⟩
    rcases hvalid with ⟨hrefsV, hstackLe, hcapLe, hfrLe, hstarts, hscratch, hkcI⟩
    refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hms, ?_⟩, hstackLe, hcapLe, hfrLe, hstarts, hscratch, ?_⟩
      · exact hsnkBound
      · exact hkeyInv
    · simpa using hframes
    · intro hon; exact hheap hon
    · intro honF; exact hinl honF
    · exact hcptr
    · exact hrc
    · intro o
      exact htracked o
    · exact hscd
    · exact hssd
    · exact hcsd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · simpa using h.cursorBound
  · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
  · simpa using hdom'
  · simpa using hkcValid
  · exact hcomb

private theorem sliceAlloc_output_len_local {A : AllocOp} {m m' : Mem}
    {elemSize len outLen : Nat} {ptr : Option Ptr}
    (h : sliceAlloc A m elemSize len = .ok ptr outLen m') :
    outLen = len := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
    exact hz.symm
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
              injection h with _ hlen _
              exact hlen.symm

private theorem FusedKeyCacheDenotes_frame_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {kc : KeyCacheState}
    {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    st1.refs.stack = st.refs.stack ∧
    st1.refs.root = st.refs.root ∧
    st1.frames = st.frames := by
  cases hkc : st.keyCache with
  | some kc0 =>
      have hden : FusedKeyCacheDenotes A m st elemSize = some (kc0, st, m) := by
        simp [FusedKeyCacheDenotes, hkc]
      rw [hden] at h
      injection h with hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨_, hst, _⟩ := hp
      rw [← hst]
      exact ⟨rfl, rfl, rfl⟩
  | none =>
      simp only [FusedKeyCacheDenotes, hkc] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr len m' =>
          cases ptr with
          | none => simp [hs] at h
          | some p =>
              have hlenEq := sliceAlloc_output_len_local hs
              subst len
              simp only [hs] at h
              have hp := Option.some.inj h
              simp only [Prod.mk.injEq] at hp
              obtain ⟨_, hst, _⟩ := hp
              rw [← hst]
              simp [FusedSetKeyCache]
      | fail m' => simp [hs] at h

private theorem FusedKeyCacheDenotes_refs_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {kc : KeyCacheState}
    {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    st1.refs = st.refs := by
  cases hkc : st.keyCache with
  | some kc0 =>
      have hden : FusedKeyCacheDenotes A m st elemSize = some (kc0, st, m) := by
        simp [FusedKeyCacheDenotes, hkc]
      rw [hden] at h
      injection h with hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨_, hst, _⟩ := hp
      exact congrArg FusedBuilderState.refs hst.symm
  | none =>
      simp only [FusedKeyCacheDenotes, hkc] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr len m' =>
          cases ptr with
          | none => simp [hs] at h
          | some p =>
              have hlenEq := sliceAlloc_output_len_local hs
              subst len
              simp only [hs] at h
              have hp := Option.some.inj h
              simp only [Prod.mk.injEq] at hp
              obtain ⟨_, hst, _⟩ := hp
              simpa [FusedSetKeyCache] using
                congrArg FusedBuilderState.refs hst.symm
      | fail m' => simp [hs] at h

private theorem retainCachedModel_errRefs_local (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).errRefs = s.errRefs := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        unfold Invocation.errRefs
        rfl
      · simp only [himm, if_false]
        unfold Invocation.acquire Invocation.errRefs
        rfl

private theorem retainCachedModel_heapObj_local (s : Invocation) (o : ObjId)
    (x : ObjId) (c : HeapObject)
    (hx : s.heap.lookup x = some c) :
    ∃ c' : HeapObject,
      (s.retainCachedModel o).heap.lookup x = some c' ∧ c'.obj = c.obj := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      simp only [hl]
      exact ⟨c, hx, rfl⟩
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        exact ⟨c, hx, rfl⟩
      · rw [if_neg himm]
        unfold Invocation.acquire
        refine ⟨if x = o then { c with refcnt := c.refcnt + 1 } else c, ?_, ?_⟩
        · exact Heap.lookup_incRef_map_some (h := s.heap) (o := o) (x := x) hx
        · by_cases hxo : x = o <;> simp [hxo]

private theorem retainCachedModel_owned_ne_local (s : Invocation) (o x : ObjId)
    (hx : x ≠ o) :
    (s.retainCachedModel o).owned.occurs x = s.owned.occurs x := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => rfl
  | some e =>
      dsimp only
      have hxo : o ≠ x := fun h => hx h.symm
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        change ((o :: s.owned).occurs x) = s.owned.occurs x
        rw [List.occurs_cons]
        simp [hxo]
      · rw [if_neg himm]
        unfold Invocation.acquire
        change ((o :: s.owned).occurs x) = s.owned.occurs x
        rw [List.occurs_cons]
        simp [hxo]

private theorem retainCachedModel_lookup_ne_local (s : Invocation) (o x : ObjId)
    (c : HeapObject) (hxo : x ≠ o)
    (hx : s.heap.lookup x = some c) :
    (s.retainCachedModel o).heap.lookup x = some c := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      simpa [hl] using hx
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        exact hx
      · rw [if_neg himm]
        unfold Invocation.acquire
        simpa [hxo] using
          Heap.lookup_incRef_map_some (h := s.heap) (o := o) (x := x) hx

private theorem releaseOne_heapObj_local (s : Invocation) (o x : ObjId)
    (c : HeapObject) (hx : s.heap.lookup x = some c) :
    (∃ c' : HeapObject,
       (s.releaseOne o).heap.lookup x = some c' ∧ c'.obj = c.obj) ∨
    ((s.releaseOne o).heap.lookup x = none ∧ x = o) := by
  by_cases hxo : x = o
  · subst x
    unfold Invocation.releaseOne
    unfold Heap.dropEdge
    rw [hx]
    dsimp only
    by_cases himm : c.immortal = true
    · rw [if_pos himm]
      left
      exact ⟨c, hx, rfl⟩
    · rw [if_neg himm]
      by_cases hle : c.refcnt ≤ 1
      · rw [if_pos hle]
        right
        refine ⟨?_, rfl⟩
        rw [Heap.lookup_eraseId_self]
      · rw [if_neg hle]
        left
        refine ⟨{ c with refcnt := c.refcnt - 1 }, ?_, rfl⟩
        unfold Heap.decRef
        rw [Heap.lookup_modify_self, hx]
        rfl
  · left
    refine ⟨c, ?_, rfl⟩
    unfold Invocation.releaseOne
    rw [Heap.lookup_dropEdge_of_ne _ hxo]
    exact hx

private theorem releaseOne_heap_lookup_self_eq_none_local (s : Invocation)
    (o : ObjId) (c : HeapObject)
    (hx : s.heap.lookup o = some c)
    (hnone : (s.releaseOne o).heap.lookup o = none) :
    c.immortal = false ∧ c.refcnt ≤ 1 := by
  unfold Invocation.releaseOne at hnone
  unfold Heap.dropEdge at hnone
  rw [hx] at hnone
  dsimp only at hnone
  by_cases himm : c.immortal = true
  · rw [if_pos himm] at hnone
    rw [hx] at hnone
    cases hnone
  · rw [if_neg himm] at hnone
    by_cases hle : c.refcnt ≤ 1
    · have himmFalse : c.immortal = false := by
        cases hb : c.immortal with
        | false => rfl
        | true => exact absurd hb himm
      exact ⟨himmFalse, hle⟩
    · rw [if_neg hle] at hnone
      exfalso
      unfold Heap.decRef at hnone
      rw [Heap.lookup_modify_self, hx] at hnone
      cases hnone

private theorem FusedKeyCacheDenotes_pending_local {A : AllocOp} {m : Mem}
    {st st1 : FusedBuilderState} {elemSize : Nat} {kc : KeyCacheState}
    {m1 : Mem}
    (hden : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    st1.pending = st.pending := by
  unfold FusedKeyCacheDenotes at hden
  cases hk : st.keyCache with
  | some kc0 =>
      simp only [hk] at hden
      injection hden with hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨_, hst, _⟩ := hp
      rw [← hst]
  | none =>
      simp only [hk] at hden
      cases hs : sliceAlloc A m elemSize 1 with
      | fail m' => simp [hs] at hden
      | ok ptr len m' =>
          cases ptr with
          | none => simp [hs] at hden
          | some p =>
              cases len with
              | zero => simp [hs] at hden
              | succ n =>
                  cases n with
                  | zero =>
                      simp only [hs] at hden
                      injection hden with hp
                      simp only [Prod.mk.injEq] at hp
                      obtain ⟨_, hst, _⟩ := hp
                      rw [← hst]
                      simp [FusedSetKeyCache]
                  | succ n => simp [hs] at hden
private theorem FusedRememberKeyDenotes_pending_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {bytes : List UInt8}
    {len : Nat} {obj : ObjId} :
    (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.pending =
      st.pending := by
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none => simp
    | some trip =>
        rcases trip with ⟨kc, st1, m1⟩
        dsimp only
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact FusedKeyCacheDenotes_pending_local hden
        · rw [if_neg hblocked]
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind]
              exact FusedKeyCacheDenotes_pending_local hden
          | some slot =>
              simp only [hfind]
              simp [fusedRememberInsertState, FusedSetKeyCache]
              exact FusedKeyCacheDenotes_pending_local hden

private theorem FusedRememberKeyDenotes_heapObj_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {bytes : List UInt8}
    {len : Nat} {obj : ObjId} :
    ∀ (x : ObjId) (c : HeapObject),
      st.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.inv.heap.lookup x =
          some c' ∧ c'.obj = c.obj := by
  intro x c hx
  unfold FusedRememberKeyDenotes
  dsimp only
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact ⟨c, hx, rfl⟩
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none => exact ⟨c, hx, rfl⟩
    | some trip =>
        rcases trip with ⟨kc, st1, m1⟩
        have hrefs := FusedKeyCacheDenotes_refs_local hden
        dsimp only
        have hx1 : st1.refs.inv.heap.lookup x = some c := by
          rw [hrefs]
          exact hx
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact ⟨c, hx1, rfl⟩
        · rw [if_neg hblocked]
          split
          · exact ⟨c, hx1, rfl⟩
          · rename_i slot
            have hret := retainCachedModel_heapObj_local st1.refs.inv obj x c hx1
            simpa [fusedRememberInsertState, FusedSetKeyCache] using hret

private theorem FusedRememberKeyDenotes_owned_ne_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {bytes : List UInt8}
    {len : Nat} {obj : ObjId} :
    ∀ x : ObjId, x ≠ obj →
      (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.inv.owned.occurs x =
        st.refs.inv.owned.occurs x := by
  intro x hx
  unfold FusedRememberKeyDenotes
  dsimp only
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none => rfl
    | some trip =>
        rcases trip with ⟨kc, st1, m1⟩
        have hrefs := FusedKeyCacheDenotes_refs_local hden
        dsimp only
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          rw [hrefs]
        · rw [if_neg hblocked]
          split
          · rw [hrefs]
          · rename_i slot
            have hret := retainCachedModel_owned_ne_local st1.refs.inv obj x hx
            simpa [fusedRememberInsertState, FusedSetKeyCache, hrefs] using hret

private theorem FusedRememberKeyDenotes_errRefs_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {bytes : List UInt8}
    {len : Nat} {obj : ObjId} :
    (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.inv.errRefs =
        st.refs.inv.errRefs := by
  unfold FusedRememberKeyDenotes
  dsimp only
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none => rfl
    | some trip =>
        rcases trip with ⟨kc, st1, m1⟩
        have hrefs := FusedKeyCacheDenotes_refs_local hden
        have hrefsErr : st1.refs.inv.errRefs = st.refs.inv.errRefs :=
          congrArg (fun r => r.inv.errRefs) hrefs
        dsimp only
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          simpa [hrefs]
        · rw [if_neg hblocked]
          split
          · simpa [hrefs]
          · rename_i slot
            have hret := retainCachedModel_errRefs_local st1.refs.inv obj
            change (st1.refs.inv.retainCachedModel obj).errRefs =
              st.refs.inv.errRefs
            exact hret.trans hrefsErr

private theorem FusedRememberKeyDenotes_frame_local {A : AllocOp} {m : Mem}
    {st : FusedBuilderState} {elemSize : Nat} {bytes : List UInt8}
    {len : Nat} {obj : ObjId} :
    (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.stack =
        st.refs.stack ∧
    (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.root =
        st.refs.root ∧
    (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.frames =
        st.frames := by
  unfold FusedRememberKeyDenotes
  dsimp only
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some trip =>
        rcases trip with ⟨kc, st1, m1⟩
        dsimp only
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact FusedKeyCacheDenotes_frame_local hden
        · rw [if_neg hblocked]
          split
          · exact FusedKeyCacheDenotes_frame_local hden
          · rename_i slot
            have hfr := FusedKeyCacheDenotes_frame_local hden
            exact
              ⟨by simpa [fusedRememberInsertState, FusedSetKeyCache] using hfr.1,
               by simpa [fusedRememberInsertState, FusedSetKeyCache] using hfr.2.1,
               by simpa [fusedRememberInsertState, FusedSetKeyCache] using hfr.2.2⟩

theorem parseStringEffects_realization {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    (sourceStringEffects S A E).Spec S := by
  have hPushOk : ∀ (m : Mem) (st : FusedDomState),
      FusedDomInv S m st → ∀ (value : Option ObjId)
        (st' : FusedDomState) (m' : Mem),
      FusedPushDenotes A E m st value = .ok st' m' →
      st'.base.frames = pushFramesNe st.base.frames value ∧
      st'.base.refs.inv = st.base.refs.inv ∧
      st'.base.pending = st.base.pending ∧
      (match value with
       | some o => ParserRootSlot st' (some o)
       | none => ParserRootSlot st' none) ∧
      (st'.base.refs.stack =
        (match value with
         | some o =>
             if st.base.frames = [] then st.base.refs.stack
             else st.base.refs.stack ++ [some o]
         | none =>
             if st.base.frames = [] then st.base.refs.stack
             else st.base.refs.stack ++ [none])) ∧
      (st'.base.refs.root =
        (match value with
         | some o =>
             if st.base.frames = [] then some o else st.base.refs.root
         | none =>
             if st.base.frames = [] then none else st.base.refs.root)) ∧
      st'.base.keyCache = st.base.keyCache := by
    intro m st hdom value st' m' hden
    unfold FusedPushDenotes at hden
    by_cases hfr : st.base.frames = []
    · rw [if_pos hfr] at hden
      injection hden with hst hm
      subst st'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases value with
        | none => simp [FusedDomState.setRoot, pushFramesNe, hfr, markLastFailed]
        | some o => simp [FusedDomState.setRoot, pushFramesNe, hfr]
      · simp [FusedDomState.setRoot]
      · simp [FusedDomState.setRoot]
      · cases value with
        | none => simp [ParserRootSlot, FusedDomState.setRoot, hfr]
        | some o => simp [ParserRootSlot, FusedDomState.setRoot, hfr]
      · cases value with
        | none => simp [FusedDomState.setRoot, hfr]
        | some o => simp [FusedDomState.setRoot, hfr]
      · cases value with
        | none => simp [FusedDomState.setRoot, hfr]
        | some o => simp [FusedDomState.setRoot, hfr]
      · simp [FusedDomState.setRoot]
    · rw [if_neg hfr] at hden
      by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · rw [if_pos hlt] at hden
        injection hden with hst hm
        subst st'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases value with
          | none => simp [FusedDomState.pushStack, pushFramesNe, hfr]
          | some o => simp [FusedDomState.pushStack, pushFramesNe]
        · simp [FusedDomState.pushStack]
        · simp [FusedDomState.pushStack]
        · cases value with
          | none =>
              have hframes' : (st.pushStack none).base.frames =
                  markLastFailed st.base.frames := by
                simp [FusedDomState.pushStack, hfr]
              have hne : markLastFailed st.base.frames ≠ [] := by
                intro h
                have hlen := congrArg List.length h
                rw [markLastFailed_length, List.length_nil] at hlen
                have hpos : 0 < st.base.frames.length :=
                  List.length_pos_iff.mpr hfr
                omega
              rw [ParserRootSlot.stack (by rw [hframes']; exact hne)]
              simp [FusedDomState.pushStack, hfr, List.getLast?_append]
          | some o =>
              have hframes' : (st.pushStack (some o)).base.frames =
                  st.base.frames := by
                simp [FusedDomState.pushStack]
              unfold ParserRootSlot
              rw [hframes']
              cases hfs : st.base.frames with
              | nil => exact absurd hfs hfr
              | cons f rest =>
                  simp [FusedDomState.pushStack, hfs, List.getLast?_append]
        · cases value with
          | none => simp [FusedDomState.pushStack, hfr]
          | some o => simp [FusedDomState.pushStack, hfr]
        · cases value with
          | none => simp [FusedDomState.pushStack, hfr]
          | some o => simp [FusedDomState.pushStack, hfr]
        · simp [FusedDomState.pushStack]
      · rw [if_neg hlt] at hden
        cases hEns : FusedEnsureDenotes A m st
            (st.base.refs.stack.length + 1) with
        | fail mf =>
            rw [hEns] at hden
            dsimp only at hden
            cases value with
            | none => cases hden
            | some o => cases hden
        | ok es me =>
            rw [hEns] at hden
            dsimp only at hden
            injection hden with hst hm
            subst st'
            have hEnsC := Fused_ensure_contract (S := S) (A := A)
              hA hdom.wf hdom (st.base.refs.stack.length + 1)
            rw [hEns] at hEnsC
            obtain ⟨-, -, hrefsE, hframesE, hpendingE, -, hkeyE, -⟩ := hEnsC
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · cases value with
              | none =>
                  simp [FusedDomState.pushStack, pushFramesNe, hframesE, hfr]
              | some o =>
                  simp [FusedDomState.pushStack, pushFramesNe, hframesE]
            · simp [FusedDomState.pushStack, hrefsE]
            · simp [FusedDomState.pushStack, hpendingE]
            · cases value with
              | none =>
                  have hframes' : (es.pushStack none).base.frames =
                      markLastFailed st.base.frames := by
                    simp [FusedDomState.pushStack, hframesE, hfr]
                  have hne : markLastFailed st.base.frames ≠ [] := by
                    intro h
                    have hlen := congrArg List.length h
                    rw [markLastFailed_length, List.length_nil] at hlen
                    have hpos : 0 < st.base.frames.length :=
                      List.length_pos_iff.mpr hfr
                    omega
                  rw [ParserRootSlot.stack (by rw [hframes']; exact hne)]
                  simp [FusedDomState.pushStack, hrefsE, List.getLast?_append]
              | some o =>
                  have hframes' : (es.pushStack (some o)).base.frames =
                      st.base.frames := by
                    simp [FusedDomState.pushStack, hframesE]
                  unfold ParserRootSlot
                  rw [hframes']
                  cases hfs : st.base.frames with
                  | nil => exact absurd hfs hfr
                  | cons f rest =>
                      simp [FusedDomState.pushStack, hfs, hrefsE, List.getLast?_append]
            · cases value with
              | none => simp [FusedDomState.pushStack, hrefsE, hfr]
              | some o => simp [FusedDomState.pushStack, hrefsE, hfr]
            · cases value with
              | none => simp [FusedDomState.pushStack, hrefsE, hfr]
              | some o => simp [FusedDomState.pushStack, hrefsE, hfr]
            · simp [FusedDomState.pushStack, hkeyE]
  have hPushErr : ∀ (m : Mem) (st : FusedDomState),
      FusedDomInv S m st → ∀ (value : Option ObjId) (e : Fail)
        (st' : FusedDomState) (m' : Mem),
      FusedPushDenotes A E m st value = .error e st' m' →
      e = .noMemory ∧ m' = m ∧ st'.base.frames = st.base.frames ∧
      st'.base.refs.stack = st.base.refs.stack ∧
      st'.base.refs.root = st.base.refs.root ∧
      st'.base.keyCache = st.base.keyCache := by
    intro m st hdom value e st' m' hden
    unfold FusedPushDenotes at hden
    by_cases hfr : st.base.frames = []
    · rw [if_pos hfr] at hden
      cases hden
    · rw [if_neg hfr] at hden
      by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · rw [if_pos hlt] at hden
        cases hden
      · rw [if_neg hlt] at hden
        cases hEns : FusedEnsureDenotes A m st
            (st.base.refs.stack.length + 1) with
        | ok es me =>
            rw [hEns] at hden
            dsimp only at hden
            cases hden
        | fail mf =>
            rw [hEns] at hden
            dsimp only at hden
            have hEnsC := Fused_ensure_contract (S := S) (A := A)
              hA hdom.wf hdom (st.base.refs.stack.length + 1)
            rw [hEns] at hEnsC
            obtain ⟨hmf, -⟩ := hEnsC
            cases value with
            | none =>
                injection hden with he hm hmf'
                refine ⟨he.symm, ?_, ?_, ?_, ?_, ?_⟩
                · rw [← hmf']; exact hmf
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
            | some o =>
                injection hden with he hm hmf'
                refine ⟨he.symm, ?_, ?_, ?_, ?_, ?_⟩
                · rw [← hmf']; exact hmf
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
  have hPushCachedFrames : ∀ (m : Mem) (st : FusedDomState),
      FusedDomInv S m st → ∀ (obj : ObjId) (st' : FusedDomState) (m' : Mem),
      FusedPushCachedDenotes A m st obj = .ok st' m' →
      st'.base.frames = st.base.frames ∧
      st'.base.pending = st.base.pending ∧
      st'.base.refs.stack =
        (if st.base.frames = [] then st.base.refs.stack
         else st.base.refs.stack ++ [some obj]) ∧
      st'.base.refs.root =
        (if st.base.frames = [] then some obj else st.base.refs.root) ∧
      st'.base.keyCache = st.base.keyCache := by
    intro m st hdom obj st' m' hden
    unfold FusedPushCachedDenotes at hden
    by_cases hfr : st.base.frames = []
    · rw [if_pos hfr] at hden
      injection hden with hst hm
      subst st'
      simp [retainRootState, hfr]
    · rw [if_neg hfr] at hden
      by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · rw [if_pos hlt] at hden
        injection hden with hst hm
        subst st'
        simp [retainPushStackState, hfr]
      · rw [if_neg hlt] at hden
        cases hEns : FusedEnsureDenotes A m st
            (st.base.refs.stack.length + 1) with
        | fail mf =>
            rw [hEns] at hden
            dsimp only at hden
            cases hden
        | ok es me =>
            rw [hEns] at hden
            dsimp only at hden
            injection hden with hst hm
            subst st'
            have hEnsC := Fused_ensure_contract (S := S) (A := A)
              hA hdom.wf hdom (st.base.refs.stack.length + 1)
            rw [hEns] at hEnsC
            obtain ⟨-, -, hrefsE, hframesE, hpendingE, -, hkeyE, -⟩ := hEnsC
            simp [retainPushStackState, hframesE, hpendingE, hrefsE, hkeyE, hfr]
  refine ⟨hA, ⟨hL, hU⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' o bytes hinv h
    dsimp only [sourceStringEffects] at h
    unfold chooseEffectCall at h
    split at h
    · rename_i hex
      have hspec := Classical.choose_spec hex
      have hp := Classical.choose_spec hspec
      injection h with hpair
      injection hpair with hs ho
      rw [← hs, ← ho]
      exact hp
    · cases h
  · intro s bytes f hinv h
    dsimp only [sourceStringEffects] at h
    unfold chooseEffectCall at h
    split at h
    · cases h
    · injection h with hf
      exact hf.symm
  · intro s s' o bytes nchars maxchar hinv h
    dsimp only [sourceStringEffects] at h
    unfold chooseEffectCall at h
    split at h
    · rename_i hex
      have hspec := Classical.choose_spec hex
      have hp := Classical.choose_spec hspec
      injection h with hpair
      injection hpair with hs ho
      rw [← hs, ← ho]
      exact hp
    · cases h
  · intro s bytes nchars maxchar f hinv h
    dsimp only [sourceStringEffects] at h
    unfold chooseEffectCall at h
    split at h
    · cases h
    · injection h with hf
      exact hf.symm
  · intro s s' o codes nchars maxchar hinv h
    dsimp only [sourceStringEffects] at h
    unfold chooseEffectCall at h
    split at h
    · rename_i hex
      have hspec := Classical.choose_spec hex
      have hp := Classical.choose_spec hspec
      injection h with hpair
      injection hpair with hs ho
      rw [← hs, ← ho]
      exact hp
    · cases h
  · intro s codes nchars maxchar f hinv h
    dsimp only [sourceStringEffects] at h
    unfold chooseEffectCall at h
    split at h
    · cases h
    · injection h with hf
      exact hf.symm
  · intro s s' built r hinv hpre hcall
    dsimp only [sourceStringEffects] at hcall
    have herrPre : ∀ o, built = .ok o →
        o ∉ s.snk.base.refs.inv.errRefs := fun o ho => (hpre o ho).1
    have hslackPre : ∀ o, built = .ok o →
        s.snk.trackedOccurs o + 1 ≤
          s.snk.base.refs.inv.owned.occurs o := fun o ho => (hpre o ho).2.1
    have hkcPre : ∀ o, built = .ok o →
        o ∉ s.keyCache.ids := fun o ho => (hpre o ho).2.2
    have hbase := sinkPushBuiltCallInv (S := S) (A := A) (E := E)
      hA hinv built herrPre hslackPre hkcPre
    rcases hbase with ⟨hinvP, hdocP, hnP, hiP, hrefP, hsawP,
      hcacheOnP, hkeyP, hresErrP⟩
    have hs'eq : (sinkPushBuiltCall A E s built).1 = s' :=
      congrArg Prod.fst hcall
    have hkeyP' : s'.keyCache = s.keyCache := by
      simpa [hs'eq] using hkeyP
    have hinvP' : ParserInv S s' := by
      simpa [hs'eq] using hinvP
    have hlocalkey : s'.snk.base.keyCache = s.snk.base.keyCache := by
      cases built with
      | ok o =>
          cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
          | ok st' m' =>
              have hcallEq : sinkPushBuiltCall A E s (.ok o) =
                  ({ s with snk := st', mem := m' }, .ok ()) := by
                rw [parserDom_sinkPushBuiltCall_ok_eq]
                simp [hden]
              have hs'val : s' = { s with snk := st', mem := m' } := by
                rw [← hs'eq, hcallEq]
              obtain ⟨_, _, _, _, _, _, hkeyE⟩ :=
                hPushOk s.mem s.snk hinv.dom (some o) st' m' hden
              rw [hs'val]
              dsimp only
              exact hkeyE
          | error e st' m' =>
              have hcallEq : sinkPushBuiltCall A E s (.ok o) =
                  ({ s with snk := st', mem := m' }, .error e) := by
                rw [parserDom_sinkPushBuiltCall_ok_eq]
                simp [hden]
              have hs'val : s' = { s with snk := st', mem := m' } := by
                rw [← hs'eq, hcallEq]
              obtain ⟨_, _, _, _, _, hkeyE⟩ :=
                hPushErr s.mem s.snk hinv.dom (some o) e st' m' hden
              rw [hs'val]
              dsimp only
              exact hkeyE
      | error f =>
          let stN : FusedDomState :=
            { s.snk with base := FusedNoteState s.snk.base f }
          have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
            hA hinv.dom (.error f) (by intro o ho; cases ho)
            (by intro o ho; cases ho)
          have hpcErr := hpc.2.1 f rfl
          have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
              FusedPushDenotes A E s.mem stN none := by
            simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
          have hstNkey : stN.base.keyCache = s.snk.base.keyCache := by
            unfold stN FusedNoteState
            split <;> rfl
          have hdomN : FusedDomInv S s.mem stN := by
            simpa [stN] using hpcErr.2.2.1
          cases hpush : FusedPushDenotes A E s.mem stN none with
          | ok st' m' =>
              have hcallEq : sinkPushBuiltCall A E s (.error f) =
                  ({ s with snk := st', mem := m' }, .ok ()) := by
                unfold sinkPushBuiltCall
                rw [hdenEq, hpush]
              have hs'val : s' = { s with snk := st', mem := m' } := by
                rw [← hs'eq, hcallEq]
              obtain ⟨_, _, _, _, _, _, hkeyE⟩ :=
                hPushOk s.mem stN hdomN none st' m' hpush
              rw [hs'val]
              dsimp only
              exact hkeyE.trans hstNkey
          | error e st' m' =>
              have hcallEq : sinkPushBuiltCall A E s (.error f) =
                  ({ s with snk := st', mem := m' }, .error e) := by
                unfold sinkPushBuiltCall
                rw [hdenEq, hpush]
              have hs'val : s' = { s with snk := st', mem := m' } := by
                rw [← hs'eq, hcallEq]
              obtain ⟨_, _, _, _, _, hkeyE⟩ :=
                hPushErr s.mem stN hdomN none e st' m' hpush
              rw [hs'val]
              dsimp only
              exact hkeyE.trans hstNkey
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hs'eq] using hinvP
    · simpa [hs'eq] using hdocP
    · simpa [hs'eq] using hnP
    · simpa [hs'eq] using hiP
    · simpa [hs'eq] using hrefP
    · simpa [hs'eq] using hsawP
    · simpa [hs'eq] using hcacheOnP
    · simpa [hs'eq] using hkeyP
    · exact hlocalkey
    · intro o hbo hro
      have hcallO := hcall
      rw [hbo, hro] at hcallO
      unfold sinkPushBuiltCall FusedPushBuiltDenotes at hcallO
      dsimp only at hcallO
      have hpreO := hpre o hbo
      rcases hpreO with ⟨herrO, hslackO, hkcO⟩
      cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
      | error e st' m' =>
          rw [hden] at hcallO
          injection hcallO with h1 h2
          cases h2
      | ok st' m' =>
          rw [hden] at hcallO
          injection hcallO with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          rcases hPushOk s.mem s.snk hinv.dom (some o) st' m' hden with
            ⟨hframes, hinvE, hpendingE, hslot, hstack, hroot, _⟩
          have hslot' : ParserRootSlot st' (some o) := by simpa using hslot
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hs'val]
            simpa using hpendingE
          · rw [hs'val]
            simpa [pushFramesNe] using hframes
          · rw [hs'val]
            simpa [hinvE] using herrO
          · have hkcIds : o ∉ s'.keyCache.ids := by
              rw [hkeyP']; exact hkcO
            have hzero := List.occurs_eq_zero_of_not_mem hkcIds
            have hcomb := hinvP'.combinedOwned o
            omega
          · rw [hkeyP']; exact hkcO
          · rw [hs'val]
            simpa using hinvE
          · rw [hs'val]
            exact hslot'
          · rw [hs'val]
            simpa using hstack
          · rw [hs'val]
            simpa using hroot
    · intro f hbf hro
      have hcallE := hcall
      rw [hbf, hro] at hcallE
      let stN : FusedDomState :=
        { s.snk with base := FusedNoteState s.snk.base f }
      have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
        hA hinv.dom (.error f) (by intro o ho; cases ho)
        (by intro o ho; cases ho)
      have hpcErr := hpc.2.1 f rfl
      have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
          FusedPushDenotes A E s.mem stN none := by
        simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
      have hpendN : stN.base.pending ≠ none := by
        have hp : stN.base.pending =
            (if s.snk.base.pending = none then some f else
              s.snk.base.pending) := by
          simpa [stN] using hpcErr.2.1
        by_cases hpn : s.snk.base.pending = none
        · simp [hp, hpn]
        · cases hps : s.snk.base.pending with
          | none => exact absurd hps hpn
          | some e =>
              rw [hp, if_neg hpn, hps]
              simp
      have hdomN : FusedDomInv S s.mem stN := by
        simpa [stN] using hpcErr.2.2.1
      have hframesN : stN.base.frames = s.snk.base.frames := by
        by_cases hpn : s.snk.base.pending = none <;>
          simp [stN, FusedNoteState, hpn]
      have hstNrefs : stN.base.refs = s.snk.base.refs := by
        have h := FusedNoteState_refs s.snk.base f
        simpa [stN] using h
      unfold sinkPushBuiltCall at hcallE
      rw [hdenEq] at hcallE
      cases hpush : FusedPushDenotes A E s.mem stN none with
      | error e st' m' =>
          rw [hpush] at hcallE
          injection hcallE with h1 h2
          cases h2
      | ok st' m' =>
          rw [hpush] at hcallE
          injection hcallE with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          rcases hPushOk s.mem stN hdomN none st' m' hpush with
            ⟨hframes, hinvE, hpendingE, hslot, hstack, hroot, _⟩
          have hslotN : ParserRootSlot st' none := by simpa using hslot
          have hpendPost :=
            (hpcErr.2.2.2.2.1 st' m' hpush).2.2.1
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simpa [hs'val, hpendPost] using hpendN
          · simpa [hs'val] using hslotN
          · simpa [hs'val, pushFramesNe, hframesN] using hframes
          · rw [hs'val]
            simpa [hframesN, hstNrefs] using hstack
          · rw [hs'val]
            simpa [hframesN, hstNrefs] using hroot
    · intro err herr
      cases built with
      | ok o =>
          have hcallErr := hcall
          rw [herr] at hcallErr
          unfold sinkPushBuiltCall FusedPushBuiltDenotes at hcallErr
          dsimp only at hcallErr
          cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
          | ok st' m' =>
              rw [hden] at hcallErr
              injection hcallErr with h1 h2
              cases h2
          | error e st' m' =>
              rw [hden] at hcallErr
              injection hcallErr with hsEq herrEq
              injection herrEq with heq
              have hErrFacts := hPushErr s.mem s.snk hinv.dom
                (some o) e st' m' hden
              rcases hErrFacts with ⟨he, hm, hfrE, hstkE, hrtE, _⟩
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [← heq]; exact he
              · simpa [hsEq.symm] using hm
              · simpa [hsEq.symm] using hfrE
              · simpa [hsEq.symm] using hstkE
              · simpa [hsEq.symm] using hrtE
      | error f =>
          have hcallErr := hcall
          rw [herr] at hcallErr
          let stN : FusedDomState :=
            { s.snk with base := FusedNoteState s.snk.base f }
          have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
            hA hinv.dom (.error f) (by intro o ho; cases ho)
            (by intro o ho; cases ho)
          have hpcErr := hpc.2.1 f rfl
          have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
              FusedPushDenotes A E s.mem stN none := by
            simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
          have hdomN : FusedDomInv S s.mem stN := by
            simpa [stN] using hpcErr.2.2.1
          have hframesN : stN.base.frames = s.snk.base.frames := by
            by_cases hpn : s.snk.base.pending = none <;>
              simp [stN, FusedNoteState, hpn]
          unfold sinkPushBuiltCall at hcallErr
          rw [hdenEq] at hcallErr
          cases hpush : FusedPushDenotes A E s.mem stN none with
          | ok st' m' =>
              rw [hpush] at hcallErr
              injection hcallErr with h1 h2
              cases h2
          | error e st' m' =>
              rw [hpush] at hcallErr
              injection hcallErr with hsEq herrEq
              injection herrEq with heq
              have hErrFacts := hPushErr s.mem stN hdomN
                none e st' m' hpush
              rcases hErrFacts with ⟨he, hm, hfrE, hstkE, hrtE, _⟩
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [← heq]; exact he
              · simpa [hsEq.symm] using hm
              · have hfr' : s'.snk.base.frames = st'.base.frames := by
                  rw [hsEq.symm]
                rw [hfr', hfrE, hframesN]
              · have hstk' : s'.snk.base.refs.stack = st'.base.refs.stack := by
                  rw [hsEq.symm]
                have hstNrefs : stN.base.refs = s.snk.base.refs := by
                  have h := FusedNoteState_refs s.snk.base f
                  simpa [stN] using h
                rw [hstk', hstkE, hstNrefs]
              · have hrt' : s'.snk.base.refs.root = st'.base.refs.root := by
                  rw [hsEq.symm]
                have hstNrefs : stN.base.refs = s.snk.base.refs := by
                  have h := FusedNoteState_refs s.snk.base f
                  simpa [stN] using h
                rw [hrt', hrtE, hstNrefs]
    · intro o hbo x c hxo hlook
      have hcallO := hcall
      rw [hbo] at hcallO
      unfold sinkPushBuiltCall FusedPushBuiltDenotes at hcallO
      dsimp only at hcallO
      cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
      | ok st' m' =>
          rw [hden] at hcallO
          injection hcallO with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          obtain ⟨hinvEq, -, -⟩ :=
            parserDom_fusedPush_ok_facts hA hinv.dom (some o) hden
          refine ⟨c, ?_, rfl⟩
          rw [hs'val]
          dsimp only
          rw [hinvEq]
          exact hlook
      | error e st' m' =>
          rw [hden] at hcallO
          injection hcallO with hsEq herrEq
          have hstShape :=
            (parserDom_fusedPush_error_some_state (A := A) (E := E) hden).2
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          rcases releaseOne_heapObj_local s.snk.base.refs.inv o x c hlook with
            ⟨c', hc', hobj⟩ | ⟨hnone', hxeq⟩
          · refine ⟨c', ?_, hobj⟩
            rw [hs'val]
            dsimp only
            rw [hstShape]
            simpa [parserReleaseOneState] using hc'
          · exact absurd hxeq hxo
    · intro f hbf x c hlook
      have hcallE := hcall
      rw [hbf] at hcallE
      let stN : FusedDomState :=
        { s.snk with base := FusedNoteState s.snk.base f }
      have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
        hA hinv.dom (.error f) (by intro o ho; cases ho)
        (by intro o ho; cases ho)
      have hpcErr := hpc.2.1 f rfl
      have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
          FusedPushDenotes A E s.mem stN none := by
        simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
      have hstNrefs : stN.base.refs = s.snk.base.refs := by
        have h := FusedNoteState_refs s.snk.base f
        simpa [stN] using h
      have hdomN : FusedDomInv S s.mem stN := by
        simpa [stN] using hpcErr.2.2.1
      unfold sinkPushBuiltCall at hcallE
      rw [hdenEq] at hcallE
      cases hpush : FusedPushDenotes A E s.mem stN none with
      | ok st' m' =>
          rw [hpush] at hcallE
          injection hcallE with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          obtain ⟨hinvEq, -, -⟩ :=
            parserDom_fusedPush_ok_facts hA hdomN none hpush
          refine ⟨c, ?_, rfl⟩
          rw [hs'val]
          dsimp only
          rw [hinvEq, hstNrefs]
          exact hlook
      | error e st' m' =>
          rw [hpush] at hcallE
          injection hcallE with hsEq herrEq
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          have hstEq :=
            (parserDom_fusedPush_error_none_state (A := A) (E := E) hpush).2
          refine ⟨c, ?_, rfl⟩
          rw [hs'val]
          dsimp only
          rw [hstEq, hstNrefs]
          exact hlook
    · intro o hbo x hxo
      have hcallO := hcall
      rw [hbo] at hcallO
      unfold sinkPushBuiltCall FusedPushBuiltDenotes at hcallO
      dsimp only at hcallO
      cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
      | ok st' m' =>
          rw [hden] at hcallO
          injection hcallO with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          obtain ⟨hinvEq, -, -⟩ :=
            parserDom_fusedPush_ok_facts hA hinv.dom (some o) hden
          rw [hs'val]
          dsimp only
          rw [hinvEq]
      | error e st' m' =>
          rw [hden] at hcallO
          injection hcallO with hsEq herrEq
          have hstShape :=
            (parserDom_fusedPush_error_some_state (A := A) (E := E) hden).2
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          have hslackO : s.snk.trackedOccurs o + 1 ≤
              s.snk.base.refs.inv.owned.occurs o := hslackPre o hbo
          have hown : o ∈ s.snk.base.refs.inv.owned :=
            parserDom_occurs_pos_mem (by omega)
          have hrel := parserDom_owned_occurs_releaseOne
            (s := s.snk.base.refs.inv) (a := o) (x := x) hown
          have hox : ¬ (o = x) := fun hh => hxo hh.symm
          rw [if_neg hox, Nat.sub_zero] at hrel
          rw [hs'val]
          dsimp only
          rw [hstShape]
          simpa [parserReleaseOneState] using hrel
    · intro f hbf x
      have hcallE := hcall
      rw [hbf] at hcallE
      let stN : FusedDomState :=
        { s.snk with base := FusedNoteState s.snk.base f }
      have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
        hA hinv.dom (.error f) (by intro o ho; cases ho)
        (by intro o ho; cases ho)
      have hpcErr := hpc.2.1 f rfl
      have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
          FusedPushDenotes A E s.mem stN none := by
        simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
      have hstNrefs : stN.base.refs = s.snk.base.refs := by
        have h := FusedNoteState_refs s.snk.base f
        simpa [stN] using h
      have hdomN : FusedDomInv S s.mem stN := by
        simpa [stN] using hpcErr.2.2.1
      unfold sinkPushBuiltCall at hcallE
      rw [hdenEq] at hcallE
      cases hpush : FusedPushDenotes A E s.mem stN none with
      | ok st' m' =>
          rw [hpush] at hcallE
          injection hcallE with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          obtain ⟨hinvEq, -, -⟩ :=
            parserDom_fusedPush_ok_facts hA hdomN none hpush
          rw [hs'val]
          dsimp only
          rw [hinvEq, hstNrefs]
      | error e st' m' =>
          rw [hpush] at hcallE
          injection hcallE with hsEq herrEq
          have hs'val : s' = { s with snk := st', mem := m' } := hsEq.symm
          have hstEq :=
            (parserDom_fusedPush_error_none_state (A := A) (E := E) hpush).2
          rw [hs'val]
          dsimp only
          rw [hstEq, hstNrefs]
  · intro s s' obj res hinv hlive hcall
    dsimp only [sourceStringEffects] at hcall
    have hbase := sinkPushCachedCallInv (S := S) (A := A)
      hA hinv obj hlive
    rcases hbase with ⟨hinvP, hdocP, hnP, hiP, hrefP, hsawP,
      hcacheOnP, hkeyP, hresP⟩
    have hs'eq : (sinkPushCachedCall A s obj).1 = s' :=
      congrArg Prod.fst hcall
    have hlocalkey : s'.snk.base.keyCache = s.snk.base.keyCache := by
      cases hresEq : res with
      | ok u =>
          cases u
          cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
          | ok st' m' =>
              have hcallEq : sinkPushCachedCall A s obj =
                  ({ s with snk := st', mem := m' }, .ok ()) := by
                rw [parserDom_sinkPushCachedCall_eq, hden]
              have hs'val : s' = { s with snk := st', mem := m' } := by
                rw [← hs'eq, hcallEq]
              obtain ⟨_, _, _, _, hkeyE⟩ :=
                hPushCachedFrames s.mem s.snk hinv.dom obj st' m' hden
              rw [hs'val]
              dsimp only
              exact hkeyE
          | error e st' m' =>
              have hcallEq : sinkPushCachedCall A s obj =
                  ({ s with snk := st', mem := m' }, .error e) := by
                rw [parserDom_sinkPushCachedCall_eq, hden]
              have hp := hcall
              rw [hcallEq] at hp
              injection hp with _ hr
              rw [hresEq] at hr
              cases hr
      | error f =>
          have hresP' := hresP
          rw [hcall, hresEq] at hresP'
          dsimp only at hresP'
          have hs'eqs : s' = s := hresP'.2
          rw [hs'eqs]
    have hframes : s'.snk.base.frames = s.snk.base.frames := by
      cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
      | ok st' m' =>
          have hcallEq : sinkPushCachedCall A s obj =
              ({ s with snk := st', mem := m' }, .ok ()) := by
            rw [parserDom_sinkPushCachedCall_eq, hden]
          have hs'val : s' = { s with snk := st', mem := m' } := by
            rw [← hs'eq, hcallEq]
          rw [hs'val]
          exact (hPushCachedFrames s.mem s.snk hinv.dom obj st' m' hden).1
      | error e st' m' =>
          have hcallEq : sinkPushCachedCall A s obj =
              ({ s with snk := st', mem := m' }, .error e) := by
            rw [parserDom_sinkPushCachedCall_eq, hden]
          have hs'val : s' = { s with snk := st', mem := m' } := by
            rw [← hs'eq, hcallEq]
          rw [hs'val]
          have hresP' := hresP
          rw [hcallEq] at hresP'
          have hstEq : st' = s.snk := by
            have hpair : ({ s with snk := st', mem := m' } : ParserState) = s :=
              hresP'.2
            have := congrArg (fun p : ParserState => p.snk) hpair
            simpa using this
          rw [hstEq]
    refine ⟨?_, hframes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hs'eq] using hinvP
    · simpa [hs'eq] using hdocP
    · simpa [hs'eq] using hnP
    · simpa [hs'eq] using hiP
    · simpa [hs'eq] using hrefP
    · simpa [hs'eq] using hsawP
    · simpa [hs'eq] using hcacheOnP
    · simpa [hs'eq] using hkeyP
    · exact hlocalkey
    · intro hrok
      have hresP' := hresP
      rw [hcall] at hresP'
      rw [hrok] at hresP'
      have hOwn : s'.snk.base.refs.inv.owned.occurs obj =
          s.snk.base.refs.inv.owned.occurs obj + 1 ∧
          (∀ x ≠ obj, s'.snk.base.refs.inv.owned.occurs x =
            s.snk.base.refs.inv.owned.occurs x) := by
        simpa [hrok] using hresP'
      rcases hOwn with ⟨hOccObj, hOccNe⟩
      have hshape : s'.snk.base.pending = s.snk.base.pending ∧
          s'.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [some obj]) ∧
          s'.snk.base.refs.root =
          (if s.snk.base.frames = [] then some obj else s.snk.base.refs.root) := by
        cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
        | ok st' m' =>
            have hcallEq : sinkPushCachedCall A s obj =
                ({ s with snk := st', mem := m' }, .ok ()) := by
              rw [parserDom_sinkPushCachedCall_eq, hden]
            have hs'val : s' = { s with snk := st', mem := m' } := by
              rw [← hs'eq, hcallEq]
            have hshape3 := hPushCachedFrames s.mem s.snk hinv.dom obj st' m' hden
            rw [hs'val]
            exact ⟨hshape3.2.1, hshape3.2.2.1, hshape3.2.2.2.1⟩
        | error e st' m' =>
            have hcallEq : sinkPushCachedCall A s obj =
                ({ s with snk := st', mem := m' }, .error e) := by
              rw [parserDom_sinkPushCachedCall_eq, hden]
            have hpair : (s', res) =
                ({ s with snk := st', mem := m' }, .error e) := by
              rw [← hcall, hcallEq]
            injection hpair with hs hr
            rw [hrok] at hr
            cases hr
      exact ⟨hshape.1, hOccObj, hOccNe, hshape.2.1, hshape.2.2⟩
    · intro f hferr
      have hresP' := hresP
      rw [hcall] at hresP'
      rw [hferr] at hresP'
      simpa [hferr] using hresP'
    · intro x c hlook
      cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
      | ok st' m' =>
          have hcallEq : sinkPushCachedCall A s obj =
              ({ s with snk := st', mem := m' }, .ok ()) := by
            rw [parserDom_sinkPushCachedCall_eq, hden]
          have hpair : (s', res) =
              ({ s with snk := st', mem := m' }, .ok ()) := by
            rw [← hcall, hcallEq]
          injection hpair with hs hr
          have hs'val : s' = { s with snk := st', mem := m' } := hs
          obtain ⟨hinvEq, -, -⟩ :=
            parserDom_fusedPushCached_ok_facts hA hinv.dom hden
          rcases retainCachedModel_heapObj_local s.snk.base.refs.inv
            obj x c hlook with ⟨c', hc', hobj⟩
          refine ⟨c', ?_, hobj⟩
          rw [hs'val]
          dsimp only
          rw [hinvEq]
          exact hc'
      | error e st' m' =>
          have hcallEq : sinkPushCachedCall A s obj =
              ({ s with snk := st', mem := m' }, .error e) := by
            rw [parserDom_sinkPushCachedCall_eq, hden]
          have hpair : (s', res) =
              ({ s with snk := st', mem := m' }, .error e) := by
            rw [← hcall, hcallEq]
          injection hpair with hs hr
          have hresP' : e = .noMemory ∧ s' = s := by
            have h0 := hresP
            rw [hcall] at h0
            rw [hr] at h0
            simpa using h0
          have hsEq : s' = s := hresP'.2
          refine ⟨c, ?_, rfl⟩
          rw [hsEq]
          exact hlook
  · intro s bytes len obj hinv hlive
    dsimp only [sourceStringEffects]
    have h := parserRememberKeyInv_contract (S := S) (A := A)
      hA hinv bytes len obj hlive
    dsimp only at h
    rcases h with ⟨hinv', -, -, hdoc, hn, hi, hsaw, href, hco, hkc, -⟩
    have hshape := FusedRememberKeyDenotes_frame_local
      (A := A) (m := s.mem) (st := s.snk.base)
      (elemSize := s.snk.cacheElemSize) (bytes := bytes) (len := len) (obj := obj)
    have herrRefs := FusedRememberKeyDenotes_errRefs_local
      (A := A) (m := s.mem) (st := s.snk.base)
      (elemSize := s.snk.cacheElemSize) (bytes := bytes) (len := len) (obj := obj)
    refine ⟨hinv', hdoc, hn, hi, href, hsaw, hco, hkc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [parserRememberKeyInv] using hshape.1
    · simpa [parserRememberKeyInv] using hshape.2.1
    · simpa [parserRememberKeyInv] using hshape.2.2
    · simpa [parserRememberKeyInv] using
        (FusedRememberKeyDenotes_pending_local (A := A) (m := s.mem)
          (st := s.snk.base) (elemSize := s.snk.cacheElemSize)
          (bytes := bytes) (len := len) (obj := obj))
    · simpa [parserRememberKeyInv] using herrRefs
    · intro x c hlook
      have hh := FusedRememberKeyDenotes_heapObj_local (A := A) (m := s.mem)
        (st := s.snk.base) (elemSize := s.snk.cacheElemSize)
        (bytes := bytes) (len := len) (obj := obj) x c hlook
      rcases hh with ⟨c', hc', hobj⟩
      refine ⟨c', ?_, hobj⟩
      simpa [parserRememberKeyInv] using hc'
    · intro x hx
      have ho := FusedRememberKeyDenotes_owned_ne_local (A := A) (m := s.mem)
        (st := s.snk.base) (elemSize := s.snk.cacheElemSize)
        (bytes := bytes) (len := len) (obj := obj) x hx
      simpa [parserRememberKeyInv] using ho
  · intro s bytes len hinv hlen
    dsimp only [sourceStringEffects]
    have hc := keyCacheLookupInv_contract (S := S) (s := s)
      (bytes := bytes) (len := len) hinv hlen
    dsimp only at hc
    rcases hc with ⟨hinvOut, hsingle, htable, hids, htorn, hgateOut, -⟩
    have hmem : ∀ key : ObjId,
        (keyCacheLookup s.keyCache bytes len).1 = some key ->
        key ∈ s.keyCache.ids := by
      intro key hkey
      have hk := keyCacheLookup_contract (S := S) (kc := s.keyCache)
        (inv := s.snk.base.refs.inv) (bytes := bytes) (len := len)
        hinv.keyCacheValid hlen
      dsimp only at hk
      rcases hk with ⟨_, _, _, _, _, _, hgate, hsucc⟩
      by_cases hg : s.keyCache.enabled = false ∨ keyCacheMaxLen < len
      · have hout := hgate hg
        have h1 : (keyCacheLookup s.keyCache bytes len).1 = none :=
          congrArg Prod.fst hout
        rw [h1] at hkey
        cases hkey
      · have hen : s.keyCache.enabled = true := by
          cases h : s.keyCache.enabled with
          | false => exact absurd (Or.inl h) hg
          | true => rfl
        have hlenMax : len ≤ keyCacheMaxLen := by
          have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
          omega
        have hs := hsucc hen hlenMax
        exact (hs.1 key hkey).1
    have henabled : s.keyCache.enabled = false →
        (keyCacheLookupInv s bytes len).2.keyCache.enabled = false := by
      intro hen
      have hEq := (hgateOut (Or.inl hen)).2
      rw [hEq]
      exact hen
    exact ⟨hinvOut, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsingle, htable,
      hids, htorn, henabled, hmem⟩
  · intro s bytes len obj hinv hlen hlive herrObj
    dsimp only [sourceStringEffects]
    let out := keyCacheStore s.keyCache s.snk.base.refs.inv bytes len obj
    have hpost := keyCacheStore_contract (S := S)
      (kc := s.keyCache) (inv := s.snk.base.refs.inv)
      (bytes := bytes) (len := len) (obj := obj)
      hinv.keyCacheValid hlen (fun _ _ => hlive) (fun _ _ => herrObj)
    unfold KeyCacheStorePost at hpost
    dsimp only at hpost
    rcases hpost with ⟨hvalid, hms, hen, hmiss, htd, hslen, htlen, hgate, hsucc⟩
    have havl : ∀ x, out.2.owned.occurs x - out.1.ids.occurs x =
        s.snk.base.refs.inv.owned.occurs x - s.keyCache.ids.occurs x := by
      intro x
      by_cases hg : s.keyCache.enabled = false ∨ keyCacheMaxLen < len
      · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hgate hg
        simp [out, hout]
      · have henT : s.keyCache.enabled = true := by
          cases h : s.keyCache.enabled with
          | false => exact absurd (Or.inl h) hg
          | true => rfl
        have hlenMax : len ≤ keyCacheMaxLen := by
          have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
          omega
        obtain ⟨-, -, hdedup, hother⟩ := hsucc henT hlenMax
        by_cases hold : keyCacheStoreOld s.keyCache bytes len = some obj
        · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hdedup hold
          rw [show out = (s.keyCache, s.snk.base.refs.inv) from hout]
        · obtain ⟨hocc, -, hcache⟩ := hother hold
          have hcDelta : out.1.ids.occurs x =
              s.keyCache.ids.occurs x -
                (keyCacheStoreOld s.keyCache bytes len).toList.occurs x +
                (if x = obj then 1 else 0) := by
            by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
                bytes = b :: rest ∧ b.toNat < 128
            · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
              have hc := hcache
              simp only [hb, if_pos] at hc
              have holdEq : keyCacheStoreOld s.keyCache (b :: rest) 1 =
                  s.keyCache.single.getD b.toNat none := by
                unfold keyCacheStoreOld
                simp [hb]
              rw [show out.1 = keyCacheSetSingle s.keyCache b.toNat obj from hc]
              rw [holdEq]
              exact keyCacheSetSingle_ids_occurs_local hinv.keyCacheValid.single_len
                (by simpa [keyCacheSingleLen] using hb)
            · have hc := hcache
              have holdEq : keyCacheStoreOld s.keyCache bytes len =
                  (keyCacheTableCandidate s.keyCache bytes len).obj := by
                unfold keyCacheStoreOld
                cases len with
                | zero => rfl
                | succ n =>
                    cases n with
                    | zero =>
                        cases bytes with
                        | nil => rfl
                        | cons b rest =>
                            have hb : ¬ b.toNat < 128 := by
                              intro hb
                              exact hsingle ⟨rfl, b, rest, rfl, hb⟩
                            simp [hb]
                    | succ m => rfl
              have hout1 : out.1 =
                  keyCacheStoreTableUpdate s.keyCache bytes len obj := by
                cases len with
                | zero => simpa using hc
                | succ n =>
                    cases n with
                    | zero =>
                        cases bytes with
                        | nil => simpa using hc
                        | cons b rest =>
                            have hb : ¬ b.toNat < 128 := by
                              intro hb
                              exact hsingle ⟨rfl, b, rest, rfl, hb⟩
                            simpa [hb] using hc
                    | succ m => simpa using hc
              rw [hout1, holdEq]
              exact keyCacheStoreTableUpdate_ids_occurs_local
                hinv.keyCacheValid.table_len
          have hoccx' : out.2.owned.occurs x =
              s.snk.base.refs.inv.owned.occurs x +
                  (if x = obj then 1 else 0) -
                (keyCacheStoreOld s.keyCache bytes len).toList.occurs x := by
            cases hOld : keyCacheStoreOld s.keyCache bytes len with
            | none =>
                have hx := hocc x
                simpa [hOld, List.occurs] using hx
            | some o =>
                have hx := hocc x
                rw [hOld] at hx
                simp only at hx
                have htl := toList_some_occurs_local o x
                rw [htl]
                exact hx
          rw [hcDelta, hoccx']
          have hCO := hinv.keyCacheValid.owned_bound x
          have holdLe := keyCacheStoreOld_occurs_le_local
            (kc := s.keyCache) (bytes := bytes) (len := len) (x := x)
            hinv.keyCacheValid.single_len hinv.keyCacheValid.table_len
          exact keyCache_diff_arith
            (s.snk.base.refs.inv.owned.occurs x)
            (s.keyCache.ids.occurs x)
            ((keyCacheStoreOld s.keyCache bytes len).toList.occurs x)
            (if x = obj then 1 else 0) holdLe hCO
    have hcomb : ∀ x, s.snk.trackedOccurs x + out.1.ids.occurs x ≤
        out.2.owned.occurs x := by
      intro x
      have hdiff := havl x
      have hbound := hvalid.owned_bound x
      have holdc := hinv.combinedOwned x
      have hT : s.snk.trackedOccurs x ≤
          s.snk.base.refs.inv.owned.occurs x - s.keyCache.ids.occurs x := by
        omega
      calc s.snk.trackedOccurs x + out.1.ids.occurs x
          ≤ (s.snk.base.refs.inv.owned.occurs x -
              s.keyCache.ids.occurs x) + out.1.ids.occurs x :=
            Nat.add_le_add_right hT _
        _ = (out.2.owned.occurs x - out.1.ids.occurs x) +
              out.1.ids.occurs x := by rw [← hdiff]
        _ = out.2.owned.occurs x := Nat.sub_add_cancel hbound
    have hheap : ∀ (x : ObjId) (c : HeapObject),
        s.snk.base.refs.inv.heap.lookup x = some c →
        (∃ c' : HeapObject,
           out.2.heap.lookup x = some c' ∧ c'.obj = c.obj) ∨
        (out.2.heap.lookup x = none ∧
           s.snk.base.refs.inv.owned.occurs x = 1 ∧
           ∃ old : ObjId,
             keyCacheStoreOld s.keyCache bytes len = some old ∧ x = old) := by
      intro x c hlook
      by_cases hg : s.keyCache.enabled = false ∨ keyCacheMaxLen < len
      · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hgate hg
        have hout2 : out.2 = s.snk.base.refs.inv := congrArg Prod.snd hout
        left
        refine ⟨c, ?_, rfl⟩
        rw [hout2]
        exact hlook
      · have henT : s.keyCache.enabled = true := by
          cases h : s.keyCache.enabled with
          | false => exact absurd (Or.inl h) hg
          | true => rfl
        have hlenMax : len ≤ keyCacheMaxLen := by
          have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
          omega
        obtain ⟨-, -, hdedup, hother⟩ := hsucc henT hlenMax
        by_cases holdObj : keyCacheStoreOld s.keyCache bytes len = some obj
        · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hdedup holdObj
          have hout2 : out.2 = s.snk.base.refs.inv := congrArg Prod.snd hout
          left
          refine ⟨c, ?_, rfl⟩
          rw [hout2]
          exact hlook
        · cases hold : keyCacheStoreOld s.keyCache bytes len with
          | none =>
              have hInvEq := (hother holdObj).2.1
              have hInveq : out.2 =
                  s.snk.base.refs.inv.retainCachedModel obj := by
                simpa [hold] using hInvEq
              rcases retainCachedModel_heapObj_local s.snk.base.refs.inv
                obj x c hlook with ⟨c', hc', hobj⟩
              left
              refine ⟨c', ?_, hobj⟩
              rw [hInveq]
              exact hc'
          | some o =>
              have hno : o ≠ obj := by
                intro hEq
                apply holdObj
                rw [hold, hEq]
              have hInvEq := (hother holdObj).2.1
              have hInveq : out.2 =
                  (s.snk.base.refs.inv.retainCachedModel obj).releaseOne o := by
                simpa [hold] using hInvEq
              rcases retainCachedModel_heapObj_local s.snk.base.refs.inv
                obj x c hlook with ⟨c1, hc1, hobj1⟩
              rcases releaseOne_heapObj_local
                (s.snk.base.refs.inv.retainCachedModel obj) o x c1 hc1 with
                ⟨c', hc', hobj'⟩ | ⟨hnone1, hxeq⟩
              · left
                refine ⟨c', ?_, hobj'.trans hobj1⟩
                rw [hInveq]
                exact hc'
              · right
                refine ⟨?_, ?_, ?_⟩
                · rw [hInveq]
                  exact hnone1
                · have hx_o : x = o := hxeq
                  have hlookO :
                      s.snk.base.refs.inv.heap.lookup o = some c := by
                    simpa [hx_o] using hlook
                  have hlook1 :
                      (s.snk.base.refs.inv.retainCachedModel obj).heap.lookup o =
                        some c :=
                    retainCachedModel_lookup_ne_local s.snk.base.refs.inv
                      obj o c hno hlookO
                  have hnoneO :
                      ((s.snk.base.refs.inv.retainCachedModel obj).releaseOne o).heap.lookup o =
                        none := by
                    simpa [hx_o] using hnone1
                  obtain ⟨himmFalse, hleRef⟩ :=
                    releaseOne_heap_lookup_self_eq_none_local
                      (s := s.snk.base.refs.inv.retainCachedModel obj)
                      (o := o) (c := c) hlook1 hnoneO
                  have hmemOld : o ∈ s.keyCache.ids :=
                    keyCacheStoreOld_mem_ids_local
                      hinv.keyCacheValid.table_len hold
                  have hlow : 1 ≤ s.snk.base.refs.inv.owned.occurs o := by
                    have hpos : 0 < s.keyCache.ids.occurs o :=
                      List.occurs_pos_of_mem hmemOld
                    have hbound := hinv.keyCacheValid.owned_bound o
                    omega
                  have hup : s.snk.base.refs.inv.owned.occurs o ≤ 1 := by
                    have hmsSafe : Invocation.MultiSafe S s.snk.base.refs.inv :=
                      hinv.keyCacheValid.multi_safe
                    have hpre := List.all_eq_true.mp hmsSafe.2.2.2.2
                      (o, c) (Heap.mem_of_lookup hlookO)
                    rw [decide_eq_true_eq] at hpre
                    rcases hpre with hle | himm
                    · have hle' : s.snk.base.refs.inv.heap.edgeCount o +
                          s.snk.base.refs.inv.owned.occurs o ≤ c.refcnt := by
                        unfold Invocation.referenceCountMulti at hle
                        rw [Invocation.multiplicity_eq_occurs] at hle
                        exact hle
                      omega
                    · rw [himmFalse] at himm
                      cases himm
                  have hone : s.snk.base.refs.inv.owned.occurs o = 1 := by
                    omega
                  rw [hx_o]
                  exact hone
                · exact ⟨o, rfl, hxeq⟩
    have hinvOut := parserInv_update_inv_kc (S := S) hinv hms hvalid hcomb
    exact ⟨hinvOut, rfl, rfl, rfl, rfl, rfl, rfl, hen, hmiss, htd, hslen, htlen,
      rfl, rfl, rfl, rfl, hheap⟩

theorem witness_sourceStringEffects_newAscii :
    let s0 := witnessDocState [0x22, 0x61, 0x22] 0
    ParserInv sampleSingletons s0 ∧
    ∃ (s' : ParserState) (o : ObjId) (ps : PyStr),
      (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii s0 [0x61] =
          .ok (s', o) ∧
      ParserNewAsciiStringOk sampleSingletons dictEnv s0 s' [0x61] o ∧
      ParserInv sampleSingletons s' ∧
      CellIs s'.snk.base.refs.inv o (.str ps) ∧
      ps.codePoints = [0x61] ∧
      s'.doc = s0.doc ∧ s'.i = s0.i := by
  let s0 := witnessDocState [0x22, 0x61, 0x22] 0
  have h0 : ParserInv sampleSingletons s0 :=
    witnessDocState_parserInv [0x22, 0x61, 0x22] 0 (by decide)
  let st : PyStr := ⟨.ascii, [0x61]⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  let cell : Cell :=
    { gen := 0,
      extent := unicodeDataOffset dictEnv.layout.unicode .ascii + 1,
      bytes := fun j =>
        if j = unicodeDataOffset dictEnv.layout.unicode .ascii then 0x61 else 0,
      init := fun j => decide (j < unicodeDataOffset dictEnv.layout.unicode .ascii + 1),
      refs := 0, borrows := 0, owner := .cpython }
  let mem : Mem := parserMemOverlayCell s0.mem 9 cell
  let sinkA : FusedDomState :=
    { base :=
        { refs := { inv := t, cache := [], stack := [], root := none }
          stackCap := fusedInlineNodes
          onHeap := false
          frames := []
          pending := none
          scratch := ScratchState.empty
          keyCache := none
          cacheEnabled := true }
      stackPtr := none
      cachePtr := none
      cacheElemSize := 0 }
  let s' : ParserState :=
    { s0 with
      snk := sinkA,
      mem := mem }
  have overlay_wf : ∀ (m : Mem) (id : AllocId) (c : Cell),
      m.WF → (parserMemOverlayCell m id c).WF := by
    intro m id c hm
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
  have hmemWF : mem.WF := overlay_wf s0.mem 9 cell h0.dom.wf
  have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
  have hlookNone : sampleInvocation.heap.lookup 9 = none :=
    Heap.lookup_eq_none_of_not_mem_objects hfresh
  have hlook9 : t.heap.lookup 9 =
      some { obj := .str st, refcnt := 1, immortal := false } := by
    rw [show t.heap = sampleInvocation.heap ++
      [(9, { obj := .str st, refcnt := 1, immortal := false })] from rfl]
    rw [Heap.lookup_append_of_none hlookNone]
    simp
  have hcellIs : CellIs t 9 (.str st) :=
    ⟨{ obj := .str st, refcnt := 1, immortal := false }, hlook9, rfl⟩
  have hpost : (unicodeNew dictEnv).postOk sampleInvocation
      [.num (1 : Int), .num (0x7F : Int)] (.newRef 9) [] t := by
    unfold unicodeNew
    dsimp only
    refine ⟨9, [0x61], ?_, ?_, rfl, rfl, ?_⟩
    · decide
    · intro c hc
      simp at hc
      subst hc
      decide
    · simp [t, st, StrKind.ofMaxChar]
  have hnew : UnicodeNewSuccess dictEnv sampleInvocation t
      (1 : Int) (0x7F : Int) (.newRef 9) [] 9 st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := by
        unfold StrKind.ofMaxChar
        simp [st]
      bound := by
        intro c hc
        have hc' : c = 0x61 := by simpa [st] using hc
        subst hc'
        decide }
  have hmulti : Invocation.MultiSafe sampleSingletons t :=
    unicodeNewSuccess_multiSafe witness_sampleInvocation_multiSafe hnew (by decide)
  have hstor : UnicodeStorageAt dictEnv.layout.unicode mem
      (unicodeAllocPtr 9)
      (unicodeDataOffset dictEnv.layout.unicode .ascii)
      (unicodeUnitSize .ascii) 1 := by
    refine ⟨cell, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mem, parserMemOverlayCell, unicodeAllocPtr, cell]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [cell, unicodeUnitSize] <;> omega
  have hcontent : UnicodeStorageContent dictEnv.layout.unicode mem 9 st := by
    intro i hi
    have hi0 : i = 0 := by
      simp [st] at hi
      omega
    subst hi0
    unfold memNat
    have hcellLook : mem.cells (unicodeAllocPtr 9).prov.id = some cell := by
      simp [mem, parserMemOverlayCell, cell, unicodeAllocPtr]
    rw [hcellLook]
    simp [cell, st, unicodeAllocPtr, unicodeUnitSize, Cell.bytesNat,
      Cell.toAlloc, Zjson.Semantics.Model.Ptr.bytesNat] <;> decide
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s0 s' 9 st := by
    refine ⟨cell, ?_, ?_, hmemWF, ?_, rfl, rfl, ?_, hcontent⟩
    · simp [s0, witnessDocState, witnessState, memOfBytes]
    · rfl
    · intro id hid
      have hne : id ≠ (9 : ObjId) := hid
      simp [s', mem, parserMemOverlayCell, hne]
    · simpa [s', mem, st] using hstor
  have hs' : s' = { s0 with snk := sinkA, mem := mem } := rfl
  have hs'mem : s'.mem = mem := rfl
  have hs'snk : s'.snk = sinkA := rfl
  have hdomA : FusedDomInv sampleSingletons mem sinkA := by
    refine ⟨hmemWF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hmulti, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro o
        change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
          rootOccurs (none : Option ObjId) o ≤ t.owned.occurs o
        unfold rootOccurs
        rw [Option.toList_none]
        change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
          ([] : List ObjId).occurs o ≤ t.owned.occurs o
        simp [List.occurs]
      · simp [sinkA]
      · show fusedInlineNodes ≤ maxUsize
        decide
      · simp [sinkA]
      · intro f hf
        simp [sinkA] at hf
      · show ScratchState.empty.WF mem
        simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        simp [sinkA] at hkc
    · simp [sinkA, List.Pairwise]
    · intro hon
      simp [sinkA] at hon
    · intro _
      exact ⟨rfl, Or.inr rfl⟩
    · refine ⟨?_, ?_⟩
      · simp [sinkA]
      · intro kc hkc
        simp [sinkA] at hkc
    · rfl
    · intro o
      simp [sinkA, FusedDomState.trackedOccurs, FusedDomState.trackedIds,
        FusedRefs.stackIds, rootOccurs, List.occurs]
    · intro sp cp hsp hcp
      simp [sinkA] at hsp
    · intro sp q hsp hq
      simp [sinkA] at hsp
    · intro cp q hcp hq
      simp [sinkA] at hcp
  have hinv' : ParserInv sampleSingletons s' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s'.n = s'.doc.size
      simpa [s', s0, witnessDocState, witnessState] using h0.docShape
    · show s'.i ≤ s'.n
      simpa [s', s0, witnessDocState, witnessState] using h0.cursorBound
    · show ParserRefusalWellFormed s'
      have hrf := h0.refusalWellFormed
      unfold ParserRefusalWellFormed at hrf ⊢
      simpa [s', s0, witnessDocState, witnessState, sinkA, mem] using hrf
    · show FusedDomInv sampleSingletons s'.mem s'.snk
      rw [hs'mem, hs'snk]
      exact hdomA
    · show KeyCacheValid sampleSingletons s'.keyCache s'.snk.base.refs.inv
      have hids := witness_keyCache_initial
      have hinitValid : KeyCacheValid sampleSingletons initialKeyCache t :=
        initialKeyCache_valid (S := sampleSingletons) hmulti
      simpa [s', s0, witnessDocState, witnessState, sinkA] using hinitValid
    · intro o
      show s'.snk.trackedOccurs o + s'.keyCache.ids.occurs o ≤
        s'.snk.base.refs.inv.owned.occurs o
      have htr0 : s'.snk.trackedOccurs o = 0 := by
        simp [s', sinkA, FusedDomState.trackedOccurs, FusedDomState.trackedIds,
          FusedRefs.stackIds, rootOccurs, List.occurs]
      have hids0 : s'.keyCache.ids.occurs o = 0 := by
        have hids := witness_keyCache_initial
        rcases hids with ⟨_, _, _, _, _, hidsEq, _⟩
        simp [s', s0, witnessDocState, witnessState, hidsEq, List.occurs]
      rw [htr0, hids0]
      exact Nat.zero_le _
  have hok : ParserNewAsciiStringOk sampleSingletons dictEnv s0 s' [0x61] 9 := by
    refine ⟨.newRef 9, [], st, hnew, rfl, rfl, ?len, ?cps, ?bound, hcellIs,
      hmulti, hwrite, hinv', rfl, rfl, rfl, rfl, rfl, rfl, ?frame⟩
    · simp [st]
    · simp [st]
    · intro b hb
      have hb' : b = 0x61 := by simpa using hb
      subst hb'
      decide
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have choose_ok : ∀ {P : ParserState → ObjId → Prop} {s : ParserState},
      (h : ∃ s' o, P s' o) →
      ∃ s' o, chooseEffectCall P s = .ok (s', o) ∧ P s' o := by
    intro P s hex
    have hspec := Classical.choose_spec hex
    have hPspec : P (Classical.choose hex) (Classical.choose hspec) :=
      Classical.choose_spec hspec
    refine ⟨Classical.choose hex, Classical.choose hspec, ?_, hPspec⟩
    unfold chooseEffectCall
    rw [dif_pos hex]
  have hexists : ∃ s' o, ParserNewAsciiStringOk sampleSingletons dictEnv
      s0 s' [0x61] o := ⟨s', 9, hok⟩
  obtain ⟨sChosen, oChosen, hcall, hrel⟩ :=
    choose_ok (P := fun s' o =>
      ParserNewAsciiStringOk sampleSingletons dictEnv s0 s' [0x61] o) hexists
  have hcall' : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii
      s0 [0x61] = .ok (sChosen, oChosen) := by
    simpa [sourceStringEffects] using hcall
  rcases hrel with ⟨r, out, ps, hsuccess, hr, hkind, hlen, hcps, hbound,
    hpscell, hpsmulti, hpwrite, hpinv, hpi, href, hsaw, hkc, hcacheOn,
    hframes, hframe⟩
  have hpwriteCopy := hpwrite
  rcases hpwrite with ⟨_, _, _, _, _, hdoc, _, _, _⟩
  refine ⟨h0, sChosen, oChosen, ps, hcall', ?_, hpinv, hpscell, ?_, hdoc, hpi⟩
  · exact ⟨r, out, ps, hsuccess, hr, hkind, hlen, hcps, hbound,
      hpscell, hpsmulti, hpwriteCopy, hpinv, hpi, href, hsaw, hkc, hcacheOn,
      hframes, hframe⟩
  · simpa using hcps

theorem witness_sourceStringEffects_cache :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let eff := sourceStringEffects sampleSingletons m1Alloc dictEnv
    ∃ (out : Option ObjId × ParserState) (s1 : ParserState),
      eff.cacheLookup s0 [0x61] 1 = out ∧
      out.1 = none ∧
      eff.cacheStore out.2 [0x61] 1 3 = s1 ∧
      ParserInv sampleSingletons s1 ∧
      s1.doc = s0.doc ∧ s1.n = s0.n := by
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  let eff := sourceStringEffects sampleSingletons m1Alloc dictEnv
  have h0 : ParserInv sampleSingletons s0 := by
    simpa [s0] using witness_initial_parserInv
  let kc0 := recordKeyCacheMiss initialKeyCache
  let sLook := { s0 with keyCache := kc0 }
  let inv1 := sampleInvocation.retainCachedModel 3
  let kc1 := keyCacheSetSingle kc0 97 3
  let sink1 : FusedDomState :=
    { base :=
        { refs := { inv := inv1, cache := [], stack := [], root := none }
          stackCap := fusedInlineNodes
          onHeap := false
          frames := []
          pending := none
          scratch := ScratchState.empty
          keyCache := none
          cacheEnabled := true }
      stackPtr := none
      cachePtr := none
      cacheElemSize := 0 }
  let s1 : ParserState :=
    { sLook with
      keyCache := kc1,
      snk := { sLook.snk with
        base := { sLook.snk.base with
          refs := { sLook.snk.base.refs with inv := inv1 } } } }
  have hinit : initialKeyCache.single.getD (0x61 : Nat) none = none := by
    unfold initialKeyCache
    rw [List.getD_eq_getElem?_getD]
    simp [keyCacheSingleLen, List.getElem?_replicate]
  have hinit97 : initialKeyCache.single.getD 97 none = none := by
    simpa using hinit
  have hlk : keyCacheLookup initialKeyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) := by
    refine keyCacheLookup_single_miss (kc := initialKeyCache)
      (bytes := [0x61]) (b := 0x61) (rest := []) ?_ rfl (by decide) ?_
    · rfl
    · simpa using hinit97
  have hlookL : keyCacheLookupInv s0 [0x61] 1 = (none, sLook) := by
    simp [keyCacheLookupInv, s0, witnessState, sLook, kc0, hlk]
  have hlook : eff.cacheLookup s0 [0x61] 1 = (none, sLook) := by
    simp [eff, sourceStringEffects, hlookL]
  have hgate : ¬ (kc0.enabled = false ∨ keyCacheMaxLen < 1) := by
    simp [kc0, recordKeyCacheMiss, initialKeyCache, keyCacheMissBudget,
      keyCacheMaxLen]
  have hold : kc0.single.getD 97 none = none := by
    simpa [kc0, recordKeyCacheMiss] using hinit97
  have hold' : kc0.single[97]?.getD none = none := by
    rw [← List.getD_eq_getElem?_getD]
    exact hold
  have hstore : keyCacheStore kc0 sampleInvocation [0x61] 1 3 =
      (kc1, inv1) := by
    unfold keyCacheStore kc1 inv1
    rw [if_neg hgate]
    have hb : (0x61 : UInt8).toNat < 128 := by decide
    have hb97 : (0x61 : UInt8).toNat = 97 := by decide
    dsimp only
    simp [hb, hb97, hold']
  have hsinv : sLook.snk.base.refs.inv = sampleInvocation := by
    simp [sLook, s0, witnessState, witnessRootSink, witnessSink]
  have hstore' : eff.cacheStore sLook [0x61] 1 3 = s1 := by
    have hsinv0 : s0.snk.base.refs.inv = sampleInvocation := by
      simpa [sLook] using hsinv
    simp [eff, sourceStringEffects, sLook, s1, hstore, hsinv0]
  have hlookContract := keyCacheLookupInv_contract (S := sampleSingletons)
    (s := s0) (bytes := [0x61]) (len := 1) h0 (by decide)
  dsimp only at hlookContract
  rw [hlookL] at hlookContract
  have hinvLook : ParserInv sampleSingletons sLook := hlookContract.1
  have hpost := keyCacheStore_contract (S := sampleSingletons)
    (kc := kc0) (inv := sampleInvocation) (bytes := [0x61]) (len := 1)
    (obj := 3) hinvLook.keyCacheValid (by decide)
    (by intro _ _; decide) (by intro _ _; decide)
  unfold KeyCacheStorePost at hpost
  rw [hstore] at hpost
  have hkcValid : KeyCacheValid sampleSingletons kc1 inv1 := hpost.1
  have hinv1MS : Invocation.MultiSafe sampleSingletons inv1 := hkcValid.multi_safe
  have hs1mem : s1.mem = Mem.empty := rfl
  have hs1snk : s1.snk = sink1 := by
    simp [s1, sLook, s0, witnessState, witnessRootSink, witnessSink, kc0,
      sink1, kc1, inv1]
  have hdom1 : FusedDomInv sampleSingletons Mem.empty sink1 := by
    refine ⟨Mem.empty_WF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hinv1MS, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro o
        change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
          rootOccurs (none : Option ObjId) o ≤ inv1.owned.occurs o
        unfold rootOccurs
        rw [Option.toList_none]
        change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
          ([] : List ObjId).occurs o ≤ inv1.owned.occurs o
        simp [List.occurs]
      · simp [sink1]
      · show fusedInlineNodes ≤ maxUsize
        decide
      · simp [sink1]
      · intro f hf
        simp [sink1] at hf
      · show ScratchState.empty.WF Mem.empty
        simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        simp [sink1] at hkc
    · simp [sink1, List.Pairwise]
    · intro hon
      simp [sink1] at hon
    · intro _
      exact ⟨rfl, Or.inr rfl⟩
    · refine ⟨?_, ?_⟩
      · simp [sink1]
      · intro kc hkc
        simp [sink1] at hkc
    · rfl
    · intro o
      simp [sink1, FusedDomState.trackedOccurs, FusedDomState.trackedIds,
        FusedRefs.stackIds, rootOccurs, List.occurs]
    · intro sp cp hsp hcp
      simp [sink1] at hsp
    · intro sp q hsp hq
      simp [sink1] at hsp
    · intro cp q hcp hq
      simp [sink1] at hcp
  have hinv1 : ParserInv sampleSingletons s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s1.n = s1.doc.size
      have hdoc : s1.doc = s0.doc := rfl
      have hn : s1.n = s0.n := rfl
      rw [hn, hdoc]
      exact h0.docShape
    · show s1.i ≤ s1.n
      have hi : s1.i = s0.i := rfl
      have hn : s1.n = s0.n := rfl
      rw [hi, hn]
      exact h0.cursorBound
    · show ParserRefusalWellFormed s1
      have hrf := h0.refusalWellFormed
      unfold ParserRefusalWellFormed at hrf ⊢
      simpa [s1, sLook, s0, witnessState, witnessRootSink, witnessSink,
        kc0, kc1, inv1] using hrf
    · show FusedDomInv sampleSingletons s1.mem s1.snk
      rw [hs1mem, hs1snk]
      exact hdom1
    · show KeyCacheValid sampleSingletons s1.keyCache s1.snk.base.refs.inv
      exact hkcValid
    · intro o
      show s1.snk.trackedOccurs o + s1.keyCache.ids.occurs o ≤
        s1.snk.base.refs.inv.owned.occurs o
      have htr0 : s1.snk.trackedOccurs o = 0 := by
        simp [s1, sLook, s0, witnessState, witnessRootSink, witnessSink,
          kc0, kc1, inv1, FusedDomState.trackedOccurs,
          FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs,
          List.occurs]
      rw [htr0, Nat.zero_add]
      exact hkcValid.owned_bound o
  exact ⟨(none, sLook), s1, hlook, rfl, hstore', hinv1, rfl, rfl⟩

end Zjson.ParserProof.FusedRefinement
