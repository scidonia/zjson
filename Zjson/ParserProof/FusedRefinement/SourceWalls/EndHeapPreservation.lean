/-
Heap-object preservation for container-close outcomes (`Fused.end`).
The existing `FusedEndDenotes` outcomes can release child references, allocate
fresh list/dict cells, and install payloads into those fresh cells, but they
never mutate the payload of an old cell that survives.  Likewise, a cell that
is still tracked by the receiver after the outcome must still exist and carry
the same payload.
-/
import Zjson.MemoryBridge.FusedDomEndContracts
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
namespace Zjson.ParserProof.FusedRefinement
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
/-- Surviving cells keep their payload object. -/
def HeapPayloadSame (h h' : Heap) : Prop :=
  ∀ (x : ObjId) (c c' : HeapObject),
    h.lookup x = some c -> h'.lookup x = some c' -> c'.obj = c.obj
/-- Per-id preservation: no resurrection from absence, and any surviving cell
keeps its payload object. -/
def HeapPointPreserved (x : ObjId) (h h' : Heap) : Prop :=
  (h.lookup x = none -> h'.lookup x = none) ∧
  (∀ c : HeapObject, h.lookup x = some c ->
    h'.lookup x = none ∨
      ∃ c' : HeapObject, h'.lookup x = some c' ∧ c'.obj = c.obj)
theorem HeapPointPreserved.refl (h : Heap) (x : ObjId) :
    HeapPointPreserved x h h := by
  constructor
  · intro hn; exact hn
  · intro c hl; exact Or.inr ⟨c, hl, rfl⟩
theorem HeapPointPreserved.trans {x : ObjId} {h1 h2 h3 : Heap}
    (h12 : HeapPointPreserved x h1 h2) (h23 : HeapPointPreserved x h2 h3) :
    HeapPointPreserved x h1 h3 := by
  constructor
  · intro hn
    exact h23.1 (h12.1 hn)
  · intro c hl
    rcases h12.2 c hl with hnone | ⟨c1, hl1, ho1⟩
    · exact Or.inl (h23.1 hnone)
    · rcases h23.2 c1 hl1 with hnone | ⟨c2, hl2, ho2⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨c2, hl2, ho2.trans ho1⟩
theorem HeapPointPreserved.payload {x : ObjId} {h h' : Heap}
    (hp : HeapPointPreserved x h h') {c c' : HeapObject}
    (hl : h.lookup x = some c) (hl' : h'.lookup x = some c') :
    c'.obj = c.obj := by
  rcases hp.2 c hl with hnone | ⟨c1, hl1, ho1⟩
  · rw [hnone] at hl'; cases hl'
  · rw [hl1] at hl'
    injection hl' with hcc
    rw [<- hcc]
    exact ho1
private theorem HeapPointPreserved.toPayload {h h' : Heap}
    (hp : ∀ x : ObjId, HeapPointPreserved x h h') : HeapPayloadSame h h' := by
  intro x c c' hl hl'
  exact (hp x).payload hl hl'
private theorem HeapPointPreserved.of_other {h h' : Heap} {x y : ObjId}
    (hxy : x ≠ y) (hlook : h.lookup x = h'.lookup x) :
    HeapPointPreserved x h h' := by
  constructor
  · intro hn; rw [<- hlook]; exact hn
  · intro c hl
    exact Or.inr ⟨c, by rw [<- hlook]; exact hl, rfl⟩
private theorem heapPointPreserved_modify (h : Heap) (o : ObjId)
    (f : HeapObject -> HeapObject) (hf : ∀ e, (f e).obj = e.obj) (x : ObjId) :
    HeapPointPreserved x h (h.modify o f) := by
  constructor
  · intro hn
    rw [Heap.lookup_modify_map]
    rw [hn]
    rfl
  · intro c hl
    rw [Heap.lookup_modify_map_some h o f hl]
    by_cases hx : x = o
    · subst hx
      simp only [if_true]
      exact Or.inr ⟨f c, rfl, hf c⟩
    · simp only [if_neg hx]
      exact Or.inr ⟨c, rfl, rfl⟩
private theorem heapPointPreserved_modify_of_ne (h : Heap) (o : ObjId)
    (f : HeapObject -> HeapObject) (x : ObjId) (hx : x ≠ o) :
    HeapPointPreserved x h (h.modify o f) := by
  constructor
  · intro hn
    rw [Heap.lookup_modify_of_ne h o f hx]
    exact hn
  · intro c hl
    rw [Heap.lookup_modify_of_ne h o f hx]
    exact Or.inr ⟨c, hl, rfl⟩
private theorem heapPointPreserved_incRef (h : Heap) (o x : ObjId) :
    HeapPointPreserved x h (h.incRef o) := by
  unfold Heap.incRef
  exact heapPointPreserved_modify h o
    (fun e => { e with refcnt := e.refcnt + 1 }) (fun e => rfl) x
private theorem heapPointPreserved_decRef (h : Heap) (o x : ObjId) :
    HeapPointPreserved x h (h.decRef o) := by
  unfold Heap.decRef
  exact heapPointPreserved_modify h o
    (fun e => { e with refcnt := e.refcnt - 1 }) (fun e => rfl) x
private theorem heapPointPreserved_dropEdge (h : Heap) (o x : ObjId) :
    HeapPointPreserved x h (h.dropEdge o) := by
  unfold Heap.dropEdge
  cases hd : h.lookup o with
  | none =>
      simp only [hd]
      exact HeapPointPreserved.refl h x
  | some e =>
      simp only [hd]
      by_cases him : e.immortal = true
      · rw [if_pos him]
        exact HeapPointPreserved.refl h x
      · rw [if_neg him]
        by_cases hle : e.refcnt ≤ 1
        · rw [if_pos hle]
          constructor
          · intro hn
            by_cases hx : x = o
            · subst x
              exact Heap.lookup_eraseId_self h o
            · rw [Heap.lookup_eraseId_of_ne h hx]
              exact hn
          · intro c hl
            by_cases hx : x = o
            · subst x
              left
              exact Heap.lookup_eraseId_self h o
            · rw [Heap.lookup_eraseId_of_ne h hx]
              exact Or.inr ⟨c, hl, rfl⟩
        · rw [if_neg hle]
          exact heapPointPreserved_decRef h o x
private theorem invocation_releaseOne_pointPreserved (s : Invocation) (o x : ObjId) :
    HeapPointPreserved x s.heap (s.releaseOne o).heap := by
  change HeapPointPreserved x s.heap (s.heap.dropEdge o)
  exact heapPointPreserved_dropEdge s.heap o x
private theorem releaseOneAll_pointPreserved (s : Invocation) (ids : List ObjId)
    (x : ObjId) :
    HeapPointPreserved x s.heap (releaseOneAll s ids).heap := by
  induction ids generalizing s with
  | nil => exact HeapPointPreserved.refl s.heap x
  | cons id rest ih =>
      change HeapPointPreserved x s.heap
        (releaseOneAll (s.releaseOne id) rest).heap
      exact (invocation_releaseOne_pointPreserved s id x).trans
        (ih (s.releaseOne id))
private theorem invocation_raise_pointPreserved (s : Invocation) (e : PyErr) (x : ObjId) :
    HeapPointPreserved x s.heap (s.raise e).heap := by
  simpa [Invocation.raise] using HeapPointPreserved.refl s.heap x
private theorem invocation_alloc_pointPreserved_of_ne (s : Invocation) (o : ObjId)
    (obj : PyObject) (x : ObjId) (hx : x ≠ o) :
    HeapPointPreserved x s.heap (s.alloc o obj).heap := by
  constructor
  · intro hn
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none hn]
    simp [hx]
  · intro c hl
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_some hl
      (o, { obj := obj, refcnt := 1, immortal := false })]
    exact Or.inr ⟨c, rfl, rfl⟩
private theorem allocPost_payload {s t : Invocation} {k : PyObject}
    {r : ApiResult} (h : AllocPost s k r t) :
    HeapPayloadSame s.heap t.heap := by
  rcases h with ⟨o, hr, hnotmem, hnotOwn, hnotBor, ht⟩
  subst t
  intro x c c' hl hl'
  unfold Invocation.alloc at hl'
  have happ := Heap.lookup_append_of_some hl
    (o, { obj := k, refcnt := 1, immortal := false })
  rw [happ] at hl'
  injection hl' with hcc
  rw [hcc]
private theorem heapPointPreserved_dictInsert_of_ne (h : Heap) (d k v : ObjId)
    {x : ObjId} (hx : x ≠ d) :
    HeapPointPreserved x h (h.dictInsert d k v) := by
  unfold Heap.dictInsert
  exact ((heapPointPreserved_modify_of_ne h d _ x hx).trans
    (heapPointPreserved_incRef (h.modify d _) k x)).trans
    (heapPointPreserved_incRef ((h.modify d _).incRef k) v x)
private theorem heapPointPreserved_dictReplace_of_ne (h : Heap) (d k v : ObjId)
    {x : ObjId} (hx : x ≠ d) :
    HeapPointPreserved x h (h.dictReplace d k v) := by
  unfold Heap.dictReplace
  cases hd : h.lookup d with
  | none =>
      simp only [hd]
      exact HeapPointPreserved.refl h x
  | some c =>
      simp only [hd]
      cases hobj : c.obj with
      | dict es =>
          simp only [hobj]
          let p := List.replaceKey es k v
          have hmod : HeapPointPreserved x h
              (h.modify d (fun e => { e with obj := .dict p.1 })) :=
            heapPointPreserved_modify_of_ne h d _ x hx
          have hinc1 : HeapPointPreserved x
              (h.modify d (fun e => { e with obj := .dict p.1 }))
              ((h.modify d (fun e => { e with obj := .dict p.1 })).incRef k) :=
            heapPointPreserved_incRef _ k x
          cases hp : p.2 with
          | none =>
              simp only [hp]
              exact (hmod.trans hinc1).trans
                (heapPointPreserved_incRef _ v x)
          | some ov =>
              simp only [hp]
              exact hmod.trans
                ((heapPointPreserved_incRef
                  (h.modify d (fun e => { e with obj := .dict p.1 })) v x).trans
                  (heapPointPreserved_dropEdge
                    ((h.modify d (fun e => { e with obj := .dict p.1 })).incRef v)
                    ov x))
      | _ =>
          simp only [hobj]
          exact HeapPointPreserved.refl h x
private theorem invocation_dictUpsert_pointPreserved_of_ne (s : Invocation)
    (d k v : ObjId) {x : ObjId} (hx : x ≠ d) :
    HeapPointPreserved x s.heap (s.dictUpsert d k v).heap := by
  unfold Invocation.dictUpsert
  cases hd : s.heap.lookup d with
  | none =>
      simp only [hd]
      exact HeapPointPreserved.refl s.heap x
  | some c =>
      simp only [hd]
      cases hobj : c.obj with
      | dict es =>
          simp only [hobj]
          cases hfind : s.heap.findKeyEqualB es k with
          | none =>
              simp only [hfind]
              exact heapPointPreserved_dictInsert_of_ne s.heap d k v hx
          | some old =>
              simp only [hfind]
              exact heapPointPreserved_dictReplace_of_ne s.heap d old v hx
      | _ =>
          simp only [hobj]
          exact HeapPointPreserved.refl s.heap x
private theorem listInstall_pointPreserved_of_ne (s : Invocation) (l : ObjId)
    (slots : List (Option ObjId)) {x : ObjId} (hx : x ≠ l) :
    HeapPointPreserved x s.heap (listInstall s l slots).heap := by
  unfold listInstall
  exact heapPointPreserved_modify_of_ne s.heap l _ x hx
private theorem releaseInlinePair_pointPreserved {s t : Invocation} {k v : ObjId}
    (h : ReleaseInlinePair s t k v) (x : ObjId) :
    HeapPointPreserved x s.heap t.heap := by
  rw [h.k_then_v]
  exact (invocation_releaseOne_pointPreserved s k x).trans
    (invocation_releaseOne_pointPreserved (s.releaseOne k) v x)
private theorem dictLoopTrace_pointPreserved {E : Env} {S : Singletons} {d : ObjId}
    {s0 sf : Invocation} {pairs : List (ObjId × ObjId)}
    {out : List (Option ObjId)} {x : ObjId} (hx : x ≠ d)
    (htr : DictLoopTrace E S d s0 pairs sf out) :
    HeapPointPreserved x s0.heap sf.heap := by
  induction htr with
  | nil s => exact HeapPointPreserved.refl s.heap x
  | success s0 s1 s2 sf k v cached h rest outRest hcache hhash hpre hset hrel hp hr ih =>
      rcases hset with ⟨rK, outK, hset⟩
      unfold dictSetItemKnownHash at hset
      dsimp only at hset
      rcases hset with ⟨_, hpost⟩
      unfold DictSetPost at hpost
      subst s1
      have h01 := invocation_dictUpsert_pointPreserved_of_ne s0 d k v hx
      have h12 := releaseInlinePair_pointPreserved hrel x
      have h1 : HeapPointPreserved x s0.heap s2.heap := h01.trans h12
      exact h1.trans ih
  | hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      unfold objectHash at hpostHash
      dsimp only at hpostHash
      rcases hpostHash with ⟨_, _, _, hs1⟩
      rw [hs1]
      exact (invocation_raise_pointPreserved s0 _ x).trans
        (invocation_releaseOne_pointPreserved (s0.raise _) d x)
  | setFail s0 s1 k v rest h rK outK e hpostSet hp =>
      unfold dictSetItemKnownHash at hpostSet
      dsimp only at hpostSet
      rcases hpostSet with ⟨_, _, _, hs1⟩
      rw [hs1]
      exact (invocation_raise_pointPreserved s0 _ x).trans
        (invocation_releaseOne_pointPreserved (s0.raise _) d x)
theorem newListFromRefsDenotes_point {E : Env} {s t : Invocation}
    {slots : List (Option ObjId)} {r : ApiResult}
    (h : newListFromRefsDenotes E s slots r t) {x : ObjId}
    (hold : s.heap.lookup x ≠ none) :
    HeapPointPreserved x s.heap t.heap := by
  rcases h with ⟨out, e, hpost⟩ | ⟨out, l, t0, hok, hfresh, hnotin, ht, hr⟩
  · unfold listNew at hpost
    dsimp only at hpost
    rcases hpost with ⟨_, _, _, ht⟩
    rw [ht]
    exact invocation_raise_pointPreserved s _ x
  · unfold listNew at hok
    dsimp only at hok
    rcases hok with ⟨halloc, hout⟩
    rcases halloc with ⟨o, hr, hnotmem, hnotOwn, hnotBor, ht0⟩
    injection hr with hor
    subst o
    subst t0
    have hxl : x ≠ l := by
      intro hx; subst x
      rw [Heap.lookup_eq_none_of_not_mem_objects hnotmem] at hold
      exact hold rfl
    have h01 := invocation_alloc_pointPreserved_of_ne s l (.list []) x hxl
    rw [ht]
    have h12 := listInstall_pointPreserved_of_ne (s.alloc l (.list [])) l slots hxl
    exact h01.trans h12
private theorem NewDictCreationPost_alloc {E : Env} {s : Invocation}
    {pairs : List (ObjId × ObjId)} {d : ObjId} {t0 : Invocation}
    (h : NewDictCreationPost E s pairs d t0) :
    (d ∉ s.heap.objects ∧ d ∉ s.owned ∧ d ∉ s.borrowed) ∧
      t0 = s.alloc d (.dict []) := by
  rcases h with ⟨hpost, hown, hnot, hcell⟩
  rcases hpost with ⟨hmem, out, hpost⟩ | ⟨hmem, out, hpost⟩
  · unfold dictNew at hpost
    dsimp only at hpost
    rcases hpost with ⟨halloc, hout⟩
    rcases halloc with ⟨o, hr, hnotmem, hnotOwn, hnotBor, ht0⟩
    injection hr with hdo
    subst o
    exact ⟨⟨hnotmem, hnotOwn, hnotBor⟩, ht0⟩
  · unfold dictNewPresized at hpost
    dsimp only at hpost
    rcases hpost with ⟨halloc, hout⟩
    rcases halloc with ⟨o, hr, hnotmem, hnotOwn, hnotBor, ht0⟩
    injection hr with hdo
    subst o
    exact ⟨⟨hnotmem, hnotOwn, hnotBor⟩, ht0⟩
theorem newDictFromRefsDenotes_point {S : Singletons} {E : Env}
    {s t : Invocation} {slots : List (Option ObjId)} {r : ApiResult}
    {outSlots : List (Option ObjId)}
    (h : newDictFromRefsDenotes S E s slots r t outSlots) {x : ObjId}
    (hold : s.heap.lookup x ≠ none) :
    HeapPointPreserved x s.heap t.heap := by
  rcases h with ⟨out, e, hzero, hpost, hout⟩ | ⟨out, e, hnz, hpost, hout⟩ |
    ⟨sp, d, t0, t', out, hcreate, hkeys, htrace, hr, ht, hout⟩ |
    ⟨sp, pref, rest, k, v, d, t0, t', hpairs, hcreate, hkeys, htrace, hr, ht, hout⟩
  · simp only [dictNew] at hpost
    rcases hpost with ⟨_, _, _, ht⟩
    rw [ht]
    exact invocation_raise_pointPreserved s _ x
  · simp only [dictNewPresized] at hpost
    rcases hpost with ⟨_, _, _, ht⟩
    rw [ht]
    exact invocation_raise_pointPreserved s _ x
  · rcases NewDictCreationPost_alloc hcreate with ⟨⟨hnotmem, hnotOwn, hnotBor⟩, ht0⟩
    have hxd : x ≠ d := by
      intro hx; subst x
      rw [Heap.lookup_eq_none_of_not_mem_objects hnotmem] at hold
      exact hold rfl
    have hbuild : HeapPointPreserved x s.heap t0.heap := by
      rw [ht0]
      exact invocation_alloc_pointPreserved_of_ne s d (.dict []) x hxd
    have htr := dictLoopTrace_pointPreserved (d := d) (x := x) hxd htrace
    rw [ht]
    exact hbuild.trans htr
  · rcases NewDictCreationPost_alloc hcreate with ⟨⟨hnotmem, hnotOwn, hnotBor⟩, ht0⟩
    have hxd : x ≠ d := by
      intro hx; subst x
      rw [Heap.lookup_eq_none_of_not_mem_objects hnotmem] at hold
      exact hold rfl
    have hbuild : HeapPointPreserved x s.heap t0.heap := by
      rw [ht0]
      exact invocation_alloc_pointPreserved_of_ne s d (.dict []) x hxd
    have htr := dictLoopTrace_pointPreserved (d := d) (x := x) hxd htrace
    rw [ht]
    exact hbuild.trans htr
private theorem FusedEnsureDenotes_ok_inv_eq {A : AllocOp} {m me : Mem}
    {st es : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .ok es me) :
    es.base.refs.inv = st.base.refs.inv := by
  unfold FusedEnsureDenotes at h
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
    rfl
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
      rfl
    · rw [if_neg hinl] at h
      dsimp only at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none =>
          simp only [hg] at h
          cases h
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail m' =>
              simp only [hs] at h
              cases h
          | ok ptr len m1 =>
              cases ptr with
              | none =>
                  simp only [hs] at h
                  cases h
              | some p =>
                  simp only [hs] at h
                  cases h
                  rfl
theorem FusedPushDenotes_pointPreserved (A : AllocOp) (E : Env)
    (m : Mem) (st : FusedDomState) (value : Option ObjId)
    {st' : FusedDomState} {m' : Mem} (x : ObjId)
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    HeapPointPreserved x st.base.refs.inv.heap st'.base.refs.inv.heap := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    simpa [FusedDomState.setRoot] using HeapPointPreserved.refl st.base.refs.inv.heap x
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      simpa [FusedDomState.pushStack] using HeapPointPreserved.refl st.base.refs.inv.heap x
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [hE] at h
          cases value <;> cases h
      | ok es me =>
          simp only [hE] at h
          cases h
          have hinv := FusedEnsureDenotes_ok_inv_eq hE
          simpa [FusedDomState.pushStack, hinv] using
            HeapPointPreserved.refl st.base.refs.inv.heap x
private theorem FusedReleaseTruncate_pointPreserved (st : FusedDomState)
    (start len : Nat) (x : ObjId) :
    HeapPointPreserved x st.base.refs.inv.heap
      (fusedReleaseTruncate st start len).base.refs.inv.heap := by
  unfold fusedReleaseTruncate FusedDomState.releaseRangeDom
    FusedDomState.truncateStackDom
  simpa using releaseOneAll_pointPreserved st.base.refs.inv
    (rangeIds st.base.refs.stack start len) x
private theorem FusedPushDenotes_payload (A : AllocOp) (E : Env)
    (m : Mem) (st : FusedDomState) (value : Option ObjId)
    {st' : FusedDomState} {m' : Mem}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    HeapPayloadSame st.base.refs.inv.heap st'.base.refs.inv.heap := by
  intro x c c' hl hl'
  exact (FusedPushDenotes_pointPreserved A E m st value x h).payload hl hl'
private theorem FusedPushDenotes_error_pointPreserved (A : AllocOp) (E : Env)
    (m : Mem) (st : FusedDomState) (value : Option ObjId)
    {e : Fail} {st' : FusedDomState} {m' : Mem} (x : ObjId)
    (h : FusedPushDenotes A E m st value = .error e st' m') :
    HeapPointPreserved x st.base.refs.inv.heap st'.base.refs.inv.heap := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h; cases h
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h; cases h
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me => simp only [hE] at h; cases h
      | fail mf =>
          simp only [hE] at h
          cases value with
          | none =>
              cases h
              exact HeapPointPreserved.refl st.base.refs.inv.heap x
          | some o =>
              cases h
              change HeapPointPreserved x st.base.refs.inv.heap
                (st.base.refs.inv.releaseOne o).heap
              exact invocation_releaseOne_pointPreserved st.base.refs.inv o x
private theorem FusedPushDenotes_cases {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {value : Option ObjId} :
    (∃ st' m', FusedPushDenotes A E m st value = .ok st' m') ∨
    (∃ e st' m', FusedPushDenotes A E m st value = .error e st' m') := by
  cases h : FusedPushDenotes A E m st value with
  | ok st' m' => exact Or.inl ⟨st', m', rfl⟩
  | error e st' m' => exact Or.inr ⟨e, st', m', rfl⟩
private theorem popLastFrame_pointPreserved (st : FusedDomState) (x : ObjId) :
    HeapPointPreserved x st.base.refs.inv.heap
      (popLastFrame st).base.refs.inv.heap := by
  constructor
  · intro hn
    simpa [popLastFrame] using hn
  · intro c hl
    exact Or.inr ⟨c, by simpa [popLastFrame] using hl, rfl⟩
private theorem HeapPayloadSame.refl (h : Heap) : HeapPayloadSame h h := by
  intro x c c' hl hl'
  injection hl.symm.trans hl' with hcc
  rw [<- hcc]
private theorem push_ok_payload_from_point {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {value : Option ObjId} {st' : FusedDomState} {m' : Mem}
    {old : Heap} {x : ObjId}
    (hp : HeapPointPreserved x old st.base.refs.inv.heap)
    (hpush : FusedPushDenotes A E m st value = .ok st' m')
    {c c' : HeapObject}
    (hl : old.lookup x = some c)
    (hl' : st'.base.refs.inv.heap.lookup x = some c') :
    c'.obj = c.obj := by
  exact (hp.trans
    (FusedPushDenotes_pointPreserved A E m st value x hpush)).payload hl hl'
private theorem push_error_payload_from_point {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {value : Option ObjId} {e : Fail}
    {st' : FusedDomState} {m' : Mem} {old : Heap} {x : ObjId}
    (hp : HeapPointPreserved x old st.base.refs.inv.heap)
    (hpush : FusedPushDenotes A E m st value = .error e st' m')
    {c c' : HeapObject}
    (hl : old.lookup x = some c)
    (hl' : st'.base.refs.inv.heap.lookup x = some c') :
    c'.obj = c.obj := by
  exact (hp.trans
    (FusedPushDenotes_error_pointPreserved A E m st value x hpush)).payload hl hl'
private theorem FusedEndDenotes_payload_cases {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState} {isObject : Bool}
    {out : FusedEndResult}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st)
    (h : FusedEndDenotes S A E m st isObject out) :
    (∀ st' m', out = .ok st' m' ->
      HeapPayloadSame st.base.refs.inv.heap st'.base.refs.inv.heap) ∧
    (∀ e st' m', out = .error e st' m' ->
      HeapPayloadSame st.base.refs.inv.heap st'.base.refs.inv.heap) := by
  cases h with
  | depthBad hf =>
      constructor
      · intro st' m' hEq; cases hEq
      · intro e st' m' hEq
        injection hEq with he hstEq hmEq
        subst st'; subst m'
        exact HeapPayloadSame.refl st.base.refs.inv.heap
  | frameMismatch rest f hf hne =>
      constructor
      · intro st' m' hEq; cases hEq
      · intro e st' m' hEq
        injection hEq with he hstEq hmEq
        subst st'; subst m'
        exact HeapPayloadSame.refl st.base.refs.inv.heap
  | oddObject rest f hf hmatch hisObj hfailed hodd =>
      constructor
      · intro st' m' hEq; cases hEq
      · intro e st' m' hEq
        injection hEq with he hstEq hmEq
        subst st'; subst m'
        intro x c c' hl hl'
        have hl0 : st.base.refs.inv.heap.lookup x = some c' := by
          simpa [popLastFrame] using hl'
        injection hl.symm.trans hl0 with hcc
        rw [hcc]
  | frameFailed rest f hf hmatch hfailed hready =>
      have hpre : ∀ x : ObjId, HeapPointPreserved x st.base.refs.inv.heap
          (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)).base.refs.inv.heap := by
        intro x
        exact (popLastFrame_pointPreserved st x).trans
          (FusedReleaseTruncate_pointPreserved (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start) x)
      constructor
      · intro st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)) (value := none) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with hst hmem
          subst st'; subst m'
          exact push_ok_payload_from_point
            (st := fusedReleaseTruncate (popLastFrame st) f.start
              (st.base.refs.stack.length - f.start)) (hpre x) hpush hl hl'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
      · intro e st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)) (value := none) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) =
              .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with he hst hmem
          subst st'; subst m'
          exact push_error_payload_from_point
            (st := fusedReleaseTruncate (popLastFrame st) f.start
              (st.base.refs.stack.length - f.start)) (hpre x) hpush hl hl'
  | listOk rest f l t hf hobj hisObj hfailed hden =>
      have hlist : newListFromRefsDenotes E (popLastFrame st).base.refs.inv
          (((popLastFrame st).base.refs.stack.drop f.start).take
            (st.base.refs.stack.length - f.start)) (.newRef l) t := by
        simpa [FusedBuildListDenotes] using hden.2
      constructor
      · intro st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedBuildPre (popLastFrame st) t f.start) (value := some l) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newListFromRefsDenotes_point hlist hold
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedBuildPre (popLastFrame st) t f.start).base.refs.inv.heap :=
            (popLastFrame_pointPreserved st x).trans
              (by simpa [fusedBuildPre] using hpBuild)
          exact push_ok_payload_from_point
            (st := fusedBuildPre (popLastFrame st) t f.start)
            hpAll hpush hl hl'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
      · intro e st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedBuildPre (popLastFrame st) t f.start) (value := some l) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) =
              .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with he hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newListFromRefsDenotes_point hlist hold
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedBuildPre (popLastFrame st) t f.start).base.refs.inv.heap :=
            (popLastFrame_pointPreserved st x).trans
              (by simpa [fusedBuildPre] using hpBuild)
          exact push_error_payload_from_point
            (st := fusedBuildPre (popLastFrame st) t f.start)
            hpAll hpush hl hl'
  | listFail rest f t hf hobj hisObj hfailed hden hready =>
      have hlist : newListFromRefsDenotes E (popLastFrame st).base.refs.inv
          (((popLastFrame st).base.refs.stack.drop f.start).take
            (st.base.refs.stack.length - f.start)) .null t := by
        simpa [FusedBuildListDenotes] using hden.2
      constructor
      · intro st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedReleaseTruncate (fusedListFailNote st t) f.start
            (st.base.refs.stack.length - f.start)) (value := none) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newListFromRefsDenotes_point hlist hold
          have h0 : HeapPointPreserved x st.base.refs.inv.heap t.heap :=
            (popLastFrame_pointPreserved st x).trans hpBuild
          have hnote : HeapPointPreserved x t.heap
              (fusedListFailNote st t).base.refs.inv.heap := by
            simpa [fusedListFailNote, FusedDomState.noteInvDom]
              using HeapPointPreserved.refl t.heap x
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedReleaseTruncate (fusedListFailNote st t) f.start
                (st.base.refs.stack.length - f.start)).base.refs.inv.heap :=
            h0.trans (hnote.trans
              (FusedReleaseTruncate_pointPreserved (fusedListFailNote st t)
                f.start (st.base.refs.stack.length - f.start) x))
          exact (hpAll.trans
            (FusedPushDenotes_pointPreserved A E m
              (fusedReleaseTruncate (fusedListFailNote st t) f.start
                (st.base.refs.stack.length - f.start)) none x hpush)).payload hl hl'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
      · intro e st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedReleaseTruncate (fusedListFailNote st t) f.start
            (st.base.refs.stack.length - f.start)) (value := none) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) =
              .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with he hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newListFromRefsDenotes_point hlist hold
          have h0 : HeapPointPreserved x st.base.refs.inv.heap t.heap :=
            (popLastFrame_pointPreserved st x).trans hpBuild
          have hnote : HeapPointPreserved x t.heap
              (fusedListFailNote st t).base.refs.inv.heap := by
            simpa [fusedListFailNote, FusedDomState.noteInvDom]
              using HeapPointPreserved.refl t.heap x
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedReleaseTruncate (fusedListFailNote st t) f.start
                (st.base.refs.stack.length - f.start)).base.refs.inv.heap :=
            h0.trans (hnote.trans
              (FusedReleaseTruncate_pointPreserved (fusedListFailNote st t)
                f.start (st.base.refs.stack.length - f.start) x))
          exact (hpAll.trans
            (FusedPushDenotes_error_pointPreserved A E m
              (fusedReleaseTruncate (fusedListFailNote st t) f.start
                (st.base.refs.stack.length - f.start)) none x hpush)).payload hl hl'
  | dictOk rest f d t outSlots hf hobj hisObj hfailed heven hden houtlen =>
      have hdict : newDictFromRefsDenotes S E (popLastFrame st).base.refs.inv
          (((popLastFrame st).base.refs.stack.drop f.start).take
            (2 * ((st.base.refs.stack.length - f.start) / 2)))
          (.newRef d) t outSlots := by
        simpa [FusedBuildDictDenotes] using hden.2
      constructor
      · intro st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedBuildPre (popLastFrame st) t f.start) (value := some d) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newDictFromRefsDenotes_point hdict hold
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedBuildPre (popLastFrame st) t f.start).base.refs.inv.heap :=
            (popLastFrame_pointPreserved st x).trans
              (by simpa [fusedBuildPre] using hpBuild)
          exact push_ok_payload_from_point
            (st := fusedBuildPre (popLastFrame st) t f.start)
            hpAll hpush hl hl'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
      · intro e st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedBuildPre (popLastFrame st) t f.start) (value := some d) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) =
              .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with he hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newDictFromRefsDenotes_point hdict hold
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedBuildPre (popLastFrame st) t f.start).base.refs.inv.heap :=
            (popLastFrame_pointPreserved st x).trans
              (by simpa [fusedBuildPre] using hpBuild)
          exact push_error_payload_from_point
            (st := fusedBuildPre (popLastFrame st) t f.start)
            hpAll hpush hl hl'
  | dictFail rest f t outSlots hf hobj hisObj hfailed heven hden houtlen hready =>
      have hdict : newDictFromRefsDenotes S E (popLastFrame st).base.refs.inv
          (((popLastFrame st).base.refs.stack.drop f.start).take
            (2 * ((st.base.refs.stack.length - f.start) / 2)))
          .null t outSlots := by
        simpa [FusedBuildDictDenotes] using hden.2
      constructor
      · intro st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start
            (st.base.refs.stack.length - f.start)) (value := none) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newDictFromRefsDenotes_point hdict hold
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedReleaseTruncate
                (fusedDictFailNote st t f.start outSlots) f.start
                (st.base.refs.stack.length - f.start)).base.refs.inv.heap := by
            have h0 : HeapPointPreserved x st.base.refs.inv.heap t.heap :=
              (popLastFrame_pointPreserved st x).trans hpBuild
            have hnote : HeapPointPreserved x t.heap
                (fusedDictFailNote st t f.start outSlots).base.refs.inv.heap := by
              simpa [fusedDictFailNote, fusedSliceReplace,
                FusedDomState.noteInvDom, FusedDomState.setInvDom,
                FusedDomState.setStackDom] using HeapPointPreserved.refl t.heap x
            exact h0.trans (hnote.trans
              (FusedReleaseTruncate_pointPreserved
                (fusedDictFailNote st t f.start outSlots) f.start
                (st.base.refs.stack.length - f.start) x))
          exact push_ok_payload_from_point
            (st := fusedReleaseTruncate
              (fusedDictFailNote st t f.start outSlots) f.start
              (st.base.refs.stack.length - f.start))
            hpAll hpush hl hl'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) = .ok st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
      · intro e st' m' hEq x c c' hl hl'
        rcases FusedPushDenotes_cases (A := A) (E := E) (m := m)
          (st := fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start
            (st.base.refs.stack.length - f.start)) (value := none) with
          ⟨st0, m0, hpush⟩ | ⟨e0, st0, m0, hpush⟩
        · have hEq' : FusedEndResult.ofPush (.ok st0 m0) = .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          cases hEq'
        · have hEq' : FusedEndResult.ofPush (.error e0 st0 m0) =
              .error e st' m' := by
            simpa [FusedEndResult.ofPush, hpush] using hEq
          injection hEq' with he hst hmem
          subst st'; subst m'
          have hlP : (popLastFrame st).base.refs.inv.heap.lookup x = some c := by
            simpa [popLastFrame] using hl
          have hold : (popLastFrame st).base.refs.inv.heap.lookup x ≠ none := by
            rw [hlP]; simp
          have hpBuild := newDictFromRefsDenotes_point hdict hold
          have hpAll : HeapPointPreserved x st.base.refs.inv.heap
              (fusedReleaseTruncate
                (fusedDictFailNote st t f.start outSlots) f.start
                (st.base.refs.stack.length - f.start)).base.refs.inv.heap := by
            have h0 : HeapPointPreserved x st.base.refs.inv.heap t.heap :=
              (popLastFrame_pointPreserved st x).trans hpBuild
            have hnote : HeapPointPreserved x t.heap
                (fusedDictFailNote st t f.start outSlots).base.refs.inv.heap := by
              simpa [fusedDictFailNote, fusedSliceReplace,
                FusedDomState.noteInvDom, FusedDomState.setInvDom,
                FusedDomState.setStackDom] using HeapPointPreserved.refl t.heap x
            exact h0.trans (hnote.trans
              (FusedReleaseTruncate_pointPreserved
                (fusedDictFailNote st t f.start outSlots) f.start
                (st.base.refs.stack.length - f.start) x))
          exact push_error_payload_from_point
            (st := fusedReleaseTruncate
              (fusedDictFailNote st t f.start outSlots) f.start
              (st.base.refs.stack.length - f.start))
            hpAll hpush hl hl'
private theorem list_mem_of_occurs_pos_local {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · have hz := List.occurs_eq_zero_of_not_mem hm
    omega
private theorem live_of_multisafe_owned_pos {S : Singletons} {inv : Invocation}
    (hms : Invocation.MultiSafe S inv) {x : ObjId}
    (hpos : 0 < inv.owned.occurs x) :
    ∃ c : HeapObject, inv.heap.lookup x = some c := by
  have hmem : x ∈ inv.owned := list_mem_of_occurs_pos_local hpos
  have hall : inv.owned.all (fun o => inv.heap.live o) = true := hms.2.2.1
  have hlive : inv.heap.live x = true := List.all_eq_true.mp hall x hmem
  unfold Heap.live at hlive
  cases hl : inv.heap.lookup x with
  | none => simp [hl] at hlive
  | some c => exact ⟨c, rfl⟩
theorem FusedEndDenotes_tracked_live_payload {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState} {isObject : Bool}
    {out : FusedEndResult}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st)
    (h : FusedEndDenotes S A E m st isObject out) :
    (∀ st' m', out = .ok st' m' -> ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      st'.trackedOccurs x > 0 ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
    (∀ e st' m', out = .error e st' m' -> ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      st'.trackedOccurs x > 0 ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) := by
  have hpay := FusedEndDenotes_payload_cases hA hL hst h
  have hcc := Fused_end_contract_kc (S := S) (A := A) (E := E) (m := m)
    (st := st) isObject hA hL hst [] (by
      intro o
      change st.trackedOccurs o + 0 ≤ st.base.refs.inv.owned.occurs o
      exact hst.trackedBound o) (by
      intro o ho
      simp at ho) out h
  constructor
  · intro st' m' hEq x c hl hpos
    simp only [hEq] at hcc
    rcases hcc with ⟨_, _, hms, hbound, _⟩
    have hbx : st'.trackedOccurs x ≤ st'.base.refs.inv.owned.occurs x := by
      have hb := hbound x
      change st'.trackedOccurs x + 0 ≤ st'.base.refs.inv.owned.occurs x at hb
      omega
    have hownpos : 0 < st'.base.refs.inv.owned.occurs x := by omega
    rcases live_of_multisafe_owned_pos hms hownpos with ⟨c', hl'⟩
    have hobj := hpay.1 st' m' hEq x c c' hl hl'
    exact ⟨c', hl', hobj⟩
  · intro e st' m' hEq x c hl hpos
    simp only [hEq] at hcc
    rcases hcc with ⟨_, _, _, hms, hbound, _⟩
    have hbx : st'.trackedOccurs x ≤ st'.base.refs.inv.owned.occurs x := by
      have hb := hbound x
      change st'.trackedOccurs x + 0 ≤ st'.base.refs.inv.owned.occurs x at hb
      omega
    have hownpos : 0 < st'.base.refs.inv.owned.occurs x := by omega
    rcases live_of_multisafe_owned_pos hms hownpos with ⟨c', hl'⟩
    have hobj := hpay.2 e st' m' hEq x c c' hl hl'
    exact ⟨c', hl', hobj⟩
theorem FusedEndDenotes_payload_preserved {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState} {isObject : Bool}
    {out : FusedEndResult}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st)
    (h : FusedEndDenotes S A E m st isObject out) :
    (∀ st' m', out = .ok st' m' ->
      HeapPayloadSame st.base.refs.inv.heap st'.base.refs.inv.heap) ∧
    (∀ e st' m', out = .error e st' m' ->
      HeapPayloadSame st.base.refs.inv.heap st'.base.refs.inv.heap) :=
  FusedEndDenotes_payload_cases hA hL hst h
end Zjson.ParserProof.FusedRefinement
