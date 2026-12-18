/-
C4 contracts: the allocator failure path, `_PyBytes_Resize`, the two private
dict entry points, the compact-Unicode and probe layouts, and buffer lifetimes.

C3's per-call contracts live in `Zjson.CPython.Api`; this module never
restates them.  It refines their posts into named failure and ownership
relations and proves the contract-level consequences: an allocation failure
leaves the heap and the owned/borrowed sets unchanged, a failed resize consumes
the stolen reference without leaving a live cell or a borrow, the private dict
entry points report the model's hash and raise without allocating, the pinned
compact layout places its data region behind the header, the probe
predicates select the in-place read only when fully detected, and
acquire/release round-trips a buffer view without a dangling owned reference.

The interpreter, allocator and machine stay external (X4/X5); no statement here
claims their correctness.  Every hypothesis is a named proposition, never
`True`.
-/
import Zjson.CPython.Api

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Allocation failure -/

/-- The named allocation-failure post: `NULL`, the `MemoryError` class, and the
raised error.  The reference sets and the heap are untouched. -/
def AllocErrPost (s : Invocation) (r : ApiResult) (e : PyErr) (t : Invocation) : Prop :=
  r = .null ∧ e.cls = .memory ∧ t = s.raise e

/-- A failed allocation changes no reference set and allocates no cell: the
no-leak half as well as the unchanged half. -/
theorem AllocErrPost.unchanged {s t : Invocation} {r : ApiResult} {e : PyErr}
    (h : AllocErrPost s r e t) :
    r = .null ∧ t.heap = s.heap ∧ t.heap.objects = s.heap.objects ∧
      t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = some e := by
  obtain ⟨hr, -, ht⟩ := h
  rw [ht]
  exact ⟨hr, rfl, rfl, rfl, rfl, rfl⟩

/-- The failure path preserves the reference discipline when the raised error's
value and traceback are live. -/
theorem AllocErrPost.safe {S : Singletons} {s t : Invocation} {r : ApiResult} {e : PyErr}
    (hsafe : Invocation.Safe S s) (h : AllocErrPost s r e t)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList → s.heap.live o = true) :
    Invocation.Safe S t := by
  obtain ⟨-, -, ht⟩ := h
  rw [ht]
  exact raise_wellFormed hsafe hlive

/-- Every C3 `postErr` that fails with `⟨.memory, name, none, none⟩` satisfies
the named post, so the consequence lemmas apply without a per-call restatement. -/
theorem AllocErrPost.ofMemoryShape {s t : Invocation} {r : ApiResult} {e : PyErr}
    {name : String}
    (hpost : r = .null ∧ e = ⟨.memory, name, none, none⟩ ∧
      t = s.raise ⟨.memory, name, none, none⟩) :
    AllocErrPost s r e t := by
  obtain ⟨hr, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_⟩
  · rw [he]
  · rw [ht, he]

/-! ### Successful allocation freshness -/

/-- A successful allocation gives the fresh id the new payload and leaves every
other id's cell exactly as it was: the no-alias form of `AllocPost`. -/
theorem AllocPost.fresh_lookup {s t : Invocation} {k : PyObject} {r : ApiResult}
    (hpost : AllocPost s k r t) :
    ∃ o, r = .newRef o ∧ t.heap.lookup o = some ⟨k, 1, false⟩ ∧
      (∀ x, x ≠ o → t.heap.lookup x = s.heap.lookup x) := by
  obtain ⟨o, hr, hfresh, hown, hbor, ht⟩ := hpost
  refine ⟨o, hr, ?_, ?_⟩
  · rw [ht]
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp
  · intro x hx
    rw [ht]
    unfold Invocation.alloc
    cases hl : s.heap.lookup x with
    | some e =>
        rw [Heap.lookup_append_of_some hl]
    | none =>
        rw [Heap.lookup_append_of_none hl]
        simp [hx]

/-- No id the active exception names can be the fresh result: the part of
freshness `AllocPost` does not itself state. -/
theorem AllocPost.fresh_not_errRef {s t : Invocation} {k : PyObject} {r : ApiResult}
    (hpost : AllocPost s k r t) (hErrs : s.exceptionRefsLive) {o : ObjId}
    (hr : r = .newRef o) : o ∉ s.errRefs := by
  intro ho
  obtain ⟨o', hr', hfresh, -, -, -⟩ := hpost
  rw [hr] at hr'
  cases hr'
  have hlive := Invocation.errRefs_live_of_exceptionRefsLive hErrs o ho
  have hmem : o ∈ s.heap.objects := by
    unfold Heap.live at hlive
    cases hl : s.heap.lookup o with
    | none => rw [hl] at hlive; simp at hlive
    | some e => exact List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hl)
  exact hfresh hmem

/-! ### `_PyBytes_Resize` failure -/

/-- The resize target is unshared: no heap edge reaches it, it is not an
immortal static cell, and no active exception names it. -/
def Invocation.Unshared (s : Invocation) (o : ObjId) : Prop :=
  s.heap.edgeCount o = 0 ∧
    (∀ c, s.heap.lookup o = some c → c.immortal = false) ∧
    o ∉ s.errRefs

/-- Discarding the resized cell never raises the justified lower bound of any
id. -/
theorem Invocation.referenceCount_resizeDiscard_le {s : Invocation} {o x : ObjId} :
    (s.resizeDiscard o).referenceCount x ≤ s.referenceCount x := by
  unfold Invocation.referenceCount Invocation.resizeDiscard
  change (s.heap.eraseId o).edgeCount x +
      (if x ∈ List.removeId s.owned o then 1 else 0) ≤
    s.heap.edgeCount x + (if x ∈ s.owned then 1 else 0)
  have hle : (s.heap.eraseId o).edgeCount x ≤ s.heap.edgeCount x :=
    Heap.edgeCount_eraseId_le s.heap o x
  have hmem : (x ∈ List.removeId s.owned o) → x ∈ s.owned := by
    intro h
    exact (List.mem_filter.mp h).1
  by_cases hx : x ∈ s.owned
  · by_cases hx' : x ∈ List.removeId s.owned o
    · rw [if_pos hx', if_pos hx]; omega
    · rw [if_neg hx', if_pos hx]; omega
  · have hx' : x ∉ List.removeId s.owned o := fun h => hx (hmem h)
    rw [if_neg hx', if_neg hx]; omega

theorem List.not_mem_removeId (l : List ObjId) (o : ObjId) :
    o ∉ List.removeId l o := by
  unfold List.removeId
  rw [List.mem_filter]
  rintro ⟨-, hp⟩
  exact (decide_eq_true_eq.mp hp) rfl

/-- After a failed resize the stolen id is in no reference set: not owned, not
borrowed, not live, and not an exception reference. -/
theorem bytesResize_error_forgets {E : Env} {s t : Invocation} {o : ObjId} {n : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpre : (bytesResize E).pre s [.obj (some o), .num n])
    (hpost : (bytesResize E).postErr s [.obj (some o), .num n] r out e t)
    (hne : o ∉ e.value.toList ++ e.traceback.toList) :
    o ∉ t.owned ∧ o ∉ t.borrowed ∧ t.heap.live o = false ∧ o ∉ t.errRefs := by
  have hown : o ∉ t.owned :=
    bytesResize_error_owned (a := [.obj (some o), .num n]) hpost
  have hdead : t.heap.live o = false :=
    bytesResize_error_dead (a := [.obj (some o), .num n]) hpost
  unfold bytesResize at hpre hpost
  obtain ⟨bt, c, hcell, hl, hn, hown', hbor⟩ := hpre
  obtain ⟨-, -, ht⟩ := hpost
  have hbor' : o ∉ t.borrowed := by
    rw [ht]
    simpa [Invocation.raise, Invocation.resizeDiscard] using hbor
  have herr : o ∉ t.errRefs := by
    rw [ht]
    simpa [Invocation.errRefs, Invocation.raise] using hne
  exact ⟨hown, hbor', hdead, herr⟩

/-- Discarding the stolen cell preserves the reference discipline for an
unshared target. -/
theorem resizeDiscard_safe {S : Singletons} {s : Invocation} {o : ObjId} {bt : Bytes}
    (hsafe : Invocation.Safe S s)
    (hcell : CellIs s o (.bytes bt))
    (hown : o ∈ s.owned) (hbor : o ∉ s.borrowed)
    (hun : Invocation.Unshared s o) :
    Invocation.Safe S (s.resizeDiscard o) := by
  obtain ⟨hnoEdge, himm, herr⟩ := hun
  obtain ⟨c, hl, hc⟩ := hcell
  have hchildren : c.obj.children = [] := by rw [hc]; rfl
  have hwf := hsafe.1
  have hb := hsafe.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Heap.WellFormed.eraseId hwf.heap himm hnoEdge
  · refine Invocation.exceptionRefsLive_congr (s := s) (t := s.resizeDiscard o) rfl ?_
      hwf.exceptionRefsLive
    intro x hx
    have hxo : x ≠ o := fun h => herr (h ▸ hx)
    exact Heap.live_eraseId_of_ne s.heap hxo
  · unfold Invocation.resizeDiscard List.removeId
    exact List.nodup_filter _ hwf.owned_nodup
  · unfold Invocation.resizeDiscard List.removeId
    rw [List.all_filter_eq_true]
    intro x hx hpx
    rw [decide_eq_true_eq] at hpx
    rw [Heap.live_eraseId_of_ne s.heap hpx]
    exact List.all_eq_true.mp hwf.owned_live x hx
  · unfold Invocation.resizeDiscard
    rw [List.all_eq_true]
    intro x hx
    have hxo : x ≠ o := fun h => hbor (h ▸ hx)
    rw [Heap.live_eraseId_of_ne s.heap hxo]
    exact List.all_eq_true.mp hwf.borrowed_live x hx
  · unfold Invocation.resizeDiscard
    rw [List.all_eq_true]
    intro ce hce
    unfold Heap.eraseId at hce
    rw [List.mem_filter] at hce
    obtain ⟨hxmem, hp⟩ := hce
    rw [decide_eq_true_eq] at hp
    rw [decide_eq_true_eq]
    have hpre := List.all_eq_true.mp hwf.bound ce hxmem
    rw [decide_eq_true_eq] at hpre
    have hle := Invocation.referenceCount_resizeDiscard_le (s := s) (o := o) (x := ce.1)
    change (s.heap.eraseId o).edgeCount ce.1 +
        (if ce.1 ∈ List.removeId s.owned o then 1 else 0) ≤
      s.heap.edgeCount ce.1 + (if ce.1 ∈ s.owned then 1 else 0) at hle
    change (s.heap.edgeCount ce.1 + (if ce.1 ∈ s.owned then 1 else 0) ≤ ce.2.refcnt) ∨
      ce.2.immortal = true at hpre
    change (s.heap.eraseId o).edgeCount ce.1 +
        (if ce.1 ∈ List.removeId s.owned o then 1 else 0) ≤ ce.2.refcnt ∨
      ce.2.immortal = true
    rcases hpre with hpre | hpre
    · left; omega
    · right; exact hpre
  · exact hb.borrowed_nodup
  · unfold Invocation.resizeDiscard
    rw [List.all_eq_true]
    intro x hx
    have hxo : x ≠ o := fun h => hbor (h ▸ hx)
    rw [Heap.live_eraseId_of_ne s.heap hxo]
    exact List.all_eq_true.mp hb.borrowed_live x hx
  · unfold Invocation.resizeDiscard List.removeId
    rw [List.all_filter_eq_true]
    intro x hx hpx
    rw [decide_eq_true_eq] at hpx
    rw [decide_eq_true_eq]
    exact hb.not_mem_borrowed_of_mem_owned hx

/-- The failed-resize effect composes with raising the failure error and
preserves the reference discipline for an unshared target. -/
theorem bytesResize_error_safe {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s) (hun : Invocation.Unshared s o)
    (hpre : (bytesResize E).pre s [.obj (some o), .num n])
    (hlive : ∀ x, x ∈ e.value.toList ++ e.traceback.toList →
      (s.heap.eraseId o).live x = true)
    (hpost : (bytesResize E).postErr s [.obj (some o), .num n] r out e t) :
    Invocation.Safe S t := by
  unfold bytesResize at hpre hpost
  obtain ⟨bt, c, hcell, hl, hn, hown, hbor⟩ := hpre
  obtain ⟨-, -, ht⟩ := hpost
  rw [ht]
  exact raise_wellFormed (resizeDiscard_safe hsafe hcell hown hbor hun) hlive

/-! ### `_PyBytes_Resize` success -/

/-- Replacing the looked-up cell's payload without changing its children leaves
every edge count unchanged. -/
theorem Heap.edgeCount_modify_of_lookup_children {h : Heap} {o : ObjId}
    {f : HeapObject → HeapObject} {c : HeapObject}
    (hl : h.lookup o = some c) (hch : (f c).obj.children = c.obj.children) (x : ObjId) :
    (h.modify o f).edgeCount x = h.edgeCount x := by
  induction h with
  | nil => simp [Heap.lookup] at hl
  | cons q rest ih =>
      obtain ⟨i, e⟩ := q
      simp only [Heap.lookup] at hl
      by_cases hio : i = o
      · rw [if_pos hio] at hl
        have hec : e = c := Option.some.inj hl
        subst hec
        simp [Heap.modify, hio, Heap.edgeCount_cons, hch]
      · rw [if_neg hio] at hl
        simp [Heap.modify, hio, Heap.edgeCount_cons, ih hl]

/-- Replacing one cell's payload by another bytes payload leaves the justified
lower bound of every id unchanged, because a bytes object has no children. -/
theorem Invocation.referenceCount_bytesModify {s : Invocation} {o : ObjId} {bt bt' : Bytes}
    {c : HeapObject} (hl : s.heap.lookup o = some c) (hc : c.obj = .bytes bt) (x : ObjId) :
    ({ s with heap := s.heap.modify o (fun e => { e with obj := .bytes bt' }) } :
        Invocation).referenceCount x = s.referenceCount x := by
  unfold Invocation.referenceCount
  simp only
  rw [Heap.edgeCount_modify_of_lookup_children (f := fun e => { e with obj := .bytes bt' })
    hl (by rw [hc]; simp [PyObject.children]) x]

/-- Replacing a bytes cell by a bytes cell of the same key-identity class
preserves heap well-formedness. -/
theorem bytesCell_modify_wellFormed {S : Singletons} {h : Heap} {o : ObjId}
    {c : HeapObject} {bt bt' : Bytes}
    (hwf : Heap.WellFormed S h) (hl : h.lookup o = some c) (hc : c.obj = .bytes bt)
    (hke : ∀ a b, (h.modify o (fun e => { e with obj := .bytes bt' })).keyEqualB a b
      = h.keyEqualB a b) :
    Heap.WellFormed S (h.modify o (fun e => { e with obj := .bytes bt' })) := by
  let f : HeapObject → HeapObject := fun e => { e with obj := .bytes bt' }
  have hmem : (o, c) ∈ h := Heap.mem_of_lookup hl
  have hpos : 0 < c.refcnt ∨ c.immortal = true := by
    have hp := List.all_eq_true.mp hwf.all_pos (o, c) hmem
    rw [decide_eq_true_eq] at hp
    exact hp
  have hnoNone : o ≠ S.none := by
    intro h
    obtain ⟨e, he, hk, him⟩ := Heap.singletonShape_some hwf.singleton_none
    rw [h] at hl
    rw [hl] at he
    have hce : c = e := Option.some.inj he
    rw [hce, hk] at hc
    exact absurd hc (by simp)
  have hnoTrue : o ≠ S.true := by
    intro h
    obtain ⟨e, he, hk, him⟩ := Heap.singletonShape_some hwf.singleton_true
    rw [h] at hl
    rw [hl] at he
    have hce : c = e := Option.some.inj he
    rw [hce, hk] at hc
    exact absurd hc (by simp)
  have hnoFalse : o ≠ S.false := by
    intro h
    obtain ⟨e, he, hk, him⟩ := Heap.singletonShape_some hwf.singleton_false
    rw [h] at hl
    rw [hl] at he
    have hce : c = e := Option.some.inj he
    rw [hce, hk] at hc
    exact absurd hc (by simp)
  refine Heap.WellFormed.modify_payload hwf hl hke hnoNone hnoTrue hnoFalse
    (by rfl) ?_ ?_ ?_ ?_ (by rfl) (by rfl) (by simp [PyObject.dictEntries])
      (by simp [PyObject.dictEntries, Heap.keysDistinct])
  · simpa [f] using hpos
  · intro h; exact absurd h (by simp [f])
  · intro h; exact absurd h (by simp [f])
  · intro h; exact absurd h (by simp [f])

/-- The successful resize preserves the reference sets, the error slot, heap
well-formedness and the reference discipline. -/
theorem bytesResize_ok_safe {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpost : (bytesResize E).postOk s [.obj (some o), .num n] r out t)
    (hke : ∀ a b, t.heap.keyEqualB a b = s.heap.keyEqualB a b) :
    t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err ∧
      Heap.WellFormed S t.heap ∧ Invocation.Safe S t := by
  unfold bytesResize at hpost
  obtain ⟨bt, bt', hcell, hcell', hsize, hprefix, hr, hout, hown, hbor, herr,
    hheap_eq⟩ := hpost
  obtain ⟨c, hl, hc⟩ := hcell
  let f : HeapObject → HeapObject := fun e => { e with obj := .bytes bt' }
  have hke' : ∀ a b, (s.heap.modify o f).keyEqualB a b = s.heap.keyEqualB a b := by
    intro a b
    have := hke a b
    rwa [hheap_eq] at this
  have hheapWF : Heap.WellFormed S t.heap := by
    rw [hheap_eq]
    exact bytesCell_modify_wellFormed hsafe.1.heap hl hc hke'
  refine ⟨hown, hbor, herr, hheapWF, ?_⟩
  refine ⟨⟨hheapWF, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine Invocation.exceptionRefsLive_congr (s := s) (t := t) herr ?_
      hsafe.1.exceptionRefsLive
    intro x hx
    rw [hheap_eq]
    exact Heap.live_modify s.heap o f x
  · rw [hown]; exact hsafe.1.owned_nodup
  · rw [hown]
    rw [List.all_eq_true]
    intro x hx
    rw [hheap_eq, Heap.live_modify]
    exact List.all_eq_true.mp hsafe.1.owned_live x hx
  · rw [hbor]
    rw [List.all_eq_true]
    intro x hx
    rw [hheap_eq, Heap.live_modify]
    exact List.all_eq_true.mp hsafe.1.borrowed_live x hx
  · rw [hheap_eq]
    rw [Heap.all_modify_of_nodup _ _ _ _ hsafe.1.heap.objects_nodup]
    rw [List.all_eq_true]
    intro ce hce
    have hpre := List.all_eq_true.mp hsafe.1.bound ce hce
    rw [decide_eq_true_eq] at hpre
    have hrc : t.referenceCount ce.1 = s.referenceCount ce.1 := by
      unfold Invocation.referenceCount
      rw [hheap_eq, hown]
      exact Invocation.referenceCount_bytesModify hl hc ce.1
    by_cases hco : ce.1 = o
    · rw [if_pos hco, decide_eq_true_eq]
      rw [hrc]
      rw [show (f ce.2).refcnt = ce.2.refcnt from rfl,
        show (f ce.2).immortal = ce.2.immortal from rfl]
      exact hpre
    · rw [if_neg hco, decide_eq_true_eq]
      rw [hrc]
      exact hpre
  · rw [hbor]; exact hsafe.2.borrowed_nodup
  · rw [hbor]
    rw [List.all_eq_true]
    intro x hx
    rw [hheap_eq, Heap.live_modify]
    exact List.all_eq_true.mp hsafe.2.borrowed_live x hx
  · rw [hown, hbor]; exact hsafe.2.2.2

/-- An identity payload replacement preserves key identity, so it supplies the
success theorem's `hke` obligation in the unchanged-payload case. -/
theorem Heap.keyEqualB_modify_same_bytes {h : Heap} {o : ObjId} {bt : Bytes}
    {c : HeapObject} (hl : h.lookup o = some c) (hc : c.obj = .bytes bt) (a b : ObjId) :
    (h.modify o (fun e => { e with obj := .bytes bt })).keyEqualB a b = h.keyEqualB a b := by
  have hfc : ({ c with obj := .bytes bt } : HeapObject) = c := by
    cases c
    simp at hc
    subst hc
    rfl
  have ha : (h.modify o (fun e => { e with obj := .bytes bt })).lookup a = h.lookup a := by
    by_cases hao : a = o
    · rw [hao, Heap.lookup_modify_map_some h o (fun e => { e with obj := .bytes bt })
        (x := o) hl]; simp [hfc, hl]
    · rw [Heap.lookup_modify_of_ne h o _ hao]
  have hb : (h.modify o (fun e => { e with obj := .bytes bt })).lookup b = h.lookup b := by
    by_cases hbo : b = o
    · rw [hbo, Heap.lookup_modify_map_some h o (fun e => { e with obj := .bytes bt })
        (x := o) hl]; simp [hfc, hl]
    · rw [Heap.lookup_modify_of_ne h o _ hbo]
  unfold Heap.keyEqualB
  rw [ha, hb]

/-! ### `_PyDict_NewPresized` -/

theorem dictNewPresized_ok {S : Singletons} {E : Env} {s t : Invocation} {m : Int}
    {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpost : (dictNewPresized E).postOk s [.num m] r out t) :
    ∃ o, r = .newRef o ∧ CellIs t o (.dict []) ∧
      (∀ es, CellIs t o (.dict es) → es = []) ∧
      t.owned = o :: s.owned ∧ t.borrowed = s.borrowed ∧ Invocation.Safe S t := by
  unfold dictNewPresized at hpost
  obtain ⟨halloc, -⟩ := hpost
  obtain ⟨o, hr, hlook, -⟩ := AllocPost.fresh_lookup halloc
  obtain ⟨o', hr', hfresh, hown, hbor, ht⟩ := halloc
  rw [hr] at hr'
  cases hr'
  refine ⟨o, hr, ⟨⟨.dict [], 1, false⟩, hlook, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro es hcell
    obtain ⟨c, hc, hcobj⟩ := hcell
    rw [hlook] at hc
    have hce : c = ⟨.dict [], 1, false⟩ := (Option.some.inj hc).symm
    rw [hce] at hcobj
    injection hcobj with hes
    exact hes.symm
  · rw [ht]; unfold Invocation.alloc; rfl
  · rw [ht]; unfold Invocation.alloc; rfl
  · exact allocPost_safe hsafe ⟨o, hr, hfresh, hown, hbor, ht⟩
      (by decide) rfl rfl (by decide) (by decide) (by decide)

theorem dictNewPresized_err {S : Singletons} {E : Env} {s t : Invocation} {m : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpost : (dictNewPresized E).postErr s [.num m] r out e t) :
    r = .null ∧ t.heap = s.heap ∧ t.owned = s.owned ∧ t.borrowed = s.borrowed ∧
      e = ⟨.memory, "_PyDict_NewPresized", none, none⟩ ∧ Invocation.Safe S t := by
  unfold dictNewPresized at hpost
  obtain ⟨hr, -, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_, ?_, he, ?_⟩
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]
    exact raise_wellFormed hsafe (by intro o ho; simp at ho)

/-! ### `_PyDict_SetItem_KnownHash` -/

/-- The hash the private entry point is handed is exactly the model's scalar
hash of the key's denotation, sentinel rule included. -/
theorem knownHash_agrees {E : Env} {s : Invocation} {d k v : ObjId} {h : Int}
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some v), .num h]) :
    h = hashScalar (((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0) := by
  unfold dictSetItemKnownHash at hpre
  obtain ⟨-, -, -, -, hh⟩ := hpre
  exact hh

/-- The known-hash failure path allocates nothing, touches no reference set and
preserves the reference discipline. -/
theorem knownHash_err_safe {S : Singletons} {E : Env} {s t : Invocation}
    {d k v : ObjId} {h : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpost : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out e t) :
    r = .int (-1) ∧ t.heap = s.heap ∧ t.owned = s.owned ∧ t.borrowed = s.borrowed ∧
      Invocation.Safe S t := by
  unfold dictSetItemKnownHash at hpost
  obtain ⟨hr, -, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]
    exact raise_wellFormed hsafe (by intro o ho; simp [he] at ho)

/-! ### Compact-Unicode layout -/

theorem unicodeLayout_offsets {L : PyUnicodeLayout} (hL : L.Assumptions) :
    L.lengthOffset = 16 ∧ L.hashOffset = 24 ∧ L.stateOffset = 32 ∧
    L.asciiHeaderSize = 40 ∧ L.compactHeaderSize = 56 ∧
    L.asciiDataOffset = 40 ∧ L.asciiAltDataOffset = 48 ∧ L.unitsDataOffset = 56 ∧
    L.utf8LengthOffset = 40 ∧ L.utf8PointerOffset = 48 ∧
    L.asciiHeaderSize ≤ L.asciiDataOffset ∧
    L.compactHeaderSize = L.unitsDataOffset ∧
    L.asciiAltDataOffset = L.asciiDataOffset + 8 ∧
    L.utf8LengthOffset + 8 = L.utf8PointerOffset ∧
    L.asciiDataOffset % 8 = 0 ∧ L.asciiAltDataOffset % 8 = 0 ∧
    L.unitsDataOffset % 8 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hL
  refine ⟨h1, h2, h3, h4, h5, h8, h9, h10, h11, h12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · simp [h8]
  · simp [h9]
  · simp [h10]

/-! ### `PyUnicode_New` width selection -/

/-- The width `ofMaxChar` selects bounds every code point up to `maxChar`. -/
theorem StrKind.ofMaxChar_covers {m c : Nat} (hm : m ≤ 0x10FFFF) (hc : c ≤ m) :
    (match StrKind.ofMaxChar m with
     | .ascii => c ≤ 0x7F
     | .latin1 => c ≤ 0xFF
     | .bmp => c ≤ 0xFFFF
     | .ucs4 => c ≤ 0x10FFFF) := by
  unfold StrKind.ofMaxChar
  by_cases h1 : m ≤ 0x7F
  · rw [if_pos h1]; omega
  · rw [if_neg h1]
    by_cases h2 : m ≤ 0xFF
    · rw [if_pos h2]; omega
    · rw [if_neg h2]
      by_cases h3 : m ≤ 0xFFFF
      · rw [if_pos h3]; omega
      · rw [if_neg h3]; omega

theorem StrKind.ofMaxChar_ascii_iff {m : Nat} :
    StrKind.ofMaxChar m = .ascii ↔ m ≤ 0x7F := by
  unfold StrKind.ofMaxChar
  by_cases h1 : m ≤ 0x7F
  · rw [if_pos h1]
    constructor
    · intro _; exact h1
    · intro _; rfl
  · rw [if_neg h1]
    by_cases h2 : m ≤ 0xFF
    · rw [if_pos h2]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h h1
    · rw [if_neg h2]
      by_cases h3 : m ≤ 0xFFFF
      · rw [if_pos h3]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h h1
      · rw [if_neg h3]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h h1

theorem StrKind.ofMaxChar_latin1_iff {m : Nat} :
    StrKind.ofMaxChar m = .latin1 ↔ ¬ m ≤ 0x7F ∧ m ≤ 0xFF := by
  unfold StrKind.ofMaxChar
  by_cases h1 : m ≤ 0x7F
  · rw [if_pos h1]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h1 h.1
  · rw [if_neg h1]
    by_cases h2 : m ≤ 0xFF
    · rw [if_pos h2]
      constructor
      · intro _; exact ⟨h1, h2⟩
      · intro _; rfl
    · rw [if_neg h2]
      by_cases h3 : m ≤ 0xFFFF
      · rw [if_pos h3]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h.2 h2
      · rw [if_neg h3]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h.2 h2

theorem StrKind.ofMaxChar_bmp_iff {m : Nat} :
    StrKind.ofMaxChar m = .bmp ↔ ¬ m ≤ 0xFF ∧ m ≤ 0xFFFF := by
  unfold StrKind.ofMaxChar
  by_cases h1 : m ≤ 0x7F
  · rw [if_pos h1]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd (by omega : m ≤ 0xFF) h.1
  · rw [if_neg h1]
    by_cases h2 : m ≤ 0xFF
    · rw [if_pos h2]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h2 h.1
    · rw [if_neg h2]
      by_cases h3 : m ≤ 0xFFFF
      · rw [if_pos h3]
        constructor
        · intro _; exact ⟨h2, h3⟩
        · intro _; rfl
      · rw [if_neg h3]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h.2 h3

theorem StrKind.ofMaxChar_ucs4_iff {m : Nat} :
    StrKind.ofMaxChar m = .ucs4 ↔ ¬ m ≤ 0xFFFF := by
  unfold StrKind.ofMaxChar
  by_cases h1 : m ≤ 0x7F
  · rw [if_pos h1]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · rw [if_neg h1]
    by_cases h2 : m ≤ 0xFF
    · rw [if_pos h2]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · rw [if_neg h2]
      by_cases h3 : m ≤ 0xFFFF
      · rw [if_pos h3]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; omega
      · rw [if_neg h3]
        constructor
        · intro _; exact h3
        · intro _; rfl

/-- The selected kind is the narrowest one that covers `maxChar`. -/
theorem StrKind.ofMaxChar_least {m : Nat} (hm : m ≤ 0x10FFFF) :
    (StrKind.ofMaxChar m = .ascii → m ≤ 0x7F) ∧
    (StrKind.ofMaxChar m = .latin1 → m ≤ 0xFF) ∧
    (StrKind.ofMaxChar m = .bmp → m ≤ 0xFFFF) ∧
    (StrKind.ofMaxChar m = .ucs4 → 0xFFFF < m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact StrKind.ofMaxChar_ascii_iff.mp h
  · intro h; exact (StrKind.ofMaxChar_latin1_iff.mp h).2
  · intro h; exact (StrKind.ofMaxChar_bmp_iff.mp h).2
  · intro h
    have h' := StrKind.ofMaxChar_ucs4_iff.mp h
    omega

/-! ### `UnicodeProbe` -/

/-- The reader mode is decided exactly by whether both probes succeeded. -/
theorem UnicodeProbe.readMode_iff (p : UnicodeProbe) :
    (p.readMode = .inPlace ↔ p.asciiDetected = true ∧ p.unitsDetected = true) ∧
    (p.readMode = .viaInterpreter ↔ ¬ (p.asciiDetected = true ∧ p.unitsDetected = true)) := by
  unfold UnicodeProbe.readMode
  by_cases h : p.asciiDetected = true ∧ p.unitsDetected = true
  · simp [h]
  · simp [h]

/-- A consistent probe's successful measurements are the pinned data offsets,
and a fully detected probe selects the in-place read. -/
theorem UnicodeProbe.Consistent.reads {p : UnicodeProbe} {L : PyUnicodeLayout}
    (hp : p.Consistent L) (hL : L.Assumptions) :
    (p.asciiDetected = true → p.asciiOffset = 40 ∨ p.asciiOffset = 48) ∧
    (p.unitsDetected = true → p.unitsOffset = 56) ∧
    (p.asciiDetected = true ∧ p.unitsDetected = true → p.readMode = .inPlace) := by
  unfold UnicodeProbe.Consistent at hp
  obtain ⟨ha, hu, hm⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, h40, h48, h56, -, -⟩ := hL
  refine ⟨?_, ?_, hm⟩
  · intro h
    rcases ha h with h' | h'
    · left; rw [h', h40]
    · right; rw [h', h48]
  · intro h
    rw [hu h, h56]

/-! ### `LongProbe` -/

/-- The long probe's measurements are reproduced by the model's tag encoder and
denotation function. -/
theorem LongProbe.Consistent.readback {p : LongProbe} {L : PyLongLayout}
    (hp : p.Consistent L) (hL : L.Assumptions) :
    L.tagOf ⟨.zero, []⟩ = p.zeroTag ∧
    L.tagOf ⟨.positive, [12345]⟩ = p.positiveTag ∧
    L.tagOf ⟨.negative, [12345]⟩ = p.negativeTag ∧
    (⟨.zero, []⟩ : PyLong).toInt = 0 ∧
    (⟨.positive, [p.positiveDigit]⟩ : PyLong).toInt = 12345 ∧
    (⟨.negative, [p.negativeDigit]⟩ : PyLong).toInt = -12345 := by
  unfold LongProbe.Consistent at hp
  obtain ⟨hz, hzd, hpt, hnt, hpd, hnd⟩ := hp
  obtain ⟨-, -, -, -, -, -, hshift, hpos, hneg, hsign, htag⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PyLongLayout.tagOf PyLong.count
    simp [hshift, hsign, hz, htag]
  · unfold PyLongLayout.tagOf PyLong.count
    simp [hshift, hpos, hpt]
  · unfold PyLongLayout.tagOf PyLong.count
    simp [hshift, hneg, hnt]
  · unfold PyLong.toInt PyLong.digitValue
    simp
  · unfold PyLong.toInt PyLong.digitValue
    simp [hpd]
  · unfold PyLong.toInt PyLong.digitValue
    simp [hnd]

/-! ### Combined-table gate -/

/-- Start of the entry block of a combined table: the keys prefix followed by
the index array of `2 ^ log2Size` slots of `2 ^ log2IndexBytes` bytes. -/
def PyDictLayout.entriesBase (L : PyDictLayout) (log2Size log2IndexBytes : Nat) : Nat :=
  L.keysIndicesOffset + 2 ^ log2Size * 2 ^ log2IndexBytes

/-- Byte offset of the `i`-th entry behind the index array. -/
def PyDictLayout.entryOffset (L : PyDictLayout) (log2Size log2IndexBytes i entrySize : Nat) : Nat :=
  L.entriesBase log2Size log2IndexBytes + i * entrySize

/-- The gate's conjuncts at their concrete numerals, the entry block's lower
bound, and the walker's two strides. -/
theorem DictTableGate.fields_and_offsets {g : DictTableGate} {L : PyDictLayout}
    (hg : g.Accepts L) (hL : L.Assumptions) (log2Size i : Nat) :
    g.combined = true ∧ g.kind ≠ 2 ∧ 3 ≤ g.log2IndexBytes ∧ 0 ≤ g.nentries ∧
    g.valuesPresent = false ∧ L.keysIndicesOffset = 32 ∧
    32 + 2 ^ log2Size * 8 ≤ L.entriesBase log2Size g.log2IndexBytes ∧
    L.entryOffset log2Size g.log2IndexBytes (i + 1) L.generalEntrySize =
      L.entryOffset log2Size g.log2IndexBytes i L.generalEntrySize + 24 ∧
    L.entryOffset log2Size g.log2IndexBytes (i + 1) L.unicodeEntrySize =
      L.entryOffset log2Size g.log2IndexBytes i L.unicodeEntrySize + 16 := by
  unfold DictTableGate.Accepts at hg
  obtain ⟨hc, hk, hw, hn, hv⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hkeys, hgen, huni, hsplit⟩ := hL
  have hk2 : g.kind ≠ 2 := by rw [← hsplit]; exact hk
  have hp8 : 8 ≤ 2 ^ g.log2IndexBytes := by
    have hp3 : (2 : Nat) ^ 3 ≤ 2 ^ g.log2IndexBytes :=
      Nat.pow_le_pow_right (by decide) hw
    simpa using hp3
  have hbase : 32 + 2 ^ log2Size * 8 ≤ L.entriesBase log2Size g.log2IndexBytes := by
    unfold PyDictLayout.entriesBase
    rw [hkeys]
    have hmul : 2 ^ log2Size * 8 ≤ 2 ^ log2Size * 2 ^ g.log2IndexBytes :=
      Nat.mul_le_mul_left _ hp8
    omega
  refine ⟨hc, hk2, hw, hn, hv, hkeys, hbase, ?_, ?_⟩
  · unfold PyDictLayout.entryOffset
    rw [Nat.succ_mul, hgen]
    omega
  · unfold PyDictLayout.entryOffset
    rw [Nat.succ_mul, huni]
    omega

/-! ### Buffer round trip -/

theorem Heap.incRef_dropEdge_lookup {h : Heap} {o : ObjId} {c : HeapObject}
    (hl : h.lookup o = some c) (hpos : 1 ≤ c.refcnt) (himm : c.immortal = false) :
    ((h.incRef o).dropEdge o).lookup o = some c := by
  have hinc : (h.incRef o).lookup o = some { c with refcnt := c.refcnt + 1 } := by
    rw [Heap.lookup_incRef_map_some h o o hl]
    simp
  unfold Heap.dropEdge
  rw [hinc]
  simp only
  rw [if_neg (by simp [himm])]
  rw [if_neg (by simp; omega)]
  unfold Heap.incRef Heap.decRef
  have h1 : (h.modify o (fun e => { e with refcnt := e.refcnt + 1 })).lookup o =
      some { c with refcnt := c.refcnt + 1 } := by
    rw [Heap.lookup_modify_map_some h o (fun e => { e with refcnt := e.refcnt + 1 })
      (x := o) hl]
    simp
  rw [Heap.lookup_modify_map_some _ o (fun e => { e with refcnt := e.refcnt - 1 })
    (x := o) h1]
  simp

theorem buffer_roundtrip {S : Singletons} {s : Invocation} {o : ObjId} {c : HeapObject}
    (hwf : Heap.WellFormed S s.heap) (hl : s.heap.lookup o = some c)
    (himm : c.immortal = false) (hown : o ∉ s.owned) :
    ((s.acquire o).release o).heap.lookup o = some c ∧
    ((s.acquire o).release o).owned = s.owned ∧
    ((s.acquire o).release o).borrowed = List.removeId s.borrowed o := by
  have hpos : 1 ≤ c.refcnt := by
    have hp := List.all_eq_true.mp hwf.all_pos (o, c) (Heap.mem_of_lookup hl)
    rw [decide_eq_true_eq] at hp
    change 0 < c.refcnt ∨ c.immortal = true at hp
    rcases hp with hp | hp
    · omega
    · exact absurd hp (by simp [himm])
  refine ⟨?_, ?_, ?_⟩
  · unfold Invocation.acquire Invocation.release
    exact Heap.incRef_dropEdge_lookup hl hpos himm
  · exact buffer_roundtrip_owned hown
  · unfold Invocation.acquire Invocation.release
    rfl

/-! ### Post-release forgetfulness -/

theorem release_no_dangling {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s) (hown : o ∈ s.owned) (herr : o ∉ s.errRefs) :
    o ∉ (s.release o).owned ∧ o ∉ (s.release o).borrowed ∧
      o ∉ (s.release o).errRefs ∧
      ∀ x, x ∈ (s.release o).owned → x ≠ o := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Invocation.release
    exact List.not_mem_removeId s.owned o
  · unfold Invocation.release
    exact hsafe.2.not_mem_borrowed_of_mem_owned hown
  · unfold Invocation.release
    change o ∉ s.errRefs
    exact herr
  · intro x hx
    unfold Invocation.release at hx
    exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2

/-! ### Buffer contracts -/

/-- A successful `PyObject_GetBuffer` installs the exact resolved descriptor,
acquires the object through its token export, and ends any borrow of it. -/
theorem getBuffer_acquires {E : Env} {s t : Invocation} {o : ObjId}
    {tok flags : Int} {r : ApiResult} {out : List Arg}
    (hpre : (objectGetBuffer E).pre s [.obj (some o), .num tok, .num flags])
    (hpost : (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags]
      r out t) :
    ∃ d, s.bufferDescriptor? o = some d ∧ d.contiguous = true ∧
      t = s.acquireBuffer o tok.toNat flags.toNat d ∧ o ∉ s.owned ∧
      t.owned = o :: s.owned ∧ t.borrowed = List.removeId s.borrowed o := by
  unfold objectGetBuffer at hpre hpost
  obtain ⟨-, -, -, hown, -, -⟩ := hpre
  obtain ⟨-, -, d, hd, hcontig, -, -, ht⟩ := hpost
  refine ⟨d, hd, hcontig, ht, hown, ?_, ?_⟩
  · rw [ht]; rfl
  · rw [ht]; rfl

/-- The token-bound buffer pair preserves the reference discipline and the
active-export invariant, composing the two contract-level safety theorems. -/
theorem getBuffer_release_safe {S : Singletons} {E : Env} {s t u : Invocation}
    {o : ObjId} {tok flags : Int} {r : ApiResult} {out : List Arg} {vp : Int}
    {r' : ApiResult} {out' : List Arg}
    (hsafe : Invocation.Safe S s)
    (hinv : BufferInvariant s)
    (hpreG : (objectGetBuffer E).pre s [.obj (some o), .num tok, .num flags])
    (hpostG : (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags]
      r out t)
    (hpreR : (bufferRelease E).pre t [.num vp])
    (hpostR : (bufferRelease E).postOk t [.num vp] r' out' u)
    (hcomp : BufferReleaseCompatible t vp.toNat) :
    Invocation.Safe S u ∧ BufferInvariant u := by
  obtain ⟨hsafeT, hinvT⟩ := getBuffer_contract_safe hsafe hinv hpreG hpostG
  exact bufferRelease_contract_safe hsafeT hinvT hcomp hpreR hpostR

end Zjson.CPython
