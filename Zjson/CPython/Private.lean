/-
C7 contracts: the private CPython surface consolidated beyond C3 and C4.

Three C4 statements carried caller obligations rather than closed contracts:
`_PyBytes_Resize`'s failure path needed `Invocation.Unshared`, its success
path needed a global key-identity preservation hypothesis, and the combined
dict-table bound was parameterized on a `log2Size` no measured structure
supplied.  This module folds the first two into one private precondition
(`PrivateBytesPre`), replaces the success path's global key-identity
hypothesis with the structural `Invocation.KeyFree` caller condition (the
resized bytes object is not a dict key anywhere), and carries `log2Size` on a
measured `DictTableProbe` together with the index-array capacity bound, so the
entry block is bounded for every entry the probe reports.

The module also closes the consequences the private surface needs around the
hash type, the exception-class bucket, the Unicode allocation failure path,
and the private entry points: a `Py_hash_t` range and the proof that the raw
model hash is not always in it, the allocation bucket's uniqueness, the
`PyUnicode_New` failure post, and the caller's known-hash obligation stated as
a satisfiable precondition.  The interpreter, allocator and machine remain
external; `externalBoundary` records X4/X5 by name and no statement here
claims their correctness.
-/
import Zjson.CPython.Allocator

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Key isolation -/

/-- No dict in the invocation has `o` among its entry keys.  This is the
structural condition under which replacing `o`'s payload cannot disturb the
dict key-distinctness invariant. -/
def Invocation.KeyFree (s : Invocation) (o : ObjId) : Prop :=
  ∀ e, e ∈ s.heap → o ∉ e.2.obj.dictEntries.map Prod.fst

/-- The decidable form of `Invocation.KeyFree`, used by the witnesses. -/
def Invocation.keyFreeB (s : Invocation) (o : ObjId) : Bool :=
  s.heap.all (fun e => e.2.obj.dictEntries.all (fun p => decide (p.1 ≠ o)))

theorem Invocation.keyFree_iff_keyFreeB (s : Invocation) (o : ObjId) :
    s.KeyFree o ↔ s.keyFreeB o = true := by
  unfold Invocation.KeyFree Invocation.keyFreeB
  constructor
  · intro h
    rw [List.all_eq_true]
    intro e he
    rw [List.all_eq_true]
    intro p hp
    rw [decide_eq_true_eq]
    intro hpo
    have hmem : p.1 ∈ e.2.obj.dictEntries.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) hp
    rw [hpo] at hmem
    exact h e he hmem
  · intro h e he hmem
    obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp hmem
    have hinner : (e.2.obj.dictEntries.all (fun p => decide (p.1 ≠ o))) = true :=
      List.all_eq_true.mp h e he
    exact (decide_eq_true_eq.mp (List.all_eq_true.mp hinner p hp)) hpfst

/-- Two ids distinct from the modified one keep their key identity. -/
theorem Heap.keyEqualB_modify_of_ne_both (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) {a b : ObjId} (ha : a ≠ o) (hb : b ≠ o) :
    (h.modify o f).keyEqualB a b = h.keyEqualB a b := by
  unfold Heap.keyEqualB
  rw [Heap.lookup_modify_of_ne h o f (o' := a) ha,
    Heap.lookup_modify_of_ne h o f (o' := b) hb]

/-- A payload replacement at `o` preserves key distinctness over an entry list
that does not key on `o`. -/
theorem Heap.keysDistinct_modify_of_not_mem_keys (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) (es : List (ObjId × ObjId))
    (hk : o ∉ es.map Prod.fst) :
    (h.modify o f).keysDistinct es = h.keysDistinct es := by
  unfold Heap.keysDistinct
  apply List.all_congr_mem
  intro p hp
  apply List.all_congr_mem
  intro q hq
  by_cases hpq : p.1 = q.1
  · rw [if_pos hpq, if_pos hpq]
  · rw [if_neg hpq, if_neg hpq]
    have hpne : p.1 ≠ o := by
      intro hpo
      exact hk (hpo ▸ List.mem_map_of_mem (f := Prod.fst) hp)
    have hqne : q.1 ≠ o := by
      intro hqo
      exact hk (hqo ▸ List.mem_map_of_mem (f := Prod.fst) hq)
    rw [Heap.keyEqualB_modify_of_ne_both h o f hpne hqne]

/-- Well-formedness survives replacing a bytes cell's payload when the cell is
no dict key: every other cell's key identity is untouched, and the replaced
cell holds no dict entries. -/
theorem Heap.WellFormed.modify_bytes_keyFree {S : Singletons} {h : Heap} {o : ObjId}
    {c : HeapObject} {bt bt' : Bytes}
    (hwf : Heap.WellFormed S h) (hl : h.lookup o = some c) (hc : c.obj = .bytes bt)
    (hkf : ∀ e, e ∈ h → o ∉ e.2.obj.dictEntries.map Prod.fst) :
    Heap.WellFormed S (h.modify o (fun e => { e with obj := .bytes bt' })) := by
  let f : HeapObject → HeapObject := fun e => { e with obj := .bytes bt' }
  have hnd : h.objects.Nodup := hwf.objects_nodup
  have cell_eq : ∀ e : ObjId × HeapObject, e ∈ h → e.1 = o → e.2 = c := by
    intro e he heo
    have hlook := Heap.lookup_eq_some_of_mem hnd he
    rw [heo, hl] at hlook
    exact (Option.some.inj hlook).symm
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
  refine ⟨hwf.distinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Heap.objects_modify]
    exact hnd
  · refine (Heap.all_modify_of_nodup h o f (fun c => c.2.obj.wellFormedB) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce]
      simp [f, PyObject.wellFormedB]
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_wfB (i, ce) he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (0 < c.2.refcnt ∨ c.2.immortal = true)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce, decide_eq_true_eq]
      have hpre := List.all_eq_true.mp hwf.all_pos (o, c) (Heap.mem_of_lookup hl)
      rw [decide_eq_true_eq] at hpre
      exact hpre
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_pos (i, ce) he
  · unfold Heap.singletonShape
    rw [Heap.lookup_modify_of_ne h o f (fun hh => hnoNone hh.symm)]
    exact hwf.singleton_none
  · unfold Heap.singletonShape
    rw [Heap.lookup_modify_of_ne h o f (fun hh => hnoTrue hh.symm)]
    exact hwf.singleton_true
  · unfold Heap.singletonShape
    rw [Heap.lookup_modify_of_ne h o f (fun hh => hnoFalse hh.symm)]
    exact hwf.singleton_false
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (c.2.obj = .none → c.1 = S.none ∧ c.2.immortal = true))
      hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce, hio, decide_eq_true_eq]
      intro h
      exact absurd h (by simp [f])
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_none (i, ce) he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (c.2.obj = .bool true → c.1 = S.true ∧ c.2.immortal = true))
      hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce, hio, decide_eq_true_eq]
      intro h
      exact absurd h (by simp [f])
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_true (i, ce) he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (c.2.obj = .bool false → c.1 = S.false ∧ c.2.immortal = true))
      hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce, hio, decide_eq_true_eq]
      intro h
      exact absurd h (by simp [f])
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_false (i, ce) he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => c.2.obj.children.all (fun x => (h.modify o f).live x)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce]
      simp [f, PyObject.children]
    · rw [if_neg hio, List.all_eq_true]
      intro x hx
      rw [Heap.live_modify]
      exact List.all_eq_true.mp (List.all_eq_true.mp hwf.children_live (i, ce) he) x hx
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => c.2.obj.dictEntries.all
        (fun p => (h.modify o f).live p.1 && (h.modify o f).live p.2)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce]
      simp [f, PyObject.dictEntries]
    · rw [if_neg hio, List.all_eq_true]
      intro p hp
      rw [Heap.live_modify, Heap.live_modify]
      exact List.all_eq_true.mp (List.all_eq_true.mp hwf.dict_live (i, ce) he) p hp
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide ((c.2.obj.dictEntries.map Prod.fst).Nodup)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce, decide_eq_true_eq]
      simp [f, PyObject.dictEntries]
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.key_nodup (i, ce) he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => (h.modify o f).keysDistinct c.2.obj.dictEntries) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i, ce⟩ := e
    by_cases hio : i = o
    · have hce := cell_eq (i, ce) he hio
      rw [if_pos hio, hce]
      simp [f, PyObject.dictEntries, Heap.keysDistinct]
    · rw [if_neg hio]
      rw [Heap.keysDistinct_modify_of_not_mem_keys h o f ce.obj.dictEntries
        (hkf (i, ce) he)]
      exact List.all_eq_true.mp hwf.keys_distinct (i, ce) he

/-- The bytes-cell form C4's C44 restated: the payload replacement preserves
heap well-formedness under the key-free caller condition. -/
theorem bytesCell_modify_wellFormed_keyFree {S : Singletons} {h : Heap} {o : ObjId}
    {c : HeapObject} {bt bt' : Bytes}
    (hwf : Heap.WellFormed S h) (hl : h.lookup o = some c) (hc : c.obj = .bytes bt)
    (hkf : ∀ e, e ∈ h → o ∉ e.2.obj.dictEntries.map Prod.fst) :
    Heap.WellFormed S (h.modify o (fun e => { e with obj := .bytes bt' })) :=
  Heap.WellFormed.modify_bytes_keyFree hwf hl hc hkf

/-! ### Private resize precondition -/

/-- The private `_PyBytes_Resize` precondition: C3's pre, the C4 unshared
condition, and the key-free caller condition.  The first is what the API
contract already requires; the other two are the caller obligations C4 stated
separately. -/
def PrivateBytesPre (E : Env) (s : Invocation) (o : ObjId) (n : Int) : Prop :=
  (bytesResize E).pre s [.obj (some o), .num n] ∧
    Invocation.Unshared s o ∧ Invocation.KeyFree s o

theorem PrivateBytesPre.contract {E : Env} {s : Invocation} {o : ObjId} {n : Int}
    (h : PrivateBytesPre E s o n) :
    (bytesResize E).pre s [.obj (some o), .num n] := h.1

theorem PrivateBytesPre.unshared {E : Env} {s : Invocation} {o : ObjId} {n : Int}
    (h : PrivateBytesPre E s o n) : Invocation.Unshared s o := h.2.1

theorem PrivateBytesPre.keyFree {E : Env} {s : Invocation} {o : ObjId} {n : Int}
    (h : PrivateBytesPre E s o n) : Invocation.KeyFree s o := h.2.2

/-- The failed resize under the folded precondition: the stolen id is in no
reference set and its cell is gone. -/
theorem privateBytesResize_error_forgets {E : Env} {s t : Invocation} {o : ObjId}
    {n : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpre : PrivateBytesPre E s o n)
    (hpost : (bytesResize E).postErr s [.obj (some o), .num n] r out e t)
    (hne : o ∉ e.value.toList ++ e.traceback.toList) :
    o ∉ t.owned ∧ o ∉ t.borrowed ∧ t.heap.live o = false ∧ o ∉ t.errRefs :=
  bytesResize_error_forgets (E := E) hpre.contract hpost hne

/-- The failed resize under the folded precondition preserves the invocation
invariant. -/
theorem privateBytesResize_error_safe {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s) (hpre : PrivateBytesPre E s o n)
    (hlive : ∀ x, x ∈ e.value.toList ++ e.traceback.toList →
      (s.heap.eraseId o).live x = true)
    (hpost : (bytesResize E).postErr s [.obj (some o), .num n] r out e t) :
    Invocation.Safe S t :=
  bytesResize_error_safe (S := S) (E := E) hsafe hpre.unshared hpre.contract hlive hpost

/-- The successful resize under the key-free caller condition, closing C44's
global key-identity hypothesis. -/
theorem bytesResize_ok_safe_keyFree {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s) (hkf : Invocation.KeyFree s o)
    (hpost : (bytesResize E).postOk s [.obj (some o), .num n] r out t) :
    t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err ∧
      Heap.WellFormed S t.heap ∧ Invocation.Safe S t := by
  unfold bytesResize at hpost
  obtain ⟨bt, bt', hcell, hcell', hsize, hprefix, hr, hout, hown, hbor, herr,
    hheap_eq⟩ := hpost
  obtain ⟨c, hl, hc⟩ := hcell
  let f : HeapObject → HeapObject := fun e => { e with obj := .bytes bt' }
  have hheapWF : Heap.WellFormed S t.heap := by
    rw [hheap_eq]
    exact bytesCell_modify_wellFormed_keyFree hsafe.1.heap hl hc hkf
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

/-- The successful resize under the folded private precondition. -/
theorem privateBytesResize_ok_safe {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s) (hpre : PrivateBytesPre E s o n)
    (hpost : (bytesResize E).postOk s [.obj (some o), .num n] r out t) :
    t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err ∧
      Heap.WellFormed S t.heap ∧ Invocation.Safe S t :=
  bytesResize_ok_safe_keyFree (S := S) hsafe hpre.keyFree hpost

/-! ### Unicode allocation failure -/

/-- `PyUnicode_New`'s failure post is the allocation-failure post: a null
result, the allocation bucket, and the raised error. -/
theorem unicodeNew_err_allocErr {E : Env} {s t : Invocation} {size maxchar : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpost : (unicodeNew E).postErr s [.num size, .num maxchar] r out e t) :
    AllocErrPost s r e t := by
  unfold unicodeNew at hpost
  obtain ⟨hr, -, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_⟩
  · rw [he]
  · rw [ht, he]

/-- The failed Unicode allocation preserves the invocation invariant. -/
theorem unicodeNew_err_safe {S : Singletons} {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpost : (unicodeNew E).postErr s [.num size, .num maxchar] r out e t) :
    Invocation.Safe S t := by
  have hp := hpost
  unfold unicodeNew at hp
  obtain ⟨-, -, he, ht⟩ := hp
  refine AllocErrPost.safe hsafe (unicodeNew_err_allocErr hpost) ?_
  intro o ho
  rw [he] at ho
  simp at ho

/-- `PyUnicode_New`'s success path: the result is a fresh, childless, dict-free
scalar string, and the invocation stays safe.  C3's post omits freshness, so
the caller's fresh-id obligation is explicit. -/
theorem unicodeNew_ok_safe {S : Singletons} {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpre : (unicodeNew E).pre s [.num size, .num maxchar])
    (hpost : (unicodeNew E).postOk s [.num size, .num maxchar] r out t)
    (hfresh : ∀ o, r = .newRef o →
      o ∉ s.heap.objects ∧ o ∉ s.owned ∧ o ∉ s.borrowed) :
    Invocation.Safe S t := by
  unfold unicodeNew at hpre hpost
  obtain ⟨hsize, hmax, hmaxb⟩ := hpre
  obtain ⟨o, cps, hlen, hbound, hr, hout, ht⟩ := hpost
  obtain ⟨hfr, how, hbo⟩ := hfresh o hr
  have hstr : (PyStr.mk (StrKind.ofMaxChar maxchar.toNat) cps).wellFormed := by
    refine unicodeNew_str_wellFormed ?_ hbound
    omega
  rw [ht]
  refine allocPost_safe (S := S) (s := s)
    (t := s.alloc o (.str ⟨StrKind.ofMaxChar maxchar.toNat, cps⟩))
    (k := .str ⟨StrKind.ofMaxChar maxchar.toNat, cps⟩) (r := r)
    hsafe ⟨o, hr, hfr, how, hbo, rfl⟩ hstr rfl rfl ?_ ?_ ?_
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ### Private dict entry points -/

/-- `_PyDict_NewPresized`'s failure post is the allocation-failure post. -/
theorem dictNewPresized_err_allocErr {E : Env} {s t : Invocation} {m : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpost : (dictNewPresized E).postErr s [.num m] r out e t) :
    AllocErrPost s r e t := by
  unfold dictNewPresized at hpost
  obtain ⟨hr, -, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_⟩
  · rw [he]
  · rw [ht, he]

/-- The failed presized allocation preserves the invocation invariant. -/
theorem dictNewPresized_err_safe {S : Singletons} {E : Env} {s t : Invocation}
    {m : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpost : (dictNewPresized E).postErr s [.num m] r out e t) :
    Invocation.Safe S t := by
  have hp := hpost
  unfold dictNewPresized at hp
  obtain ⟨-, -, he, ht⟩ := hp
  refine AllocErrPost.safe hsafe (dictNewPresized_err_allocErr hpost) ?_
  intro o ho
  rw [he] at ho
  simp at ho

/-- A caller that supplies the model hash of the live key satisfies the private
known-hash precondition exactly; this is the forward direction of C4's
`knownHash_agrees`. -/
theorem knownHash_pre_of_model {E : Env} {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)}
    (hd : CellIs s d (.dict es)) (hk : s.heap.live k = true)
    (hv : s.heap.live v = true) :
    (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some v),
        .num (hashScalar (((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0))] := by
  unfold dictSetItemKnownHash
  exact ⟨es, hd, hk, hv, rfl⟩

/-- The caller-side admission of the private known-hash entry point when the
caller computes the hash with the model. -/
theorem knownHash_admits_of_model {E : Env} {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)}
    (hlink : E.privateLinked = true)
    (hd : CellIs s d (.dict es)) (hk : s.heap.live k = true)
    (hv : s.heap.live v = true) :
    (dictSetItemKnownHash E).Admits s
      [.obj (some d), .obj (some k), .obj (some v),
        .num (hashScalar (((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0))] :=
  ⟨hlink, knownHash_pre_of_model hd hk hv⟩

/-- A dict upsert changes only the heap: the private dict entry points take no
and release no reference. -/
theorem Invocation.dictUpsert_reference_unchanged (s : Invocation) (d k v : ObjId) :
    (s.dictUpsert d k v).owned = s.owned ∧
      (s.dictUpsert d k v).borrowed = s.borrowed ∧
      (s.dictUpsert d k v).err = s.err := by
  unfold Invocation.dictUpsert
  split
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The successful known-hash insert leaves every reference set unchanged: the
borrowed key and value are consumed by nobody. -/
theorem knownHash_ok_reference_unchanged {E : Env} {s t : Invocation}
    {d k v : ObjId} {h : Int} {r : ApiResult} {out : List Arg}
    (hpost : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out t) :
    t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err := by
  unfold dictSetItemKnownHash at hpost
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  rw [ht]
  exact Invocation.dictUpsert_reference_unchanged s d k v

/-! ### Hash type -/

/-- The C `Py_hash_t` range on the LP64 target: signed 64-bit. -/
def PyHashT (h : Int) : Prop :=
  -9223372036854775808 ≤ h ∧ h < 9223372036854775808

/-- The sentinel-adjusted hash is never the error value `-1`. -/
theorem hashScalar_never_neg_one (h : Int) : hashScalar h ≠ -1 := by
  unfold hashScalar
  by_cases hh : h = -1
  · rw [if_pos hh]; decide
  · rw [if_neg hh]; exact hh

/-- The sentinel adjustment preserves the `Py_hash_t` range. -/
theorem hashScalar_preserves_PyHashT {h : Int} (hh : PyHashT h) :
    PyHashT (hashScalar h) := by
  unfold PyHashT hashScalar at *
  by_cases h1 : h = -1
  · rw [if_pos h1]; constructor <;> decide
  · rw [if_neg h1]; exact hh

theorem PyHashT.hashScalar_iff (h : Int) :
    PyHashT (hashScalar h) ↔ PyHashT h := by
  constructor
  · intro hh
    by_cases h1 : h = -1
    · rw [h1]; unfold PyHashT; constructor <;> decide
    · have h2 : hashScalar h = h := by
        unfold hashScalar; rw [if_neg h1]
      rwa [h2] at hh
  · exact hashScalar_preserves_PyHashT

/-- A 14-codepoint ASCII string: the model's polynomial fold exceeds the
signed 64-bit range. -/
def hashOverflowStr : PyStr := ⟨.ascii, List.replicate 14 122⟩

def hashOverflowObj : PyObject := .str hashOverflowStr

theorem hashOverflowObj_not_PyHashT : ¬ PyHashT hashOverflowObj.hashModelB := by
  unfold PyHashT hashOverflowObj hashOverflowStr PyObject.hashModelB
  decide

/-- The raw model hash is not always a C `Py_hash_t`; the equality C3's
known-hash pre asserts therefore cannot be read as an identification of the
model hash with the runtime's hash. -/
theorem hashModelB_not_always_PyHashT : ¬ ∀ o : PyObject, PyHashT o.hashModelB := by
  intro hall
  exact hashOverflowObj_not_PyHashT (hall hashOverflowObj)

/-- The modulus CPython's string/bytes hashes reduce modulo (`2^61 - 1`). -/
def hashMod : Int := 2305843009213693951

theorem hashMod_pos : 0 < hashMod := by decide

/-- Reducing any integer by the hash modulus lands in the `Py_hash_t` range. -/
theorem hashReduced_PyHashT (h : Int) : PyHashT (h % hashMod) := by
  have hb : hashMod ≠ 0 := by decide
  have hp : 0 < hashMod := hashMod_pos
  have h1 : 0 ≤ h % hashMod := Int.emod_nonneg h hb
  have h2 : h % hashMod < hashMod := Int.emod_lt_of_pos h hp
  have h3 : hashMod ≤ 9223372036854775808 := by decide
  unfold PyHashT
  omega

/-- A runtime hash agreeing with the model and bounded by `Py_hash_t`. -/
def HashRuntimeAgreement (runtimeHash : PyObject → Int) : Prop :=
  (∀ o, PyHashT (runtimeHash o)) ∧
    (∀ o, runtimeHash o = hashScalar o.hashModelB)

/-- No `Py_hash_t`-valued runtime hash can agree with the raw model hash on
every object: the reduction is a real external step, not a consequence of the
model. -/
theorem no_hashRuntimeAgreement :
    ¬ ∃ H : PyObject → Int, HashRuntimeAgreement H := by
  rintro ⟨H, hbound, hagree⟩
  have hb := hbound hashOverflowObj
  rw [hagree hashOverflowObj] at hb
  exact hashOverflowObj_not_PyHashT ((PyHashT.hashScalar_iff _).1 hb)

/-- The model-facing hash boundary claim; refuted above, recorded here so the
external trust list names it. -/
def HashBoundaryClaim : Prop := ∃ H : PyObject → Int, HashRuntimeAgreement H

theorem hashBoundaryClaim_refuted : ¬ HashBoundaryClaim := no_hashRuntimeAgreement

/-! ### Exception-class bucket -/

/-- The CPython class name each bucket stands for. -/
def PyExcClass.cpythonName : PyExcClass → String
  | .memory => "MemoryError"
  | .type => "TypeError"
  | .value => "ValueError"
  | .buffer => "BufferError"
  | .attribute => "AttributeError"
  | .overflow => "OverflowError"
  | .jsonDecode => "JSONDecodeError"
  | .limit => "RecursionError"
  | .runtime => "RuntimeError"

/-- The single bucket an allocation failure may carry. -/
def PyExcClass.isAllocationBucket (c : PyExcClass) : Bool := c == .memory

theorem memory_isAllocationBucket : PyExcClass.memory.isAllocationBucket = true := rfl

theorem type_not_allocationBucket : PyExcClass.type.isAllocationBucket = false := rfl

/-- Every class bucket names a CPython exception class. -/
def ExcClassBoundaryClaim : Prop := ∀ c : PyExcClass, c.cpythonName ≠ ""

theorem excClassBoundaryClaim : ExcClassBoundaryClaim := by
  intro c; cases c <;> decide

/-- An allocation-failure post carries exactly the allocation bucket. -/
theorem allocErrPost_class {s t : Invocation} {r : ApiResult} {e : PyErr}
    (h : AllocErrPost s r e t) : e.cls.isAllocationBucket = true := by
  obtain ⟨-, hcls, -⟩ := h
  rw [hcls]; rfl

/-- An allocation failure names the allocation bucket and leaves the heap as it
was: the contract-level consequence the private surface uses. -/
theorem allocErrPost_memory_unchanged {s t : Invocation} {r : ApiResult} {e : PyErr}
    (h : AllocErrPost s r e t) :
    e.cls.isAllocationBucket = true ∧ t.heap = s.heap :=
  ⟨allocErrPost_class h, (AllocErrPost.unchanged h).2.1⟩

/-! ### Probe hypotheses -/

/-- The measured layout and probe facts the private contracts consume.  The
`Env` already stores the two consistency proofs as fields; this names the whole
bundle once so each C3 hypothesis is one projection. -/
structure PrivateHypotheses (E : Env) : Prop where
  layout : E.layout.Assumptions
  unicode : E.unicodeProbe.Consistent E.layout.unicode
  long : E.longProbe.Consistent E.layout.long
  bytesReady : E.bytesResizeReady = true
  privateLinked : E.privateLinked = true

theorem CpythonLayout.Assumptions.bytes {L : CpythonLayout} (h : L.Assumptions) :
    L.bytes.Holds := by
  obtain ⟨-, -, -, -, -, -, -, hb, -, -⟩ := h
  exact hb

theorem CpythonLayout.Assumptions.unicode {L : CpythonLayout} (h : L.Assumptions) :
    L.unicode.Assumptions := by
  obtain ⟨-, -, -, -, hu, -, -, -, -, -⟩ := h
  exact hu

theorem CpythonLayout.Assumptions.dict {L : CpythonLayout} (h : L.Assumptions) :
    L.dict.Assumptions := by
  obtain ⟨-, -, -, -, -, -, hd, -, -, -⟩ := h
  exact hd

theorem PrivateHypotheses.unicodeHyp {E : Env} (h : PrivateHypotheses E) :
    (unicodeNew E).hyp := h.layout.unicode

theorem PrivateHypotheses.bytesHyp {E : Env} (h : PrivateHypotheses E) :
    (bytesResize E).hyp := ⟨h.layout.bytes, h.bytesReady⟩

theorem PrivateHypotheses.dictNewHyp {E : Env} (h : PrivateHypotheses E) :
    (dictNewPresized E).hyp := h.privateLinked

theorem PrivateHypotheses.knownHashHyp {E : Env} (h : PrivateHypotheses E) :
    (dictSetItemKnownHash E).hyp := h.privateLinked

/-- A failed Unicode probe leaves the reader on the interpreter path. -/
theorem UnicodeProbe.viaInterpreter_of_not_detected {p : UnicodeProbe}
    (h : ¬ (p.asciiDetected = true ∧ p.unitsDetected = true)) :
    p.readMode = .viaInterpreter := by
  unfold UnicodeProbe.readMode
  rw [if_neg h]

/-- A fully detected probe reads in place only at offsets behind the compact
header: the ASCII data offset is a data offset, and the unit offset is the
compact header size. -/
theorem UnicodeProbe.inPlace_offsets_bounded {p : UnicodeProbe} {L : PyUnicodeLayout}
    (hp : p.Consistent L) (hL : L.Assumptions) (hm : p.readMode = .inPlace) :
    L.asciiHeaderSize ≤ p.asciiOffset ∧ p.unitsOffset = L.compactHeaderSize := by
  have hmode := (UnicodeProbe.readMode_iff p).1.mp hm
  have hreads := hp.reads hL
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hL
  have hascii : p.asciiOffset = 40 ∨ p.asciiOffset = 48 := hreads.1 hmode.1
  have hunits : p.unitsOffset = 56 := hreads.2.1 hmode.2
  constructor
  · rcases hascii with h | h <;> omega
  · rw [hunits, h5]

/-! ### Combined dict-table probe -/

/-- A measured combined-table probe: the gate's readings plus the keys object's
`log2_size`, which `PyDictLayout` does not itself carry. -/
structure DictTableProbe where
  combined : Bool
  kind : Nat
  log2Size : Nat
  log2IndexBytes : Nat
  nentries : Nat
  valuesPresent : Bool
deriving Repr, DecidableEq

/-- The probe accepts a table when the gate's five readings hold and the entry
count fits the `2 ^ log2Size` slot array the keys object was allocated for. -/
def DictTableProbe.Consistent (p : DictTableProbe) (L : PyDictLayout) : Prop :=
  p.combined = true ∧ p.kind ≠ L.splitKind ∧ 3 ≤ p.log2IndexBytes ∧
    p.nentries ≤ 2 ^ p.log2Size ∧ p.valuesPresent = false

/-- The gate the private walker checks, as a `DictTableGate`. -/
def DictTableProbe.gate (p : DictTableProbe) : DictTableGate :=
  { combined := p.combined, kind := p.kind, log2IndexBytes := p.log2IndexBytes,
    nentries := (p.nentries : Int), valuesPresent := p.valuesPresent }

theorem DictTableProbe.accepts {p : DictTableProbe} {L : PyDictLayout}
    (hp : p.Consistent L) : p.gate.Accepts L := by
  obtain ⟨hc, hk, hw, -, hv⟩ := hp
  unfold DictTableProbe.gate DictTableGate.Accepts
  refine ⟨hc, hk, hw, ?_, hv⟩
  show (0 : Int) ≤ (p.nentries : Int)
  omega

/-- Every entry the probe reports lies inside the entry block implied by its
own `log2Size`, for either entry stride. -/
theorem PyDictLayout.entry_within_block (L : PyDictLayout) {log2Size log2IndexBytes
    i entrySize : Nat} (hi : i < 2 ^ log2Size) (hpos : 0 < entrySize) :
    L.entryOffset log2Size log2IndexBytes i entrySize + entrySize ≤
      L.entriesBase log2Size log2IndexBytes + 2 ^ log2Size * entrySize := by
  unfold PyDictLayout.entryOffset
  have hle : i + 1 ≤ 2 ^ log2Size := Nat.succ_le_of_lt hi
  have hmul : (i + 1) * entrySize ≤ 2 ^ log2Size * entrySize :=
    Nat.mul_le_mul_right entrySize hle
  have hsucc : (i + 1) * entrySize = i * entrySize + entrySize := Nat.succ_mul i entrySize
  omega

/-- C411's entry bound with the measured `log2Size`: no free parameter. -/
theorem DictTableProbe.entry_bound {p : DictTableProbe} {L : PyDictLayout}
    (hp : p.Consistent L) (hL : L.Assumptions) {i : Nat} (hi : i < p.nentries)
    (entrySize : Nat) (hpos : 0 < entrySize) :
    L.entryOffset p.log2Size p.log2IndexBytes i entrySize + entrySize ≤
      L.entriesBase p.log2Size p.log2IndexBytes + 2 ^ p.log2Size * entrySize := by
  obtain ⟨-, -, -, hcap, -⟩ := hp
  exact PyDictLayout.entry_within_block L (Nat.lt_of_lt_of_le hi hcap) hpos

/-- The measured probe also supplies C411's entry-block start bound, with its
own `log2Size` and index width. -/
theorem DictTableProbe.entriesBase_bound {p : DictTableProbe} {L : PyDictLayout}
    (hp : p.Consistent L) (hL : L.Assumptions) :
    32 + 2 ^ p.log2Size * 8 ≤ L.entriesBase p.log2Size p.log2IndexBytes := by
  have hacc := DictTableProbe.accepts hp
  have h := DictTableGate.fields_and_offsets (g := p.gate) (L := L) hacc hL
    p.log2Size 0
  obtain ⟨-, -, -, -, -, -, hbase, -, -⟩ := h
  simpa [DictTableProbe.gate] using hbase

/-! ### External boundary record -/

/-- How much of an external claim the tree establishes. -/
inductive BoundaryStatus where
  | proved
  | refuted
  | open
deriving DecidableEq, Repr

/-- One named external trust entry. -/
structure BoundaryEntry where
  id : String
  status : BoundaryStatus
  claim : String
deriving DecidableEq, Repr

/-- The X4/X5 trust list the private contracts are conditional on.  The hash
entry is refuted for the raw model hash (see `no_hashRuntimeAgreement`), so a
deployment must reduce the hash before equating it with `Py_hash_t`; the
remaining entries are external measurements or the interpreter/allocator. -/
def externalBoundary : List BoundaryEntry :=
  [ ⟨"X4-hash", .refuted, "the runtime Py_hash_t equals the raw model hash"⟩,
    ⟨"X4-exception-class", .open, "the PyExcClass buckets are the CPython static classes"⟩,
    ⟨"X4-layout", .open, "the running interpreter's layout is the pinned one"⟩,
    ⟨"X4-interpreter", .open, "the interpreter executes the modeled API as C3 states"⟩,
    ⟨"X5-allocator", .open, "the platform allocator's failure path is the model's"⟩ ]

theorem boundary_ids_distinct :
    (externalBoundary.map (fun e => e.id)).Nodup := by decide

theorem boundary_has_open_external :
    externalBoundary.any (fun e => e.status == .open) = true := by decide

theorem boundary_hash_refuted :
    externalBoundary.any (fun e => e.id == "X4-hash" && e.status == .refuted) = true := by
  decide

/-- Preserving the caller-side key-free condition across a bytes payload write:
only the target cell changes, and a bytes cell has no dict entries. -/
theorem Heap.keyFree_modify_bytes {h : Heap} {o : ObjId} {bt : Bytes}
    (hk : ∀ e, e ∈ h → o ∉ e.2.obj.dictEntries.map Prod.fst) :
    ∀ e, e ∈ h.modify o (fun c => { c with obj := .bytes bt }) →
      o ∉ e.2.obj.dictEntries.map Prod.fst := by
  induction h with
  | nil => intro e he; simp [Heap.modify] at he
  | cons cell rest ih =>
      obtain ⟨i, c0⟩ := cell
      intro e he
      by_cases hio : i = o
      · rw [Heap.modify, if_pos hio] at he
        rcases List.mem_cons.mp he with hEq | hrest
        · subst hEq
          simp [PyObject.dictEntries]
        · exact hk e (List.mem_cons_of_mem _ hrest)
      · rw [Heap.modify, if_neg hio] at he
        rcases List.mem_cons.mp he with hEq | hrest
        · subst hEq
          exact hk (i, c0) (List.mem_cons_self ..)
        · exact ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)) e hrest

theorem Invocation.KeyFree.modify_bytes {s : Invocation} {o : ObjId} {bt : Bytes}
    (hk : s.KeyFree o) :
    ({ s with heap := s.heap.modify o (fun e => { e with obj := .bytes bt }) }).KeyFree o := by
  unfold Invocation.KeyFree at hk ⊢
  exact Heap.keyFree_modify_bytes hk

/-- A fresh bytes allocation has no dictionary entry naming its id, so it is
key-free. -/
theorem Invocation.keyFree_alloc {S : Singletons} {s : Invocation} {o : ObjId}
    {obj : PyObject} (hsafe : Invocation.Safe S s) (hfresh : o ∉ s.heap.objects)
    (hde : obj.dictEntries = []) :
    (s.alloc o obj).KeyFree o := by
  intro e he hmem
  unfold Invocation.alloc at he
  rw [List.mem_append] at he
  rcases he with heOld | heNew
  · have hdlAll : ∀ p ∈ e.2.obj.dictEntries,
        (s.heap.live p.1 && s.heap.live p.2) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hsafe.1.heap.dict_live e heOld)
    obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp hmem
    have hpall := hdlAll p hp
    have hliveP1 : s.heap.live p.1 = true :=
      (Bool.and_eq_true_iff.mp hpall).1
    have hliveKey : s.heap.live o = true := by
      rw [← hpfst]; exact hliveP1
    unfold Heap.live at hliveKey
    rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hliveKey
    simp at hliveKey
  · rw [List.mem_singleton] at heNew
    rw [heNew] at hmem
    simp [hde] at hmem

/-- A fresh `PyBytes_FromStringAndSize` post supplies the private resize
precondition for every non-negative new size. -/
theorem PrivateBytesPre.of_fresh_alloc {S : Singletons} {E : Env}
    {s t : Invocation} {o : ObjId} {bt : Bytes} {n : Int} {r : ApiResult}
    (hsafe : Invocation.Safe S s)
    (hpost : AllocPost s (.bytes bt) r t) (hr : r = .newRef o) (hn : 0 ≤ n) :
    PrivateBytesPre E t o n := by
  have hpostKeep := hpost
  obtain ⟨o', hr', hfresh, hown, hbor, ht⟩ := hpost
  have ho : o' = o := by
    have hEq : ApiResult.newRef o' = ApiResult.newRef o := hr'.symm.trans hr
    cases hEq; rfl
  subst ho
  subst ht
  have hlook : (s.alloc o' (.bytes bt)).heap.lookup o' =
      some ({ obj := .bytes bt, refcnt := 1, immortal := false } : HeapObject) := by
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp
  have hedge0 : s.heap.edgeCount o' = 0 := by
    cases hzero : s.heap.edgeCount o' with
    | zero => rfl
    | succ k =>
        exfalso
        have hpos : 0 < s.heap.edgeCount o' := by omega
        have hlive := Heap.live_of_edgeCount_pos hsafe.1.heap hpos
        unfold Heap.live at hlive
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
        simp at hlive
  have herrOld : o' ∉ s.errRefs :=
    AllocPost.fresh_not_errRef (k := .bytes bt) (r := r) (o := o') hpostKeep
      hsafe.1.exceptionRefsLive hr'
  refine ⟨?_, ?_, ?_⟩
  · unfold bytesResize
    refine ⟨bt, ({ obj := .bytes bt, refcnt := 1, immortal := false } : HeapObject),
      ⟨{ obj := .bytes bt, refcnt := 1, immortal := false }, hlook, rfl⟩,
      hlook, hn, List.mem_cons_self .., hbor⟩
  · refine ⟨?_, ?_, ?_⟩
    · change (s.heap ++ [(o', ({ obj := .bytes bt, refcnt := 1, immortal := false } : HeapObject))]).edgeCount o' = 0
      rw [Heap.edgeCount_append_of_children_nil (p := (o', ({ obj := .bytes bt, refcnt := 1, immortal := false } : HeapObject))) (by rfl)]
      exact hedge0
    · intro c hlc
      change (s.heap ++ [(o', ({ obj := .bytes bt, refcnt := 1, immortal := false } : HeapObject))]).lookup o' = some c at hlc
      rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)] at hlc
      simp at hlc
      subst hlc
      rfl
    · simpa [Invocation.errRefs, Invocation.alloc] using herrOld
  · exact Invocation.keyFree_alloc hsafe hfresh (by rfl)

/-- A successful resize preserves the private bytes precondition for every
non-negative follow-up size. -/
theorem PrivateBytesPre.preserve_ok {E : Env} {s t : Invocation} {o : ObjId}
    {n : Int} {r : ApiResult} {out : List Arg}
    (hpre : PrivateBytesPre E s o n)
    (hpost : (bytesResize E).postOk s [.obj (some o), .num n] r out t) :
    ∀ n' : Int, 0 ≤ n' → PrivateBytesPre E t o n' := by
  intro n' hn'
  obtain ⟨bt, c, hcell, hlook, hn, hownS, hborS⟩ := hpre.contract
  obtain ⟨hnoEdge, himm, herr⟩ := hpre.unshared
  obtain ⟨bt0, bt1, hcellS, hcellT, hsize, hprefix, hr, hout, hownT, hborT,
    herrT, hheapT⟩ := by
    unfold bytesResize at hpost
    exact hpost
  have hc : c.obj = .bytes bt := by
    obtain ⟨c', hl', hobj'⟩ := hcell
    rw [hlook] at hl'
    have heqc : c = c' := Option.some.inj hl'
    rw [heqc]
    exact hobj'
  obtain ⟨cT, hlookT, hobjT⟩ := hcellT
  have hEdge : t.heap.edgeCount o = 0 := by
    rw [hheapT]
    rw [Heap.edgeCount_modify_of_lookup_children (h := s.heap) (o := o)
      (f := fun e => { e with obj := .bytes bt1 }) (c := c) hlook
      (by rw [hc]; rfl)]
    exact hnoEdge
  have hImm : ∀ c', t.heap.lookup o = some c' → c'.immortal = false := by
    intro c' hlc'
    rw [hheapT, Heap.lookup_modify_self] at hlc'
    cases hl : s.heap.lookup o with
    | none => rw [hl] at hlc'; simp at hlc'
    | some c0 =>
        rw [hl] at hlc'
        simp at hlc'
        rw [← hlc']
        exact himm c0 hl
  have hErr : o ∉ t.errRefs := by
    simpa [Invocation.errRefs, herrT] using herr
  have hkfT : t.KeyFree o := by
    have hkfS : s.KeyFree o := hpre.keyFree
    unfold Invocation.KeyFree at hkfS ⊢
    rw [hheapT]
    exact Heap.keyFree_modify_bytes hkfS
  refine ⟨?_, ⟨hEdge, hImm, hErr⟩, hkfT⟩
  unfold bytesResize
  refine ⟨bt1, cT, ⟨cT, hlookT, hobjT⟩, hlookT, hn', ?_, ?_⟩
  · rw [hownT]; exact hownS
  · rw [hborT]; exact hborS

/-- The model-side claim the class record names, proved: every bucket has a
nonempty CPython class name. -/
theorem class_record_proved : ExcClassBoundaryClaim := excClassBoundaryClaim

/-- The four open entries are exactly the named interpreter/layout/allocator
assumptions; no open entry is an unproved model assertion. -/
theorem externalBoundary_open_entries_named :
    ∀ e ∈ externalBoundary, e.status = .open →
      e.id = "X4-exception-class" ∨ e.id = "X4-layout" ∨
      e.id = "X4-interpreter" ∨ e.id = "X5-allocator" := by
  decide

/-- A runtime hash that agrees with the model after the pinned reduction modulo
`2^61 - 1`: this is the corrected hash boundary, since the unreduced raw model
hash is not always a `Py_hash_t` (`hashModelB_not_always_PyHashT`). -/
def HashRuntimeAgreementReduced (runtimeHash : PyObject → Int) : Prop :=
  (∀ o, PyHashT (runtimeHash o)) ∧
    (∀ o, runtimeHash o = hashScalar (o.hashModelB % hashMod))

/-- The reduced-model runtime hash is bounded on every object and agrees with
the model after reduction. -/
theorem hashRuntimeAgreementReduced_exists :
    ∃ H : PyObject → Int, HashRuntimeAgreementReduced H :=
  ⟨fun o => hashScalar (o.hashModelB % hashMod),
    fun o => hashScalar_preserves_PyHashT (hashReduced_PyHashT (o.hashModelB)),
    fun _ => rfl⟩

/-- The reduced boundary claim is kernel-checked, unlike the refuted raw
equality entry in `externalBoundary`. -/
def HashBoundaryClaimReduced : Prop :=
  ∃ H : PyObject → Int, HashRuntimeAgreementReduced H

theorem hashBoundaryClaimReduced_holds : HashBoundaryClaimReduced :=
  hashRuntimeAgreementReduced_exists

/-- Any reduced runtime hash agrees with the model's sentinel-adjusted scalar
on every object. -/
theorem HashRuntimeAgreementReduced.agrees {H : PyObject → Int}
    (h : HashRuntimeAgreementReduced H) (o : PyObject) :
    H o = hashScalar (o.hashModelB % hashMod) := h.2 o

/-- The refuted raw hash equality is replaced at the model boundary by the
kernel-checked reduced hash agreement. -/
theorem boundary_hash_corrected :
    externalBoundary.any (fun e => e.id == "X4-hash" && e.status == .refuted) = true ∧
      HashBoundaryClaimReduced :=
  ⟨boundary_hash_refuted, hashBoundaryClaimReduced_holds⟩

/-- A kernel-checked corrected hash contract: a concrete runtime hash that is
bounded by `Py_hash_t` everywhere and agrees with the reduced model hash. -/
structure ReducedHashContract where
  runtimeHash : PyObject → Int
  bounded : ∀ o, PyHashT (runtimeHash o)
  agrees : ∀ o, runtimeHash o = hashScalar (o.hashModelB % hashMod)

def reducedHashContract_witness : ReducedHashContract where
  runtimeHash := fun o => hashScalar (o.hashModelB % hashMod)
  bounded := fun o => hashScalar_preserves_PyHashT (hashReduced_PyHashT (o.hashModelB))
  agrees := fun _ => rfl

theorem reducedHashContract_nonempty : Nonempty ReducedHashContract :=
  ⟨reducedHashContract_witness⟩

theorem ReducedHashContract.toHashRuntimeAgreementReduced
    (h : ReducedHashContract) :
    HashRuntimeAgreementReduced h.runtimeHash :=
  ⟨h.bounded, h.agrees⟩

/-- The kernel-checked contract each boundary status denotes: an open entry is
one of the four named X4/X5 interpreter/layout/allocator assumptions, and the
only refuted entry is the raw hash equality with its kernel-checked refutation. -/
def BoundaryEntry.StatusContract (e : BoundaryEntry) : Prop :=
  match e.status with
  | .proved => True
  | .refuted => e.id = "X4-hash" ∧ ¬ HashBoundaryClaim
  | .open =>
      e.id = "X4-exception-class" ∨ e.id = "X4-layout" ∨
        e.id = "X4-interpreter" ∨ e.id = "X5-allocator"

/-- Every entry in the CPython boundary list satisfies the contract of its
recorded status; no status is asserted without a matching kernel-checked
proposition. -/
theorem externalBoundary_status_contracts :
    ∀ e ∈ externalBoundary, BoundaryEntry.StatusContract e := by
  intro e he
  simp only [externalBoundary, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, hashBoundaryClaim_refuted⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The reconciled boundary summary: the legacy status counts are unchanged,
every status is backed by its kernel-checked contract, and the corrected
reduced hash contract is provided. -/
theorem boundary_status_reconciled :
    externalBoundary.length = 5 ∧
    (externalBoundary.filter (fun e => e.status == .open)).length = 4 ∧
    (externalBoundary.filter (fun e => e.status == .refuted)).length = 1 ∧
    (∀ e ∈ externalBoundary, BoundaryEntry.StatusContract e) ∧
    Nonempty ReducedHashContract ∧
    HashBoundaryClaimReduced := by
  refine ⟨by decide, by decide, by decide, externalBoundary_status_contracts,
    reducedHashContract_nonempty, hashBoundaryClaimReduced_holds⟩

end Zjson.CPython
