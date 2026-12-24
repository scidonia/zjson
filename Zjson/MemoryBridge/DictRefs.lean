/-
The source-level private-dict ownership boundary in the Python builder.

`zigolean_dom.zig` `newDictFromRefs` allocates with `PyDict_New` for an empty
pair list and `_PyDict_NewPresized` otherwise, inserts each pair with
`_PyDict_SetItem_KnownHash`, and then drops its own key and value references
with `Py_DecRef`.  On a failed insert it drops the dict instead and leaves the
current and remaining caller slots populated.  This module states those
source-call effects against C2/C3/C4/C7: one successful pair transfer under a
fresh unique key, one failed pair with its dict cleanup, and the presized
allocation.  The loop itself is a list recursion over these steps.  Duplicate key replacement, both `PyObject_Hash` outcomes, and the pair-loop
composition are modelled below; the single-owner C2 set limitation remains a
wall.

The C2 ownership set is a set of identities.  The shipped builder can hold two
independent owned references to the same cached key/singleton, which a single
set cannot represent; that limitation is recorded as a statement wall in
`Zjson.MemoryBridge.Register`, not hidden by a weakened ownership predicate.
-/
import Zjson.CPython.Private
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

theorem List.mem_removeId_of_ne {l : List ObjId} {o x : ObjId}
    (hx : x ∈ l) (hne : x ≠ o) : x ∈ List.removeId l o := by
  unfold List.removeId
  exact List.mem_filter.mpr ⟨hx, by simp [hne]⟩

theorem List.not_mem_removeId_of_not_mem {l : List ObjId} {o x : ObjId}
    (hx : x ∉ l) : x ∉ List.removeId l o := by
  intro h
  exact hx (List.mem_filter.mp h).1

/-- `_PyDict_NewPresized` produces a fresh owned empty dict and preserves the
invocation invariant (C4's `dictNewPresized_ok`). -/
theorem dictSource_create_safe {S : Singletons} {E : Env} {s t : Invocation}
    {m : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpost : (dictNewPresized E).postOk s [.num m] r out t) :
    ∃ d : ObjId, r = .newRef d ∧ CellIs t d (.dict []) ∧
      t.owned = d :: s.owned ∧ t.borrowed = s.borrowed ∧ Invocation.Safe S t := by
  obtain ⟨d, hr, hcell, huniq, hown, hbor, hsafeT⟩ :=
    dictNewPresized_ok (S := S) hsafe hpost
  exact ⟨d, hr, hcell, hown, hbor, hsafeT⟩

/-- One successful `newDictFromRefs` pair: the private known-hash insert leaves
the reference sets alone, then the source drops the key and value temporaries.
The two `Py_DecRef` calls are C2 releases; the result is safe and both
temporaries are gone, so the caller's slot-clearing must not release them
again. -/
theorem dictSource_pair_success {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k val = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRef E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRef E).postOk u [.obj (some val)] rV outV v) :
    Invocation.Safe S v ∧ k ∉ v.owned ∧ val ∉ v.owned := by
  have hsafeT := knownHashSetItem_contract_safe
    (a := [.obj (some d), .obj (some k), .obj (some val), .num h])
    (r := rK) (out := outK) hsafe hd hc hfind hpre hfresh hpostK
  unfold decRef at hpostKey hpostVal
  obtain ⟨-, htKey⟩ := hpostKey
  obtain ⟨-, htVal⟩ := hpostVal
  have hsafeU : Invocation.Safe S u := by
    rw [htKey]
    exact release_wellFormed hsafeT hkeyOwn hkeyErr
  have hvalU : val ∈ u.owned := by
    rw [htKey]
    exact List.mem_removeId_of_ne hvalOwn (Ne.symm hne)
  have hvalErrU : val ∉ u.errRefs := by
    rw [htKey]
    change val ∉ t.errRefs
    exact hvalErr
  have hsafeV : Invocation.Safe S v := by
    rw [htVal]
    exact release_wellFormed hsafeU hvalU hvalErrU
  have hkeyNotU : k ∉ u.owned := by
    rw [htKey]
    exact List.not_mem_removeId t.owned k
  refine ⟨hsafeV, ?_, ?_⟩
  · rw [htVal]
    exact List.not_mem_removeId_of_not_mem hkeyNotU
  · rw [htVal]
    exact List.not_mem_removeId u.owned val

/-- A failed private known-hash insert installs an exception with no value or
traceback, so the post-state's error-reference set is empty: the dict release
needs no caller error-slot hypothesis. -/
theorem dictSource_pair_failure_errRefs_nil {E : Env} {s t : Invocation}
    {d k val : ObjId} {h : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpostK : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t) :
    t.errRefs = [] := by
  have hpostCopy := hpostK
  unfold dictSetItemKnownHash at hpostCopy
  obtain ⟨-, -, he, ht⟩ := hpostCopy
  rw [ht]
  simp [Invocation.errRefs, Invocation.raise, he]

/-- One failed `_PyDict_SetItem_KnownHash` pair: the failure touches no
reference set, the source drops the newly created dict, and the key/value
temporaries remain owned for the caller's unwind.  The dict is not released
twice: it ends absent from `owned`.  The error-slot condition is discharged by
`dictSource_pair_failure_errRefs_nil`, not taken as a caller premise. -/
theorem dictSource_pair_failure {S : Singletons} {E : Env}
    {s t u : Invocation} {d k val : ObjId} {h : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpostK : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t)
    (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d) :
    Invocation.Safe S (t.release d) ∧ d ∉ (t.release d).owned ∧
      k ∈ (t.release d).owned ∧ val ∈ (t.release d).owned := by
  have herr := knownHash_err_safe (S := S) hsafe hpostK
  obtain ⟨hr, hheap, hown, hbor, hsafeT⟩ := herr
  have hdictErrT : d ∉ t.errRefs := by
    rw [dictSource_pair_failure_errRefs_nil hpostK]
    simp
  have hsafeU : Invocation.Safe S (t.release d) := by
    exact release_wellFormed hsafeT (by rw [hown]; exact hdictOwn) hdictErrT
  refine ⟨hsafeU, ?_, ?_, ?_⟩
  · exact List.not_mem_removeId t.owned d
  · exact List.mem_removeId_of_ne (by rw [hown]; exact hkeyOwn) hkeyNe
  · exact List.mem_removeId_of_ne (by rw [hown]; exact hvalOwn) hvalNe

/-- The source's `Py_DecRef` on the dict after a failed insert is the same C2
release as `sinkRelease`; the cleanup theorem is named here for the builder
call site. -/
theorem dictSource_dict_release_safe {S : Singletons} {s : Invocation} {d : ObjId}
    (hsafe : Invocation.Safe S s) (hown : d ∈ s.owned) (herr : d ∉ s.errRefs) :
    Invocation.Safe S (s.release d) ∧ d ∉ (s.release d).owned :=
  ⟨release_wellFormed hsafe hown herr, List.not_mem_removeId s.owned d⟩

/-! ## Hash success/failure and duplicate-key replacement -/

/-- A successful `PyObject_Hash` supplies exactly the hash the private
known-hash insert requires, and leaves the invocation unchanged. -/
theorem dictSource_hash_success_known_pre {E : Env} {s t : Invocation}
    {d k val : ObjId} {es : List (ObjId × ObjId)}
    {r : ApiResult} {out : List Arg}
    (hd : CellIs s d (.dict es)) (hk : s.heap.live k = true)
    (hv : s.heap.live val = true)
    (hpost : (objectHash E).postOk s [.obj (some k)] r out t) :
    ∃ h : Int, r = .int h ∧ t = s ∧
      (dictSetItemKnownHash E).pre s
        [.obj (some d), .obj (some k), .obj (some val), .num h] := by
  dsimp [objectHash] at hpost
  obtain ⟨hr, ht⟩ := hpost
  refine ⟨hashScalar (((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0),
    hr, ht, ?_⟩
  unfold dictSetItemKnownHash
  exact ⟨es, hd, hk, hv, rfl⟩

/-- The `PyObject_Hash == -1` failure path: the source drops the new dict and
returns, leaving the current key/value slots owned for the caller's unwind. -/
theorem dictSource_hash_failure {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {r : ApiResult} {out : List Arg}
    {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d)
    (hpostHash : (objectHash E).postErr s [.obj (some k)] r out e t) :
    Invocation.Safe S (t.release d) ∧ d ∉ (t.release d).owned ∧
      k ∈ (t.release d).owned ∧ val ∈ (t.release d).owned ∧
      t = s.raise e := by
  unfold objectHash at hpostHash
  obtain ⟨hr, hout, he, ht⟩ := hpostHash
  have hsafeT : Invocation.Safe S t := by
    rw [ht]
    exact raise_wellFormed hsafe (by
      intro o ho
      simp at ho)
  have hdErr : d ∉ t.errRefs := by
    rw [ht]
    simp [Invocation.errRefs, Invocation.raise]
  have hsafeU : Invocation.Safe S (t.release d) :=
    release_wellFormed hsafeT (by rw [ht]; exact hdictOwn) hdErr
  refine ⟨hsafeU, List.not_mem_removeId t.owned d, ?_, ?_, ?_⟩
  · exact List.mem_removeId_of_ne (by rw [ht]; exact hkeyOwn) hkeyNe
  · exact List.mem_removeId_of_ne (by rw [ht]; exact hvalOwn) hvalNe
  · rw [ht, he]

/-- One successful duplicate-key pair: `_PyDict_SetItem_KnownHash` replaces
the existing entry's value (the first matching key id reported by
`findKeyEqualB`), the source drops the key and value temporaries, and both
are gone from the owned set.  The replaced value is required not to be the
dict, borrowed, or named by the active exception, exactly as
`dictReplace_wellFormed` demands. -/
theorem dictSource_pair_replace {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val old oldVal : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfindF : s.heap.findKeyEqualB es k = some old)
    (hfind : List.replaceKey es old val = (es', some oldVal))
    (hnotSelf : oldVal ≠ d) (hbor : oldVal ∉ s.borrowed)
    (herr : oldVal ∉ s.errRefs)
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRef E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRef E).postOk u [.obj (some val)] rV outV v) :
    Invocation.Safe S v ∧ k ∉ v.owned ∧ val ∉ v.owned := by
  unfold dictSetItemKnownHash at hpre hpostK
  obtain ⟨-, -, hkLive, hvLive, hhash⟩ := hpre
  obtain ⟨-, ht⟩ := hpostK
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k val = s.dictReplace d old val := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfindF]
  rw [hups] at ht
  have hsafeT : Invocation.Safe S t := by
    rw [ht]
    exact dictReplace_wellFormed hsafe hd hc hfind hvLive hnotSelf hbor herr
  unfold decRef at hpostKey hpostVal
  obtain ⟨-, htKey⟩ := hpostKey
  obtain ⟨-, htVal⟩ := hpostVal
  have hsafeU : Invocation.Safe S u := by
    rw [htKey]
    exact release_wellFormed hsafeT hkeyOwn hkeyErr
  have hvalU : val ∈ u.owned := by
    rw [htKey]
    exact List.mem_removeId_of_ne hvalOwn (Ne.symm hne)
  have hvalErrU : val ∉ u.errRefs := by
    rw [htKey]
    change val ∉ t.errRefs
    exact hvalErr
  have hsafeV : Invocation.Safe S v := by
    rw [htVal]
    exact release_wellFormed hsafeU hvalU hvalErrU
  have hkeyNotU : k ∉ u.owned := by
    rw [htKey]
    exact List.not_mem_removeId t.owned k
  refine ⟨hsafeV, ?_, ?_⟩
  · rw [htVal]
    exact List.not_mem_removeId_of_not_mem hkeyNotU
  · rw [htVal]
    exact List.not_mem_removeId u.owned val

/-! ## Pair-loop composition -/

/-- The frame of one successful source pair step. -/
structure DictPairSuccess (S : Singletons) (d k val : ObjId)
    (s t : Invocation) : Prop where
  safe : Invocation.Safe S t
  d_kept : d ∈ s.owned → d ∈ t.owned
  key_out : k ∉ t.owned
  val_out : val ∉ t.owned
  owned_other : ∀ x, x ∈ s.owned → x ≠ k → x ≠ val → x ∈ t.owned
  owned_subset : ∀ x, x ∈ t.owned → x ∈ s.owned
  borrowed_eq : t.borrowed = s.borrowed
  err_eq : t.err = s.err

/-- The frame of one failed source pair step: the dict is released, the
current and remaining slots stay owned for the caller's unwind. -/
structure DictPairFailure (S : Singletons) (d k val : ObjId)
    (s t : Invocation) : Prop where
  safe : Invocation.Safe S t
  d_out : d ∉ t.owned
  key_in : k ∈ s.owned → k ∈ t.owned
  val_in : val ∈ s.owned → val ∈ t.owned
  owned_other : ∀ x, x ∈ s.owned → x ≠ d → x ∈ t.owned
  owned_subset : ∀ x, x ∈ t.owned → x ∈ s.owned
  borrowed_eq : t.borrowed = s.borrowed

/-- The shared reference-set frame of the two `Py_DecRef` cleanups after a
successful known-hash insert or replacement. -/
theorem dictPairSuccess_of_frame {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hsafeV : Invocation.Safe S v)
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hpostKey : (decRef E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRef E).postOk u [.obj (some val)] rV outV v)
    (hdOwn : d ∈ s.owned) (hdk : d ≠ k) (hdv : d ≠ val) (hne : k ≠ val) :
    DictPairSuccess S d k val s v := by
  obtain ⟨hownEq, hborEq, herrEq⟩ := knownHash_ok_reference_unchanged hpostK
  unfold decRef at hpostKey hpostVal
  obtain ⟨-, htKey⟩ := hpostKey
  obtain ⟨-, htVal⟩ := hpostVal
  have hKeyEq : u.owned = List.removeId t.owned k := by
    rw [htKey]; rfl
  have hValEq : v.owned = List.removeId u.owned val := by
    rw [htVal]; rfl
  have hborU : u.borrowed = t.borrowed := by rw [htKey]; rfl
  have hborV : v.borrowed = u.borrowed := by rw [htVal]; rfl
  have herrU : u.err = t.err := by rw [htKey]; rfl
  have herrV : v.err = u.err := by rw [htVal]; rfl
  have hkeyNotU : k ∉ u.owned := by
    rw [hKeyEq]
    exact List.not_mem_removeId t.owned k
  refine
    { safe := hsafeV
      d_kept := ?_
      key_out := ?_
      val_out := ?_
      owned_other := ?_
      owned_subset := ?_
      borrowed_eq := hborV.trans (hborU.trans hborEq)
      err_eq := herrV.trans (herrU.trans herrEq) }
  · intro hd
    have hdT : d ∈ t.owned := by rw [hownEq]; exact hd
    have hdU : d ∈ u.owned := by
      rw [hKeyEq]; exact List.mem_removeId_of_ne hdT hdk
    rw [hValEq]
    exact List.mem_removeId_of_ne hdU hdv
  · rw [hValEq]
    exact List.not_mem_removeId_of_not_mem hkeyNotU
  · rw [hValEq]
    exact List.not_mem_removeId u.owned val
  · intro x hx hxk hxv
    have hxT : x ∈ t.owned := by rw [hownEq]; exact hx
    have hxU : x ∈ u.owned := by
      rw [hKeyEq]; exact List.mem_removeId_of_ne hxT hxk
    rw [hValEq]
    exact List.mem_removeId_of_ne hxU hxv
  · intro x hx
    have hxU : x ∈ u.owned := by
      rw [hValEq] at hx; exact (List.mem_filter.mp hx).1
    have hxT : x ∈ t.owned := by
      rw [hKeyEq] at hxU; exact (List.mem_filter.mp hxU).1
    rw [hownEq] at hxT
    exact hxT

/-- A successful source pair whose key is fresh: the known-hash insert takes
the insertion branch, then the key/value temporaries are released. -/
theorem dictPairSuccess_of_insert {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k val = (es', none))
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRef E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRef E).postOk u [.obj (some val)] rV outV v)
    (hdOwn : d ∈ s.owned) (hdk : d ≠ k) (hdv : d ≠ val) :
    DictPairSuccess S d k val s v := by
  have hsafeV := (dictSource_pair_success
    (S := S) (E := E) (s := s) (t := t) (u := u) (v := v)
    (d := d) (k := k) (val := val) (h := h) (es := es) (es' := es') (c := c)
    (rK := rK) (rK' := rK') (rV := rV) (outK := outK) (outV := outV)
    hsafe hd hc hfind hpre hfresh hpostK hkeyOwn hvalOwn hne hkeyErr hvalErr
    hpostKey hpostVal).1
  exact dictPairSuccess_of_frame (S := S) (E := E)
    (s := s) (t := t) (u := u) (v := v) (d := d) (k := k) (val := val)
    (h := h) (rK := rK) (rK' := rK') (rV := rV)
    (outK := outK) (outV := outV)
    hsafeV hpostK hpostKey hpostVal hdOwn hdk hdv hne

/-- A successful source pair whose key duplicates an existing entry: the
known-hash insert replaces the old value under `findKeyEqualB`, then releases
the key/value temporaries exactly as the insert path does. -/
theorem dictPairSuccess_of_replace {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val old oldVal : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfindF : s.heap.findKeyEqualB es k = some old)
    (hfind : List.replaceKey es old val = (es', some oldVal))
    (hnotSelf : oldVal ≠ d) (hbor : oldVal ∉ s.borrowed)
    (herr : oldVal ∉ s.errRefs)
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRef E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRef E).postOk u [.obj (some val)] rV outV v)
    (hdOwn : d ∈ s.owned) (hdk : d ≠ k) (hdv : d ≠ val) :
    DictPairSuccess S d k val s v := by
  have hsafeV := (dictSource_pair_replace
    (S := S) (E := E) (s := s) (t := t) (u := u) (v := v)
    (d := d) (k := k) (val := val) (old := old) (oldVal := oldVal)
    (h := h) (es := es) (es' := es') (c := c)
    (rK := rK) (rK' := rK') (rV := rV) (outK := outK) (outV := outV)
    hsafe hd hc hfindF hfind hnotSelf hbor herr hpre hpostK hkeyOwn hvalOwn
    hne hkeyErr hvalErr hpostKey hpostVal).1
  exact dictPairSuccess_of_frame (S := S) (E := E)
    (s := s) (t := t) (u := u) (v := v) (d := d) (k := k) (val := val)
    (h := h) (rK := rK) (rK' := rK') (rV := rV)
    (outK := outK) (outV := outV)
    hsafeV hpostK hpostKey hpostVal hdOwn hdk hdv hne

/-- A hash failure at one pair: the dict is released and the current key/value
stay owned. -/
theorem dictPairFailure_of_hash {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {rH : ApiResult} {outH : List Arg}
    {e : PyErr}
    (hsafe : Invocation.Safe S s) (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d)
    (hpostHash : (objectHash E).postErr s [.obj (some k)] rH outH e t) :
    DictPairFailure S d k val s (t.release d) := by
  obtain ⟨hsafeRel, hdOut, hkIn, hvIn, ht⟩ :=
    dictSource_hash_failure (S := S) (E := E)
      (s := s) (t := t) (d := d) (k := k) (val := val)
      (r := rH) (out := outH) (e := e)
      hsafe hdictOwn hkeyOwn hvalOwn hkeyNe hvalNe hpostHash
  have hownT : t.owned = s.owned := by rw [ht]; rfl
  have hborT : t.borrowed = s.borrowed := by rw [ht]; rfl
  have hborRel : (t.release d).borrowed = t.borrowed := rfl
  refine
    { safe := hsafeRel
      d_out := hdOut
      key_in := fun _ => hkIn
      val_in := fun _ => hvIn
      owned_other := ?_
      owned_subset := ?_
      borrowed_eq := hborRel.trans hborT }
  · intro x hx hxd
    have hxt : x ∈ t.owned := by rw [hownT]; exact hx
    show x ∈ List.removeId t.owned d
    exact List.mem_removeId_of_ne hxt hxd
  · intro x hx
    have hxR : x ∈ List.removeId t.owned d := hx
    have hxt : x ∈ t.owned := (List.mem_filter.mp hxR).1
    rw [hownT] at hxt
    exact hxt

/-- A known-hash insert failure at one pair: the source drops the dict and
leaves the current key/value owned. -/
theorem dictPairFailure_of_set {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {h : Int}
    {rK : ApiResult} {outK : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s) (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d)
    (hpostK : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK e t) :
    DictPairFailure S d k val s (t.release d) := by
  obtain ⟨hsafeRel, hdOut, hkIn, hvIn⟩ :=
    dictSource_pair_failure (S := S) (E := E)
      (s := s) (t := t) (u := t) (d := d) (k := k) (val := val) (h := h)
      (r := rK) (out := outK) (e := e)
      hsafe hpostK hdictOwn hkeyOwn hvalOwn hkeyNe hvalNe
  obtain ⟨-, hheap, hown, hbor, hsafeT⟩ := knownHash_err_safe (S := S) (E := E) hsafe hpostK
  have hborRel : (t.release d).borrowed = t.borrowed := rfl
  refine
    { safe := hsafeRel
      d_out := hdOut
      key_in := fun _ => hkIn
      val_in := fun _ => hvIn
      owned_other := ?_
      owned_subset := ?_
      borrowed_eq := hborRel.trans hbor }
  · intro x hx hxd
    have hxt : x ∈ t.owned := by rw [hown]; exact hx
    show x ∈ List.removeId t.owned d
    exact List.mem_removeId_of_ne hxt hxd
  · intro x hx
    have hxR : x ∈ List.removeId t.owned d := hx
    have hxt : x ∈ t.owned := (List.mem_filter.mp hxR).1
    rw [hown] at hxt
    exact hxt

/-- The pair ids of a list of pairs, in source slot order. -/
def pairIds (pairs : List (ObjId × ObjId)) : List ObjId :=
  pairs.flatMap (fun p => [p.1, p.2])

theorem mem_pairIds_fst {pairs : List (ObjId × ObjId)} {p : ObjId × ObjId}
    (hp : p ∈ pairs) : p.1 ∈ pairIds pairs := by
  unfold pairIds
  exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩

theorem mem_pairIds_snd {pairs : List (ObjId × ObjId)} {p : ObjId × ObjId}
    (hp : p ∈ pairs) : p.2 ∈ pairIds pairs := by
  unfold pairIds
  exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩

theorem pairIds_cons (k v : ObjId) (rest : List (ObjId × ObjId)) :
    pairIds ((k, v) :: rest) = k :: v :: pairIds rest := by
  simp [pairIds]

/-- The all-success pair loop: every pair has a `DictPairSuccess` step. -/
inductive DictLoopOk (S : Singletons) (d : ObjId) :
    Invocation → List (ObjId × ObjId) → Invocation → Prop
  | nil (s : Invocation) : DictLoopOk S d s [] s
  | step (s t : Invocation) (rest : List (ObjId × ObjId)) (u : Invocation)
      (k v : ObjId)
      (hp : DictPairSuccess S d k v s t)
      (hr : DictLoopOk S d t rest u) :
      DictLoopOk S d s ((k, v) :: rest) u

/-- The failing pair loop: `pairs` runs successfully through a prefix and
then fails at the head of `suffix`, which is the unprocessed remainder. -/
inductive DictLoopFail (S : Singletons) (d : ObjId) :
    Invocation → List (ObjId × ObjId) → List (ObjId × ObjId) → Invocation → Prop
  | here (s t : Invocation) (rest : List (ObjId × ObjId)) (k v : ObjId)
      (hp : DictPairFailure S d k v s t) :
      DictLoopFail S d s ((k, v) :: rest) ((k, v) :: rest) t
  | later (s t : Invocation) (rest suffix : List (ObjId × ObjId))
      (u : Invocation) (k v : ObjId)
      (hp : DictPairSuccess S d k v s t)
      (hr : DictLoopFail S d t rest suffix u) :
      DictLoopFail S d s ((k, v) :: rest) suffix u

/-- Pair-loop composition on success: every pair's key and value leaves the
owned set, the dict stays owned, and the invocation remains safe. -/
theorem dictSourceLoop_ok {S : Singletons} {d : ObjId}
    {s u : Invocation} {pairs : List (ObjId × ObjId)}
    (h : DictLoopOk S d s pairs u)
    (hsafe : Invocation.Safe S s) (hdOwn : d ∈ s.owned)
    (hpairsOwned : ∀ p ∈ pairs, p.1 ∈ s.owned ∧ p.2 ∈ s.owned)
    (hpairsNeD : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hnd : (pairIds pairs).Nodup) :
    Invocation.Safe S u ∧ d ∈ u.owned ∧
      (∀ x, x ∈ u.owned → x ∈ s.owned) ∧
      ∀ p ∈ pairs, p.1 ∉ u.owned ∧ p.2 ∉ u.owned := by
  revert hsafe hdOwn hpairsOwned hpairsNeD hnd
  induction h with
  | nil s =>
      intro hsafe hdOwn hpairsOwned hpairsNeD hnd
      refine ⟨hsafe, hdOwn, fun _ hx => hx, ?_⟩
      intro p hp; cases hp
  | step s t rest u k v hp hr ih =>
      intro hsafe hdOwn hpairsOwned hpairsNeD hnd
      have hnd' : (k :: v :: pairIds rest).Nodup := by
        simpa [pairIds_cons] using hnd
      have hknot : k ∉ v :: pairIds rest := (List.nodup_cons.mp hnd').1
      have hrestnd0 : (v :: pairIds rest).Nodup := (List.nodup_cons.mp hnd').2
      have hvnot : v ∉ pairIds rest := (List.nodup_cons.mp hrestnd0).1
      have hrestnd : (pairIds rest).Nodup := (List.nodup_cons.mp hrestnd0).2
      have hdT : d ∈ t.owned := hp.d_kept hdOwn
      have hrestOwned : ∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned := by
        intro p hpMem
        have hpOrig := hpairsOwned p (List.mem_cons_of_mem _ hpMem)
        have hp1mem := mem_pairIds_fst hpMem
        have hp2mem := mem_pairIds_snd hpMem
        have h1k : p.1 ≠ k := by
          intro heq
          exact hknot (List.mem_cons_of_mem v (heq ▸ hp1mem))
        have h1v : p.1 ≠ v := by
          intro heq; exact hvnot (heq ▸ hp1mem)
        have h2k : p.2 ≠ k := by
          intro heq
          exact hknot (List.mem_cons_of_mem v (heq ▸ hp2mem))
        have h2v : p.2 ≠ v := by
          intro heq; exact hvnot (heq ▸ hp2mem)
        exact ⟨hp.owned_other p.1 hpOrig.1 h1k h1v,
          hp.owned_other p.2 hpOrig.2 h2k h2v⟩
      have hrestNeD : ∀ p ∈ rest, p.1 ≠ d ∧ p.2 ≠ d :=
        fun p hpMem => hpairsNeD p (List.mem_cons_of_mem _ hpMem)
      obtain ⟨hsafeU, hdU, hsubTU, houtRest⟩ :=
        ih hp.safe hdT hrestOwned hrestNeD hrestnd
      refine ⟨hsafeU, hdU, fun x hx => hp.owned_subset x (hsubTU x hx), ?_⟩
      intro p hpMem
      rcases List.mem_cons.mp hpMem with rfl | hpTail
      · constructor
        · intro hkU; exact hp.key_out (hsubTU k hkU)
        · intro hvU; exact hp.val_out (hsubTU v hvU)
      · exact houtRest p hpTail

/-- Pair-loop composition on failure: the failing suffix's key/value slots
stay owned for the caller's unwind, while the dict is removed from `owned`. -/
theorem dictSourceLoop_fail {S : Singletons} {d : ObjId}
    {s u : Invocation} {pairs suffix : List (ObjId × ObjId)}
    (h : DictLoopFail S d s pairs suffix u)
    (hsafe : Invocation.Safe S s) (hdOwn : d ∈ s.owned)
    (hpairsOwned : ∀ p ∈ pairs, p.1 ∈ s.owned ∧ p.2 ∈ s.owned)
    (hpairsNeD : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hnd : (pairIds pairs).Nodup) :
    Invocation.Safe S u ∧ d ∉ u.owned ∧
      ∀ p ∈ suffix, p.1 ∈ u.owned ∧ p.2 ∈ u.owned := by
  revert hsafe hdOwn hpairsOwned hpairsNeD hnd
  induction h with
  | here s t rest k v hp =>
      intro hsafe hdOwn hpairsOwned hpairsNeD hnd
      have hpNow := hpairsOwned (k, v) (by simp)
      refine ⟨hp.safe, hp.d_out, ?_⟩
      intro p hpMem
      rcases List.mem_cons.mp hpMem with rfl | hpRest
      · exact ⟨hp.key_in hpNow.1, hp.val_in hpNow.2⟩
      · have hpOrig := hpairsOwned p (List.mem_cons_of_mem _ hpRest)
        have hxd := hpairsNeD p (List.mem_cons_of_mem _ hpRest)
        exact ⟨hp.owned_other p.1 hpOrig.1 hxd.1,
          hp.owned_other p.2 hpOrig.2 hxd.2⟩
  | later s t rest suffix u k v hp hr ih =>
      intro hsafe hdOwn hpairsOwned hpairsNeD hnd
      have hnd' : (k :: v :: pairIds rest).Nodup := by
        simpa [pairIds_cons] using hnd
      have hknot : k ∉ v :: pairIds rest := (List.nodup_cons.mp hnd').1
      have hrestnd0 : (v :: pairIds rest).Nodup := (List.nodup_cons.mp hnd').2
      have hvnot : v ∉ pairIds rest := (List.nodup_cons.mp hrestnd0).1
      have hrestnd : (pairIds rest).Nodup := (List.nodup_cons.mp hrestnd0).2
      have hdT : d ∈ t.owned := hp.d_kept hdOwn
      have hrestOwned : ∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned := by
        intro p hpMem
        have hpOrig := hpairsOwned p (List.mem_cons_of_mem _ hpMem)
        have hp1mem := mem_pairIds_fst hpMem
        have hp2mem := mem_pairIds_snd hpMem
        have h1k : p.1 ≠ k := by
          intro heq
          exact hknot (List.mem_cons_of_mem v (heq ▸ hp1mem))
        have h1v : p.1 ≠ v := by
          intro heq; exact hvnot (heq ▸ hp1mem)
        have h2k : p.2 ≠ k := by
          intro heq
          exact hknot (List.mem_cons_of_mem v (heq ▸ hp2mem))
        have h2v : p.2 ≠ v := by
          intro heq; exact hvnot (heq ▸ hp2mem)
        exact ⟨hp.owned_other p.1 hpOrig.1 h1k h1v,
          hp.owned_other p.2 hpOrig.2 h2k h2v⟩
      have hrestNeD : ∀ p ∈ rest, p.1 ≠ d ∧ p.2 ≠ d :=
        fun p hpMem => hpairsNeD p (List.mem_cons_of_mem _ hpMem)
      exact ih hp.safe hdT hrestOwned hrestNeD hrestnd

end Zjson.MemoryBridge
