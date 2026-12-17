/-
Multiplicity-aware dict ownership contracts and one-occurrence release.

`DictRefs` states the shipped `newDictFromRefs` pair steps under the
single-owner `Invocation.Safe` set and the all-occurrence `s.release`.  A
multiplicity-safe invocation may own the same key or value more than once; one
`Py_DecRef` discharges exactly one occurrence.  This module derives the
multiplicity-safe fresh-key dict insert, known-hash success and one-occurrence
pair cleanup facts, using `Invocation.releaseOne`/`decRefOne` and preserving
`Invocation.MultiSafe`.

The duplicate-key replacement step (`Heap.dictReplace`) and the pair loop are
also covered under multiplicity ownership, with exact occurrence effects for
the paired key/value cleanup.
-/
import Zjson.MemoryBridge.DictRefs
import Zjson.CPython.Multiplicity
import Zjson.CPython.MultiRelease
import Zjson.CPython.Ownership
import Zjson.CPython.Api
import Zjson.CPython.Allocator
import Zjson.CPython.Private
import Zjson.CPython.MultiplicityChecks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

private def eraseStep (acc : List ObjId) (o : ObjId) : List ObjId :=
  if o ∈ acc then acc else o :: acc

private def ownedNodupList (l : List ObjId) : List ObjId :=
  l.foldl eraseStep []

private theorem foldl_erase_nodup (xs ys : List ObjId) (hx : xs.Nodup) :
    (List.foldl (fun acc o => if o ∈ acc then acc else o :: acc) xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact hx
  | cons a rest ih =>
      simp only [List.foldl_cons]
      by_cases ha : a ∈ xs
      · rw [if_pos ha]; exact ih xs hx
      · rw [if_neg ha]
        exact ih (a :: xs) (by rw [List.nodup_cons]; exact ⟨ha, hx⟩)

private theorem ownedNodupList_nodup (l : List ObjId) :
    (ownedNodupList l).Nodup :=
  foldl_erase_nodup [] l List.nodup_nil

private theorem foldl_erase_mem (xs ys : List ObjId) (z : ObjId) :
    z ∈ List.foldl eraseStep xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction ys generalizing xs with
  | nil =>
      simp [List.foldl_nil, eraseStep]
  | cons a rest ih =>
      simp only [List.foldl_cons]
      change z ∈ List.foldl eraseStep (if a ∈ xs then xs else a :: xs) rest ↔
        z ∈ xs ∨ z ∈ a :: rest
      by_cases ha : a ∈ xs
      · rw [if_pos ha]
        rw [ih xs, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl ha
          · exact Or.inr h
      · rw [if_neg ha]
        rw [ih (a :: xs), List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | (rfl | h))
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h

private theorem mem_ownedNodupList_iff (l : List ObjId) (o : ObjId) :
    o ∈ ownedNodupList l ↔ o ∈ l := by
  unfold ownedNodupList
  rw [foldl_erase_mem]
  simp

/-- A multiplicity-safe invocation's deduplicated owned list is safe. -/
theorem Invocation.safeOfMultiSafeDedup {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) :
    Invocation.Safe S { s with owned := ownedNodupList s.owned } := by
  rcases hs with ⟨hwf, hexc, hownLive, hbor, hbound⟩
  refine ⟨⟨hwf, hexc, ownedNodupList_nodup s.owned, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro o ho
    rw [mem_ownedNodupList_iff] at ho
    exact List.all_eq_true.mp hownLive o ho
  · rw [List.all_eq_true]
    intro o ho
    exact List.all_eq_true.mp hbor.borrowed_live o ho
  · rw [List.all_eq_true]
    intro e he
    rw [decide_eq_true_eq]
    have hb := List.all_eq_true.mp hbound e he
    rw [decide_eq_true_eq] at hb
    have hmult : (if e.1 ∈ ownedNodupList s.owned then (1 : Nat) else 0) ≤
        s.multiplicity e.1 := by
      by_cases hm : e.1 ∈ s.owned
      · have hm' : e.1 ∈ ownedNodupList s.owned :=
          (mem_ownedNodupList_iff s.owned e.1).mpr hm
        rw [if_pos hm']
        exact List.occurs_pos_of_mem hm
      · have hm' : e.1 ∉ ownedNodupList s.owned := by
          rw [mem_ownedNodupList_iff]; exact hm
        rw [if_neg hm']
        exact Nat.zero_le _
    change s.heap.edgeCount e.1 + (if e.1 ∈ ownedNodupList s.owned then 1 else 0) ≤
      e.2.refcnt ∨ e.2.immortal = true
    unfold Invocation.referenceCountMulti at hb
    rcases hb with hle | him
    · left; omega
    · right; exact him
  · refine ⟨hbor.borrowed_nodup, hbor.borrowed_live, ?_⟩
    rw [List.all_eq_true]
    intro o ho
    rw [decide_eq_true_eq]
    exact hbor.not_mem_borrowed_of_mem_owned
      ((mem_ownedNodupList_iff s.owned o).mp ho)

/-- A multiplicity-safe invocation remains multiplicity-safe after inserting a
fresh key into a live dict cell. -/
theorem dictInsert_multiSafe {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es : List (ObjId × ObjId)} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hk : s.heap.live k = true) (hv : s.heap.live v = true)
    (hkeys : ((es ++ [(k, v)]).map Prod.fst).Nodup)
    (hdistinct : s.heap.keysDistinct (es ++ [(k, v)]) = true) :
    Invocation.MultiSafe S (s.dictInsert d k v) := by
  let s' : Invocation := { s with owned := ownedNodupList s.owned }
  have hs' : Invocation.Safe S s' := Invocation.safeOfMultiSafeDedup hs
  have hsafe := dictInsert_wellFormed (S := S) (s := s') hs' hd hc hk hv hkeys hdistinct
  have hheap : Heap.WellFormed S (s.dictInsert d k v).heap := by
    have hEq : (s'.dictInsert d k v).heap = (s.dictInsert d k v).heap := rfl
    rw [← hEq]
    exact hsafe.1.heap
  rcases hs with ⟨_, hexc, hownLive, hbor, hbound⟩
  have hlive : ∀ x, s.heap.live x = true → (s.dictInsert d k v).heap.live x = true :=
    fun x hx => dictInsert_live (s := s) (d := d) (k := k) (v := v) hx
  refine ⟨hheap, ?_, ?_, ?_, ?_⟩
  · change Invocation.exceptionRefsLive { s with heap := s.heap.dictInsert d k v }
    unfold Invocation.exceptionRefsLive at hexc ⊢
    cases hse : s.err with
    | none => trivial
    | some e =>
        simp only [hse] at hexc ⊢
        constructor
        · cases hv' : e.value with
          | none => trivial
          | some v => simp only [hv'] at hexc ⊢; exact hlive v hexc.1
        · cases ht' : e.traceback with
          | none => trivial
          | some t => simp only [ht'] at hexc ⊢; exact hlive t hexc.2
  · change s.owned.all (fun o => (s.heap.dictInsert d k v).live o) = true
    rw [List.all_eq_true]
    intro o ho
    exact hlive o (List.all_eq_true.mp hownLive o ho)
  · refine ⟨hbor.borrowed_nodup, ?_, hbor.2.2⟩
    change s.borrowed.all (fun o => (s.heap.dictInsert d k v).live o) = true
    rw [List.all_eq_true]
    intro o ho
    exact hlive o (List.all_eq_true.mp hbor.borrowed_live o ho)
  · rw [List.all_eq_true]
    intro e he
    rw [decide_eq_true_eq]
    have hnd' : (s.dictInsert d k v).heap.objects.Nodup := hheap.objects_nodup
    have hlook : (s.dictInsert d k v).heap.lookup e.1 = some e.2 :=
      Heap.lookup_eq_some_of_mem hnd' he
    obtain ⟨e0, hlook0, hrefcnt, himm⟩ :=
      Heap.dictInsert_refcnt (h := s.heap) (d := d) (k := k) (v := v) hd hc e.1 hlook
    have hmem0 : (e.1, e0) ∈ s.heap := Heap.mem_of_lookup hlook0
    have hb := List.all_eq_true.mp hbound (e.1, e0) hmem0
    rw [decide_eq_true_eq] at hb
    have hedge := dictInsert_edgeCount (s := s) (d := d) (k := k) (v := v) hd hc e.1
    have hmult : (s.dictInsert d k v).multiplicity e.1 = s.multiplicity e.1 := by
      unfold Invocation.multiplicity
      change (s.owned.filter (fun x => decide (x = e.1))).length =
        (s.owned.filter (fun x => decide (x = e.1))).length
      rfl
    unfold Invocation.referenceCountMulti at hb ⊢
    rcases hb with hle | him
    · have hle' : s.heap.edgeCount e.1 + s.multiplicity e.1 ≤ e0.refcnt := hle
      left
      rw [hedge, hrefcnt, hmult]
      omega
    · right
      rw [himm]
      exact him

/-- A successful fresh-key known-hash insert preserves multiplicity safety. -/
theorem knownHashSetItem_contract_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult} {out : List Arg}
    {d k v : ObjId} {h : Int} {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some v), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpost : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out t) :
    Invocation.MultiSafe S t := by
  have hs' := Invocation.safeOfMultiSafeDedup hs
  obtain ⟨hnodup, hdistinct⟩ := dictInsert_facts (S := S) hs' hd hc hfind hfresh
  dsimp [dictSetItemKnownHash] at hpre hpost
  obtain ⟨-, -, hk, hv, -⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k v = s.dictInsert d k v := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfresh]
  rw [hups] at ht
  subst ht
  exact dictInsert_multiSafe hs hd hc hk hv hnodup hdistinct

/-- Raising an exception whose references are live preserves multiplicity safety. -/
private theorem raise_multiSafe {S : Singletons} {s : Invocation} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList → s.heap.live o = true) :
    Invocation.MultiSafe S (s.raise e) := by
  rcases hs with ⟨hwf, _, hown, hbor, hbound⟩
  refine ⟨hwf, ?_, hown, hbor, hbound⟩
  unfold Invocation.raise Invocation.exceptionRefsLive
  cases hv : e.value with
  | none =>
      simp only [Option.toList, List.nil_append] at hlive
      cases ht : e.traceback with
      | none => simp [hv, ht]
      | some t =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨trivial, hlive t (by simp [hv, ht])⟩
  | some v =>
      cases ht : e.traceback with
      | none =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨hlive v (by simp [hv, ht]), trivial⟩
      | some t =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨hlive v (by simp [hv, ht]), hlive t (by simp [hv, ht])⟩

/-- The known-hash failure path preserves multiplicity safety. -/
theorem knownHash_err_multiSafe {S : Singletons} {E : Env} {s t : Invocation}
    {d k v : ObjId} {h : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hpost : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out e t) :
    r = .int (-1) ∧ t.heap = s.heap ∧ t.owned = s.owned ∧ t.borrowed = s.borrowed ∧
      Invocation.MultiSafe S t := by
  unfold dictSetItemKnownHash at hpost
  obtain ⟨hr, -, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]
    exact raise_multiSafe hs (by intro o ho; simp [he] at ho)

private theorem list_mem_removeFirst_owned_of_ne {l : List ObjId} {k v : ObjId}
    (hv : v ∈ l) (hne : v ≠ k) : v ∈ l.removeFirstOwned k := by
  induction l with
  | nil => cases hv
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hk : a = k
      · rw [if_pos hk]
        rcases List.mem_cons.mp hv with h | h
        · exact absurd (h.trans hk) hne
        · exact h
      · rw [if_neg hk]
        rcases List.mem_cons.mp hv with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (ih h))

/-- One successful fresh-key pair under multiplicity ownership: the known-hash
insert preserves `MultiSafe`, and each `decRefOne` discharges exactly one owned
occurrence of the key or value. -/
theorem dictSource_pair_success_multiSafe {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k val = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRefOne E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRefOne E).postOk u [.obj (some val)] rV outV v) :
    Invocation.MultiSafe S v ∧ u = t.releaseOne k ∧ v = u.releaseOne val ∧
      v.owned.occurs k = t.owned.occurs k - 1 ∧
      v.owned.occurs val = t.owned.occurs val - 1 := by
  have hT : Invocation.MultiSafe S t :=
    knownHashSetItem_contract_multiSafe hs hd hc hfind hpre hfresh hpostK
  have hkrel := decRefOne_post_multiSafe (S := S) (E := E) (s := t) (o := k)
    hT ⟨hkeyOwn, hkeyErr⟩ hpostKey
  obtain ⟨hU, huEq, hkOcc⟩ := hkrel
  have hvalU : val ∈ u.owned := by
    rw [huEq]
    exact list_mem_removeFirst_owned_of_ne hvalOwn (Ne.symm hne)
  have hvalErrU : val ∉ u.errRefs := by
    rw [huEq]
    simpa [Invocation.releaseOne, Invocation.errRefs] using hvalErr
  have hvrel := decRefOne_post_multiSafe (S := S) (E := E) (s := u) (o := val)
    hU ⟨hvalU, hvalErrU⟩ hpostVal
  obtain ⟨hV, hvEq, hvalOcc⟩ := hvrel
  refine ⟨hV, huEq, hvEq, ?_, ?_⟩
  · rw [hvEq]
    change (u.owned.removeFirstOwned val).occurs k = t.owned.occurs k - 1
    rw [List.occurs_removeFirstOwned_of_ne (l := u.owned) (o := val) (x := k) hne]
    rw [hkOcc]
  · have hUnchanged : u.owned.occurs val = t.owned.occurs val := by
      rw [huEq]
      exact List.occurs_removeFirstOwned_of_ne (l := t.owned) (o := k) (x := val) (Ne.symm hne)
    have hvOcc : (u.owned.removeFirstOwned val).occurs val =
        u.owned.occurs val - 1 :=
      List.occurs_removeFirstOwned (l := u.owned) (o := val) hvalU
    rw [hvEq]
    change (u.owned.removeFirstOwned val).occurs val = t.owned.occurs val - 1
    rw [hvOcc, hUnchanged]

/-- A failed known-hash pair under multiplicity ownership drops exactly one
dict occurrence while keeping the current and remaining slots owned. -/
theorem dictSource_pair_failure_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {h : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hpost : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t)
    (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d) :
    Invocation.MultiSafe S (t.releaseOne d) ∧
      (t.releaseOne d).owned.occurs d = s.owned.occurs d - 1 ∧
      k ∈ (t.releaseOne d).owned ∧ val ∈ (t.releaseOne d).owned := by
  have hTp := knownHash_err_multiSafe hs hpost
  obtain ⟨-, hheap, hown, hbor, hT⟩ := hTp
  unfold dictSetItemKnownHash at hpost
  obtain ⟨-, -, he, ht⟩ := hpost
  have hdT : d ∈ t.owned := by rw [hown]; exact hdictOwn
  have hdErr : d ∉ t.errRefs := by
    rw [ht]
    simp [Invocation.errRefs, Invocation.raise, he]
  have hrel := Invocation.releaseOne_multiSafe (S := S) (s := t) (o := d) hT hdT hdErr
  have hoccT : (t.releaseOne d).owned.occurs d = t.owned.occurs d - 1 := by
    have h := Invocation.multiplicity_releaseOne (s := t) (o := d) hdT
    simpa [Invocation.multiplicity, List.occurs] using h
  refine ⟨hrel, ?_, ?_, ?_⟩
  · rw [hoccT, hown]
  · show k ∈ List.removeFirstOwned t.owned d
    rw [hown]
    exact list_mem_removeFirst_owned_of_ne hkeyOwn hkeyNe
  · show val ∈ List.removeFirstOwned t.owned d
    rw [hown]
    exact list_mem_removeFirst_owned_of_ne hvalOwn hvalNe

theorem witness_dictInsert_multiSafe_duplicate :
    let s : Invocation := (sampleInvocation.acquire 1).acquire 1
    Invocation.MultiSafe sampleSingletons s ∧
      Invocation.MultiSafe sampleSingletons (s.dictInsert 7 3 6) := by
  let s : Invocation := (sampleInvocation.acquire 1).acquire 1
  have hsafe : Invocation.Safe sampleSingletons sampleInvocation := by decide
  have hmulti : Invocation.MultiSafe sampleSingletons sampleInvocation := hsafe.toMultiSafe
  have hlive : sampleInvocation.heap.live 1 = true := by decide
  have hdup : Invocation.MultiSafe sampleSingletons s :=
    Invocation.acquire_duplicate_multiSafe hmulti hlive
  refine ⟨hdup, ?_⟩
  have hd : s.heap.lookup 7 = some
      ({ obj := .dict [(4, 6), (5, 6)], refcnt := 1, immortal := false } :
        HeapObject) := by
    simp [s, sampleInvocation, sampleHeap, Invocation.acquire, Heap.incRef,
      Heap.modify, Heap.lookup]
  have hk : s.heap.live 3 = true := by decide
  have hv : s.heap.live 6 = true := by decide
  have hkeys : (([(4, 6), (5, 6)] ++ [(3, 6)]).map Prod.fst).Nodup := by decide
  have hdistinct : s.heap.keysDistinct ([(4, 6), (5, 6)] ++ [(3, 6)]) = true := by decide
  exact dictInsert_multiSafe (S := sampleSingletons) (s := s)
    (d := 7) (k := 3) (v := 6) hdup hd rfl hk hv hkeys hdistinct

/-! Multiplicity-safe duplicate-key replacement, paired cleanup and pair-loop
composition. -/

/-- A successful duplicate-key replacement preserves multiplicity safety. -/
theorem dictReplace_multiSafe {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es es' : List (ObjId × ObjId)} {old : ObjId} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', some old))
    (hv : s.heap.live v = true)
    (hnotSelf : old ≠ d) (hbor : old ∉ s.borrowed) (herr : old ∉ s.errRefs) :
    Invocation.MultiSafe S (s.dictReplace d k v) := by
  let s' : Invocation := { s with owned := ownedNodupList s.owned }
  have hs' : Invocation.Safe S s' := Invocation.safeOfMultiSafeDedup hs
  have hsafe := dictReplace_wellFormed (S := S) (s := s') hs' hd hc hfind hv
    hnotSelf hbor herr
  rcases hs with ⟨hwf, hexc, hownLive, hborInv, hbound⟩
  let f : HeapObject → HeapObject := fun e => { e with obj := .dict es' }
  let h1 : Heap := s.heap.modify d f
  let h2 : Heap := h1.incRef v
  let h3 : Heap := h2.dropEdge old
  have hfinal_eq : s.dictReplace d k v = { s with heap := h3 } := by
    simp only [Invocation.dictReplace, h3, h2, h1, f, Heap.dictReplace, hd, hc, hfind]
  have hheapEq : (s'.dictReplace d k v).heap = h3 := by
    change (s.dictReplace d k v).heap = h3
    rw [hfinal_eq]
  have hheap3 : Heap.WellFormed S h3 := by
    rw [← hheapEq]
    exact hsafe.1.heap
  have hmemc : (d, c) ∈ s.heap := Heap.mem_of_lookup hd
  have hnd_es : (es.map Prod.fst).Nodup := by
    have h := List.all_eq_true.mp hwf.key_nodup (d, c) hmemc
    rw [hc] at h
    exact of_decide_eq_true h
  obtain ⟨hmap_es, holdmem, hkv_mem, huniq⟩ := replaceKey_spec hfind hnd_es
  have hold_child : old ∈ c.obj.children := by
    rw [hc]
    exact List.mem_flatMap.mpr ⟨(k, old), holdmem, by simp⟩
  have holdpos : 0 < s.heap.edgeCount old :=
    Heap.edgeCount_pos_of_mem_child hmemc hold_child
  obtain ⟨pre, post, hes, hes'⟩ := List.replaceKey_spec_split hfind
  have hlive2 : ∀ x, h2.live x = s.heap.live x := by
    intro x
    show (h1.incRef v).live x = s.heap.live x
    rw [Heap.live_incRef]
    show (s.heap.modify d f).live x = s.heap.live x
    rw [Heap.live_modify]
  have hlive : ∀ x, x ≠ old → h3.live x = s.heap.live x := by
    intro x hxo
    show (h2.dropEdge old).live x = s.heap.live x
    rw [Heap.live_dropEdge_of_ne h2 hxo]
    exact hlive2 x
  have holdNotOwned_of_erase : ∀ (e : HeapObject),
      h2.lookup old = some e → e.immortal = false → e.refcnt ≤ 1 →
      old ∉ s.owned := by
    intro e hlo himmf hle hown
    obtain ⟨eold, holdlook, heq, heimm⟩ :=
      Heap.modify_incRef_refcnt (h := s.heap) (o := d) (v := v) (f := f)
        (fun _ => ⟨rfl, rfl⟩) old hlo
    have heoldimm : eold.immortal = false := by
      rw [← heimm]
      exact himmf
    have hposmult : 0 < s.multiplicity old := by
      rw [Invocation.multiplicity_eq_occurs]
      exact List.occurs_pos_of_mem hown
    have hb := List.all_eq_true.mp hbound (old, eold) (Heap.mem_of_lookup holdlook)
    rw [decide_eq_true_eq] at hb
    unfold Invocation.referenceCountMulti at hb
    have hb' : s.heap.edgeCount old + s.multiplicity old ≤ eold.refcnt := by
      rcases hb with hle' | him'
      · exact hle'
      · rw [heoldimm] at him'
        simp at him'
    by_cases hov : old = v
    · have heq' : e.refcnt = eold.refcnt + 1 := by
        rw [heq, if_pos hov]
      omega
    · have heq' : e.refcnt = eold.refcnt := by
        rw [heq, if_neg hov]
        simp
      omega
  have hobj2 : h2.objects = s.heap.objects := by
    show ((s.heap.modify d f).incRef v).objects = s.heap.objects
    simp only [Heap.incRef, Heap.objects_modify]
  have hnd2 : h2.objects.Nodup := by
    rw [hobj2]
    exact hwf.objects_nodup
  have hbound2 : h2.all (fun e => decide
      (h2.edgeCount e.1 + s.multiplicity e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true := by
    rw [List.all_eq_true]
    intro e he
    have hlooke : h2.lookup e.1 = some e.2 :=
      Heap.lookup_eq_some_of_mem hnd2 he
    obtain ⟨e0, hlook0, hrefcnt, himm⟩ :=
      Heap.modify_incRef_refcnt (h := s.heap) (o := d) (v := v) (f := f)
        (fun _ => ⟨rfl, rfl⟩) e.1 hlooke
    have hmem0 : (e.1, e0) ∈ s.heap := Heap.mem_of_lookup hlook0
    have hb := List.all_eq_true.mp hbound (e.1, e0) hmem0
    rw [decide_eq_true_eq] at hb
    have hb' : s.heap.edgeCount e.1 + s.multiplicity e.1 ≤ e0.refcnt ∨
        e0.immortal = true := by
      simpa [Invocation.referenceCountMulti] using hb
    have hedge : h2.edgeCount e.1 ≤ s.heap.edgeCount e.1 +
        (if e.1 = v then 1 else 0) := by
      show ((s.heap.modify d f).incRef v).edgeCount e.1 ≤ _
      rw [Heap.edgeCount_incRef]
      exact Heap.edgeCount_modify_dict_le (h := s.heap) (c := c)
        hd hc hes hes' e.1
    rw [decide_eq_true_eq]
    rcases hb' with hle | him
    · left
      have hrc : e.2.refcnt = e0.refcnt + (if e.1 = v then 1 else 0) := hrefcnt
      omega
    · right
      rw [himm]
      exact him
  have hbound3 : h3.all (fun e => decide
      (h3.edgeCount e.1 + s.multiplicity e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true := by
    cases hlo : h2.lookup old with
    | none =>
        have h3h2 : h3 = h2 := by simp [h3, Heap.dropEdge, hlo]
        rw [h3h2]
        rw [List.all_eq_true]
        intro e he
        exact List.all_eq_true.mp hbound2 e he
    | some eobj =>
        by_cases himm : eobj.immortal = true
        · have h3h2 : h3 = h2 := by simp [h3, Heap.dropEdge, hlo, himm]
          rw [h3h2]
          rw [List.all_eq_true]
          intro e he
          exact List.all_eq_true.mp hbound2 e he
        · have himmf : eobj.immortal = false := by
            cases h : eobj.immortal with
            | false => rfl
            | true => exact absurd h himm
          by_cases hle : eobj.refcnt ≤ 1
          · have h3erase : h3 = h2.eraseId old := by
              simp [h3, Heap.dropEdge, hlo, himm, hle]
            rw [h3erase]
            rw [List.all_eq_true]
            intro e' he'
            have hnd3 : (h2.eraseId old).objects.Nodup := by
              rw [Heap.objects_eraseId]
              exact List.nodup_filter (fun i => decide (i ≠ old)) hnd2
            have hlooke' : (h2.eraseId old).lookup e'.1 = some e'.2 :=
              Heap.lookup_eq_some_of_mem hnd3 he'
            have hxold : e'.1 ≠ old := by
              intro hx
              rw [hx, Heap.lookup_eraseId_self] at hlooke'
              simp at hlooke'
            rw [Heap.lookup_eraseId_of_ne h2 hxold] at hlooke'
            have hmeme2 : e' ∈ h2 := Heap.mem_of_lookup hlooke'
            have hb2 := List.all_eq_true.mp hbound2 e' hmeme2
            rw [decide_eq_true_eq] at hb2
            have hedge := Heap.edgeCount_eraseId_le h2 old e'.1
            rw [decide_eq_true_eq]
            rcases hb2 with hle2 | him2
            · left
              omega
            · right
              exact him2
          · have h3dec : h3 = h2.decRef old := by
              simp [h3, Heap.dropEdge, hlo, himm, hle]
            rw [h3dec]
            have hnd3 : (h2.decRef old).objects.Nodup := by
              rw [show (h2.decRef old).objects = h2.objects from by
                unfold Heap.decRef
                exact Heap.objects_modify h2 old _]
              exact hnd2
            rw [List.all_eq_true]
            intro e' he'
            have hlooke' : (h2.decRef old).lookup e'.1 = some e'.2 :=
              Heap.lookup_eq_some_of_mem hnd3 he'
            by_cases hxo : e'.1 = old
            · rw [hxo] at hlooke' ⊢
              have hedge0 : (h2.decRef old).edgeCount old = h2.edgeCount old := by
                unfold Heap.decRef
                exact Heap.edgeCount_modify_of_obj
                  (f := fun e => { e with refcnt := e.refcnt - 1 })
                  (fun e => rfl) old
              rw [hedge0]
              have hdec : (h2.decRef old).lookup old =
                  some { eobj with refcnt := eobj.refcnt - 1 } := by
                unfold Heap.decRef
                rw [Heap.lookup_modify_self, hlo]
                simp
              rw [hdec] at hlooke'
              have hee' : e'.2 = { eobj with refcnt := eobj.refcnt - 1 } :=
                (Option.some.inj hlooke').symm
              rw [hee']
              dsimp only
              obtain ⟨eold, holdlook, heq, heimm⟩ :=
                Heap.modify_incRef_refcnt (h := s.heap) (o := d) (v := v) (f := f)
                  (fun _ => ⟨rfl, rfl⟩) old hlo
              have hb := List.all_eq_true.mp hbound (old, eold)
                (Heap.mem_of_lookup holdlook)
              rw [decide_eq_true_eq] at hb
              unfold Invocation.referenceCountMulti at hb
              have heoldimm : eold.immortal = false := by
                rw [← heimm]
                exact himmf
              have hb' : s.heap.edgeCount old + s.multiplicity old ≤ eold.refcnt := by
                rcases hb with hle' | him'
                · exact hle'
                · rw [heoldimm] at him'
                  simp at him'
              have hedge2 : h2.edgeCount old =
                  s.heap.edgeCount old - (if v = old then 0 else 1) := by
                show (h1.incRef v).edgeCount old = _
                rw [Heap.edgeCount_incRef]
                exact Heap.edgeCount_modify_dict_old (h := s.heap) (c := c)
                  hd hc hes hes'
              rw [decide_eq_true_eq]
              by_cases hov : old = v
              · have hedge2' : h2.edgeCount old = s.heap.edgeCount old := by
                  rw [hedge2, if_pos (show v = old from hov.symm)]
                  simp
                have heq' : eobj.refcnt = eold.refcnt + 1 := by
                  rw [heq, if_pos hov]
                left
                rw [hedge2', heq']
                omega
              · have hedge2' : h2.edgeCount old =
                    s.heap.edgeCount old - 1 := by
                  rw [hedge2, if_neg (show ¬ v = old from fun h => hov h.symm)]
                have heq' : eobj.refcnt = eold.refcnt := by
                  rw [heq, if_neg hov]
                  simp
                left
                rw [hedge2', heq']
                omega
            · rw [show (h2.decRef old).lookup e'.1 = h2.lookup e'.1 from by
                unfold Heap.decRef
                exact Heap.lookup_modify_of_ne h2 old _ hxo] at hlooke'
              have hmem2 : e' ∈ h2 := Heap.mem_of_lookup hlooke'
              have hb2 := List.all_eq_true.mp hbound2 e' hmem2
              rw [decide_eq_true_eq] at hb2
              have hedge : (h2.decRef old).edgeCount e'.1 = h2.edgeCount e'.1 := by
                unfold Heap.decRef
                exact Heap.edgeCount_modify_of_obj
                  (f := fun e => { e with refcnt := e.refcnt - 1 })
                  (fun e => rfl) e'.1
              rw [decide_eq_true_eq, hedge]
              exact hb2
  rw [hfinal_eq]
  refine ⟨hheap3, ?_, ?_, ?_, ?_⟩
  · change Invocation.exceptionRefsLive { s with heap := h3 }
    unfold Invocation.exceptionRefsLive at hexc ⊢
    cases hse : s.err with
    | none => trivial
    | some e =>
        simp only [hse] at hexc ⊢
        constructor
        · cases hv' : e.value with
          | none => trivial
          | some x =>
              simp only [hv'] at hexc ⊢
              have hxerr : x ∈ s.errRefs := by
                unfold Invocation.errRefs
                rw [hse]
                simp [hv']
              have hxne : x ≠ old := fun hx => herr (hx ▸ hxerr)
              rw [hlive x hxne]
              exact hexc.1
        · cases ht' : e.traceback with
          | none => trivial
          | some x =>
              simp only [ht'] at hexc ⊢
              have hxerr : x ∈ s.errRefs := by
                unfold Invocation.errRefs
                rw [hse]
                simp [ht']
              have hxne : x ≠ old := fun hx => herr (hx ▸ hxerr)
              rw [hlive x hxne]
              exact hexc.2
  · show ({ s with heap := h3 }).owned.all
        (fun o => ({ s with heap := h3 }).heap.live o) = true
    rw [List.all_eq_true]
    intro o ho
    change h3.live o = true
    by_cases hoo : o = old
    · subst o
      have hs_live : s.heap.live old = true :=
        List.all_eq_true.mp hownLive old ho
      cases hlo : h2.lookup old with
      | none =>
          have h3false : h3.live old = false := by
            rw [show h3 = h2 by simp [h3, Heap.dropEdge, hlo]]
            unfold Heap.live
            rw [hlo]
            rfl
          have h3h2 : h3 = h2 := by simp [h3, Heap.dropEdge, hlo]
          rw [h3h2] at h3false
          have hsfalse : s.heap.live old = false := by
            rw [← hlive2 old]
            exact h3false
          rw [hsfalse] at hs_live
          simp at hs_live
      | some e =>
          by_cases himm : e.immortal = true
          · have h3live : h3.live old = true := by
              rw [show h3 = h2 by simp [h3, Heap.dropEdge, hlo, himm]]
              rw [hlive2 old]
              exact hs_live
            exact h3live
          · by_cases hle : e.refcnt ≤ 1
            · exfalso
              have himmf : e.immortal = false := by
                cases h : e.immortal with
                | false => rfl
                | true => exact absurd h himm
              exact holdNotOwned_of_erase e hlo himmf hle ho
            · have h3live : h3.live old = true := by
                rw [show h3 = h2.decRef old by
                  simp [h3, Heap.dropEdge, hlo, himm, hle]]
                show (h2.decRef old).live old = true
                unfold Heap.decRef
                rw [Heap.live_modify, hlive2 old]
                exact hs_live
              exact h3live
    · rw [hlive o hoo]
      exact List.all_eq_true.mp hownLive o ho
  · refine ⟨?_, ?_, ?_⟩
    · exact hborInv.borrowed_nodup
    · show s.borrowed.all (fun o => h3.live o) = true
      rw [List.all_eq_true]
      intro o ho
      have hoo : o ≠ old := fun h => hbor (h ▸ ho)
      rw [hlive o hoo]
      exact List.all_eq_true.mp hborInv.borrowed_live o ho
    · show s.owned.all (fun o => decide (o ∉ s.borrowed)) = true
      exact hborInv.disjoint
  · show h3.all (fun e => decide
        (h3.edgeCount e.1 + s.multiplicity e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true
    exact hbound3

/-- A successful duplicate-key known-hash insert preserves multiplicity
safety. -/
theorem knownHashSetItem_replace_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult} {out : List Arg}
    {d k val : ObjId} {h : Int} {es es' : List (ObjId × ObjId)}
    {c : HeapObject} {old oldVal : ObjId}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfindF : s.heap.findKeyEqualB es k = some old)
    (hfind : List.replaceKey es old val = (es', some oldVal))
    (hnotSelf : oldVal ≠ d) (hbor : oldVal ∉ s.borrowed)
    (herr : oldVal ∉ s.errRefs)
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hpost : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out t) :
    Invocation.MultiSafe S t := by
  dsimp [dictSetItemKnownHash] at hpre hpost
  obtain ⟨-, -, hk, hval, -⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k val = s.dictReplace d old val := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfindF]
  rw [hups] at ht
  subst ht
  exact dictReplace_multiSafe hs hd hc hfind hval hnotSelf hbor herr

/-- A successful duplicate-key pair under multiplicity ownership: the
known-hash replacement preserves `MultiSafe`, and each `decRefOne` discharges
exactly one owned occurrence of the key or value. -/
theorem dictSource_pair_replace_multiSafe {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val old oldVal : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hs : Invocation.MultiSafe S s)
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
    (hpostKey : (decRefOne E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRefOne E).postOk u [.obj (some val)] rV outV v) :
    Invocation.MultiSafe S v ∧ u = t.releaseOne k ∧ v = u.releaseOne val ∧
      v.owned.occurs k = t.owned.occurs k - 1 ∧
      v.owned.occurs val = t.owned.occurs val - 1 := by
  have hT : Invocation.MultiSafe S t :=
    knownHashSetItem_replace_multiSafe hs hd hc hfindF hfind hnotSelf hbor
      herr hpre hpostK
  have hkrel := decRefOne_post_multiSafe (S := S) (E := E) (s := t) (o := k)
    hT ⟨hkeyOwn, hkeyErr⟩ hpostKey
  obtain ⟨hU, huEq, hkOcc⟩ := hkrel
  have hvalU : val ∈ u.owned := by
    rw [huEq]
    exact list_mem_removeFirst_owned_of_ne hvalOwn (Ne.symm hne)
  have hvalErrU : val ∉ u.errRefs := by
    rw [huEq]
    simpa [Invocation.releaseOne, Invocation.errRefs] using hvalErr
  have hvrel := decRefOne_post_multiSafe (S := S) (E := E) (s := u) (o := val)
    hU ⟨hvalU, hvalErrU⟩ hpostVal
  obtain ⟨hV, hvEq, hvalOcc⟩ := hvrel
  refine ⟨hV, huEq, hvEq, ?_, ?_⟩
  · rw [hvEq]
    change (u.owned.removeFirstOwned val).occurs k = t.owned.occurs k - 1
    rw [List.occurs_removeFirstOwned_of_ne (l := u.owned) (o := val) (x := k) hne]
    rw [hkOcc]
  · have hUnchanged : u.owned.occurs val = t.owned.occurs val := by
      rw [huEq]
      exact List.occurs_removeFirstOwned_of_ne (l := t.owned) (o := k) (x := val) (Ne.symm hne)
    have hvOcc : (u.owned.removeFirstOwned val).occurs val =
        u.owned.occurs val - 1 :=
      List.occurs_removeFirstOwned (l := u.owned) (o := val) hvalU
    rw [hvEq]
    change (u.owned.removeFirstOwned val).occurs val = t.owned.occurs val - 1
    rw [hvOcc, hUnchanged]

/-- The frame of one successful source pair step under multiplicity safety. -/
structure DictMultiPairSuccess (S : Singletons) (d k val : ObjId)
    (s t : Invocation) : Prop where
  multiSafe : Invocation.MultiSafe S t
  d_kept : d ∈ s.owned → d ∈ t.owned
  occ_eq : ∀ x, t.owned.occurs x =
    s.owned.occurs x - (if x = k then 1 else 0) - (if x = val then 1 else 0)
  borrowed_eq : t.borrowed = s.borrowed
  err_eq : t.err = s.err

/-- The frame of one failed source pair step under multiplicity safety: the
dict occurrence is dropped and the remaining slots stay owned. -/
structure DictMultiPairFailure (S : Singletons) (d k val : ObjId)
    (s t : Invocation) : Prop where
  multiSafe : Invocation.MultiSafe S t
  d_occ : t.owned.occurs d = s.owned.occurs d - 1
  key_in : k ∈ s.owned → k ∈ t.owned
  val_in : val ∈ s.owned → val ∈ t.owned
  other_occ : ∀ x, x ≠ d → t.owned.occurs x = s.owned.occurs x
  borrowed_eq : t.borrowed = s.borrowed

/-- A successful source pair builds a multiplicity-safe success frame from the
paired key/value cleanup conclusion. -/
theorem dictPairSuccess_multiSafe {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hpair : Invocation.MultiSafe S v ∧ u = t.releaseOne k ∧
      v = u.releaseOne val ∧
      v.owned.occurs k = t.owned.occurs k - 1 ∧
      v.owned.occurs val = t.owned.occurs val - 1)
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hdk : d ≠ k) (hdv : d ≠ val) (hne : k ≠ val) :
    DictMultiPairSuccess S d k val s v := by
  obtain ⟨hV, huEq, hvEq, hkOcc, hvOcc⟩ := hpair
  obtain ⟨hownEq, hborEq, herrEq⟩ := knownHash_ok_reference_unchanged hpostK
  refine
    { multiSafe := hV
      d_kept := ?_
      occ_eq := ?_
      borrowed_eq := ?_
      err_eq := ?_ }
  · intro hd
    have hdT : d ∈ t.owned := by rw [hownEq]; exact hd
    have hdU : d ∈ u.owned := by
      rw [huEq]
      show d ∈ List.removeFirstOwned t.owned k
      exact list_mem_removeFirst_owned_of_ne hdT hdk
    rw [hvEq]
    show d ∈ List.removeFirstOwned u.owned val
    exact list_mem_removeFirst_owned_of_ne hdU hdv
  · intro x
    by_cases hxk : x = k
    · subst hxk
      rw [hkOcc, hownEq]
      simp [hne]
    · by_cases hxv : x = val
      · subst x
        rw [hvOcc, hownEq]
        have hvk : val ≠ k := fun h => hne h.symm
        simp [hvk]
      · have h1 : v.owned.occurs x = u.owned.occurs x := by
          rw [hvEq]
          change (u.owned.removeFirstOwned val).occurs x = u.owned.occurs x
          exact List.occurs_removeFirstOwned_of_ne (l := u.owned) (o := val) (x := x) hxv
        have h2 : u.owned.occurs x = t.owned.occurs x := by
          rw [huEq]
          change (t.owned.removeFirstOwned k).occurs x = t.owned.occurs x
          exact List.occurs_removeFirstOwned_of_ne (l := t.owned) (o := k) (x := x) hxk
        have h3 : t.owned.occurs x = s.owned.occurs x := by rw [hownEq]
        rw [h1, h2, h3]
        simp [hxk, hxv]
  · rw [hvEq]
    show u.borrowed = s.borrowed
    rw [huEq]
    show t.borrowed = s.borrowed
    exact hborEq
  · rw [hvEq]
    show u.err = s.err
    rw [huEq]
    show t.err = s.err
    exact herrEq

/-- A failed source pair builds a multiplicity-safe failure frame. -/
theorem dictPairFailure_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {h : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hpost : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t)
    (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d) :
    DictMultiPairFailure S d k val s (t.releaseOne d) := by
  obtain ⟨-, hheap, hown, hbor, hT⟩ := knownHash_err_multiSafe hs hpost
  obtain ⟨hrel, hdocc, hk, hv⟩ :=
    dictSource_pair_failure_multiSafe (S := S) (E := E) (s := s) (t := t)
      (d := d) (k := k) (val := val) (h := h) (r := r) (out := out) (e := e)
      hs hpost hdictOwn hkeyOwn hvalOwn hkeyNe hvalNe
  refine
    { multiSafe := hrel
      d_occ := hdocc
      key_in := fun _ => hk
      val_in := fun _ => hv
      other_occ := ?_
      borrowed_eq := ?_ }
  · intro x hxd
    show (List.removeFirstOwned t.owned d).occurs x = s.owned.occurs x
    rw [List.occurs_removeFirstOwned_of_ne (l := t.owned) (o := d) (x := x) hxd]
    rw [hown]
  · show t.borrowed = s.borrowed
    exact hbor

private theorem list_mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · rw [List.occurs_eq_zero_of_not_mem hm] at h
    omega

private theorem if_eq_swap {a b : ObjId} :
    ((if a = b then (1 : Nat) else 0) = if b = a then 1 else 0) := by
  by_cases h : b = a
  · have h' : a = b := h.symm
    rw [if_pos h, if_pos h']
  · have h' : a ≠ b := fun hh => h hh.symm
    rw [if_neg h, if_neg h']

private theorem mem_owned_of_pairIds_count {s : Invocation}
    {pairs : List (ObjId × ObjId)}
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s.owned.occurs x)
    {p : ObjId × ObjId} (hp : p ∈ pairs) :
    p.1 ∈ s.owned ∧ p.2 ∈ s.owned := by
  constructor
  · apply list_mem_of_occurs_pos
    have hpos := List.occurs_pos_of_mem (mem_pairIds_fst hp)
    have hle := hcount p.1
    omega
  · apply list_mem_of_occurs_pos
    have hpos := List.occurs_pos_of_mem (mem_pairIds_snd hp)
    have hle := hcount p.2
    omega

private theorem pairIds_rest_occurs_le {s t : Invocation} {k v : ObjId}
    {rest : List (ObjId × ObjId)}
    (hocc : ∀ x, t.owned.occurs x = s.owned.occurs x -
      (if x = k then 1 else 0) - (if x = v then 1 else 0))
    (hcount : ∀ x, (pairIds ((k, v) :: rest)).occurs x ≤ s.owned.occurs x) :
    ∀ x, (pairIds rest).occurs x ≤ t.owned.occurs x := by
  intro x
  have hc := hcount x
  rw [pairIds_cons, List.occurs_cons, List.occurs_cons,
    if_eq_swap (a := k) (b := x), if_eq_swap (a := v) (b := x)] at hc
  have heq := hocc x
  have hsum : (if x = k then (1 : Nat) else 0) +
      ((if x = v then 1 else 0) + (pairIds rest).occurs x) =
      ((if x = k then 1 else 0) + (if x = v then 1 else 0)) +
        (pairIds rest).occurs x := by omega
  rw [hsum] at hc
  rw [heq]
  omega

/-- The multiplicity-safe all-success pair loop. -/
inductive DictMultiLoopOk (S : Singletons) (d : ObjId) :
    Invocation → List (ObjId × ObjId) → Invocation → Prop
  | nil (s : Invocation) : DictMultiLoopOk S d s [] s
  | step (s t : Invocation) (rest : List (ObjId × ObjId)) (u : Invocation)
      (k v : ObjId)
      (hp : DictMultiPairSuccess S d k v s t)
      (hr : DictMultiLoopOk S d t rest u) :
      DictMultiLoopOk S d s ((k, v) :: rest) u

/-- The multiplicity-safe failing pair loop. -/
inductive DictMultiLoopFail (S : Singletons) (d : ObjId) :
    Invocation → List (ObjId × ObjId) → List (ObjId × ObjId) → Invocation → Prop
  | here (s t : Invocation) (rest : List (ObjId × ObjId)) (k v : ObjId)
      (hp : DictMultiPairFailure S d k v s t) :
      DictMultiLoopFail S d s ((k, v) :: rest) ((k, v) :: rest) t
  | later (s t : Invocation) (rest suffix : List (ObjId × ObjId))
      (u : Invocation) (k v : ObjId)
      (hp : DictMultiPairSuccess S d k v s t)
      (hr : DictMultiLoopFail S d t rest suffix u) :
      DictMultiLoopFail S d s ((k, v) :: rest) suffix u

/-- Multiplicity-safe pair-loop composition on success: every pair's key and
value occurrences are discharged, the dict stays owned, and the invocation
remains multiplicity-safe. -/
theorem dictSourceLoop_ok_multiSafe {S : Singletons} {d : ObjId}
    {s u : Invocation} {pairs : List (ObjId × ObjId)}
    (h : DictMultiLoopOk S d s pairs u)
    (hs : Invocation.MultiSafe S s) (hdOwn : d ∈ s.owned)
    (hpairsNeD : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s.owned.occurs x) :
    Invocation.MultiSafe S u ∧ d ∈ u.owned ∧
      (∀ x, u.owned.occurs x = s.owned.occurs x - (pairIds pairs).occurs x) := by
  revert hs hdOwn hpairsNeD hcount
  induction h with
  | nil s =>
      intro hs hdOwn hpairsNeD hcount
      refine ⟨hs, hdOwn, ?_⟩
      intro x
      simp [pairIds, List.occurs]
  | step s t rest u k v hp hr ih =>
      intro hs hdOwn hpairsNeD hcount
      have hcountRest := pairIds_rest_occurs_le (s := s) (t := t) (k := k)
        (v := v) (rest := rest) hp.occ_eq hcount
      have hneRest : ∀ p ∈ rest, p.1 ≠ d ∧ p.2 ≠ d :=
        fun p hpMem => hpairsNeD p (List.mem_cons_of_mem _ hpMem)
      have hdT : d ∈ t.owned := hp.d_kept hdOwn
      obtain ⟨hU, hdU, hoccU⟩ :=
        ih hp.multiSafe hdT hneRest hcountRest
      refine ⟨hU, hdU, ?_⟩
      intro x
      have hk : (if k = x then (1 : Nat) else 0) = if x = k then 1 else 0 :=
        if_eq_swap (a := k) (b := x)
      have hv : (if v = x then (1 : Nat) else 0) = if x = v then 1 else 0 :=
        if_eq_swap (a := v) (b := x)
      have hxrest := hcountRest x
      rw [hoccU x, hp.occ_eq x, pairIds_cons, List.occurs_cons,
        List.occurs_cons, hk, hv]
      omega

/-- Multiplicity-safe pair-loop composition on failure: the failing suffix's
key/value slots stay owned, while the dict drops from the occurrence count. -/
theorem dictSourceLoop_fail_multiSafe {S : Singletons} {d : ObjId}
    {s u : Invocation} {pairs suffix : List (ObjId × ObjId)}
    (h : DictMultiLoopFail S d s pairs suffix u)
    (hs : Invocation.MultiSafe S s) (hdOwn : d ∈ s.owned)
    (hpairsNeD : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s.owned.occurs x) :
    Invocation.MultiSafe S u ∧ u.owned.occurs d = s.owned.occurs d - 1 ∧
      ∀ p ∈ suffix, p.1 ∈ u.owned ∧ p.2 ∈ u.owned := by
  revert hs hdOwn hpairsNeD hcount
  induction h with
  | here s t rest k v hp =>
      intro hs hdOwn hpairsNeD hcount
      refine ⟨hp.multiSafe, hp.d_occ, ?_⟩
      intro p hpMem
      have hpNeD := hpairsNeD p hpMem
      have hpOwn := mem_owned_of_pairIds_count (s := s) hcount hpMem
      constructor
      · apply list_mem_of_occurs_pos
        rw [hp.other_occ p.1 hpNeD.1]
        exact List.occurs_pos_of_mem hpOwn.1
      · apply list_mem_of_occurs_pos
        rw [hp.other_occ p.2 hpNeD.2]
        exact List.occurs_pos_of_mem hpOwn.2
  | later s t rest suffix u k v hp hr ih =>
      intro hs hdOwn hpairsNeD hcount
      have hcountRest := pairIds_rest_occurs_le (s := s) (t := t) (k := k)
        (v := v) (rest := rest) hp.occ_eq hcount
      have hneRest : ∀ p ∈ rest, p.1 ≠ d ∧ p.2 ≠ d :=
        fun p hpMem => hpairsNeD p (List.mem_cons_of_mem _ hpMem)
      have hdT : d ∈ t.owned := hp.d_kept hdOwn
      obtain ⟨hU, hdOccU, hsuffix⟩ :=
        ih hp.multiSafe hdT hneRest hcountRest
      have hdTocc : t.owned.occurs d = s.owned.occurs d := by
        have heq := hp.occ_eq d
        have hneD := hpairsNeD (k, v) (by simp)
        have hdk : ¬ d = k := fun h => hneD.1 h.symm
        have hdv : ¬ d = v := fun h => hneD.2 h.symm
        rw [heq]
        simp [hdk, hdv]
      refine ⟨hU, ?_, hsuffix⟩
      rw [hdOccU, hdTocc]

end Zjson.MemoryBridge
