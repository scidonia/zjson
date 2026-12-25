/-
Dict ownership, cached-hash layout, and the `newDictFromRefs` source contract.

Source pins:

- `newDictFromRefs` (`python/src/zigolean_dom.zig`, lines 1402–1430, inclusive):
  creates `PyDict_New()` when `pairs == 0` and `_PyDict_NewPresized(pairs)`
  otherwise; for each pair reads `objectHashCached(kobj)`, bails out with
  `Py_DecRef(dict)` when the hash is `-1` or `_PyDict_SetItem_KnownHash` fails,
  and otherwise releases `kobj` and `vobj` inline while clearing their slots to
  `null`.  An odd trailing slot is never read, written, or released.
- `objectHashCached` (`python/src/zigolean_dom.zig`, lines 1808–1812, inclusive):
  returns the stored cached hash when it is not `-1`, else `PyObject_Hash`.

This module exposes the ASCII cached-hash layout interface (I2), the cached-hash
denotation/contract (D1), the multiplicity-safe hash-failure frame (D2), and
the `newDictFromRefs` slot-split, pair trace, and contract (D3).  Inline release
effects are shared through `ReleaseInline.ReleaseWordMatches` and
`ReleaseInline.release_inline_contract`.
-/
import Zjson.MemoryBridge.DictMultiplicity
import Zjson.MemoryBridge.ReleaseInline
import Zjson.CPython.Api
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-! ## Small list/occurrence helpers -/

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

private theorem list_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  induction l₁ with
  | nil => simp [List.occurs]
  | cons a rest ih =>
      rw [List.cons_append, List.occurs_cons, List.occurs_cons, ih]
      omega

private theorem pairIds_append (ps₁ ps₂ : List (ObjId × ObjId)) :
    pairIds (ps₁ ++ ps₂) = pairIds ps₁ ++ pairIds ps₂ := by
  induction ps₁ with
  | nil => simp [pairIds]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.cons_append]
      rw [pairIds_cons, pairIds_cons, ih, List.cons_append, List.cons_append]

private theorem occurs_pairIds_cons (k v : ObjId) (rest : List (ObjId × ObjId))
    (x : ObjId) :
    (pairIds ((k, v) :: rest)).occurs x =
      (if x = k then 1 else 0) + (if x = v then 1 else 0) +
        (pairIds rest).occurs x := by
  rw [pairIds_cons, List.occurs_cons, List.occurs_cons]
  rw [if_eq_swap (a := k) (b := x), if_eq_swap (a := v) (b := x)]
  omega

private theorem pairIds_rest_occurs_le {s t : Invocation} {k v : ObjId}
    {rest : List (ObjId × ObjId)}
    (hocc : ∀ x, t.owned.occurs x = s.owned.occurs x -
      (if x = k then 1 else 0) - (if x = v then 1 else 0))
    (hcount : ∀ x, (pairIds ((k, v) :: rest)).occurs x ≤ s.owned.occurs x) :
    ∀ x, (pairIds rest).occurs x ≤ t.owned.occurs x := by
  intro x
  have hc := hcount x
  rw [occurs_pairIds_cons] at hc
  have heq := hocc x
  omega

private theorem mem_pairIds_iff {pairs : List (ObjId × ObjId)} {x : ObjId} :
    x ∈ pairIds pairs ↔ ∃ p ∈ pairs, x = p.1 ∨ x = p.2 := by
  induction pairs with
  | nil => simp [pairIds]
  | cons p rest ih =>
      cases p with
      | mk k v =>
        have hstep : x ∈ pairIds ((k, v) :: rest) ↔
            (x = k ∨ x = v ∨ x ∈ pairIds rest) := by
          simp [pairIds_cons, List.mem_cons]
        rw [hstep]
        constructor
        · intro hx
          rcases hx with hxk | hxv | hxr
          · exact ⟨(k, v), by simp, Or.inl hxk⟩
          · exact ⟨(k, v), by simp, Or.inr hxv⟩
          · obtain ⟨q, hq, hqx⟩ := ih.mp hxr
            exact ⟨q, List.mem_cons_of_mem _ hq, hqx⟩
        · rintro ⟨q, hq, hqx⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · rcases hqx with hx1 | hx2
            · left; exact hx1
            · right; left; exact hx2
          · right; right; exact ih.mpr ⟨q, hq', hqx⟩

/-! ## I2 — `PyAsciiHashCacheLayout` -/

/-- A compact Unicode string cell at `k` whose cached hash is either unset
(`-1`) or already tuned through `hashScalar` from the object's modelled hash. -/
def PyAsciiHashCacheLayout (L : PyUnicodeLayout) (s : Invocation)
    (k : ObjId) (cached : Int) : Prop :=
  L.Assumptions ∧
    ∃ c : HeapObject, s.heap.lookup k = some c ∧
      (∃ st : PyStr, c.obj = .str st ∧
        (cached = -1 ∨ cached = hashScalar c.obj.hashModelB))

/-! ## D1 — `objectHashCached_contract` -/

/-- Denotation of the source `objectHashCached`: a cached hit returns the cache
and leaves the invocation untouched; an unset cache calls `PyObject_Hash`. -/
def objectHashCachedDenotes (E : Env) (cached : Int) (s : Invocation)
    (k : ObjId) (r : ApiResult) (t : Invocation) : Prop :=
  (cached ≠ -1 ∧ r = .int cached ∧ t = s) ∨
  (cached = -1 ∧
    ((∃ out, (objectHash E).postOk s [.obj (some k)] r out t) ∨
     (∃ out e, (objectHash E).postErr s [.obj (some k)] r out e t)))

/-- Cached hits preserve multiplicity safety, return the stored hash, and are
exactly `hashScalar` of the cell's modelled hash; an unset cache delegates to
the `objectHash` postconditions. -/
theorem objectHashCached_contract {S : Singletons} {E : Env}
    {s t : Invocation} {k : ObjId} {cached : Int} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hlive : s.heap.live k = true)
    (hcache : PyAsciiHashCacheLayout E.layout.unicode s k cached)
    (hden : objectHashCachedDenotes E cached s k r t) :
    Invocation.MultiSafe S t ∧
      (cached ≠ -1 → r = .int cached ∧ t = s ∧
        cached = hashScalar (((s.heap.lookup k).map
          (fun c => c.obj.hashModelB)).getD 0)) ∧
      (cached = -1 →
        (∃ out, (objectHash E).postOk s [.obj (some k)] r out t) ∨
        (∃ out e, (objectHash E).postErr s [.obj (some k)] r out e t)) := by
  rcases hden with ⟨hne, hr, ht⟩ | ⟨hm, hpost⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [ht]; exact hs
    · intro _
      have hcacheEq : cached = hashScalar
          (((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0) := by
        rcases hcache with ⟨-, c, hl, st, hstobj, hval⟩
        rcases hval with hneg | heq
        · exact absurd hneg hne
        · simpa [hl] using heq
      exact ⟨hr, ht, hcacheEq⟩
    · intro hneg
      exact absurd hneg hne
  · have hmulti : Invocation.MultiSafe S t := by
      rcases hpost with ⟨out, hok⟩ | ⟨out, e, herr⟩
      · unfold objectHash at hok
        obtain ⟨hr, ht⟩ := hok
        rw [ht]
        exact hs
      · unfold objectHash at herr
        obtain ⟨hr, hout, he, ht⟩ := herr
        have ht' : t = s.raise e := by
          rw [← he] at ht
          exact ht
        rw [ht']
        exact Invocation.raise_multiSafe hs (by
          intro o ho
          rw [he] at ho
          simp at ho)
    refine ⟨hmulti, ?_, ?_⟩
    · intro hne'
      exact absurd hm hne'
    · intro _
      exact hpost

/-! ## D2 — `dictSource_hash_failure_multiSafe` -/

/-- The source hash failure path frees one dict occurrence while leaving the
current pair's key and value owned, preserving multiplicity safety and the
pair-failure frame. -/
theorem dictSource_hash_failure_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {r : ApiResult} {out : List Arg}
    {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hdictOwn : d ∈ s.owned) (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d)
    (hpostHash : (objectHash E).postErr s [.obj (some k)] r out e t) :
    Invocation.MultiSafe S (t.releaseOne d) ∧
      (t.releaseOne d).owned.occurs d = s.owned.occurs d - 1 ∧
      k ∈ (t.releaseOne d).owned ∧ val ∈ (t.releaseOne d).owned ∧
      DictMultiPairFailure S d k val s (t.releaseOne d) := by
  unfold objectHash at hpostHash
  obtain ⟨hr, hout, he, ht⟩ := hpostHash
  have ht' : t = s.raise e := by
    rw [← he] at ht
    exact ht
  have hownT : t.owned = s.owned := by
    rw [ht']
    rfl
  have hT : Invocation.MultiSafe S t := by
    rw [ht']
    exact Invocation.raise_multiSafe hs (by
      intro o ho
      rw [he] at ho
      simp at ho)
  have hdT : d ∈ t.owned := by rw [hownT]; exact hdictOwn
  have hkOwnT : k ∈ t.owned := by rw [hownT]; exact hkeyOwn
  have hvOwnT : val ∈ t.owned := by rw [hownT]; exact hvalOwn
  have hdErr : d ∉ t.errRefs := by
    rw [ht']
    simp [Invocation.errRefs, Invocation.raise, he]
  have hrel : Invocation.MultiSafe S (t.releaseOne d) :=
    Invocation.releaseOne_multiSafe (S := S) (s := t) (o := d) hT hdT hdErr
  have hocc : (t.releaseOne d).owned.occurs d = s.owned.occurs d - 1 := by
    show (List.removeFirstOwned t.owned d).occurs d = s.owned.occurs d - 1
    rw [List.occurs_removeFirstOwned hdT, hownT]
  have hkIn : k ∈ (t.releaseOne d).owned := by
    show k ∈ List.removeFirstOwned t.owned d
    exact list_mem_removeFirst_owned_of_ne hkOwnT hkeyNe
  have hvIn : val ∈ (t.releaseOne d).owned := by
    show val ∈ List.removeFirstOwned t.owned d
    exact list_mem_removeFirst_owned_of_ne hvOwnT hvalNe
  refine ⟨hrel, hocc, hkIn, hvIn, ?_⟩
  refine
    { multiSafe := hrel
      d_occ := hocc
      key_in := fun _ => hkIn
      val_in := fun _ => hvIn
      other_occ := ?_
      borrowed_eq := ?_ }
  · intro x hxd
    show (List.removeFirstOwned t.owned d).occurs x = s.owned.occurs x
    rw [List.occurs_removeFirstOwned_of_ne (l := t.owned) (o := d) (x := x) hxd,
      hownT]
  · show t.borrowed = s.borrowed
    rw [ht']
    rfl

/-! ## D3 — `newDictFromRefs_contract` -/

/-- All `some` slot ids in a slot list, in slot order. -/
def dictSlotIds (slots : List (Option ObjId)) : List ObjId :=
  slots.filterMap id

/-- The populated slot images of a pair list. -/
def livePairSlots (pairs : List (ObjId × ObjId)) : List (Option ObjId) :=
  pairs.flatMap (fun p => [some p.1, some p.2])

/-- The cleared slot images of a pair list. -/
def clearedPairsSlots (pairs : List (ObjId × ObjId)) : List (Option ObjId) :=
  pairs.flatMap (fun _ => [none, none])

private theorem dictSlotIds_append (l₁ l₂ : List (Option ObjId)) :
    dictSlotIds (l₁ ++ l₂) = dictSlotIds l₁ ++ dictSlotIds l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | none => simpa [dictSlotIds] using ih
      | some x => simpa [dictSlotIds] using congrArg (List.cons x) ih

private theorem dictSlotIds_livePairSlots (pairs : List (ObjId × ObjId)) :
    dictSlotIds (livePairSlots pairs) = pairIds pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change dictSlotIds ([some k, some v] ++ livePairSlots rest) =
        k :: v :: pairIds rest
      rw [dictSlotIds_append, ih]
      simp [dictSlotIds]

/-- Decompose the input slot list into complete processed pairs and the ignored
trailing slot, if any. -/
structure DictSlotSplit (slots : List (Option ObjId)) where
  pairs : List (ObjId × ObjId)
  tail : List (Option ObjId)
  split : slots = livePairSlots pairs ++ tail
  tailLen : tail.length ≤ 1

/-- The output slot list after all processed pairs are cleared and the trailing
slot is left untouched. -/
def clearedSlots (pairs : List (ObjId × ObjId))
    (tail : List (Option ObjId)) : List (Option ObjId) :=
  clearedPairsSlots pairs ++ tail

/-- Two inline release steps of a pair's key then value. -/
structure ReleaseInlinePair (s t : Invocation) (k v : ObjId) : Prop where
  k_mem : k ∈ s.owned
  v_mem : v ∈ s.owned
  k_err : k ∉ s.errRefs
  v_err : v ∉ s.errRefs
  k_then_v : t = (s.releaseOne k).releaseOne v
  frame : ∀ x, t.owned.occurs x =
    s.owned.occurs x - (if x = k then 1 else 0) - (if x = v then 1 else 0)

/-- One source pair-loop trace over the processed pair list, recording the
observable output slots for that run.  A success clears the current pair's two
slots and consumes both occurrences; a hash or set-item failure releases the
dict and leaves the current and remaining pairs populated. -/
inductive DictLoopTrace (E : Env) (S : Singletons) (d : ObjId) :
    Invocation → List (ObjId × ObjId) → Invocation → List (Option ObjId) → Prop
  | nil (s : Invocation) :
      DictLoopTrace E S d s [] s []
  | success (s0 s1 s2 sf : Invocation) (k v : ObjId) (cached h : Int)
      (rest : List (ObjId × ObjId)) (outRest : List (Option ObjId))
      (hcache : PyAsciiHashCacheLayout E.layout.unicode s0 k cached)
      (hhash : (cached ≠ -1 ∧ h = cached) ∨
        (cached = -1 ∧ ∃ rH outH, (objectHash E).postOk s0
          [.obj (some k)] rH outH s0 ∧ rH = .int h))
      (hpre : (dictSetItemKnownHash E).pre s0
        [.obj (some d), .obj (some k), .obj (some v), .num h])
      (hset : ∃ rK outK, (dictSetItemKnownHash E).postOk s0
        [.obj (some d), .obj (some k), .obj (some v), .num h] rK outK s1)
      (hrel : ReleaseInlinePair s1 s2 k v)
      (hp : DictMultiPairSuccess S d k v s0 s2)
      (hr : DictLoopTrace E S d s2 rest sf outRest) :
      DictLoopTrace E S d s0 ((k, v) :: rest) sf (none :: none :: outRest)
  | hashFail (s0 s1 : Invocation) (k v : ObjId)
      (rest : List (ObjId × ObjId)) (cached : Int) (rH : ApiResult)
      (outH : List Arg) (e : PyErr)
      (hcache : PyAsciiHashCacheLayout E.layout.unicode s0 k cached)
      (hmiss : cached = -1)
      (hpostHash : (objectHash E).postErr s0 [.obj (some k)] rH outH e s1)
      (hp : DictMultiPairFailure S d k v s0 (s1.releaseOne d)) :
      DictLoopTrace E S d s0 ((k, v) :: rest) (s1.releaseOne d)
        (some k :: some v :: livePairSlots rest)
  | setFail (s0 s1 : Invocation) (k v : ObjId)
      (rest : List (ObjId × ObjId)) (h : Int) (rK : ApiResult)
      (outK : List Arg) (e : PyErr)
      (hpostSet : (dictSetItemKnownHash E).postErr s0
        [.obj (some d), .obj (some k), .obj (some v), .num h] rK outK e s1)
      (hp : DictMultiPairFailure S d k v s0 (s1.releaseOne d)) :
      DictLoopTrace E S d s0 ((k, v) :: rest) (s1.releaseOne d)
        (some k :: some v :: livePairSlots rest)

/-- The source new-dict creation step, choosing `PyDict_New` for an empty pair
list and `_PyDict_NewPresized` otherwise; the fresh dict is owned once and is
initially an empty `.dict`. -/
def NewDictCreationPost (E : Env) (s : Invocation)
    (pairs : List (ObjId × ObjId)) (d : ObjId) (t0 : Invocation) : Prop :=
  ((pairs.isEmpty = true ∧ ∃ out,
      (dictNew E).postOk s [] (.newRef d) out t0) ∨
   (pairs.isEmpty = false ∧ ∃ out,
      (dictNewPresized E).postOk s [.num (Int.ofNat pairs.length)]
        (.newRef d) out t0)) ∧
  t0.owned = d :: s.owned ∧ d ∉ s.owned ∧
  ∃ c : HeapObject, t0.heap.lookup d = some c ∧ c.obj = .dict []

/-- Every processed pair's key denotes a string cell in the input; dict values
may be arbitrary objects. -/
def DictPairKeys (s : Invocation) (pairs : List (ObjId × ObjId)) : Prop :=
  ∀ p ∈ pairs,
    ∃ ck : HeapObject, s.heap.lookup p.1 = some ck ∧
      ∃ sk : PyStr, ck.obj = .str sk

/-- Denotation of `newDictFromRefs`: creation failure leaves the slots
untouched; loop success returns a fresh dict with all processed pairs cleared
and the tail unchanged; loop failure releases the dict, clears the prior prefix,
and leaves the failing and remaining pairs populated with the tail unchanged. -/
def newDictFromRefsDenotes (S : Singletons) (E : Env) (s : Invocation)
    (slots : List (Option ObjId)) (r : ApiResult) (t : Invocation)
    (outSlots : List (Option ObjId)) : Prop :=
  (∃ out e, slots.length / 2 = 0 ∧
      (dictNew E).postErr s [] r out e t ∧ outSlots = slots) ∨
  (∃ out e, slots.length / 2 ≠ 0 ∧
      (dictNewPresized E).postErr s
        [.num (Int.ofNat (slots.length / 2))] r out e t ∧
      outSlots = slots) ∨
  (∃ sp : DictSlotSplit slots, ∃ d t0 t', ∃ out : List Arg,
      NewDictCreationPost E s sp.pairs d t0 ∧
      DictPairKeys s sp.pairs ∧
      DictLoopTrace E S d t0 sp.pairs t' (clearedPairsSlots sp.pairs) ∧
      r = .newRef d ∧ t = t' ∧
      outSlots = clearedSlots sp.pairs sp.tail) ∨
  (∃ sp : DictSlotSplit slots, ∃ pref rest k v d t0 t',
      sp.pairs = pref ++ (k, v) :: rest ∧
      NewDictCreationPost E s sp.pairs d t0 ∧
      DictPairKeys s sp.pairs ∧
      DictLoopTrace E S d t0 sp.pairs t'
        (clearedPairsSlots pref ++ [some k, some v] ++ livePairSlots rest) ∧
      r = .null ∧ t = t' ∧
      outSlots = clearedPairsSlots pref ++ [some k, some v] ++
        livePairSlots rest ++ sp.tail)

/-! ### D3 proof helpers -/

private theorem findKeyEqualB_mem_key {h : Heap} {es : List (ObjId × ObjId)}
    {k old : ObjId} (hf : h.findKeyEqualB es k = some old) :
    ∃ p ∈ es, p.1 = old := by
  induction es with
  | nil => simp [Heap.findKeyEqualB] at hf
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [Heap.findKeyEqualB] at hf
      by_cases hq : h.keyEqualB k' k = true
      · rw [if_pos hq] at hf
        injection hf with hEq
        exact ⟨(k', v'), by simp, hEq⟩
      · rw [if_neg hq] at hf
        obtain ⟨p, hp, hpo⟩ := ih hf
        exact ⟨p, by simp [hp], hpo⟩

private theorem replaceKey_exists_of_mem_key {es : List (ObjId × ObjId)}
    {old : ObjId} (hmem : old ∈ es.map Prod.fst) (v : ObjId) :
    ∃ es' oldVal, List.replaceKey es old v = (es', some oldVal) := by
  induction es with
  | nil => cases hmem
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with hk | hrest
      · have hk' : k' = old := hk.symm
        subst k'
        refine ⟨(old, v) :: rest, v', ?_⟩
        simp [List.replaceKey]
      · by_cases h : k' = old
        · refine ⟨(old, v) :: rest, v', ?_⟩
          simp [List.replaceKey, h]
        · obtain ⟨es', oldVal, hrec⟩ := ih hrest
          refine ⟨(k', v') :: es', oldVal, ?_⟩
          simp only [List.replaceKey]
          rw [if_neg h, hrec]

private theorem dictSetItemKnownHash_dict_cell_preserved {E : Env} {s t : Invocation}
    {d k v : ObjId} {hh : Int} {r : ApiResult} {out : List Arg}
    (hpost : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some v), .num hh] r out t)
    (hdk : k ≠ d) (hdv : v ≠ d)
    {c : HeapObject} {es : List (ObjId × ObjId)}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hnoD : ∀ p ∈ es, p.1 ≠ d ∧ p.2 ≠ d) :
    ∃ c' es', t.heap.lookup d = some c' ∧ c'.obj = .dict es' ∧
      ∀ p ∈ es', p.1 ≠ d ∧ p.2 ≠ d := by
  unfold dictSetItemKnownHash at hpost
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  rw [ht]
  unfold Invocation.dictUpsert
  rw [hd]
  dsimp only
  rw [hc]
  dsimp only
  cases hf : s.heap.findKeyEqualB es k with
  | none =>
      simp only [hf]
      obtain ⟨hlook, -⟩ := dictInsert_lookup (s := s) (d := d) (k := k)
        (v := v) (es := es) (c := c) hd hc
      refine ⟨{ obj := .dict (es ++ [(k, v)]),
                refcnt := c.refcnt + (if d = k then 1 else 0) +
                  (if d = v then 1 else 0),
                immortal := c.immortal }, es ++ [(k, v)], hlook, rfl, ?_⟩
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hnoD p hp
      · rcases List.mem_cons.mp hp with hEq | hnil
        · rw [hEq]
          exact ⟨hdk, hdv⟩
        · cases hnil
  | some old =>
      simp only [hf]
      obtain ⟨q, hq, hqold⟩ := findKeyEqualB_mem_key hf
      have holdMem : old ∈ es.map Prod.fst := by
        rw [← hqold]
        exact List.mem_map_of_mem (f := Prod.fst) hq
      obtain ⟨es', oldVal, hfind⟩ := replaceKey_exists_of_mem_key holdMem v
      obtain ⟨pre, post, hes, hes'⟩ := List.replaceKey_spec_split hfind
      have holdValMem : (old, oldVal) ∈ es := by
        rw [hes]
        exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      have hnoOldVal := hnoD (old, oldVal) holdValMem
      have holdValNe : oldVal ≠ d := hnoOldVal.2
      have holdNe : old ≠ d := hnoOldVal.1
      obtain ⟨c', hlook', hobj'⟩ := Heap.dictReplace_lookup (s := s) (d := d)
        (k := old) (v := v) (es := es) (es' := es') (old := oldVal)
        (c := c) hd hc hfind holdValNe
      refine ⟨c', es', hlook', hobj', ?_⟩
      intro p hp
      rw [hes'] at hp
      rcases List.mem_append.mp hp with hp | hp
      · apply hnoD p
        rw [hes]
        exact List.mem_append.mpr (Or.inl hp)
      · rcases List.mem_cons.mp hp with hEq | hp
        · rw [hEq]
          exact ⟨holdNe, hdv⟩
        · apply hnoD p
          rw [hes]
          exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hp))

private theorem allocPost_dict_multiSafe {S : Singletons} {s t : Invocation}
    {r : ApiResult} (hs : Invocation.MultiSafe S s)
    (h : AllocPost s (.dict []) r t) : Invocation.MultiSafe S t :=
  allocPost_multiSafe hs h rfl rfl rfl (by decide) (by decide) (by decide)

private theorem dictNew_postErr_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (h : (dictNew E).postErr s [] r out e t) :
    Invocation.MultiSafe S t ∧ t.owned = s.owned := by
  unfold dictNew at h
  dsimp only at h
  obtain ⟨hr, hout, he, ht⟩ := h
  have ht' : t = s.raise e := by
    rw [← he] at ht
    exact ht
  refine ⟨?_, by rw [ht']; rfl⟩
  rw [ht']
  exact Invocation.raise_multiSafe hs (by
    intro o ho
    rw [he] at ho
    simp at ho)

private theorem dictNewPresized_postErr_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult} {out : List Arg} {e : PyErr}
    {m : Int} (hs : Invocation.MultiSafe S s)
    (h : (dictNewPresized E).postErr s [.num m] r out e t) :
    Invocation.MultiSafe S t ∧ t.owned = s.owned := by
  unfold dictNewPresized at h
  dsimp only at h
  obtain ⟨hr, hout, he, ht⟩ := h
  have ht' : t = s.raise e := by
    rw [← he] at ht
    exact ht
  refine ⟨?_, by rw [ht']; rfl⟩
  rw [ht']
  exact Invocation.raise_multiSafe hs (by
    intro o ho
    rw [he] at ho
    simp at ho)

private theorem newDictCreation_multiSafe_and_owned {S : Singletons} {E : Env}
    {s t0 : Invocation} {pairs : List (ObjId × ObjId)} {d : ObjId}
    (hs : Invocation.MultiSafe S s)
    (hcre : NewDictCreationPost E s pairs d t0) :
    Invocation.MultiSafe S t0 ∧ t0.owned = d :: s.owned ∧ d ∉ s.owned ∧
      ∃ c : HeapObject, t0.heap.lookup d = some c ∧ c.obj = .dict [] := by
  obtain ⟨hchoice, hown, hfresh, hcell⟩ := hcre
  obtain ⟨c0, hlook0, hobj0⟩ := hcell
  refine ⟨?_, hown, hfresh, c0, hlook0, hobj0⟩
  rcases hchoice with ⟨hempty, out, hpost⟩ | ⟨hnempty, out, hpost⟩
  · unfold dictNew at hpost
    dsimp only at hpost
    obtain ⟨halloc, -⟩ := hpost
    exact allocPost_dict_multiSafe hs halloc
  · unfold dictNewPresized at hpost
    dsimp only at hpost
    obtain ⟨halloc, -⟩ := hpost
    exact allocPost_dict_multiSafe hs halloc

private theorem newDictInputFacts {S : Singletons} {E : Env} {s : Invocation}
    {slots : List (Option ObjId)} {sp : DictSlotSplit slots} {d : ObjId}
    {t0 : Invocation}
    (hs : Invocation.MultiSafe S s)
    (hcount : ∀ x, (dictSlotIds slots).occurs x ≤ s.owned.occurs x)
    (hcre : NewDictCreationPost E s sp.pairs d t0) :
    Invocation.MultiSafe S t0 ∧ t0.owned = d :: s.owned ∧
      t0.owned.occurs d = 1 ∧
      (∃ c es, t0.heap.lookup d = some c ∧ c.obj = .dict es ∧
        ∀ p ∈ es, p.1 ≠ d ∧ p.2 ≠ d) ∧
      (∀ p ∈ sp.pairs, p.1 ≠ d ∧ p.2 ≠ d) ∧
      d ∉ pairIds sp.pairs ∧
      ∀ x, (pairIds sp.pairs).occurs x ≤ t0.owned.occurs x := by
  obtain ⟨hMt0, ht0own, hdfresh, c0, hlook0, hobj0⟩ :=
    newDictCreation_multiSafe_and_owned (S := S) (E := E) hs hcre
  have hdocc : t0.owned.occurs d = 1 := by
    rw [ht0own, List.occurs_cons]
    have hz := List.occurs_eq_zero_of_not_mem hdfresh
    simp [hz]
  have hpairsSlots : ∀ p ∈ sp.pairs,
      p.1 ∈ dictSlotIds slots ∧ p.2 ∈ dictSlotIds slots := by
    intro p hpMem
    have hlive1 : some p.1 ∈ livePairSlots sp.pairs := by
      unfold livePairSlots
      exact List.mem_flatMap.mpr ⟨p, hpMem, by simp⟩
    have hlive2 : some p.2 ∈ livePairSlots sp.pairs := by
      unfold livePairSlots
      exact List.mem_flatMap.mpr ⟨p, hpMem, by simp⟩
    constructor
    · unfold dictSlotIds
      apply List.mem_filterMap.mpr
      refine ⟨some p.1, ?_, rfl⟩
      rw [sp.split]
      exact List.mem_append.mpr (Or.inl hlive1)
    · unfold dictSlotIds
      apply List.mem_filterMap.mpr
      refine ⟨some p.2, ?_, rfl⟩
      rw [sp.split]
      exact List.mem_append.mpr (Or.inl hlive2)
  have hpairsNeD : ∀ p ∈ sp.pairs, p.1 ≠ d ∧ p.2 ≠ d := by
    intro p hpMem
    have hps := hpairsSlots p hpMem
    have hmem1 : p.1 ∈ s.owned := by
      apply list_mem_of_occurs_pos
      have hpos := List.occurs_pos_of_mem hps.1
      have hle := hcount p.1
      omega
    have hmem2 : p.2 ∈ s.owned := by
      apply list_mem_of_occurs_pos
      have hpos := List.occurs_pos_of_mem hps.2
      have hle := hcount p.2
      omega
    exact ⟨fun h => hdfresh (h ▸ hmem1), fun h => hdfresh (h ▸ hmem2)⟩
  have hpairsNotD : d ∉ pairIds sp.pairs := by
    intro hmem
    obtain ⟨p, hpMem, hx⟩ := mem_pairIds_iff.mp hmem
    have hne := hpairsNeD p hpMem
    rcases hx with hx | hx
    · exact hne.1 hx.symm
    · exact hne.2 hx.symm
  have hslotsEq : dictSlotIds slots =
      pairIds sp.pairs ++ dictSlotIds sp.tail := by
    have h := congrArg dictSlotIds sp.split
    rw [dictSlotIds_append, dictSlotIds_livePairSlots] at h
    exact h
  have hpairLeSlot : ∀ x,
      (pairIds sp.pairs).occurs x ≤ (dictSlotIds slots).occurs x := by
    intro x
    rw [hslotsEq, list_occurs_append]
    omega
  have hcountT0 : ∀ x, (pairIds sp.pairs).occurs x ≤ t0.owned.occurs x := by
    intro x
    rw [ht0own]
    by_cases hxd : x = d
    · subst x
      have hz := List.occurs_eq_zero_of_not_mem hdfresh
      have hle1 := hcount d
      have hle2 := hpairLeSlot d
      have hdictz : (dictSlotIds slots).occurs d = 0 := by omega
      rw [List.occurs_cons]
      have hif : (if d = d then (1 : Nat) else 0) = 1 := by simp
      rw [hif, hz, Nat.add_zero]
      omega
    · have hdx : d ≠ x := fun h => hxd h.symm
      rw [List.occurs_cons, if_neg hdx, Nat.zero_add]
      have hle1 := hcount x
      have hle2 := hpairLeSlot x
      omega
  refine ⟨hMt0, ht0own, hdocc,
    ⟨c0, [], hlook0, hobj0, by intro p hp; cases hp⟩,
    hpairsNeD, hpairsNotD, hcountT0⟩

private theorem dictLoopTrace_success {E : Env} {S : Singletons} {d : ObjId}
    {s0 sf : Invocation} {pairs : List (ObjId × ObjId)} {out : List (Option ObjId)}
    (h : DictLoopTrace E S d s0 pairs sf out)
    (hinit : Invocation.MultiSafe S s0) (hdOwn : d ∈ s0.owned)
    (hdNe : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s0.owned.occurs x)
    (hout : out = clearedPairsSlots pairs)
    (c : HeapObject) (es : List (ObjId × ObjId))
    (hdCell : s0.heap.lookup d = some c) (hdObj : c.obj = .dict es)
    (hnoD : ∀ p ∈ es, p.1 ≠ d ∧ p.2 ≠ d) :
    Invocation.MultiSafe S sf ∧ d ∈ sf.owned ∧
      (∀ x, sf.owned.occurs x =
        s0.owned.occurs x - (pairIds pairs).occurs x) ∧
      ∃ c' es', sf.heap.lookup d = some c' ∧ c'.obj = .dict es' ∧
        ∀ p ∈ es', p.1 ≠ d ∧ p.2 ≠ d := by
  revert hinit hdOwn hdNe hcount hout c es hdCell hdObj hnoD
  induction h with
  | nil s =>
      intro hinit hdOwn hdNe hcount hout c es hdCell hdObj hnoD
      refine ⟨hinit, hdOwn, ?_, ⟨_, _, hdCell, hdObj, hnoD⟩⟩
      intro x
      show s.owned.occurs x = s.owned.occurs x - (pairIds []).occurs x
      simp [pairIds, List.occurs]
  | success a0 a1 a2 af k v cached hh rest outRest hcache hhash hpre hset hrel hp hr ih =>
      intro hinit hdOwn hdNe hcount hout c es hdCell hdObj hnoD
      have houtRest : outRest = clearedPairsSlots rest := by
        simpa [clearedPairsSlots] using hout
      have hkne : k ≠ d := (hdNe (k, v) (by simp)).1
      have hvne : v ≠ d := (hdNe (k, v) (by simp)).2
      have hcountRest : ∀ x, (pairIds rest).occurs x ≤ a2.owned.occurs x :=
        pairIds_rest_occurs_le (s := a0) (t := a2) (k := k) (v := v)
          (rest := rest) hp.occ_eq hcount
      have hdNeRest : ∀ p ∈ rest, p.1 ≠ d ∧ p.2 ≠ d :=
        fun p hpMem => hdNe p (List.mem_cons_of_mem _ hpMem)
      have hdOwn2 : d ∈ a2.owned := hp.d_kept hdOwn
      obtain ⟨rK, outK, hset'⟩ := hset
      obtain ⟨c1, es1, hl1, ho1, hno1⟩ :=
        dictSetItemKnownHash_dict_cell_preserved (E := E) (s := a0) (t := a1)
          (d := d) (k := k) (v := v) (hh := hh) hset' hkne hvne hdCell hdObj hnoD
      have hl2 : a2.heap.lookup d = a1.heap.lookup d := by
        rw [hrel.k_then_v]
        show ((a1.releaseOne k).releaseOne v).heap.lookup d = a1.heap.lookup d
        unfold Invocation.releaseOne
        rw [Heap.lookup_dropEdge_of_ne (h := a1.heap.dropEdge k) (o := v) (x := d)
          (Ne.symm hvne)]
        rw [Heap.lookup_dropEdge_of_ne (h := a1.heap) (o := k) (x := d)
          (Ne.symm hkne)]
      obtain ⟨hMf, hdf, hdelt, hcelf⟩ :=
        ih hp.multiSafe hdOwn2 hdNeRest hcountRest houtRest c1 es1
          (by rw [hl2]; exact hl1) ho1 hno1
      refine ⟨hMf, hdf, ?_, hcelf⟩
      intro x
      have hcons := occurs_pairIds_cons k v rest x
      have hle2 : (pairIds rest).occurs x ≤ a2.owned.occurs x := hcountRest x
      have hleH : (if x = k then (1 : Nat) else 0) +
          (if x = v then 1 else 0) + (pairIds rest).occurs x ≤
          a0.owned.occurs x := by
        have hc := hcount x
        rw [hcons] at hc
        exact hc
      rw [hdelt x, hp.occ_eq x, hcons]
      omega
  | hashFail a0 a1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro hinit hdOwn hdNe hcount hout c es hdCell hdObj hnoD
      simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
        List.nil_append] at hout
      injection hout with hfirst _
      cases hfirst
  | setFail a0 a1 k v rest hh rK outK e hpostSet hp =>
      intro hinit hdOwn hdNe hcount hout c es hdCell hdObj hnoD
      simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
        List.nil_append] at hout
      injection hout with hfirst _
      cases hfirst

private theorem dictLoopTrace_failure {E : Env} {S : Singletons} {d : ObjId}
    {s0 sf : Invocation} {pairs : List (ObjId × ObjId)} {out : List (Option ObjId)}
    (h : DictLoopTrace E S d s0 pairs sf out)
    (hinit : Invocation.MultiSafe S s0) (hdOwn : d ∈ s0.owned)
    (hoccD : s0.owned.occurs d = 1)
    (hdNe : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s0.owned.occurs x)
    (pref rest : List (ObjId × ObjId)) (k v : ObjId)
    (hdecomp : pairs = pref ++ (k, v) :: rest)
    (hout : out = clearedPairsSlots pref ++ [some k, some v] ++ livePairSlots rest) :
    Invocation.MultiSafe S sf ∧ d ∉ sf.owned ∧
      (∀ x, x ≠ d → sf.owned.occurs x =
        s0.owned.occurs x - (pairIds pref).occurs x) ∧
      k ∈ sf.owned ∧ v ∈ sf.owned ∧
      (∀ p ∈ rest, p.1 ∈ sf.owned ∧ p.2 ∈ sf.owned) := by
  revert hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
  induction h with
  | nil s =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      simp at hdecomp
  | success a0 a1 a2 af k0 v0 cached hh rest0 outRest hcache hhash hpre hset hrel hp hr ih =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      cases pref with
      | nil =>
          rw [List.nil_append] at hdecomp
          have h' : none :: none :: outRest = some k :: some v :: livePairSlots rest := by
            apply Eq.trans hout
            simp [clearedPairsSlots]
          simp at h'
      | cons p0 prefTail =>
          cases p0 with
          | mk kp vp =>
              simp only [List.cons_append] at hdecomp
              injection hdecomp with hpEq hrest
              injection hpEq with hkEq hvEq
              subst kp
              subst vp
              have houtRest : outRest = clearedPairsSlots prefTail ++
                  [some k, some v] ++ livePairSlots rest := by
                simpa [clearedPairsSlots, List.append_assoc] using hout
              have hcountRest : ∀ x, (pairIds rest0).occurs x ≤ a2.owned.occurs x :=
                pairIds_rest_occurs_le (s := a0) (t := a2) (k := k0) (v := v0)
                  (rest := rest0) hp.occ_eq hcount
              have hdNeRest : ∀ p ∈ rest0, p.1 ≠ d ∧ p.2 ≠ d :=
                fun p hpMem => hdNe p (List.mem_cons_of_mem _ hpMem)
              have hdOwn2 : d ∈ a2.owned := hp.d_kept hdOwn
              have hk0d : k0 ≠ d := (hdNe (k0, v0) (by simp)).1
              have hv0d : v0 ≠ d := (hdNe (k0, v0) (by simp)).2
              have hoccD2 : a2.owned.occurs d = 1 := by
                rw [hp.occ_eq d]
                have hdk0 : ¬ d = k0 := fun h => hk0d h.symm
                have hdv0 : ¬ d = v0 := fun h => hv0d h.symm
                rw [if_neg hdk0, if_neg hdv0]
                simpa [hoccD]
              obtain ⟨hMf, hdNot, hdelt, hkIn, hvIn, hrestIn⟩ :=
                ih hp.multiSafe hdOwn2 hoccD2 hdNeRest hcountRest
                  prefTail rest k v hrest houtRest
              refine ⟨hMf, hdNot, ?_, hkIn, hvIn, hrestIn⟩
              intro x hxd
              have hcons := occurs_pairIds_cons k0 v0 prefTail x
              have hprefLeRest : (pairIds prefTail).occurs x ≤
                  (pairIds rest0).occurs x := by
                rw [hrest, pairIds_append, list_occurs_append]
                omega
              have hleC : (pairIds prefTail).occurs x ≤ a2.owned.occurs x :=
                Nat.le_trans hprefLeRest (hcountRest x)
              have hleH : (if x = k0 then (1 : Nat) else 0) +
                  (if x = v0 then 1 else 0) +
                  (pairIds prefTail).occurs x ≤ a0.owned.occurs x := by
                have hc := hcount x
                rw [occurs_pairIds_cons] at hc
                omega
              rw [hdelt x hxd, hp.occ_eq x, hcons]
              omega
  | hashFail a0 a1 k0 v0 rest0 cached rH outH e hcache hmiss hpostHash hp =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      cases pref with
      | cons p0 prefTail =>
          simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
            List.nil_append] at hout
          injection hout with hbad _
          cases hbad
      | nil =>
          simp only [List.nil_append] at hdecomp
          injection hdecomp with hpEq hrest
          injection hpEq with hkEq hvEq
          subst k
          subst v
          subst rest
          have hk0ne : k0 ≠ d := (hdNe (k0, v0) (by simp)).1
          have hv0ne : v0 ≠ d := (hdNe (k0, v0) (by simp)).2
          have hdNot : d ∉ (a1.releaseOne d).owned := by
            intro hmem
            have hpos := List.occurs_pos_of_mem hmem
            have hdocc := hp.d_occ
            omega
          have hdelta : ∀ x, x ≠ d → (a1.releaseOne d).owned.occurs x =
              a0.owned.occurs x - (pairIds ([] : List (ObjId × ObjId))).occurs x := by
            intro x hxd
            rw [hp.other_occ x hxd]
            simp [pairIds, List.occurs]
          have hmemFinal : ∀ x ∈ pairIds ((k0, v0) :: rest0), x ≠ d →
              x ∈ (a1.releaseOne d).owned := by
            intro x hx hxne
            have hxMemS0 : x ∈ a0.owned := by
              apply list_mem_of_occurs_pos
              have hpos := List.occurs_pos_of_mem hx
              have hle := hcount x
              omega
            apply list_mem_of_occurs_pos
            rw [hp.other_occ x hxne]
            exact List.occurs_pos_of_mem hxMemS0
          have hkIn : k0 ∈ (a1.releaseOne d).owned :=
            hmemFinal k0 (mem_pairIds_fst (p := (k0, v0)) (by simp)) hk0ne
          have hvIn : v0 ∈ (a1.releaseOne d).owned :=
            hmemFinal v0 (mem_pairIds_snd (p := (k0, v0)) (by simp)) hv0ne
          refine ⟨hp.multiSafe, hdNot, hdelta, hkIn, hvIn, ?_⟩
          intro p hpMem
          have hpNe := hdNe p (List.mem_cons_of_mem _ hpMem)
          have hmem1 : p.1 ∈ pairIds ((k0, v0) :: rest0) :=
            List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (mem_pairIds_fst (p := p) hpMem))
          have hmem2 : p.2 ∈ pairIds ((k0, v0) :: rest0) :=
            List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (mem_pairIds_snd (p := p) hpMem))
          exact ⟨hmemFinal p.1 hmem1 hpNe.1, hmemFinal p.2 hmem2 hpNe.2⟩
  | setFail a0 a1 k0 v0 rest0 hh rK outK e hpostSet hp =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      cases pref with
      | cons p0 prefTail =>
          simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
            List.nil_append] at hout
          injection hout with hbad _
          cases hbad
      | nil =>
          simp only [List.nil_append] at hdecomp
          injection hdecomp with hpEq hrest
          injection hpEq with hkEq hvEq
          subst k
          subst v
          subst rest
          have hk0ne : k0 ≠ d := (hdNe (k0, v0) (by simp)).1
          have hv0ne : v0 ≠ d := (hdNe (k0, v0) (by simp)).2
          have hdNot : d ∉ (a1.releaseOne d).owned := by
            intro hmem
            have hpos := List.occurs_pos_of_mem hmem
            have hdocc := hp.d_occ
            omega
          have hdelta : ∀ x, x ≠ d → (a1.releaseOne d).owned.occurs x =
              a0.owned.occurs x - (pairIds ([] : List (ObjId × ObjId))).occurs x := by
            intro x hxd
            rw [hp.other_occ x hxd]
            simp [pairIds, List.occurs]
          have hmemFinal : ∀ x ∈ pairIds ((k0, v0) :: rest0), x ≠ d →
              x ∈ (a1.releaseOne d).owned := by
            intro x hx hxne
            have hxMemS0 : x ∈ a0.owned := by
              apply list_mem_of_occurs_pos
              have hpos := List.occurs_pos_of_mem hx
              have hle := hcount x
              omega
            apply list_mem_of_occurs_pos
            rw [hp.other_occ x hxne]
            exact List.occurs_pos_of_mem hxMemS0
          have hkIn : k0 ∈ (a1.releaseOne d).owned :=
            hmemFinal k0 (mem_pairIds_fst (p := (k0, v0)) (by simp)) hk0ne
          have hvIn : v0 ∈ (a1.releaseOne d).owned :=
            hmemFinal v0 (mem_pairIds_snd (p := (k0, v0)) (by simp)) hv0ne
          refine ⟨hp.multiSafe, hdNot, hdelta, hkIn, hvIn, ?_⟩
          intro p hpMem
          have hpNe := hdNe p (List.mem_cons_of_mem _ hpMem)
          have hmem1 : p.1 ∈ pairIds ((k0, v0) :: rest0) :=
            List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (mem_pairIds_fst (p := p) hpMem))
          have hmem2 : p.2 ∈ pairIds ((k0, v0) :: rest0) :=
            List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (mem_pairIds_snd (p := p) hpMem))
          exact ⟨hmemFinal p.1 hmem1 hpNe.1, hmemFinal p.2 hmem2 hpNe.2⟩

/-- Full `newDictFromRefs` contract: multiplicity safety is preserved; creation
failure preserves ownership and slots; success returns a fresh owned dict with
some `.dict` contents, clears every processed pair slot, leaves the tail
untouched, and consumes exactly the processed pair occurrences; post-creation
failure releases the dict, clears the prior prefix, leaves the current and
remaining pair slots owned, and leaves the tail untouched. -/
theorem newDictFromRefs_contract {S : Singletons} {E : Env}
    {s t : Invocation} {slots outSlots : List (Option ObjId)}
    {r : ApiResult}
    (hs : Invocation.MultiSafe S s)
    (hcount : ∀ x, (dictSlotIds slots).occurs x ≤ s.owned.occurs x)
    (hden : newDictFromRefsDenotes S E s slots r t outSlots) :
    Invocation.MultiSafe S t ∧
      (((∃ out e, slots.length / 2 = 0 ∧
          (dictNew E).postErr s [] r out e t ∧
          t.owned = s.owned ∧ outSlots = slots) ∨
        (∃ out e, slots.length / 2 ≠ 0 ∧
          (dictNewPresized E).postErr s
            [.num (Int.ofNat (slots.length / 2))] r out e t ∧
          t.owned = s.owned ∧ outSlots = slots)) ∨
       (∃ sp : DictSlotSplit slots, ∃ d c es,
          r = .newRef d ∧ t.heap.lookup d = some c ∧ c.obj = .dict es ∧
          t.owned.occurs d = s.owned.occurs d + 1 ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            s.owned.occurs x - (pairIds sp.pairs).occurs x) ∧
          outSlots = clearedSlots sp.pairs sp.tail) ∨
       (∃ sp : DictSlotSplit slots, ∃ pref rest k v d,
          sp.pairs = pref ++ (k, v) :: rest ∧
          d ∉ s.owned ∧ d ∉ t.owned ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            s.owned.occurs x - (pairIds pref).occurs x) ∧
          k ∈ t.owned ∧ v ∈ t.owned ∧
          (∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned) ∧
          outSlots = clearedPairsSlots pref ++ [some k, some v] ++
            livePairSlots rest ++ sp.tail ∧
          r = .null)) := by
  rcases hden with
    ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d, t0, t', out0, hcre, hpairs, htrace, hr, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k, v, d, t0, t', hsplit, hcre, hpairs, htrace, hr, ht,
      houtSlots⟩
  · obtain ⟨hMt, htowned⟩ := dictNew_postErr_multiSafe hs hpostErr
    exact ⟨hMt, Or.inl (Or.inl ⟨out, e, hzero, hpostErr, htowned, houtSlots⟩)⟩
  · obtain ⟨hMt, htowned⟩ := dictNewPresized_postErr_multiSafe
      (m := Int.ofNat (slots.length / 2)) hs hpostErr
    exact ⟨hMt, Or.inl (Or.inr ⟨out, e, hnz, hpostErr, htowned, houtSlots⟩)⟩
  · obtain ⟨hMt0, ht0own, hdocc0, hcell0, hpairsNeD, hpairsNotD, hcountT0⟩ :=
      newDictInputFacts (S := S) (E := E) hs hcount hcre
    have hdfresh : d ∉ s.owned := by
      rcases hcre with ⟨-, -, hf, -⟩
      exact hf
    obtain ⟨c0, es0, hlook0, hobj0, hnoD0⟩ := hcell0
    have hdOwn0 : d ∈ t0.owned := by rw [ht0own]; simp
    have ht0occ_of_ne : ∀ x, x ≠ d → t0.owned.occurs x = s.owned.occurs x := by
      intro x hxd
      rw [ht0own, List.occurs_cons]
      have hdx : ¬ d = x := fun h => hxd h.symm
      rw [if_neg hdx, Nat.zero_add]
    obtain ⟨hMtf, hdfIn, hdelta, c', es', hlook', hobj', hnoD'⟩ :=
      dictLoopTrace_success (E := E) (S := S) (d := d)
        htrace hMt0 hdOwn0 hpairsNeD hcountT0 rfl c0 es0 hlook0 hobj0 hnoD0
    refine ⟨?_, Or.inr (Or.inl ?_)⟩
    · rw [ht]; exact hMtf
    · refine ⟨sp, d, c', es', hr, ?_, hobj', ?_, ?_, houtSlots⟩
      · rw [ht]; exact hlook'
      · rw [ht]
        have hpNotDocc : (pairIds sp.pairs).occurs d = 0 :=
          List.occurs_eq_zero_of_not_mem hpairsNotD
        have hs0d : s.owned.occurs d = 0 :=
          List.occurs_eq_zero_of_not_mem hdfresh
        calc t'.owned.occurs d =
              t0.owned.occurs d - (pairIds sp.pairs).occurs d := hdelta d
          _ = 1 := by rw [hdocc0, hpNotDocc, Nat.sub_zero]
          _ = s.owned.occurs d + 1 := by rw [hs0d, Nat.zero_add]
      · intro x hxd
        rw [ht, hdelta x, ht0occ_of_ne x hxd]
  · obtain ⟨hMt0, ht0own, hdocc0, hcell0, hpairsNeD, hpairsNotD, hcountT0⟩ :=
      newDictInputFacts (S := S) (E := E) hs hcount hcre
    have hdfresh : d ∉ s.owned := by
      rcases hcre with ⟨-, -, hf, -⟩
      exact hf
    have hdOwn0 : d ∈ t0.owned := by rw [ht0own]; simp
    have ht0occ_of_ne : ∀ x, x ≠ d → t0.owned.occurs x = s.owned.occurs x := by
      intro x hxd
      rw [ht0own, List.occurs_cons]
      have hdx : ¬ d = x := fun h => hxd h.symm
      rw [if_neg hdx, Nat.zero_add]
    obtain ⟨hMtf, hdNotF, hdeltaF, hkIn, hvIn, hrestIn⟩ :=
      dictLoopTrace_failure (E := E) (S := S) (d := d)
        htrace hMt0 hdOwn0 hdocc0 hpairsNeD hcountT0 pref rest k v hsplit rfl
    refine ⟨?_, Or.inr (Or.inr ?_)⟩
    · rw [ht]; exact hMtf
    · refine ⟨sp, pref, rest, k, v, d, hsplit, hdfresh, ?_, ?_, ?_, ?_, ?_,
        houtSlots, hr⟩
      · rw [ht]; exact hdNotF
      · intro x hxd
        rw [ht, hdeltaF x hxd, ht0occ_of_ne x hxd]
      · rw [ht]; exact hkIn
      · rw [ht]; exact hvIn
      · intro p hpMem
        rw [ht]; exact hrestIn p hpMem

/-- The source-level carrier of the `newDictFromRefs` contract: a
multiplicity-safe invocation, owned occurrences covering the slot ids, and the
source denotation.  It packages the full contract wrapper used for the
`newDictFromRefs` branch results; the individual pair/loop lemmas remain in
`DictRefs` and `DictMultiplicity`. -/
structure DictSourceCarrier (S : Singletons) (E : Env) (s t : Invocation)
    (slots outSlots : List (Option ObjId)) (r : ApiResult) : Prop where
  multiSafe : Invocation.MultiSafe S s
  slotCount : ∀ x, (dictSlotIds slots).occurs x ≤ s.owned.occurs x
  denotes : newDictFromRefsDenotes S E s slots r t outSlots

/-- The full `newDictFromRefs` contract from a `DictSourceCarrier`. -/
theorem dictSourceCarrier_contract {S : Singletons} {E : Env}
    {s t : Invocation} {slots outSlots : List (Option ObjId)} {r : ApiResult}
    (h : DictSourceCarrier S E s t slots outSlots r) :
    Invocation.MultiSafe S t ∧
      (((∃ out e, slots.length / 2 = 0 ∧
          (dictNew E).postErr s [] r out e t ∧
          t.owned = s.owned ∧ outSlots = slots) ∨
        (∃ out e, slots.length / 2 ≠ 0 ∧
          (dictNewPresized E).postErr s
            [.num (Int.ofNat (slots.length / 2))] r out e t ∧
          t.owned = s.owned ∧ outSlots = slots)) ∨
       (∃ sp : DictSlotSplit slots, ∃ d c es,
          r = .newRef d ∧ t.heap.lookup d = some c ∧ c.obj = .dict es ∧
          t.owned.occurs d = s.owned.occurs d + 1 ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            s.owned.occurs x - (pairIds sp.pairs).occurs x) ∧
          outSlots = clearedSlots sp.pairs sp.tail) ∨
       (∃ sp : DictSlotSplit slots, ∃ pref rest k v d,
          sp.pairs = pref ++ (k, v) :: rest ∧
          d ∉ s.owned ∧ d ∉ t.owned ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            s.owned.occurs x - (pairIds pref).occurs x) ∧
          k ∈ t.owned ∧ v ∈ t.owned ∧
          (∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned) ∧
          outSlots = clearedPairsSlots pref ++ [some k, some v] ++
            livePairSlots rest ++ sp.tail ∧
          r = .null)) :=
  newDictFromRefs_contract h.multiSafe h.slotCount h.denotes

/-- The carrier preserves multiplicity safety at the post-state. -/
theorem DictSourceCarrier.post_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {slots outSlots : List (Option ObjId)} {r : ApiResult}
    (h : DictSourceCarrier S E s t slots outSlots r) :
    Invocation.MultiSafe S t :=
  (dictSourceCarrier_contract h).1

/-! ## Non-vacuity witnesses -/

@[reducible] def dictEnv : Env :=
  { layout := CpythonLayout.pinned
    unicodeProbe := pinnedUnicodeProbe
    unicodeOk := witness_pinnedUnicodeProbe
    longProbe := pinnedLongProbe
    longOk := witness_pinnedLongProbe
    bytesResizeReady := true
    privateLinked := true }

@[reducible] def dictStrCell : HeapObject :=
  { obj := .str { kind := .ascii, codePoints := [0x61] },
    refcnt := 1, immortal := false }

private theorem dictStrCell_lookup :
    sampleInvocation.heap.lookup 4 = some dictStrCell := by
  simp [sampleInvocation, sampleHeap, dictStrCell, Heap.lookup]

private theorem sampleInvocation_multiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem sampleInvocation_live4 :
    sampleInvocation.heap.live 4 = true := by
  simp [sampleInvocation, sampleHeap, Heap.live, Heap.lookup]

/-! ### I2 / D1 witnesses -/

theorem witness_pyAsciiHashCacheLayout_hit :
    PyAsciiHashCacheLayout dictEnv.layout.unicode sampleInvocation 4 97 := by
  refine ⟨by decide, dictStrCell, dictStrCell_lookup,
    { kind := .ascii, codePoints := [0x61] }, rfl, Or.inr ?_⟩
  decide

theorem witness_pyAsciiHashCacheLayout_miss :
    PyAsciiHashCacheLayout dictEnv.layout.unicode sampleInvocation 4 (-1) := by
  refine ⟨by decide, dictStrCell, dictStrCell_lookup,
    { kind := .ascii, codePoints := [0x61] }, rfl, Or.inl rfl⟩

theorem witness_objectHashCached_hit :
    Invocation.MultiSafe sampleSingletons sampleInvocation ∧
      objectHashCachedDenotes dictEnv 97 sampleInvocation 4 (.int 97)
        sampleInvocation := by
  have hcache := witness_pyAsciiHashCacheLayout_hit
  have hden : objectHashCachedDenotes dictEnv 97 sampleInvocation 4 (.int 97)
      sampleInvocation := Or.inl ⟨by decide, rfl, rfl⟩
  have h := objectHashCached_contract (S := sampleSingletons) (E := dictEnv)
    (s := sampleInvocation) (t := sampleInvocation) (k := 4) (cached := 97)
    (r := .int 97) sampleInvocation_multiSafe sampleInvocation_live4 hcache hden
  exact ⟨h.1, hden⟩

private theorem objectHash_ok_4 :
    (objectHash dictEnv).postOk sampleInvocation [.obj (some 4)] (.int 97)
      [] sampleInvocation := by
  unfold objectHash
  dsimp only
  exact ⟨by decide, rfl⟩

theorem witness_objectHashCached_miss_success :
    Invocation.MultiSafe sampleSingletons sampleInvocation ∧
      objectHashCachedDenotes dictEnv (-1) sampleInvocation 4 (.int 97)
        sampleInvocation := by
  have hcache := witness_pyAsciiHashCacheLayout_miss
  have hden : objectHashCachedDenotes dictEnv (-1) sampleInvocation 4 (.int 97)
      sampleInvocation :=
    Or.inr ⟨rfl, Or.inl ⟨[], objectHash_ok_4⟩⟩
  have h := objectHashCached_contract (S := sampleSingletons) (E := dictEnv)
    (s := sampleInvocation) (t := sampleInvocation) (k := 4) (cached := -1)
    (r := .int 97) sampleInvocation_multiSafe sampleInvocation_live4 hcache hden
  exact ⟨h.1, hden⟩

private theorem objectHash_err_4 :
    (objectHash dictEnv).postErr sampleInvocation [.obj (some 4)] (.int (-1))
      [] ⟨.type, "unhashable", none, none⟩
      (sampleInvocation.raise ⟨.type, "unhashable", none, none⟩) := by
  unfold objectHash
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem witness_objectHashCached_miss_error :
    Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.type, "unhashable", none, none⟩) ∧
      objectHashCachedDenotes dictEnv (-1) sampleInvocation 4 (.int (-1))
        (sampleInvocation.raise ⟨.type, "unhashable", none, none⟩) := by
  have hcache := witness_pyAsciiHashCacheLayout_miss
  have hden : objectHashCachedDenotes dictEnv (-1) sampleInvocation 4
      (.int (-1)) (sampleInvocation.raise ⟨.type, "unhashable", none, none⟩) :=
    Or.inr ⟨rfl, Or.inr ⟨[], ⟨.type, "unhashable", none, none⟩,
      objectHash_err_4⟩⟩
  have h := objectHashCached_contract (S := sampleSingletons) (E := dictEnv)
    (s := sampleInvocation)
    (t := sampleInvocation.raise ⟨.type, "unhashable", none, none⟩)
    (k := 4) (cached := -1) (r := .int (-1))
    sampleInvocation_multiSafe sampleInvocation_live4 hcache hden
  exact ⟨h.1, hden⟩

/-! ### D2 witness -/

@[reducible] def dictFailBase : Invocation :=
  ((sampleInvocation.acquire 4).acquire 5).acquire 6

@[reducible] def dictUnhashable : PyErr := ⟨.type, "unhashable", none, none⟩

private theorem dictFailBase_multiSafe :
    Invocation.MultiSafe sampleSingletons dictFailBase := by
  have h0 := sampleInvocation_multiSafe
  have h1 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := sampleInvocation) (o := 4) h0 sampleInvocation_live4
  have hlive5 : (sampleInvocation.acquire 4).heap.live 5 = true := by
    simp [Invocation.acquire, Heap.incRef, Heap.live, Heap.lookup, sampleInvocation,
      sampleHeap, Heap.modify]
  have h2 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := sampleInvocation.acquire 4) (o := 5) h1 hlive5
  have hlive6 : ((sampleInvocation.acquire 4).acquire 5).heap.live 6 = true := by
    simp [Invocation.acquire, Heap.incRef, Heap.live, Heap.lookup, sampleInvocation,
      sampleHeap, Heap.modify]
  exact Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := (sampleInvocation.acquire 4).acquire 5) (o := 6) h2 hlive6

private theorem objectHash_err_at_failBase :
    (objectHash dictEnv).postErr dictFailBase [.obj (some 4)] (.int (-1))
      [] dictUnhashable (dictFailBase.raise dictUnhashable) := by
  unfold objectHash
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem witness_dictSource_hash_failure :
    let t := dictFailBase.raise dictUnhashable
    Invocation.MultiSafe sampleSingletons (t.releaseOne 3) ∧
      (t.releaseOne 3).owned.occurs 3 = dictFailBase.owned.occurs 3 - 1 ∧
      4 ∈ (t.releaseOne 3).owned ∧ 5 ∈ (t.releaseOne 3).owned := by
  let t := dictFailBase.raise dictUnhashable
  have h := dictSource_hash_failure_multiSafe (S := sampleSingletons)
    (E := dictEnv) (s := dictFailBase) (t := t) (d := 3) (k := 4) (val := 5)
    (r := .int (-1)) (out := []) (e := dictUnhashable)
    dictFailBase_multiSafe (by decide) (by decide) (by decide) (by decide)
    (by decide) (by unfold objectHash; dsimp only; exact ⟨rfl, rfl, rfl, rfl⟩)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### D3 slot and creation witnesses -/

theorem witness_dictSlotSplit_empty :
    ∃ sp : DictSlotSplit [], sp.pairs = [] ∧ sp.tail = [] := by
  refine ⟨⟨[], [], ?_, by decide⟩, rfl, rfl⟩
  simp [livePairSlots]

theorem witness_dictSlotSplit_one_pair :
    ∃ sp : DictSlotSplit [some 4, some 5],
      sp.pairs = [(4, 5)] ∧ sp.tail = [] := by
  refine ⟨⟨[(4, 5)], [], ?_, by decide⟩, rfl, rfl⟩
  simp [livePairSlots]

theorem witness_dictSlotSplit_odd_tail :
    ∃ sp : DictSlotSplit [some 4],
      sp.pairs = [] ∧ sp.tail = [some 4] := by
  refine ⟨⟨[], [some 4], ?_, by decide⟩, rfl, rfl⟩
  simp [livePairSlots]

theorem witness_clearedSlots_odd_tail :
    clearedSlots [(4, 5)] [some 6] = [none, none, some 6] := by
  decide

private theorem dictNew_postOk_empty :
    (dictNew dictEnv).postOk sampleInvocation [] (.newRef 9) []
      (sampleInvocation.alloc 9 (.dict [])) := by
  unfold dictNew
  dsimp only
  refine ⟨⟨9, rfl, ?_, ?_, ?_, rfl⟩, rfl⟩
  · decide
  · decide
  · decide

private theorem dictNew_creationPost_empty :
    NewDictCreationPost dictEnv sampleInvocation [] 9
      (sampleInvocation.alloc 9 (.dict [])) := by
  refine ⟨Or.inl ⟨rfl, [], dictNew_postOk_empty⟩, rfl, ?_, ?_⟩
  · decide
  · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
    simp [sampleInvocation, Invocation.alloc, Heap.lookup]

theorem witness_newDictFromRefs_empty_pairs :
    newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation []
        (.newRef 9) (sampleInvocation.alloc 9 (.dict [])) [] ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.dict [])) := by
  let t0 := sampleInvocation.alloc 9 (.dict [])
  have hden : newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation []
      (.newRef 9) t0 [] := by
    refine Or.inr (Or.inr (Or.inl ?_))
    refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, 9, t0, t0, [],
      dictNew_creationPost_empty, ?_, ?_, rfl, rfl, ?_⟩
    · intro p hp
      cases hp
    · exact DictLoopTrace.nil t0
    · simp [clearedSlots, clearedPairsSlots]
  have hc := newDictFromRefs_contract (S := sampleSingletons) (E := dictEnv)
    (s := sampleInvocation) (t := t0) (slots := []) (outSlots := [])
    (r := .newRef 9) (by decide) ?_ hden
  · exact ⟨hden, hc.1⟩
  · intro x
    simp [dictSlotIds, List.occurs]

/-- A concrete carrier: the empty-pair `newDictFromRefs` source run allocates
its fresh dict and clears no slots. -/
theorem witness_dictSourceCarrier_empty :
    DictSourceCarrier sampleSingletons dictEnv sampleInvocation
      (sampleInvocation.alloc 9 (.dict [])) [] [] (.newRef 9) := by
  obtain ⟨hden, -⟩ := witness_newDictFromRefs_empty_pairs
  refine ⟨sampleInvocation_multiSafe, ?_, hden⟩
  intro x
  simp [dictSlotIds, List.occurs]

private theorem dictNew_postErr_empty :
    (dictNew dictEnv).postErr sampleInvocation [] .null []
      ⟨.memory, "PyDict_New", none, none⟩
      (sampleInvocation.raise ⟨.memory, "PyDict_New", none, none⟩) := by
  unfold dictNew
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem witness_newDictFromRefs_creation_failure :
    newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation [] .null
        (sampleInvocation.raise ⟨.memory, "PyDict_New", none, none⟩) [] ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.memory, "PyDict_New", none, none⟩) := by
  let t := sampleInvocation.raise ⟨.memory, "PyDict_New", none, none⟩
  have hden : newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation []
      .null t [] :=
    Or.inl ⟨[], ⟨.memory, "PyDict_New", none, none⟩, rfl,
      dictNew_postErr_empty, rfl⟩
  have hc := newDictFromRefs_contract (S := sampleSingletons) (E := dictEnv)
    (s := sampleInvocation) (t := t) (slots := []) (outSlots := [])
    (r := .null) (by decide) ?_ hden
  · exact ⟨hden, hc.1⟩
  · intro x
    simp [dictSlotIds, List.occurs]

/-! ### D3 one-pair success and duplicate-replace witnesses -/

private theorem releaseInlinePair_of_ne {s : Invocation} {k v : ObjId}
    (hkm : k ∈ s.owned) (hvm : v ∈ s.owned) (hne : k ≠ v)
    (hke : k ∉ s.errRefs) (hve : v ∉ s.errRefs) :
    ReleaseInlinePair s ((s.releaseOne k).releaseOne v) k v := by
  have hv' : v ∈ s.owned.removeFirstOwned k :=
    list_mem_removeFirst_owned_of_ne hvm (Ne.symm hne)
  refine
    { k_mem := hkm
      v_mem := hvm
      k_err := hke
      v_err := hve
      k_then_v := rfl
      frame := ?_ }
  intro x
  show ((s.owned.removeFirstOwned k).removeFirstOwned v).occurs x =
    s.owned.occurs x - (if x = k then 1 else 0) - (if x = v then 1 else 0)
  by_cases hxk : x = k
  · subst x
    rw [List.occurs_removeFirstOwned_of_ne (l := s.owned.removeFirstOwned k)
      (o := v) (x := k) hne]
    rw [List.occurs_removeFirstOwned (l := s.owned) (o := k) hkm]
    simp [hne]
  · by_cases hxv : x = v
    · subst x
      rw [List.occurs_removeFirstOwned (l := s.owned.removeFirstOwned k)
        (o := v) hv']
      rw [List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := k)
        (x := v) (Ne.symm hne)]
      simp [Ne.symm hne]
    · rw [List.occurs_removeFirstOwned_of_ne (l := s.owned.removeFirstOwned k)
        (o := v) (x := x) hxv]
      rw [List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := k)
        (x := x) hxk]
      simp [hxk, hxv]

@[reducible] def dictTraceInputHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] },
          refcnt := 1, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] },
          refcnt := 1, immortal := false }) ]

@[reducible] def dictTraceInput : Invocation :=
  { heap := dictTraceInputHeap, owned := [4, 5], borrowed := [], err := none }

@[reducible] def dictTraceT0 : Invocation :=
  dictTraceInput.alloc 3 (.dict [])

@[reducible] def dictTraceStep1 : Invocation :=
  dictTraceT0.dictUpsert 3 4 5

@[reducible] def dictTraceStep2 : Invocation :=
  (dictTraceStep1.releaseOne 4).releaseOne 5

@[reducible] def dictTraceCell4 : HeapObject :=
  { obj := .str { kind := .ascii, codePoints := [0x61] },
    refcnt := 1, immortal := false }

private theorem dictTraceInput_lookup4 :
    dictTraceInput.heap.lookup 4 = some dictTraceCell4 := by
  simp [dictTraceInput, dictTraceInputHeap, dictTraceCell4, Heap.lookup]

private theorem dictTraceT0_lookup3 :
    dictTraceT0.heap.lookup 3 =
      some { obj := .dict [], refcnt := 1, immortal := false } := by
  simp [dictTraceT0, dictTraceInput, dictTraceInputHeap, Invocation.alloc,
    Heap.lookup]

private theorem dictTraceT0_lookup4 :
    dictTraceT0.heap.lookup 4 = some dictTraceCell4 := by
  simp [dictTraceT0, dictTraceInput, dictTraceInputHeap, Invocation.alloc,
    dictTraceCell4, Heap.lookup]

private theorem dictTraceInput_multiSafe :
    Invocation.MultiSafe sampleSingletons dictTraceInput := by decide

private theorem dictNewPresized_postOk_one_pair :
    (dictNewPresized dictEnv).postOk dictTraceInput [.num 1] (.newRef 3) []
      dictTraceT0 := by
  unfold dictNewPresized
  dsimp only
  refine ⟨⟨3, rfl, ?_, ?_, ?_, rfl⟩, rfl⟩
  · decide
  · decide
  · decide

private theorem dictTraceInput_creationPost :
    NewDictCreationPost dictEnv dictTraceInput [(4, 5)] 3 dictTraceT0 := by
  refine ⟨Or.inr ⟨by decide, [], dictNewPresized_postOk_one_pair⟩, rfl, ?_, ?_⟩
  · decide
  · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
    exact dictTraceT0_lookup3

private theorem dictTraceT0_pre :
    (dictSetItemKnownHash dictEnv).pre dictTraceT0
      [.obj (some 3), .obj (some 4), .obj (some 5), .num 97] := by
  unfold dictSetItemKnownHash
  dsimp only
  refine ⟨[], ⟨{ obj := .dict [], refcnt := 1, immortal := false },
    dictTraceT0_lookup3, rfl⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [dictTraceT0_lookup4]
    decide

private theorem dictTraceT0_cache4 :
    PyAsciiHashCacheLayout dictEnv.layout.unicode dictTraceT0 4 97 := by
  refine ⟨by decide, dictTraceCell4, dictTraceT0_lookup4,
    { kind := .ascii, codePoints := [0x61] }, rfl, Or.inr ?_⟩
  decide

private theorem dictTraceT0_postSet :
    (dictSetItemKnownHash dictEnv).postOk dictTraceT0
      [.obj (some 3), .obj (some 4), .obj (some 5), .num 97]
      (.int 0) [] dictTraceStep1 := by
  unfold dictSetItemKnownHash
  dsimp only
  exact ⟨rfl, rfl⟩

private theorem dictTraceT0_pairSuccess :
    DictMultiPairSuccess sampleSingletons 3 4 5 dictTraceT0
      dictTraceStep2 := by
  have hpair :
      Invocation.MultiSafe sampleSingletons dictTraceStep2 ∧
        (dictTraceStep1.releaseOne 4) = dictTraceStep1.releaseOne 4 ∧
        dictTraceStep2 = (dictTraceStep1.releaseOne 4).releaseOne 5 ∧
        dictTraceStep2.owned.occurs 4 =
          dictTraceStep1.owned.occurs 4 - 1 ∧
        dictTraceStep2.owned.occurs 5 =
          dictTraceStep1.owned.occurs 5 - 1 :=
    ⟨by decide, rfl, rfl, by decide, by decide⟩
  exact dictPairSuccess_multiSafe
    (rK := .int 0) (rK' := .null) (rV := .null) (outK := []) (outV := [])
    hpair dictTraceT0_postSet (by decide) (by decide) (by decide)

private theorem dictTrace_one_pair_trace :
    DictLoopTrace dictEnv sampleSingletons 3 dictTraceT0 [(4, 5)]
      dictTraceStep2 [none, none] := by
  have hrel : ReleaseInlinePair dictTraceStep1 dictTraceStep2 4 5 :=
    releaseInlinePair_of_ne (s := dictTraceStep1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact DictLoopTrace.success dictTraceT0 dictTraceStep1 dictTraceStep2
    dictTraceStep2 4 5 97 97 [] [] dictTraceT0_cache4
    (Or.inl ⟨by decide, rfl⟩) dictTraceT0_pre
    ⟨.int 0, [], dictTraceT0_postSet⟩ hrel dictTraceT0_pairSuccess
    (DictLoopTrace.nil dictTraceStep2)

private theorem dictTrace_input_pairKeys :
    DictPairKeys dictTraceInput [(4, 5)] := by
  intro p hp
  rcases List.mem_cons.mp hp with hEq | hnil
  · subst p
    exact ⟨dictTraceCell4, dictTraceInput_lookup4,
      ⟨{ kind := .ascii, codePoints := [0x61] }, rfl⟩⟩
  · cases hnil

theorem witness_newDictFromRefs_one_pair :
    newDictFromRefsDenotes sampleSingletons dictEnv dictTraceInput
        [some 4, some 5] (.newRef 3) dictTraceStep2 [none, none] ∧
      Invocation.MultiSafe sampleSingletons dictTraceStep2 := by
  have hden : newDictFromRefsDenotes sampleSingletons dictEnv dictTraceInput
      [some 4, some 5] (.newRef 3) dictTraceStep2 [none, none] := by
    refine Or.inr (Or.inr (Or.inl ?_))
    refine ⟨⟨[(4, 5)], [], by simp [livePairSlots], by decide⟩, 3,
      dictTraceT0, dictTraceStep2, [], dictTraceInput_creationPost,
      dictTrace_input_pairKeys, dictTrace_one_pair_trace, rfl, rfl, ?_⟩
    decide
  have hcount : ∀ x,
      (dictSlotIds [some 4, some 5]).occurs x ≤
        dictTraceInput.owned.occurs x := by
    intro x
    simp [dictSlotIds, dictTraceInput]
  have hc := newDictFromRefs_contract (S := sampleSingletons) (E := dictEnv)
    (s := dictTraceInput) (t := dictTraceStep2) (slots := [some 4, some 5])
    (outSlots := [none, none]) (r := .newRef 3)
    dictTraceInput_multiSafe hcount hden
  exact ⟨hden, hc.1⟩

@[reducible] def dictReplaceTraceHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .dict [(4, 6)], refcnt := 1, immortal := false }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] },
          refcnt := 2, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] },
          refcnt := 1, immortal := false }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x63] },
          refcnt := 1, immortal := false }) ]

@[reducible] def dictReplaceTraceBase : Invocation :=
  { heap := dictReplaceTraceHeap, owned := [3, 4, 5], borrowed := [],
    err := none }

@[reducible] def dictReplaceTraceStep1 : Invocation :=
  dictReplaceTraceBase.dictUpsert 3 4 5

@[reducible] def dictReplaceTraceStep2 : Invocation :=
  (dictReplaceTraceStep1.releaseOne 4).releaseOne 5

private theorem dictReplaceTraceBase_lookup3 :
    dictReplaceTraceBase.heap.lookup 3 =
      some { obj := .dict [(4, 6)], refcnt := 1, immortal := false } := by
  simp [dictReplaceTraceBase, dictReplaceTraceHeap, Heap.lookup]

private theorem dictReplaceTraceBase_lookup4 :
    dictReplaceTraceBase.heap.lookup 4 =
      some { obj := .str { kind := .ascii, codePoints := [0x61] },
             refcnt := 2, immortal := false } := by
  simp [dictReplaceTraceBase, dictReplaceTraceHeap, Heap.lookup]

private theorem dictReplaceTraceBase_cache4 :
    PyAsciiHashCacheLayout dictEnv.layout.unicode dictReplaceTraceBase 4 97 := by
  refine ⟨by decide, _, dictReplaceTraceBase_lookup4,
    { kind := .ascii, codePoints := [0x61] }, rfl, Or.inr ?_⟩
  decide

private theorem dictReplaceTraceBase_pre :
    (dictSetItemKnownHash dictEnv).pre dictReplaceTraceBase
      [.obj (some 3), .obj (some 4), .obj (some 5), .num 97] := by
  unfold dictSetItemKnownHash
  dsimp only
  refine ⟨[(4, 6)], ⟨{ obj := .dict [(4, 6)], refcnt := 1, immortal := false },
    dictReplaceTraceBase_lookup3, rfl⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [dictReplaceTraceBase_lookup4]
    decide

private theorem dictReplaceTraceBase_postSet :
    (dictSetItemKnownHash dictEnv).postOk dictReplaceTraceBase
      [.obj (some 3), .obj (some 4), .obj (some 5), .num 97]
      (.int 0) [] dictReplaceTraceStep1 := by
  unfold dictSetItemKnownHash
  dsimp only
  exact ⟨rfl, rfl⟩

private theorem dictReplaceTraceBase_pairSuccess :
    DictMultiPairSuccess sampleSingletons 3 4 5 dictReplaceTraceBase
      dictReplaceTraceStep2 := by
  have hpair :
      Invocation.MultiSafe sampleSingletons dictReplaceTraceStep2 ∧
        (dictReplaceTraceStep1.releaseOne 4) =
          dictReplaceTraceStep1.releaseOne 4 ∧
        dictReplaceTraceStep2 =
          (dictReplaceTraceStep1.releaseOne 4).releaseOne 5 ∧
        dictReplaceTraceStep2.owned.occurs 4 =
          dictReplaceTraceStep1.owned.occurs 4 - 1 ∧
        dictReplaceTraceStep2.owned.occurs 5 =
          dictReplaceTraceStep1.owned.occurs 5 - 1 :=
    ⟨by decide, rfl, rfl, by decide, by decide⟩
  exact dictPairSuccess_multiSafe
    (rK := .int 0) (rK' := .null) (rV := .null) (outK := []) (outV := [])
    hpair dictReplaceTraceBase_postSet (by decide) (by decide) (by decide)

theorem witness_dictLoopTrace_duplicate_replace :
    dictReplaceTraceBase.heap.findKeyEqualB [(4, 6)] 4 = some 4 ∧
      DictLoopTrace dictEnv sampleSingletons 3 dictReplaceTraceBase [(4, 5)]
        dictReplaceTraceStep2 [none, none] := by
  refine ⟨by decide, ?_⟩
  have hrel : ReleaseInlinePair dictReplaceTraceStep1 dictReplaceTraceStep2 4 5 :=
    releaseInlinePair_of_ne (s := dictReplaceTraceStep1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact DictLoopTrace.success dictReplaceTraceBase dictReplaceTraceStep1
    dictReplaceTraceStep2 dictReplaceTraceStep2 4 5 97 97 [] []
    dictReplaceTraceBase_cache4 (Or.inl ⟨by decide, rfl⟩)
    dictReplaceTraceBase_pre ⟨.int 0, [], dictReplaceTraceBase_postSet⟩
    hrel dictReplaceTraceBase_pairSuccess
    (DictLoopTrace.nil dictReplaceTraceStep2)

/-! ### D3 failing-pair trace witnesses (multi-pair shape) -/

@[reducible] def dictFailRaised : Invocation :=
  dictFailBase.raise dictUnhashable

private theorem pyAscii_miss_at_failBase :
    PyAsciiHashCacheLayout dictEnv.layout.unicode dictFailBase 4 (-1) := by
  have hl : dictFailBase.heap.lookup 4 = some
      { obj := .str { kind := .ascii, codePoints := [0x61] },
        refcnt := 2, immortal := false } := by
    simp [dictFailBase, sampleInvocation, sampleHeap, Invocation.acquire,
      Heap.incRef, Heap.modify, Heap.lookup]
  refine ⟨by decide, _, hl, { kind := .ascii, codePoints := [0x61] }, rfl,
    Or.inl rfl⟩

private theorem hash_failure_pair_at_failBase :
    DictMultiPairFailure sampleSingletons 3 4 5 dictFailBase
      (dictFailRaised.releaseOne 3) := by
  have h := dictSource_hash_failure_multiSafe (S := sampleSingletons)
    (E := dictEnv) (s := dictFailBase) (t := dictFailRaised) (d := 3)
    (k := 4) (val := 5) (r := .int (-1)) (out := []) (e := dictUnhashable)
    dictFailBase_multiSafe (by decide) (by decide) (by decide) (by decide)
    (by decide) (by unfold objectHash; dsimp only; exact ⟨rfl, rfl, rfl, rfl⟩)
  exact h.2.2.2.2

theorem witness_dictLoopTrace_hash_fail :
    DictLoopTrace dictEnv sampleSingletons 3 dictFailBase [(4, 5), (6, 7)]
      (dictFailRaised.releaseOne 3)
      (some 4 :: some 5 :: livePairSlots [(6, 7)]) := by
  exact DictLoopTrace.hashFail dictFailBase dictFailRaised 4 5 [(6, 7)] (-1)
    (.int (-1)) [] dictUnhashable pyAscii_miss_at_failBase rfl
    (by unfold objectHash; dsimp only; exact ⟨rfl, rfl, rfl, rfl⟩)
    hash_failure_pair_at_failBase

private theorem setHashErr_at_failBase :
    (dictSetItemKnownHash dictEnv).postErr dictFailBase
      [.obj (some 3), .obj (some 4), .obj (some 5), .num 97]
      (.int (-1)) [] dictUnhashable dictFailRaised := by
  unfold dictSetItemKnownHash
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem set_failure_pair_at_failBase :
    DictMultiPairFailure sampleSingletons 3 4 5 dictFailBase
      (dictFailRaised.releaseOne 3) :=
  dictPairFailure_multiSafe (S := sampleSingletons) (E := dictEnv)
    (s := dictFailBase) (t := dictFailRaised) (d := 3) (k := 4) (val := 5)
    (h := 97) (r := .int (-1)) (out := []) (e := dictUnhashable)
    dictFailBase_multiSafe setHashErr_at_failBase
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem witness_dictLoopTrace_set_fail :
    DictLoopTrace dictEnv sampleSingletons 3 dictFailBase [(4, 5), (6, 7)]
      (dictFailRaised.releaseOne 3)
      (some 4 :: some 5 :: livePairSlots [(6, 7)]) := by
  exact DictLoopTrace.setFail dictFailBase dictFailRaised 4 5 [(6, 7)] 97
    (.int (-1)) [] dictUnhashable setHashErr_at_failBase
    set_failure_pair_at_failBase

#print axioms Zjson.MemoryBridge.dictSlotIds
#print axioms Zjson.MemoryBridge.livePairSlots
#print axioms Zjson.MemoryBridge.clearedPairsSlots
#print axioms Zjson.MemoryBridge.DictSlotSplit
#print axioms Zjson.MemoryBridge.clearedSlots
#print axioms Zjson.MemoryBridge.ReleaseInlinePair
#print axioms Zjson.MemoryBridge.DictLoopTrace
#print axioms Zjson.MemoryBridge.NewDictCreationPost
#print axioms Zjson.MemoryBridge.DictPairKeys
#print axioms Zjson.MemoryBridge.PyAsciiHashCacheLayout
#print axioms Zjson.MemoryBridge.objectHashCachedDenotes
#print axioms Zjson.MemoryBridge.objectHashCached_contract
#print axioms Zjson.MemoryBridge.dictSource_hash_failure_multiSafe
#print axioms Zjson.MemoryBridge.newDictFromRefsDenotes
#print axioms Zjson.MemoryBridge.newDictFromRefs_contract
#print axioms Zjson.MemoryBridge.witness_pyAsciiHashCacheLayout_hit
#print axioms Zjson.MemoryBridge.witness_pyAsciiHashCacheLayout_miss
#print axioms Zjson.MemoryBridge.witness_objectHashCached_hit
#print axioms Zjson.MemoryBridge.witness_objectHashCached_miss_success
#print axioms Zjson.MemoryBridge.witness_objectHashCached_miss_error
#print axioms Zjson.MemoryBridge.witness_dictSource_hash_failure
#print axioms Zjson.MemoryBridge.witness_dictSlotSplit_empty
#print axioms Zjson.MemoryBridge.witness_dictSlotSplit_one_pair
#print axioms Zjson.MemoryBridge.witness_dictSlotSplit_odd_tail
#print axioms Zjson.MemoryBridge.witness_clearedSlots_odd_tail
#print axioms Zjson.MemoryBridge.witness_newDictFromRefs_empty_pairs
#print axioms Zjson.MemoryBridge.witness_newDictFromRefs_creation_failure
#print axioms Zjson.MemoryBridge.witness_dictLoopTrace_hash_fail
#print axioms Zjson.MemoryBridge.witness_dictLoopTrace_set_fail
#print axioms Zjson.MemoryBridge.witness_newDictFromRefs_one_pair
#print axioms Zjson.MemoryBridge.witness_dictLoopTrace_duplicate_replace
#print axioms Zjson.MemoryBridge.DictSourceCarrier
#print axioms Zjson.MemoryBridge.dictSourceCarrier_contract
#print axioms Zjson.MemoryBridge.DictSourceCarrier.post_multiSafe
#print axioms Zjson.MemoryBridge.witness_dictSourceCarrier_empty

end Zjson.MemoryBridge
