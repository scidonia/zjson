/-
Source-faithful dict content extraction for `newDictFromRefs`.

The source `newDictFromRefs` loop inserts each processed pair with
`Invocation.dictUpsert` (key equality by heap string code points, first matching
key id kept, later duplicate values replacing in place).  This module relates
the final dict cell to the processed pair list and the initial key/value cells;
it imports only the unowned MemoryBridge/CPython lower modules.

The public theorems used by the parser agreement rows are:

* `dictEntriesUpsert_model`: the source-normalized entry list, mapped through a
  key code-point function and a value interpretation, is exactly the last-wins
  first-order deduplication `dictDedupMembers` used by `ParserValueDenotation`;
* `dictEntriesUpsert_keys_nodup`, `dictEntriesUpsert_mem_parts`:
  first-occurrence key order and source-cell provenance;
* `dictLoopTrace_dictCell_entries`: the `DictLoopTrace` induction giving the
  final dict cell entries under `Invocation.dictUpsert`;
* `dictLoopTrace_lookup_obj_backward`: non-dict cell lookup/object preservation
  across the loop;
* `newDictFromRefs_success_entries_of_branch` and
  `newDictFromRefs_success_content`: the instantiated success-branch wrapper.
-/
import Zjson.MemoryBridge.DictOwnership
import Zjson.CPython.Api
import Zjson.CPython.Heap
import Zjson.CPython.Ownership
import Zjson.CPython.Multiplicity
import Zjson.CPython.PyJson

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge

/-! ## Small list/occurrence helpers -/

private theorem if_eq_swap_cp {a b : ObjId} :
    ((if a = b then (1 : Nat) else 0) = if b = a then 1 else 0) := by
  by_cases h : b = a
  · have h' : a = b := h.symm
    rw [if_pos h, if_pos h']
  · have h' : a ≠ b := fun hh => h hh.symm
    rw [if_neg h, if_neg h']

private theorem list_occurs_append_cp (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  induction l₁ with
  | nil => simp [List.occurs]
  | cons a rest ih =>
      rw [List.cons_append, List.occurs_cons, List.occurs_cons, ih]
      omega

private theorem pairIds_append_cp (ps₁ ps₂ : List (ObjId × ObjId)) :
    pairIds (ps₁ ++ ps₂) = pairIds ps₁ ++ pairIds ps₂ := by
  induction ps₁ with
  | nil => simp [pairIds]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.cons_append]
      rw [pairIds_cons, pairIds_cons, ih, List.cons_append, List.cons_append]

private theorem occurs_pairIds_cons_cp (k v : ObjId)
    (rest : List (ObjId × ObjId)) (x : ObjId) :
    (pairIds ((k, v) :: rest)).occurs x =
      (if x = k then 1 else 0) + (if x = v then 1 else 0) +
        (pairIds rest).occurs x := by
  rw [pairIds_cons, List.occurs_cons, List.occurs_cons]
  rw [if_eq_swap_cp (a := k) (b := x), if_eq_swap_cp (a := v) (b := x)]
  omega

private theorem pairIds_rest_occurs_le_cp {s t : Invocation} {k v : ObjId}
    {rest : List (ObjId × ObjId)}
    (hocc : ∀ x, t.owned.occurs x = s.owned.occurs x -
      (if x = k then 1 else 0) - (if x = v then 1 else 0))
    (hcount : ∀ x, (pairIds ((k, v) :: rest)).occurs x ≤ s.owned.occurs x) :
    ∀ x, (pairIds rest).occurs x ≤ t.owned.occurs x := by
  intro x
  have hc := hcount x
  rw [occurs_pairIds_cons_cp] at hc
  have heq := hocc x
  omega

private theorem list_mem_of_occurs_pos_cp {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · rw [List.occurs_eq_zero_of_not_mem hm] at h
    omega

private theorem mem_pairIds_iff_cp {pairs : List (ObjId × ObjId)} {x : ObjId} :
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

private theorem dictSlotIds_append_cp (l₁ l₂ : List (Option ObjId)) :
    dictSlotIds (l₁ ++ l₂) = dictSlotIds l₁ ++ dictSlotIds l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | none => simpa [dictSlotIds] using ih
      | some x => simpa [dictSlotIds] using congrArg (List.cons x) ih

private theorem dictSlotIds_livePairSlots_cp (pairs : List (ObjId × ObjId)) :
    dictSlotIds (livePairSlots pairs) = pairIds pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change dictSlotIds ([some k, some v] ++ livePairSlots rest) =
        k :: v :: pairIds rest
      rw [dictSlotIds_append_cp, ih]
      simp [dictSlotIds]

private theorem exists_lookup_of_live_cp {h : Heap} {o : ObjId}
    (hl : h.live o = true) : ∃ c : HeapObject, h.lookup o = some c := by
  unfold Heap.live at hl
  cases hlo : h.lookup o with
  | none =>
      rw [hlo] at hl
      simp at hl
  | some c => exact ⟨c, rfl⟩

/-! ## Key code-point vocabulary -/

/-- The code points of a string cell at `o` in `h`, or `[]` when absent or not
a string. -/
def heapKeyCodePoints (h : Heap) (o : ObjId) : List Nat :=
  match h.lookup o with
  | some c =>
      match c.obj with
      | .str ps => ps.codePoints
      | _ => []
  | none => []

/-- A source key id has a string heap cell whose code points are `keyCP k`. -/
def DictKeyCPString (h : Heap) (keyCP : ObjId → List Nat) (k : ObjId) : Prop :=
  ∃ ck : HeapObject, h.lookup k = some ck ∧
    ∃ sk : PyStr, ck.obj = .str sk ∧ keyCP k = sk.codePoints

/-- A cell at `o` survives from `hInit` to `hFinal` with the same payload. -/
def DictCellPreserved (hInit hFinal : Heap) (o : ObjId) : Prop :=
  ∃ c0 c1 : HeapObject, hInit.lookup o = some c0 ∧
    hFinal.lookup o = some c1 ∧ c1.obj = c0.obj

private theorem dictKeyCPString_of_backward_cp
    {hOld hNew : Heap} {keyCP : ObjId → List Nat} {x : ObjId}
    {cNew : HeapObject}
    (hOldProp : DictKeyCPString hOld keyCP x)
    (hlookNew : hNew.lookup x = some cNew)
    (hback : ∃ cOld : HeapObject,
      hOld.lookup x = some cOld ∧ cNew.obj = cOld.obj) :
    DictKeyCPString hNew keyCP x := by
  obtain ⟨cb, hlookb, sk, hobjb, hcpb⟩ := hOldProp
  obtain ⟨cOld, hlookOld, hobjBack⟩ := hback
  have hEqCell : cOld = cb := by
    rw [hlookOld] at hlookb
    exact Option.some.inj hlookb
  refine ⟨cNew, hlookNew, sk, ?_, hcpb⟩
  rw [hobjBack, hEqCell, hobjb] <;> rfl

/-! ## Pure entry-list upsert and code-point model -/

/-- Insert/replace a pair at the first existing key with the same key code
points; the existing key id is kept and the value is replaced in place. -/
def upsertDictEntry (keyCP : ObjId → List Nat)
    (es : List (ObjId × ObjId)) (p : ObjId × ObjId) :
    List (ObjId × ObjId) :=
  match es with
  | [] => [p]
  | (k', v') :: rest =>
      if keyCP k' = keyCP p.1 then (k', p.2) :: rest
      else (k', v') :: upsertDictEntry keyCP rest p

/-- Process a pair list left-to-right into a dict entry list. -/
def dictEntriesUpsert (keyCP : ObjId → List Nat)
    (pairs : List (ObjId × ObjId)) : List (ObjId × ObjId) :=
  pairs.foldl (fun acc p => upsertDictEntry keyCP acc p) []

/-- Map an entry list to model object members through the key code-point
function and value interpretation. -/
def dictEntriesModel (keyCP : ObjId → List Nat)
    (valOf : ObjId → LeanLLVM.JSON.Value) (es : List (ObjId × ObjId)) :
    List (List Nat × LeanLLVM.JSON.Value) :=
  es.map (fun p => (keyCP p.1, valOf p.2))

/-- Identical body to `ParserValueDenotation.upsertObjectMember`, with a
distinct name so both modules can be imported without collision. -/
def upsertDictMember (k : List Nat) (v : LeanLLVM.JSON.Value) :
    List (List Nat × LeanLLVM.JSON.Value) → List (List Nat × LeanLLVM.JSON.Value)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k = k' then (k, v) :: rest
      else (k', v') :: upsertDictMember k v rest

/-- Identical body to `ParserValueDenotation.dedupObjectMembers`. -/
def dictDedupMembers :
    List (List Nat × LeanLLVM.JSON.Value) →
      List (List Nat × LeanLLVM.JSON.Value) :=
  fun ms => ms.foldl (fun acc m => upsertDictMember m.1 m.2 acc) []

theorem dictEntriesModel_upsertDictEntry (keyCP : ObjId → List Nat)
    (valOf : ObjId → LeanLLVM.JSON.Value)
    (es : List (ObjId × ObjId)) (k v : ObjId) :
    dictEntriesModel keyCP valOf (upsertDictEntry keyCP es (k, v)) =
      upsertDictMember (keyCP k) (valOf v)
        (dictEntriesModel keyCP valOf es) := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      by_cases h : keyCP k' = keyCP k
      · simp [upsertDictEntry, dictEntriesModel, upsertDictMember, h]
      · have h' : ¬ keyCP k = keyCP k' := fun hh => h hh.symm
        have hupL : upsertDictEntry keyCP ((k', v') :: rest) (k, v) =
            (k', v') :: upsertDictEntry keyCP rest (k, v) := by
          show (if keyCP k' = keyCP k then (k', v) :: rest
              else (k', v') :: upsertDictEntry keyCP rest (k, v)) =
            (k', v') :: upsertDictEntry keyCP rest (k, v)
          rw [if_neg h] <;> rfl
        have hupR : upsertDictMember (keyCP k) (valOf v)
            ((keyCP k', valOf v') :: dictEntriesModel keyCP valOf rest) =
            (keyCP k', valOf v') :: upsertDictMember (keyCP k) (valOf v)
              (dictEntriesModel keyCP valOf rest) := by
          show (if keyCP k = keyCP k' then (keyCP k, valOf v) ::
                dictEntriesModel keyCP valOf rest
              else (keyCP k', valOf v') :: upsertDictMember (keyCP k) (valOf v)
                (dictEntriesModel keyCP valOf rest)) =
            (keyCP k', valOf v') :: upsertDictMember (keyCP k) (valOf v)
              (dictEntriesModel keyCP valOf rest)
          rw [if_neg h'] <;> rfl
        have hmodelCons : ∀ (xs : List (ObjId × ObjId)),
            dictEntriesModel keyCP valOf ((k', v') :: xs) =
              (keyCP k', valOf v') :: dictEntriesModel keyCP valOf xs := by
          intro xs
          rfl
        rw [hupL]
        rw [hmodelCons (upsertDictEntry keyCP rest (k, v))]
        rw [hmodelCons rest]
        rw [hupR]
        exact congrArg (List.cons (keyCP k', valOf v')) ih

private theorem dictEntriesModel_foldl (keyCP : ObjId → List Nat)
    (valOf : ObjId → LeanLLVM.JSON.Value)
    (pairs : List (ObjId × ObjId)) (acc : List (ObjId × ObjId)) :
    dictEntriesModel keyCP valOf
        (pairs.foldl (fun acc p => upsertDictEntry keyCP acc p) acc) =
      (pairs.map (fun p => (keyCP p.1, valOf p.2))).foldl
        (fun acc m => upsertDictMember m.1 m.2 acc)
        (dictEntriesModel keyCP valOf acc) := by
  induction pairs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (upsertDictEntry keyCP acc (k, v))]
      rw [dictEntriesModel_upsertDictEntry] <;> rfl

/-- The source-normalized entry list mapped to model members equals the
last-wins first-occurrence deduplication `dictDedupMembers`. -/
theorem dictEntriesUpsert_model (keyCP : ObjId → List Nat)
    (valOf : ObjId → LeanLLVM.JSON.Value)
    (pairs : List (ObjId × ObjId)) :
    dictEntriesModel keyCP valOf (dictEntriesUpsert keyCP pairs) =
      dictDedupMembers (pairs.map (fun p => (keyCP p.1, valOf p.2))) := by
  unfold dictEntriesUpsert dictDedupMembers
  have h := dictEntriesModel_foldl keyCP valOf pairs []
  simpa [dictEntriesModel] using h

/-- The same value result with the object-member normalization written
directly as the source pair mapping must be equal. -/
theorem dictEntriesUpsert_model_map (keyCP : ObjId → List Nat)
    (valOf : ObjId → LeanLLVM.JSON.Value)
    (pairs : List (ObjId × ObjId)) :
    (dictEntriesUpsert keyCP pairs).map (fun p => (keyCP p.1, valOf p.2)) =
      dictDedupMembers (pairs.map (fun p => (keyCP p.1, valOf p.2))) := by
  simpa [dictEntriesModel] using
    dictEntriesUpsert_model keyCP valOf pairs

private theorem upsertDictEntry_keyCP_mem_cp {keyCP : ObjId → List Nat}
    {es : List (ObjId × ObjId)} {k v : ObjId} {q : ObjId × ObjId}
    (hq : q ∈ upsertDictEntry keyCP es (k, v)) :
    keyCP q.1 = keyCP k ∨ ∃ p ∈ es, p.1 = q.1 := by
  induction es with
  | nil =>
      simp only [upsertDictEntry, List.mem_singleton] at hq
      subst q
      exact Or.inl rfl
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      simp only [upsertDictEntry] at hq
      by_cases h : keyCP k' = keyCP k
      · rw [if_pos h] at hq
        rcases List.mem_cons.mp hq with hEq | hrest
        · subst q
          exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hrest, rfl⟩
      · rw [if_neg h] at hq
        rcases List.mem_cons.mp hq with hEq | hrest
        · subst q
          exact Or.inr ⟨(k', v'), by simp, rfl⟩
        · rcases ih hrest with hleft | hright
          · exact Or.inl hleft
          · obtain ⟨q', hq', hqf⟩ := hright
            exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', hqf⟩

private theorem upsertDictEntry_keys_nodup_cp (keyCP : ObjId → List Nat)
    (es : List (ObjId × ObjId)) (k v : ObjId)
    (h : ((es.map (fun p => keyCP p.1)).Nodup)) :
    (((upsertDictEntry keyCP es (k, v)).map
      (fun p => keyCP p.1)).Nodup) := by
  induction es with
  | nil => simp [upsertDictEntry]
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      simp only [List.map_cons] at h
      rcases List.nodup_cons.mp h with ⟨hkNot, hrest⟩
      simp only [upsertDictEntry]
      by_cases hcp : keyCP k' = keyCP k
      · rw [if_pos hcp]
        simpa [List.map_cons] using h
      · rw [if_neg hcp]
        have hres := ih hrest
        refine List.nodup_cons.mpr ⟨?_, by simpa [List.map_cons] using hres⟩
        intro hmem
        obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
        have hqmem := upsertDictEntry_keyCP_mem_cp hq
        rcases hqmem with hqk | ⟨r, hr, hrf⟩
        · have : keyCP k' = keyCP k := hqf.symm.trans hqk
          exact hcp this
        · have : keyCP k' ∈ rest.map (fun p => keyCP p.1) := by
            refine List.mem_map.mpr ⟨r, hr, ?_⟩
            rw [hrf, hqf]
          exact hkNot this

theorem dictEntriesUpsert_keys_nodup (keyCP : ObjId → List Nat)
    (pairs : List (ObjId × ObjId)) :
    ((dictEntriesUpsert keyCP pairs).map
      (fun p => keyCP p.1)).Nodup := by
  unfold dictEntriesUpsert
  have hgen : ∀ (ps : List (ObjId × ObjId)) (acc : List (ObjId × ObjId)),
      ((acc.map (fun p => keyCP p.1)).Nodup) →
      (((ps.foldl (fun acc p => upsertDictEntry keyCP acc p) acc).map
        (fun p => keyCP p.1)).Nodup) := by
    intro ps
    induction ps with
    | nil => intro acc hacc; simpa using hacc
    | cons p rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        exact ih (upsertDictEntry keyCP acc p)
          (upsertDictEntry_keys_nodup_cp keyCP acc p.1 p.2 hacc)
  simpa using hgen pairs [] (by simp)

theorem upsertDictEntry_mem_parts {keyCP : ObjId → List Nat}
    {es : List (ObjId × ObjId)} {k v : ObjId} {p : ObjId × ObjId}
    (hp : p ∈ upsertDictEntry keyCP es (k, v)) :
    (p.1 ∈ es.map Prod.fst ∨ p.1 = k) ∧
    (p.2 ∈ es.map Prod.snd ∨ p.2 = v) := by
  induction es with
  | nil =>
      simp only [upsertDictEntry, List.mem_singleton] at hp
      subst p
      exact ⟨Or.inr rfl, Or.inr rfl⟩
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [upsertDictEntry] at hp
      by_cases h : keyCP k' = keyCP k
      · rw [if_pos h] at hp
        rcases List.mem_cons.mp hp with hEq | hrest
        · subst p
          exact ⟨Or.inl (List.mem_map.mpr ⟨(k', v'), by simp, rfl⟩),
            Or.inr rfl⟩
        · exact ⟨Or.inl (List.mem_map.mpr
              ⟨p, List.mem_cons_of_mem _ hrest, rfl⟩),
            Or.inl (List.mem_map.mpr
              ⟨p, List.mem_cons_of_mem _ hrest, rfl⟩)⟩
      · rw [if_neg h] at hp
        rcases List.mem_cons.mp hp with hEq | hrest
        · subst p
          exact ⟨Or.inl (List.mem_map.mpr ⟨(k', v'), by simp, rfl⟩),
            Or.inl (List.mem_map.mpr ⟨(k', v'), by simp, rfl⟩)⟩
        · obtain ⟨hk, hv⟩ := ih hrest
          constructor
          · rcases hk with hm | heq
            · exact Or.inl (List.mem_cons_of_mem _ hm)
            · exact Or.inr heq
          · rcases hv with hm | heq
            · exact Or.inl (List.mem_cons_of_mem _ hm)
            · exact Or.inr heq

private theorem foldl_upsertDictEntry_mem_parts (keyCP : ObjId → List Nat)
    (ps acc : List (ObjId × ObjId)) {q : ObjId × ObjId}
    (hq : q ∈ ps.foldl (fun acc p => upsertDictEntry keyCP acc p) acc) :
    (q.1 ∈ acc.map Prod.fst ∨ q.1 ∈ ps.map Prod.fst) ∧
    (q.2 ∈ acc.map Prod.snd ∨ q.2 ∈ ps.map Prod.snd) := by
  induction ps generalizing acc with
  | nil =>
      simp only [List.foldl] at hq
      exact ⟨Or.inl (List.mem_map_of_mem (f := Prod.fst) hq),
        Or.inl (List.mem_map_of_mem (f := Prod.snd) hq)⟩
  | cons a rest ih =>
      simp only [List.foldl_cons] at hq
      have hrec := ih (upsertDictEntry keyCP acc a) hq
      have hbound : ∀ r ∈ upsertDictEntry keyCP acc a,
          (r.1 ∈ acc.map Prod.fst ∨ r.1 = a.1) ∧
          (r.2 ∈ acc.map Prod.snd ∨ r.2 = a.2) := by
        intro r hr
        exact upsertDictEntry_mem_parts hr
      refine ⟨?_, ?_⟩
      · rcases hrec.1 with hm | hrest
        · obtain ⟨r, hr, hrf⟩ := List.mem_map.mp hm
          rcases (hbound r hr).1 with hracc | hra
          · exact Or.inl (by rw [← hrf]; exact hracc)
          · exact Or.inr (List.mem_map.mpr
              ⟨a, by simp, hra.symm.trans hrf⟩)
        · exact Or.inr (by simpa [List.map_cons] using
            List.mem_cons_of_mem _ hrest)
      · rcases hrec.2 with hm | hrest
        · obtain ⟨r, hr, hrf⟩ := List.mem_map.mp hm
          rcases (hbound r hr).2 with hracc | hra
          · exact Or.inl (by rw [← hrf]; exact hracc)
          · exact Or.inr (List.mem_map.mpr
              ⟨a, by simp, hra.symm.trans hrf⟩)
        · exact Or.inr (by simpa [List.map_cons] using
            List.mem_cons_of_mem _ hrest)

theorem dictEntriesUpsert_mem_parts {keyCP : ObjId → List Nat}
    {pairs : List (ObjId × ObjId)} {p : ObjId × ObjId}
    (hp : p ∈ dictEntriesUpsert keyCP pairs) :
    (p.1 ∈ pairs.map Prod.fst) ∧ (p.2 ∈ pairs.map Prod.snd) := by
  unfold dictEntriesUpsert at hp
  have h := foldl_upsertDictEntry_mem_parts keyCP pairs [] hp
  simpa using h

private theorem upsertDictEntry_congr_cp {keyCP keyCP' : ObjId → List Nat}
    (acc : List (ObjId × ObjId)) (p : ObjId × ObjId)
    (hacc : ∀ q ∈ acc, keyCP q.1 = keyCP' q.1)
    (hp : keyCP p.1 = keyCP' p.1) :
    upsertDictEntry keyCP acc p = upsertDictEntry keyCP' acc p := by
  induction acc with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      have hq : keyCP k' = keyCP' k' := hacc (k', v') (by simp)
      have hrest : ∀ r ∈ rest, keyCP r.1 = keyCP' r.1 :=
        fun r hr => hacc r (List.mem_cons_of_mem _ hr)
      by_cases hc : keyCP k' = keyCP p.1
      · have hc' : keyCP' k' = keyCP' p.1 :=
          hq.symm.trans (hc.trans hp)
        simp only [upsertDictEntry, if_pos hc, if_pos hc']
      · have hc' : ¬ keyCP' k' = keyCP' p.1 := by
          intro hEq
          apply hc
          rw [hq, hEq, ← hp]
        simp only [upsertDictEntry, if_neg hc, if_neg hc']
        rw [ih hrest] <;> rfl

private theorem dictEntriesFold_congr_cp {keyCP keyCP' : ObjId → List Nat}
    (pairs : List (ObjId × ObjId)) (acc : List (ObjId × ObjId))
    (hacc : ∀ q ∈ acc, keyCP q.1 = keyCP' q.1)
    (hpairs : ∀ p ∈ pairs, keyCP p.1 = keyCP' p.1) :
    pairs.foldl (fun acc p => upsertDictEntry keyCP acc p) acc =
      pairs.foldl (fun acc p => upsertDictEntry keyCP' acc p) acc := by
  induction pairs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hp : keyCP p.1 = keyCP' p.1 := hpairs p (by simp)
      have hrest : ∀ q ∈ rest, keyCP q.1 = keyCP' q.1 :=
        fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
      rw [upsertDictEntry_congr_cp acc p hacc hp]
      apply ih
      · intro q hq
        obtain ⟨hk, -⟩ := upsertDictEntry_mem_parts hq
        rcases hk with hm | hkp
        · obtain ⟨r, hr, hrf⟩ := List.mem_map.mp hm
          have hqi : q.1 = r.1 := hrf.symm
          rw [hqi]
          exact hacc r hr
        · rw [hkp]
          exact hp
      · exact hrest

theorem dictEntriesUpsert_congr {keyCP keyCP' : ObjId → List Nat}
    {pairs : List (ObjId × ObjId)}
    (h : ∀ p ∈ pairs, keyCP p.1 = keyCP' p.1) :
    dictEntriesUpsert keyCP pairs = dictEntriesUpsert keyCP' pairs := by
  unfold dictEntriesUpsert
  exact dictEntriesFold_congr_cp pairs [] (by intro q hq; cases hq) h

/-- A key id absent from `es` is appended by `List.replaceKey`. -/
private theorem replaceKey_append_of_not_mem_cp {es : List (ObjId × ObjId)}
    {k v : ObjId} (hk : k ∉ es.map Prod.fst) :
    List.replaceKey es k v = (es ++ [(k, v)], none) := by
  induction es with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      have hk' : k' ≠ k := by
        intro h
        apply hk
        exact List.mem_map.mpr ⟨(k', v'), by simp, h⟩
      have hkr : k ∉ rest.map Prod.fst := by
        intro hm
        apply hk
        exact List.mem_cons_of_mem _ hm
      simp only [List.replaceKey]
      rw [if_neg (show ¬ k' = k from hk'), ih hkr] <;> rfl

private theorem findKeyEqualB_mem_key_cp {h : Heap}
    {es : List (ObjId × ObjId)} {k old : ObjId}
    (hf : h.findKeyEqualB es k = some old) :
    ∃ p ∈ es, p.1 = old ∧ h.keyEqualB p.1 k = true := by
  induction es with
  | nil => simp [Heap.findKeyEqualB] at hf
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [Heap.findKeyEqualB] at hf
      by_cases hq : h.keyEqualB k' k = true
      · rw [if_pos hq] at hf
        have hold : k' = old := Option.some.inj hf
        exact ⟨(k', v'), by simp, hold, hq⟩
      · rw [if_neg hq] at hf
        obtain ⟨p, hp, hpo, hpk⟩ := ih hf
        exact ⟨p, List.mem_cons_of_mem _ hp, hpo, hpk⟩

/-- When `findKeyEqualB` finds `old`, replacing `old` by the new value has
exactly the entry-list result of `upsertDictEntry` under the code-point key. -/
private theorem replaceKey_eq_upsertDictEntry_cp {h : Heap}
    {es : List (ObjId × ObjId)} {k v old : ObjId}
    {keyCP : ObjId → List Nat}
    (hfind : h.findKeyEqualB es k = some old)
    (hcp : ∀ p ∈ es, h.keyEqualB p.1 k = decide (keyCP p.1 = keyCP k)) :
    ∃ oldVal : ObjId,
      List.replaceKey es old v =
        (upsertDictEntry keyCP es (k, v), some oldVal) := by
  induction es with
  | nil => simp [Heap.findKeyEqualB] at hfind
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [Heap.findKeyEqualB] at hfind
      by_cases hq : h.keyEqualB k' k = true
      · rw [if_pos hq] at hfind
        have hko : k' = old := Option.some.inj hfind
        have hdec : decide (keyCP k' = keyCP k) = true := by
          rw [← hcp (k', v') (by simp)]
          exact hq
        have hcpEq : keyCP k' = keyCP k := of_decide_eq_true hdec
        subst old
        refine ⟨v', ?_⟩
        simp only [upsertDictEntry, List.replaceKey, if_pos rfl, if_pos hcpEq] <;> rfl
      · rw [if_neg hq] at hfind
        have hcpTail : ∀ p ∈ rest,
            h.keyEqualB p.1 k = decide (keyCP p.1 = keyCP k) :=
          fun p hp => hcp p (List.mem_cons_of_mem _ hp)
        obtain ⟨oldVal, hrec⟩ := ih hfind hcpTail
        have hneOld : ¬ k' = old := by
          intro hEq
          subst old
          obtain ⟨p, hp, hp1, hpk⟩ := findKeyEqualB_mem_key_cp hfind
          have hk'eq : k' = p.1 := hp1.symm
          have htrue : h.keyEqualB k' k = true := by
            rw [hk'eq]
            exact hpk
          exact hq htrue
        have hdecFalse : decide (keyCP k' = keyCP k) = false := by
          rw [← hcp (k', v') (by simp)]
          exact Bool.eq_false_iff.mpr hq
        have hneCP : ¬ keyCP k' = keyCP k := by
          intro hEq
          have htrue : decide (keyCP k' = keyCP k) = true :=
            decide_eq_true hEq
          rw [hdecFalse] at htrue
          cases htrue
        refine ⟨oldVal, ?_⟩
        simp only [List.replaceKey, if_neg hneOld]
        rw [hrec]
        simp only [upsertDictEntry, if_neg hneCP] <;> rfl

private theorem upsertDictEntry_append_of_no_keyCP_cp
    {keyCP : ObjId → List Nat} {es : List (ObjId × ObjId)} {k v : ObjId}
    (hne : ∀ p ∈ es, keyCP p.1 ≠ keyCP k) :
    upsertDictEntry keyCP es (k, v) = es ++ [(k, v)] := by
  induction es with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      have hne1 : ¬ keyCP k' = keyCP k := hne (k', v') (by simp)
      have hner : ∀ p ∈ rest, keyCP p.1 ≠ keyCP k :=
        fun p hp => hne p (List.mem_cons_of_mem _ hp)
      simp only [upsertDictEntry, if_neg hne1, ih hner] <;> rfl

/-- One successful `dictUpsert` step changes the dict cell to the codepoint
upsert of its entry list, provided existing entries and the new key compare by
`keyCP` through the heap's `keyEqualB`. -/
theorem dictUpsert_lookup_entry_eq {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)} {c : HeapObject}
    {keyCP : ObjId → List Nat}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hnoD : ∀ p ∈ es, p.1 ≠ d ∧ p.2 ≠ d)
    (hcp : ∀ p ∈ es, s.heap.keyEqualB p.1 k =
      decide (keyCP p.1 = keyCP k)) :
    ∃ c' : HeapObject,
      (s.dictUpsert d k v).heap.lookup d = some c' ∧
      c'.obj = .dict (upsertDictEntry keyCP es (k, v)) := by
  unfold Invocation.dictUpsert
  rw [hd]
  dsimp only
  rw [hc]
  dsimp only
  cases hf : s.heap.findKeyEqualB es k with
  | none =>
      simp only [hf]
      have hfalse : ∀ p ∈ es, s.heap.keyEqualB p.1 k = false :=
        Heap.findKeyEqualB_eq_none hf
      have hkNotMem : k ∉ es.map Prod.fst := by
        intro hmem
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmem
        have hb := hfalse p hp
        have hdec : decide (keyCP p.1 = keyCP k) = false := by
          rw [← hcp p hp]
          exact hb
        have hEqCP : keyCP p.1 = keyCP k := by
          rw [hpf]
        have htrue : decide (keyCP p.1 = keyCP k) = true :=
          decide_eq_true hEqCP
        rw [hdec] at htrue
        cases htrue
      have hneCP : ∀ p ∈ es, keyCP p.1 ≠ keyCP k := by
        intro p hp hEq
        have hdec : decide (keyCP p.1 = keyCP k) = false := by
          rw [← hcp p hp]
          exact hfalse p hp
        have htrue : decide (keyCP p.1 = keyCP k) = true :=
          decide_eq_true hEq
        rw [hdec] at htrue
        cases htrue
      have hups : upsertDictEntry keyCP es (k, v) = es ++ [(k, v)] :=
        upsertDictEntry_append_of_no_keyCP_cp hneCP
      have hlook := (dictInsert_lookup (s := s) (d := d) (k := k) (v := v)
        (es := es) (c := c) hd hc).1
      refine ⟨{ obj := .dict (es ++ [(k, v)]),
                refcnt := c.refcnt + (if d = k then 1 else 0) +
                  (if d = v then 1 else 0),
                immortal := c.immortal }, ?_, ?_⟩
      · exact hlook
      · simp only [hups]
  | some old =>
      simp only [hf]
      have hrep := replaceKey_eq_upsertDictEntry_cp
        (h := s.heap) (es := es) (k := k) (v := v) (old := old)
        (keyCP := keyCP) hf hcp
      obtain ⟨oldVal, hrepEq⟩ := hrep
      obtain ⟨pre, post, hes, -⟩ := List.replaceKey_spec_split hrepEq
      have hmemEntry : (old, oldVal) ∈ es := by
        rw [hes]
        exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      have holdValNe : oldVal ≠ d := (hnoD (old, oldVal) hmemEntry).2
      obtain ⟨c', hlook', hobj'⟩ :=
        Heap.dictReplace_lookup (s := s) (d := d) (k := old) (v := v)
          (es := es) (es' := upsertDictEntry keyCP es (k, v))
          (old := oldVal) (c := c) hd hc hrepEq holdValNe
      exact ⟨c', hlook', hobj'⟩

/-! ## Heap lookup/object preservation across the dict operations -/

private theorem heapIncRef_lookup_backward_cp {h : Heap} {o x : ObjId}
    {c' : HeapObject} (hx : (h.incRef o).lookup x = some c') :
    ∃ c : HeapObject, h.lookup x = some c ∧ c'.obj = c.obj := by
  rw [Heap.lookup_incRef_map] at hx
  cases hl : h.lookup x with
  | none =>
      rw [hl] at hx
      simp at hx
  | some c =>
      rw [hl] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      refine ⟨c, rfl, ?_⟩
      rw [← hx]
      by_cases hxo : x = o
      · simp [hxo]
      · simp [hxo]

private theorem heapDropEdge_lookup_backward_cp {h : Heap} {o x : ObjId}
    {c' : HeapObject} (hx : (h.dropEdge o).lookup x = some c') :
    ∃ c : HeapObject, h.lookup x = some c ∧ c'.obj = c.obj := by
  by_cases hxo : x = o
  · subst hxo
    cases hl : h.lookup x with
    | none =>
        have hdrop : h.dropEdge x = h := by simp [Heap.dropEdge, hl]
        rw [hdrop, hl] at hx
        cases hx
    | some c =>
        have hdrop : h.dropEdge x =
            if c.immortal = true then h
            else if c.refcnt ≤ 1 then h.eraseId x else h.decRef x := by
          simp [Heap.dropEdge, hl]
        rw [hdrop] at hx
        refine ⟨c, rfl, ?_⟩
        by_cases himm : c.immortal = true
        · rw [if_pos himm] at hx
          rw [hl] at hx
          injection hx with hEq
          rw [← hEq] <;> rfl
        · rw [if_neg himm] at hx
          by_cases hle : c.refcnt ≤ 1
          · rw [if_pos hle] at hx
            rw [Heap.lookup_eraseId_self] at hx
            cases hx
          · rw [if_neg hle] at hx
            unfold Heap.decRef at hx
            rw [Heap.lookup_modify_self, hl] at hx
            simp at hx
            rw [← hx] <;> rfl
  · rw [Heap.lookup_dropEdge_of_ne (h := h) (o := o) (x := x) hxo] at hx
    exact ⟨c', hx, rfl⟩

private theorem dictInsert_lookup_backward_cp {s : Invocation} {d k v x : ObjId}
    {c' : HeapObject} (hxd : x ≠ d)
    (hx : (s.dictInsert d k v).heap.lookup x = some c') :
    ∃ c0 : HeapObject, s.heap.lookup x = some c0 ∧ c'.obj = c0.obj := by
  unfold Invocation.dictInsert Heap.dictInsert at hx
  have hmod : (s.heap.modify d (fun e =>
      match e.obj with
      | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
      | _ => e)).lookup x = s.heap.lookup x :=
    Heap.lookup_modify_of_ne s.heap d _ hxd
  obtain ⟨c1, hc1, hobj1⟩ :=
    heapIncRef_lookup_backward_cp (h := (s.heap.modify d (fun e =>
      match e.obj with
      | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
      | _ => e)).incRef k) (o := v) (x := x) hx
  obtain ⟨c0, hc0, hobj2⟩ :=
    heapIncRef_lookup_backward_cp (h := s.heap.modify d (fun e =>
      match e.obj with
      | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
      | _ => e)) (o := k) (x := x) hc1
  rw [hmod] at hc0
  exact ⟨c0, hc0, hobj1.trans hobj2⟩

private theorem dictReplace_lookup_backward_cp {s : Invocation}
    {d k v x : ObjId} {c' : HeapObject} (hxd : x ≠ d)
    (hx : (s.dictReplace d k v).heap.lookup x = some c') :
    ∃ c0 : HeapObject, s.heap.lookup x = some c0 ∧ c'.obj = c0.obj := by
  unfold Invocation.dictReplace Heap.dictReplace at hx
  cases hd : s.heap.lookup d with
  | none => rw [hd] at hx; exact ⟨c', hx, rfl⟩
  | some cd =>
      rw [hd] at hx
      dsimp only at hx
      cases hcd : cd.obj with
      | dict es =>
          rw [hcd] at hx
          dsimp only at hx
          cases hp : List.replaceKey es k v with
          | mk es' oldOpt =>
              rw [hp] at hx
              dsimp only at hx
              have hmod : (s.heap.modify d (fun e =>
                  { e with obj := .dict es' })).lookup x = s.heap.lookup x :=
                Heap.lookup_modify_of_ne s.heap d _ hxd
              cases oldOpt with
              | none =>
                  dsimp only at hx
                  obtain ⟨c1, hc1, hobj1⟩ :=
                    heapIncRef_lookup_backward_cp
                      (h := (s.heap.modify d (fun e =>
                        { e with obj := .dict es' })).incRef k)
                      (o := v) (x := x) hx
                  obtain ⟨c0, hc0, hobj2⟩ :=
                    heapIncRef_lookup_backward_cp
                      (h := s.heap.modify d (fun e =>
                        { e with obj := .dict es' }))
                      (o := k) (x := x) hc1
                  rw [hmod] at hc0
                  exact ⟨c0, hc0, hobj1.trans hobj2⟩
              | some ov =>
                  dsimp only at hx
                  obtain ⟨c1, hc1, hobj1⟩ :=
                    heapDropEdge_lookup_backward_cp
                      (h := (s.heap.modify d (fun e =>
                        { e with obj := .dict es' })).incRef v)
                      (o := ov) (x := x) hx
                  obtain ⟨c0, hc0, hobj2⟩ :=
                    heapIncRef_lookup_backward_cp
                      (h := s.heap.modify d (fun e =>
                        { e with obj := .dict es' }))
                      (o := v) (x := x) hc1
                  rw [hmod] at hc0
                  exact ⟨c0, hc0, hobj1.trans hobj2⟩
      | none => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | bool b => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | int n => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | float f => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | str st => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | bytes b => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | byteArray ba => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | memoryView mv => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | list xs => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | tuple xs => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | other name => rw [hcd] at hx; exact ⟨c', hx, rfl⟩

private theorem dictUpsert_lookup_backward_cp {s : Invocation}
    {d k v x : ObjId} {c' : HeapObject} (hxd : x ≠ d)
    (hx : (s.dictUpsert d k v).heap.lookup x = some c') :
    ∃ c0 : HeapObject, s.heap.lookup x = some c0 ∧ c'.obj = c0.obj := by
  unfold Invocation.dictUpsert at hx
  cases hd : s.heap.lookup d with
  | none => rw [hd] at hx; exact ⟨c', hx, rfl⟩
  | some cd =>
      rw [hd] at hx
      dsimp only at hx
      cases hcd : cd.obj with
      | dict es =>
          rw [hcd] at hx
          dsimp only at hx
          cases hf : s.heap.findKeyEqualB es k with
          | none =>
              rw [hf] at hx
              dsimp only at hx
              exact dictInsert_lookup_backward_cp hxd hx
          | some old =>
              rw [hf] at hx
              dsimp only at hx
              exact dictReplace_lookup_backward_cp hxd hx
      | none => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | bool b => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | int n => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | float f => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | str st => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | bytes b => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | byteArray ba => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | memoryView mv => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | list xs => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | tuple xs => rw [hcd] at hx; exact ⟨c', hx, rfl⟩
      | other name => rw [hcd] at hx; exact ⟨c', hx, rfl⟩

private theorem releaseOne_pair_lookup_obj_backward_cp {s : Invocation}
    {k v x : ObjId} {c' : HeapObject}
    (hx : (((s.releaseOne k).releaseOne v).heap.lookup x = some c')) :
    ∃ c0 : HeapObject, s.heap.lookup x = some c0 ∧ c'.obj = c0.obj := by
  unfold Invocation.releaseOne at hx
  dsimp only at hx
  obtain ⟨c1, hc1, hobj1⟩ := heapDropEdge_lookup_backward_cp
    (h := s.heap.dropEdge k) (o := v) (x := x) hx
  obtain ⟨c0, hc0, hobj2⟩ := heapDropEdge_lookup_backward_cp
    (h := s.heap) (o := k) (x := x) hc1
  exact ⟨c0, hc0, hobj1.trans hobj2⟩

private theorem upsertRelease_lookup_obj_backward_cp
    {a0 a1 a2 : Invocation} {d k v x : ObjId}
    (hs1 : a1 = a0.dictUpsert d k v)
    (hs2 : a2 = (a1.releaseOne k).releaseOne v)
    (hxd : x ≠ d) {c2 : HeapObject}
    (hlook2 : a2.heap.lookup x = some c2) :
    ∃ c0 : HeapObject, a0.heap.lookup x = some c0 ∧ c2.obj = c0.obj := by
  rw [hs2] at hlook2
  obtain ⟨c1, hlook1, hobj12⟩ :=
    releaseOne_pair_lookup_obj_backward_cp hlook2
  rw [hs1] at hlook1
  obtain ⟨c0, hlook0, hobj01⟩ :=
    dictUpsert_lookup_backward_cp (s := a0) (d := d) (k := k) (v := v)
      (x := x) hxd hlook1
  exact ⟨c0, hlook0, hobj12.trans hobj01⟩

private theorem alloc_lookup_of_some_cp {s : Invocation} {o x : ObjId}
    {obj : PyObject} {c : HeapObject} (hx : x ≠ o)
    (hl : s.heap.lookup x = some c) :
    (s.alloc o obj).heap.lookup x = some c := by
  unfold Invocation.alloc
  exact Heap.lookup_append_of_some hl (o, { obj := obj, refcnt := 1, immortal := false })

/-- The `DictLoopTrace` success induction: the final dict cell entries are the
left-to-right `upsertDictEntry` fold over the processed pairs. -/
theorem dictLoopTrace_dictCell_entries
    {E : Env} {S : Singletons} {d : ObjId}
    {s0 sf : Invocation} {pairs : List (ObjId × ObjId)}
    {out : List (Option ObjId)}
    (h : DictLoopTrace E S d s0 pairs sf out)
    (keyCP : ObjId → List Nat)
    (es0 : List (ObjId × ObjId)) (c0 : HeapObject)
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s0.owned.occurs x)
    (hdNe : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hout : out = clearedPairsSlots pairs)
    (hkeys0 : ∀ p ∈ pairs, DictKeyCPString s0.heap keyCP p.1)
    (hEsKeys0 : ∀ p ∈ es0, DictKeyCPString s0.heap keyCP p.1)
    (hEsNeD0 : ∀ p ∈ es0, p.1 ≠ d ∧ p.2 ≠ d)
    (hdCell0 : s0.heap.lookup d = some c0)
    (hdObj0 : c0.obj = .dict es0) :
    ∃ cf : HeapObject, sf.heap.lookup d = some cf ∧
      cf.obj = .dict (pairs.foldl
        (fun acc p => upsertDictEntry keyCP acc p) es0) := by
  revert keyCP es0 c0 hcount hdNe hout hkeys0 hEsKeys0 hEsNeD0 hdCell0 hdObj0
  induction h with
  | nil s =>
      intro keyCP es0 c0 hcount hdNe hout hkeys0 hEsKeys0 hEsNeD0 hdCell0 hdObj0
      refine ⟨c0, hdCell0, ?_⟩
      simpa using hdObj0
  | success a0 a1 a2 af k v cached hh rest outRest hcache hhash hpre hset hrel
      hp hr ih =>
      intro keyCP es0 c0 hcount hdNe hout hkeys0 hEsKeys0 hEsNeD0 hdCell0 hdObj0
      have houtRest : outRest = clearedPairsSlots rest := by
        simpa [clearedPairsSlots] using hout
      have hkNeD : k ≠ d := (hdNe (k, v) (by simp)).1
      have hvNeD : v ≠ d := (hdNe (k, v) (by simp)).2
      have hdNeRest : ∀ p ∈ rest, p.1 ≠ d ∧ p.2 ≠ d :=
        fun p hpMem => hdNe p (List.mem_cons_of_mem _ hpMem)
      have hkKey0 : DictKeyCPString a0.heap keyCP k :=
        hkeys0 (k, v) (by simp)
      have hcp : ∀ p ∈ es0, a0.heap.keyEqualB p.1 k =
          decide (keyCP p.1 = keyCP k) := by
        intro p hpEs
        obtain ⟨cb, hlookb, sk, hobjb, hcpb⟩ := hEsKeys0 p hpEs
        obtain ⟨ck, hlookk, sk2, hobjk, hcpk⟩ := hkKey0
        rw [Heap.keyEqualB_of_lookup_some_some hlookb hlookk, hobjb, hobjk]
        simp [PyObject.keyEqualB, hcpb, hcpk]
      have hstep := dictUpsert_lookup_entry_eq (s := a0) (d := d)
        (k := k) (v := v) (es := es0) (c := c0) (keyCP := keyCP)
        hdCell0 hdObj0 hEsNeD0 hcp
      obtain ⟨rK, outK, hpostSet⟩ := hset
      have hs1eq : a1 = a0.dictUpsert d k v := by
        unfold dictSetItemKnownHash at hpostSet
        dsimp only at hpostSet
        obtain ⟨_, hDict⟩ := hpostSet
        simpa [DictSetPost] using hDict
      obtain ⟨c1, hlook1_0, hobj1⟩ := hstep
      have hlook1 : a1.heap.lookup d = some c1 := by
        rw [hs1eq]
        exact hlook1_0
      have hs2eq : a2 = (a1.releaseOne k).releaseOne v := hrel.k_then_v
      have hlook2 : a2.heap.lookup d = some c1 := by
        have hdk : d ≠ k := fun h => hkNeD h.symm
        have hdv : d ≠ v := fun h => hvNeD h.symm
        calc a2.heap.lookup d
            = ((a1.releaseOne k).releaseOne v).heap.lookup d := by rw [hs2eq]
          _ = (((a1.heap.dropEdge k).dropEdge v).lookup d) := rfl
          _ = (a1.heap.dropEdge k).lookup d := by
                rw [Heap.lookup_dropEdge_of_ne (h := a1.heap.dropEdge k)
                  (o := v) (x := d) hdv]
          _ = a1.heap.lookup d := by
                rw [Heap.lookup_dropEdge_of_ne (h := a1.heap)
                  (o := k) (x := d) hdk]
          _ = some c1 := hlook1
      let es1 : List (ObjId × ObjId) := upsertDictEntry keyCP es0 (k, v)
      have hobj1' : c1.obj = .dict es1 := hobj1
      have hcountRest : ∀ x, (pairIds rest).occurs x ≤ a2.owned.occurs x :=
        pairIds_rest_occurs_le_cp (s := a0) (t := a2) (k := k) (v := v)
          (rest := rest) hp.occ_eq hcount
      have hs2 : Invocation.MultiSafe S a2 := hp.multiSafe
      have hkeys2 : ∀ p ∈ rest, DictKeyCPString a2.heap keyCP p.1 := by
        intro p hpMem
        have hp1mem : p.1 ∈ pairIds rest :=
          mem_pairIds_iff_cp.mpr ⟨p, hpMem, Or.inl rfl⟩
        have hpos := List.occurs_pos_of_mem hp1mem
        have hle := hcountRest p.1
        have hown : p.1 ∈ a2.owned := list_mem_of_occurs_pos_cp (by omega)
        have hlive : a2.heap.live p.1 = true :=
          List.all_eq_true.mp hs2.2.2.1 p.1 hown
        obtain ⟨ca2, hlook2a⟩ := exists_lookup_of_live_cp hlive
        have hxd : p.1 ≠ d := (hdNeRest p hpMem).1
        have hback := upsertRelease_lookup_obj_backward_cp
          (a0 := a0) (a1 := a1) (a2 := a2) (d := d) (k := k) (v := v)
          (x := p.1) hs1eq hs2eq hxd hlook2a
        have hkey0 : DictKeyCPString a0.heap keyCP p.1 :=
          hkeys0 p (List.mem_cons_of_mem _ hpMem)
        exact dictKeyCPString_of_backward_cp hkey0 hlook2a hback
      have hEsNeD1 : ∀ p ∈ es1, p.1 ≠ d ∧ p.2 ≠ d := by
        intro p hpEs
        have hparts := upsertDictEntry_mem_parts hpEs
        constructor
        · rcases hparts.1 with hm | hkp
          · obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hm
            have hqne := (hEsNeD0 q hq).1
            intro hEq
            exact hqne (hqf.trans hEq)
          · intro hEq
            exact hkNeD (hkp.symm.trans hEq)
        · rcases hparts.2 with hm | hvp
          · obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hm
            have hqne := (hEsNeD0 q hq).2
            intro hEq
            exact hqne (hqf.trans hEq)
          · intro hEq
            exact hvNeD (hvp.symm.trans hEq)
      have hEsKeys1_a0 : ∀ p ∈ es1, DictKeyCPString a0.heap keyCP p.1 := by
        intro p hpEs
        rcases (upsertDictEntry_mem_parts hpEs).1 with hm | hkp
        · obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hm
          have hqKey := hEsKeys0 q hq
          rw [← hqf]
          exact hqKey
        · rw [hkp]
          exact hkKey0
      have hEsKeys2 : ∀ p ∈ es1, DictKeyCPString a2.heap keyCP p.1 := by
        intro p hpEs
        have hlive : a2.heap.live p.1 = true := by
          have hmemCell : (d, c1) ∈ a2.heap := Heap.mem_of_lookup hlook2
          have hdict := List.all_eq_true.mp
            (Heap.WellFormed.dict_live hs2.1) (d, c1) hmemCell
          have hdict' : es1.all (fun q =>
              a2.heap.live q.1 && a2.heap.live q.2) = true := by
            simpa [hobj1', PyObject.dictEntries] using hdict
          have hall := List.all_eq_true.mp hdict' p hpEs
          exact (Bool.and_eq_true_iff.mp hall).1
        obtain ⟨ca2, hlook2a⟩ := exists_lookup_of_live_cp hlive
        have hxd : p.1 ≠ d := (hEsNeD1 p hpEs).1
        have hback := upsertRelease_lookup_obj_backward_cp
          (a0 := a0) (a1 := a1) (a2 := a2) (d := d) (k := k) (v := v)
          (x := p.1) hs1eq hs2eq hxd hlook2a
        exact dictKeyCPString_of_backward_cp (hEsKeys1_a0 p hpEs) hlook2a hback
      obtain ⟨cf, hlookf, hobjf⟩ :=
        ih keyCP es1 c1 hcountRest hdNeRest houtRest hkeys2 hEsKeys2 hEsNeD1
          hlook2 hobj1'
      refine ⟨cf, hlookf, ?_⟩
      rw [hobjf]
      simp only [List.foldl_cons] <;> rfl
  | hashFail a0 a1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro keyCP es0 c0 hcount hdNe hout hkeys0 hEsKeys0 hEsNeD0 hdCell0 hdObj0
      simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
        List.nil_append] at hout
      injection hout with hfirst _
      cases hfirst
  | setFail a0 a1 k v rest hh rK outK e hpostSet hp =>
      intro keyCP es0 c0 hcount hdNe hout hkeys0 hEsKeys0 hEsNeD0 hdCell0 hdObj0
      simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
        List.nil_append] at hout
      injection hout with hfirst _
      cases hfirst

/-- Non-dict cell payloads are preserved backward across a successful loop:
every cell still present at the end existed in the start state with the same
object. -/
theorem dictLoopTrace_lookup_obj_backward
    {E : Env} {S : Singletons} {d : ObjId}
    {s0 sf : Invocation} {pairs : List (ObjId × ObjId)}
    {out : List (Option ObjId)}
    (h : DictLoopTrace E S d s0 pairs sf out) :
    ∀ x : ObjId, x ≠ d → ∀ c : HeapObject,
      sf.heap.lookup x = some c →
      ∃ c0 : HeapObject, s0.heap.lookup x = some c0 ∧ c.obj = c0.obj := by
  induction h with
  | nil s =>
      intro x hxd c hx
      exact ⟨c, hx, rfl⟩
  | success a0 a1 a2 af k v cached hh rest outRest hcache hhash hpre hset hrel
      hp hr ih =>
      intro x hxd c hx
      obtain ⟨rK, outK, hpostSet⟩ := hset
      have hs1eq : a1 = a0.dictUpsert d k v := by
        unfold dictSetItemKnownHash at hpostSet
        dsimp only at hpostSet
        obtain ⟨_, hDict⟩ := hpostSet
        simpa [DictSetPost] using hDict
      have hs2eq : a2 = (a1.releaseOne k).releaseOne v := hrel.k_then_v
      obtain ⟨ca2, hlook2, hobj2⟩ := ih x hxd c hx
      obtain ⟨c0, hlook0, hobj0⟩ := upsertRelease_lookup_obj_backward_cp
        (a0 := a0) (a1 := a1) (a2 := a2) (d := d) (k := k) (v := v)
        (x := x) hs1eq hs2eq hxd hlook2
      exact ⟨c0, hlook0, hobj2.trans hobj0⟩
  | hashFail a0 a1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro x hxd c hx
      unfold objectHash at hpostHash
      dsimp only at hpostHash
      obtain ⟨-, -, -, hs1eq⟩ := hpostHash
      have hxDrop : (a1.heap.dropEdge d).lookup x = some c := by
        simpa [Invocation.releaseOne] using hx
      have hx1 : a1.heap.lookup x = some c := by
        rw [Heap.lookup_dropEdge_of_ne (h := a1.heap) (o := d) (x := x) hxd]
          at hxDrop
        exact hxDrop
      rw [hs1eq] at hx1
      have hx0 : a0.heap.lookup x = some c := by
        simpa [Invocation.raise] using hx1
      exact ⟨c, hx0, rfl⟩
  | setFail a0 a1 k v rest hh rK outK e hpostSet hp =>
      intro x hxd c hx
      unfold dictSetItemKnownHash at hpostSet
      dsimp only at hpostSet
      obtain ⟨-, -, -, hs1eq⟩ := hpostSet
      have hxDrop : (a1.heap.dropEdge d).lookup x = some c := by
        simpa [Invocation.releaseOne] using hx
      have hx1 : a1.heap.lookup x = some c := by
        rw [Heap.lookup_dropEdge_of_ne (h := a1.heap) (o := d) (x := x) hxd]
          at hxDrop
        exact hxDrop
      rw [hs1eq] at hx1
      have hx0 : a0.heap.lookup x = some c := by
        simpa [Invocation.raise] using hx1
      exact ⟨c, hx0, rfl⟩

/-- The pair ids of a slot split are distinct from a fresh dict id outside the
input owned set. -/
private theorem dictPairIds_ne_of_slots
    {slots : List (Option ObjId)} {sp : DictSlotSplit slots}
    {s : Invocation} {d : ObjId}
    (hcount : ∀ x, (dictSlotIds slots).occurs x ≤ s.owned.occurs x)
    (hfresh : d ∉ s.owned) :
    ∀ p ∈ sp.pairs, p.1 ≠ d ∧ p.2 ≠ d := by
  intro p hp
  have hlive1 : some p.1 ∈ livePairSlots sp.pairs := by
    unfold livePairSlots
    exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have hlive2 : some p.2 ∈ livePairSlots sp.pairs := by
    unfold livePairSlots
    exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have hmem1 : p.1 ∈ dictSlotIds slots := by
    unfold dictSlotIds
    apply List.mem_filterMap.mpr
    refine ⟨some p.1, ?_, rfl⟩
    rw [sp.split]
    exact List.mem_append.mpr (Or.inl hlive1)
  have hmem2 : p.2 ∈ dictSlotIds slots := by
    unfold dictSlotIds
    apply List.mem_filterMap.mpr
    refine ⟨some p.2, ?_, rfl⟩
    rw [sp.split]
    exact List.mem_append.mpr (Or.inl hlive2)
  have hpos1 := List.occurs_pos_of_mem hmem1
  have hle1 := hcount p.1
  have hpos2 := List.occurs_pos_of_mem hmem2
  have hle2 := hcount p.2
  have hin1 : p.1 ∈ s.owned := list_mem_of_occurs_pos_cp (by omega)
  have hin2 : p.2 ∈ s.owned := list_mem_of_occurs_pos_cp (by omega)
  exact ⟨fun h => hfresh (h ▸ hin1), fun h => hfresh (h ▸ hin2)⟩

private theorem pairIds_occurs_le_dictSlotIds_cp
    {slots : List (Option ObjId)} (sp : DictSlotSplit slots) (x : ObjId) :
    (pairIds sp.pairs).occurs x ≤ (dictSlotIds slots).occurs x := by
  have hslotsEq : dictSlotIds slots =
      pairIds sp.pairs ++ dictSlotIds sp.tail := by
    have h := congrArg dictSlotIds sp.split
    rw [dictSlotIds_append_cp, dictSlotIds_livePairSlots_cp] at h
    exact h
  rw [hslotsEq, list_occurs_append_cp]
  omega

/-- Instantiating the loop trace theorem on one successful `newDictFromRefs`
branch, with arbitrary key code-point map matching the input key cells. -/
theorem newDictFromRefs_success_entries_of_branch
    {S : Singletons} {E : Env} {s : Invocation}
    {slots : List (Option ObjId)} {sp : DictSlotSplit slots}
    {d : ObjId} {t0 t' : Invocation}
    (hcount : ∀ x, (dictSlotIds slots).occurs x ≤ s.owned.occurs x)
    (hcre : NewDictCreationPost E s sp.pairs d t0)
    (htrace : DictLoopTrace E S d t0 sp.pairs t'
      (clearedPairsSlots sp.pairs))
    (htMulti : Invocation.MultiSafe S t')
    (keyCP : ObjId → List Nat)
    (hkeysCP : ∀ p ∈ sp.pairs, DictKeyCPString s.heap keyCP p.1) :
    ∃ cf : HeapObject,
      t'.heap.lookup d = some cf ∧
      cf.obj = .dict (dictEntriesUpsert keyCP sp.pairs) ∧
      (∀ p ∈ dictEntriesUpsert keyCP sp.pairs, p.1 ≠ d ∧ p.2 ≠ d) ∧
      (∀ x : ObjId, x ≠ d → ∀ cx : HeapObject,
        t'.heap.lookup x = some cx →
        ∃ c0 : HeapObject, s.heap.lookup x = some c0 ∧ cx.obj = c0.obj) ∧
      (∀ p ∈ dictEntriesUpsert keyCP sp.pairs,
        ∃ sk : PyStr, keyCP p.1 = sk.codePoints ∧
          ∃ ck : HeapObject, t'.heap.lookup p.1 = some ck ∧
            ck.obj = .str sk) := by
  have ht0 : t0 = s.alloc d (.dict []) := by
    rcases hcre.1 with ⟨_, out, hpost⟩ | ⟨_, out, hpost⟩
    · unfold dictNew at hpost
      dsimp only at hpost
      obtain ⟨⟨o, hr, hfreshO, hownO, hborO, htO⟩, hout⟩ := hpost
      have hdo : d = o := by
        cases hr
        rfl
      rw [← hdo] at htO
      exact htO
    · unfold dictNewPresized at hpost
      dsimp only at hpost
      obtain ⟨⟨o, hr, hfreshO, hownO, hborO, htO⟩, hout⟩ := hpost
      have hdo : d = o := by
        cases hr
        rfl
      rw [← hdo] at htO
      exact htO
  have hdNe : ∀ p ∈ sp.pairs, p.1 ≠ d ∧ p.2 ≠ d :=
    dictPairIds_ne_of_slots (slots := slots) (sp := sp) (s := s) (d := d)
      hcount hcre.2.2.1
  have hcountT0 : ∀ x, (pairIds sp.pairs).occurs x ≤ t0.owned.occurs x := by
    intro x
    rw [hcre.2.1]
    by_cases hxd : x = d
    · subst x
      have hnotD : d ∉ pairIds sp.pairs := by
        intro hmem
        obtain ⟨p, hp, hpEq⟩ := mem_pairIds_iff_cp.mp hmem
        have hpne := hdNe p hp
        rcases hpEq with hEq | hEq
        · exact hpne.1 hEq.symm
        · exact hpne.2 hEq.symm
      have hz := List.occurs_eq_zero_of_not_mem hnotD
      rw [hz, List.occurs_cons, if_pos rfl]
      omega
    · have hdne : ¬ d = x := fun h => hxd h.symm
      rw [List.occurs_cons, if_neg hdne, Nat.zero_add]
      exact Nat.le_trans (pairIds_occurs_le_dictSlotIds_cp sp x) (hcount x)
  have hkeysT0 : ∀ p ∈ sp.pairs, DictKeyCPString t0.heap keyCP p.1 := by
    intro p hp
    obtain ⟨ck, hlook, sk, hobj, hcp⟩ := hkeysCP p hp
    have hne := (hdNe p hp).1
    refine ⟨ck, ?_, sk, hobj, hcp⟩
    rw [ht0]
    exact alloc_lookup_of_some_cp hne hlook
  have hcell0 : ∃ c0 : HeapObject, t0.heap.lookup d = some c0 ∧
      c0.obj = .dict [] := hcre.2.2.2
  obtain ⟨c0, hlookC0, hobjC0⟩ := hcell0
  obtain ⟨cf, hlookf, hobjf⟩ :=
    dictLoopTrace_dictCell_entries
      (E := E) (S := S) (d := d) (s0 := t0) (sf := t') (pairs := sp.pairs)
      (out := clearedPairsSlots sp.pairs) htrace keyCP [] c0
      hcountT0 hdNe rfl hkeysT0 (by intro p hp; cases hp) (by intro p hp; cases hp)
      hlookC0 hobjC0
  have hfold : (sp.pairs.foldl
      (fun acc p => upsertDictEntry keyCP acc p) []) =
      dictEntriesUpsert keyCP sp.pairs := rfl
  refine ⟨cf, hlookf, ?_, ?_, ?_, ?_⟩
  · rw [hobjf, hfold]
  · intro p hp
    have hparts := dictEntriesUpsert_mem_parts hp
    constructor
    · obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hparts.1
      have hqne := (hdNe q hq).1
      intro hEq
      exact hqne (hqf.trans hEq)
    · obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hparts.2
      have hqne := (hdNe q hq).2
      intro hEq
      exact hqne (hqf.trans hEq)
  · intro x hxd cx hx
    obtain ⟨ct0, hlookt0, hobjt0⟩ :=
      (dictLoopTrace_lookup_obj_backward (E := E) (S := S) (d := d)
        (s0 := t0) (sf := t') (pairs := sp.pairs)
        (out := clearedPairsSlots sp.pairs) htrace) x hxd cx hx
    rw [ht0] at hlookt0
    unfold Invocation.alloc at hlookt0
    cases hl : s.heap.lookup x with
    | none =>
        rw [Heap.lookup_append_of_none hl] at hlookt0
        rw [if_neg hxd] at hlookt0
        cases hlookt0
    | some cs =>
        rw [Heap.lookup_append_of_some hl] at hlookt0
        injection hlookt0 with hEq
        exact ⟨cs, rfl, by
          calc cx.obj = ct0.obj := hobjt0
            _ = cs.obj := congrArg HeapObject.obj hEq.symm⟩
  · intro p hp
    have hparts := dictEntriesUpsert_mem_parts hp
    obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hparts.1
    obtain ⟨ckS, hlookS, sk, hobjS, hcpS⟩ := hkeysCP q hq
    have hpf : p.1 = q.1 := hqf.symm
    have hcpP : keyCP p.1 = sk.codePoints := by
      rw [hpf]
      exact hcpS
    have hne : p.1 ≠ d := by
      rw [hpf]
      exact (hdNe q hq).1
    have hmemCell : (d, cf) ∈ t'.heap := Heap.mem_of_lookup hlookf
    have hdict := List.all_eq_true.mp
      (Heap.WellFormed.dict_live htMulti.1) (d, cf) hmemCell
    have hdict' : (dictEntriesUpsert keyCP sp.pairs).all
        (fun r => t'.heap.live r.1 && t'.heap.live r.2) = true := by
      simpa [hobjf, hfold, PyObject.dictEntries] using hdict
    have hliveBoth := List.all_eq_true.mp hdict' p hp
    have hlive := (Bool.and_eq_true_iff.mp hliveBoth).1
    obtain ⟨ckF, hlookF⟩ := exists_lookup_of_live_cp hlive
    have hlookS' : s.heap.lookup p.1 = some ckS := by
      rw [hpf]
      exact hlookS
    obtain ⟨ct0, hlookt0, hobjt0⟩ :=
      (dictLoopTrace_lookup_obj_backward (E := E) (S := S) (d := d)
        (s0 := t0) (sf := t') (pairs := sp.pairs)
        (out := clearedPairsSlots sp.pairs) htrace) p.1 hne ckF hlookF
    rw [ht0] at hlookt0
    unfold Invocation.alloc at hlookt0
    rw [Heap.lookup_append_of_some hlookS'] at hlookt0
    injection hlookt0 with hEqCell
    have hObj : ckF.obj = .str sk := by
      calc ckF.obj = ct0.obj := hobjt0
        _ = ckS.obj := congrArg HeapObject.obj hEqCell.symm
        _ = .str sk := hobjS
    exact ⟨sk, hcpP, ckF, hlookF, hObj⟩

/-- Success-branch wrapper hiding the trace/creation witnesses.  The key code
point map is `heapKeyCodePoints s.heap` (the code points of the input string
cell); only the success branch is covered. -/
theorem newDictFromRefs_success_content
    {S : Singletons} {E : Env} {s t : Invocation}
    {slots outSlots : List (Option ObjId)} {d : ObjId}
    (hs : Invocation.MultiSafe S s)
    (hcount : ∀ x, (dictSlotIds slots).occurs x ≤ s.owned.occurs x)
    (hden : newDictFromRefsDenotes S E s slots (.newRef d) t outSlots) :
    ∃ sp : DictSlotSplit slots, ∃ t0 t' : Invocation, ∃ cf : HeapObject,
      Invocation.MultiSafe S t' ∧
      t = t' ∧
      outSlots = clearedSlots sp.pairs sp.tail ∧
      t'.heap.lookup d = some cf ∧
      cf.obj = .dict (dictEntriesUpsert (fun o => heapKeyCodePoints s.heap o)
        sp.pairs) ∧
      (∀ p ∈ dictEntriesUpsert (fun o => heapKeyCodePoints s.heap o) sp.pairs,
        p.1 ≠ d ∧ p.2 ≠ d) ∧
      (∀ x : ObjId, x ≠ d → ∀ cx : HeapObject,
        t'.heap.lookup x = some cx →
        ∃ c0 : HeapObject, s.heap.lookup x = some c0 ∧ cx.obj = c0.obj) ∧
      (∀ p ∈ dictEntriesUpsert (fun o => heapKeyCodePoints s.heap o) sp.pairs,
        ∃ sk : PyStr, heapKeyCodePoints s.heap p.1 = sk.codePoints ∧
          ∃ ck : HeapObject, t'.heap.lookup p.1 = some ck ∧
            ck.obj = .str sk) := by
  have hcontract := newDictFromRefs_contract (S := S) (E := E)
    (s := s) (t := t) (slots := slots) (outSlots := outSlots)
    (r := .newRef d) hs hcount hden
  have htMulti : Invocation.MultiSafe S t := hcontract.1
  rcases hden with ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d0, t0, t', out, hcre, hpairs, htrace, hr, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k, v, d0, t0, t', hsplit, hcre, hpairs, htrace, hr, ht,
      houtSlots⟩
  · unfold dictNew at hpostErr
    dsimp only at hpostErr
    obtain ⟨hrnull, -, -, -⟩ := hpostErr
    cases hrnull
  · unfold dictNewPresized at hpostErr
    dsimp only at hpostErr
    obtain ⟨hrnull, -, -, -⟩ := hpostErr
    cases hrnull
  · have hd0 : d0 = d := by
      cases hr
      rfl
    subst d0
    have htEq : t = t' := ht
    have hkeysPair : ∀ p ∈ sp.pairs,
        DictKeyCPString s.heap (fun o => heapKeyCodePoints s.heap o) p.1 := by
      intro p hp
      obtain ⟨ck, hlook, sk, hobj⟩ := hpairs p hp
      refine ⟨ck, hlook, sk, hobj, ?_⟩
      change heapKeyCodePoints s.heap p.1 = sk.codePoints
      simp only [heapKeyCodePoints, hlook, hobj] <;> rfl
    have ht'Multi : Invocation.MultiSafe S t' := by
      rw [← htEq]
      exact htMulti
    have hres := newDictFromRefs_success_entries_of_branch
      (S := S) (E := E) (s := s) (slots := slots) (sp := sp)
      (d := d) (t0 := t0) (t' := t') hcount hcre htrace ht'Multi
      (fun o => heapKeyCodePoints s.heap o) hkeysPair
    obtain ⟨cf, hlookf, hobjf, hneD, hback, hstrings⟩ := hres
    refine ⟨sp, t0, t', cf, ht'Multi, htEq, ?_, hlookf, hobjf, hneD, hback,
      hstrings⟩
    exact houtSlots
  · cases hr

end Zjson.ParserProof.FusedRefinement
