/-
Ownership transfer on the logical heap: list append, dict insert, dict
replace and the key cache.  A container holds its children as heap edges, not
as invocation-owned handles, so every transfer is a count update on the child
plus the matching edge in the container cell.  The laws below preserve the
invocation invariant across those transfers.
-/
import Zjson.CPython.Refcount

set_option autoImplicit false

namespace Zjson.CPython

/-! ### D15 — ownership-transfer definitions -/

/-- Replace the first entry whose key id is `k` by `(k, v)`, returning the old
value; when no entry has key id `k`, append `(k, v)` and return `none`. -/
def List.replaceKey (es : List (ObjId × ObjId)) (k v : ObjId) :
    List (ObjId × ObjId) × Option ObjId :=
  match es with
  | [] => ([(k, v)], none)
  | (k', v') :: rest =>
      if k' = k then ((k, v) :: rest, some v')
      else
        let p := List.replaceKey rest k v
        ((k', v') :: p.1, p.2)

/-- Append one child edge to a list cell and take the matching reference. -/
def Heap.appendItem (h : Heap) (l item : ObjId) : Heap :=
  (h.modify l (fun e =>
      match e.obj with
      | .list xs => { e with obj := .list (xs ++ [item]) }
      | _ => e)).incRef item

/-- Insert a dict entry and take the matching references to key and value. -/
def Heap.dictInsert (h : Heap) (d k v : ObjId) : Heap :=
  ((h.modify d (fun e =>
      match e.obj with
      | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
      | _ => e)).incRef k).incRef v

/-- Replace the first entry with key id `k`, taking a reference to the new
value and dropping the old value's edge. -/
def Heap.dictReplace (h : Heap) (d k v : ObjId) : Heap :=
  match h.lookup d with
  | none => h
  | some c =>
      match c.obj with
      | .dict es =>
          let p := List.replaceKey es k v
          let h1 := h.modify d (fun e => { e with obj := .dict p.1 })
          let h2 := match p.2 with
                    | none => h1.incRef k
                    | some _ => h1
          match p.2 with
          | none => h2.incRef v
          | some ov => (h2.incRef v).dropEdge ov
      | _ => h

/-- Container growth changes no invocation reference set. -/
def Invocation.appendItem (s : Invocation) (l item : ObjId) : Invocation :=
  { s with heap := s.heap.appendItem l item }

def Invocation.dictInsert (s : Invocation) (d k v : ObjId) : Invocation :=
  { s with heap := s.heap.dictInsert d k v }

def Invocation.dictReplace (s : Invocation) (d k v : ObjId) : Invocation :=
  { s with heap := s.heap.dictReplace d k v }

/-- The key cache takes its own owned reference. -/
def Invocation.cacheKey (s : Invocation) (k : ObjId) : Invocation :=
  s.acquire k

/-! ### Helper lemmas -/

theorem Heap.lookup_modify_map (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    (x : ObjId) :
    (h.modify o f).lookup x = (h.lookup x).map (fun e => if x = o then f e else e) := by
  by_cases hx : x = o
  · subst hx
    rw [Heap.lookup_modify_self]
    cases h.lookup x <;> simp
  · rw [Heap.lookup_modify_of_ne h o f hx]
    cases hl : h.lookup x with
    | none => simp
    | some e => simp [hx]

theorem Heap.lookup_modify_map_some (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    {x : ObjId} {e : HeapObject} (hl : h.lookup x = some e) :
    (h.modify o f).lookup x = some (if x = o then f e else e) := by
  rw [Heap.lookup_modify_map, hl]
  simp

theorem Heap.lookup_incRef_map (h : Heap) (o x : ObjId) :
    (h.incRef o).lookup x =
      (h.lookup x).map (fun e => if x = o then { e with refcnt := e.refcnt + 1 } else e) := by
  unfold Heap.incRef
  exact Heap.lookup_modify_map h o (fun e => { e with refcnt := e.refcnt + 1 }) x

theorem Heap.lookup_incRef_map_some (h : Heap) (o x : ObjId) {e : HeapObject}
    (hl : h.lookup x = some e) :
    (h.incRef o).lookup x =
      some (if x = o then { e with refcnt := e.refcnt + 1 } else e) := by
  rw [Heap.lookup_incRef_map, hl]
  simp

theorem Heap.lookup_dropEdge_of_ne (h : Heap) {o x : ObjId} (hne : x ≠ o) :
    (h.dropEdge o).lookup x = h.lookup x := by
  unfold Heap.dropEdge
  cases hl : h.lookup o with
  | none => simp
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · by_cases hle : e.refcnt ≤ 1
        · simp only [himm, hle, if_false, if_true]
          exact Heap.lookup_eraseId_of_ne h hne
        · simp only [himm, hle, if_false, if_true]
          unfold Heap.decRef
          exact Heap.lookup_modify_of_ne h o _ hne

theorem Heap.all_modify_of_all {h : Heap} {o : ObjId} {f : HeapObject → HeapObject}
    {p : ObjId × HeapObject → Bool} (hp : h.all p = true)
    (hloc : ∀ e, e ∈ h → e.1 = o → p (e.1, f e.2) = true) :
    (h.modify o f).all p = true := by
  induction h with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨i, e⟩ := q
      simp only [Heap.modify]
      by_cases hio : i = o
      · rw [if_pos hio]
        rw [List.all_cons] at hp ⊢
        rw [Bool.and_eq_true] at hp ⊢
        exact ⟨hloc (i, e) (by simp) hio, hp.2⟩
      · rw [if_neg hio]
        rw [List.all_cons] at hp ⊢
        rw [Bool.and_eq_true] at hp ⊢
        refine ⟨hp.1, ih hp.2 ?_⟩
        intro e' he' heq
        exact hloc e' (by simp [he']) heq

theorem Heap.all_incRef_of_all {h : Heap} {o : ObjId} {p : ObjId × HeapObject → Bool}
    (hp : h.all p = true)
    (hloc : ∀ e, e ∈ h → e.1 = o → p (e.1, { e.2 with refcnt := e.2.refcnt + 1 }) = true) :
    (h.incRef o).all p = true := by
  unfold Heap.incRef
  exact Heap.all_modify_of_all hp hloc

theorem Heap.modify_congr_of_lookup {h : Heap} {o : ObjId}
    {f g : HeapObject → HeapObject} {c : HeapObject}
    (hl : h.lookup o = some c) (hfg : f c = g c) :
    h.modify o f = h.modify o g := by
  induction h with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨i, e⟩ := q
      by_cases hio : i = o
      · simp only [Heap.lookup] at hl
        rw [if_pos hio] at hl
        have hec : e = c := Option.some.inj hl
        simp only [Heap.modify]
        rw [if_pos hio, if_pos hio]
        rw [hec, hfg]
      · simp only [Heap.lookup] at hl
        rw [if_neg hio] at hl
        simp only [Heap.modify]
        rw [if_neg hio, if_neg hio]
        rw [ih hl]

/-- `keyEqualB` reads only the looked-up object; a successful lookup pins the
left object. -/
theorem Heap.keyEqualB_of_lookup_some_some {h : Heap} {a b : ObjId}
    {ea eb : HeapObject} (ha : h.lookup a = some ea) (hb : h.lookup b = some eb) :
    h.keyEqualB a b = ea.obj.keyEqualB eb.obj := by
  unfold Heap.keyEqualB
  rw [ha, hb]

/-- A list-typed replacement of one cell leaves key identity unchanged: a list
object is never key-equal. -/
theorem Heap.keyEqualB_modify_list (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    {c : HeapObject} (hl : h.lookup o = some c) {xs : List ObjId} (hc : c.obj = .list xs)
    {ys : List ObjId} (hf : (f c).obj = .list ys) (a b : ObjId) :
    (h.modify o f).keyEqualB a b = h.keyEqualB a b := by
  unfold Heap.keyEqualB
  rw [Heap.lookup_modify_as h o a f, Heap.lookup_modify_as h o b f]
  cases hla : h.lookup a with
  | none => rfl
  | some ea =>
      cases hlb : h.lookup b with
      | none => rfl
      | some eb =>
          change (if a = o then f ea else ea).obj.keyEqualB
              (if b = o then f eb else eb).obj = ea.obj.keyEqualB eb.obj
          by_cases ha : a = o
          · have hea : ea = c := by
              rw [ha] at hla
              rw [hl] at hla
              exact (Option.some.inj hla).symm
            by_cases hb : b = o
            · have heb : eb = c := by
                rw [hb] at hlb
                rw [hl] at hlb
                exact (Option.some.inj hlb).symm
              rw [if_pos ha, if_pos hb, hea, heb, hf, hc]
              simp [PyObject.keyEqualB_list_left]
            · rw [if_pos ha, if_neg hb, hea, hf, hc]
              simp [PyObject.keyEqualB_list_left]
          · by_cases hb : b = o
            · have heb : eb = c := by
                rw [hb] at hlb
                rw [hl] at hlb
                exact (Option.some.inj hlb).symm
              rw [if_neg ha, if_pos hb, heb, hf, hc]
              simp [PyObject.keyEqualB_list_right]
            · rw [if_neg ha, if_neg hb]

/-- The dict analogue of `Heap.keyEqualB_modify_list`. -/
theorem Heap.keyEqualB_modify_dict (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    {c : HeapObject} (hl : h.lookup o = some c) {es : List (ObjId × ObjId)}
    (hc : c.obj = .dict es) {es' : List (ObjId × ObjId)} (hf : (f c).obj = .dict es')
    (a b : ObjId) :
    (h.modify o f).keyEqualB a b = h.keyEqualB a b := by
  unfold Heap.keyEqualB
  rw [Heap.lookup_modify_as h o a f, Heap.lookup_modify_as h o b f]
  cases hla : h.lookup a with
  | none => rfl
  | some ea =>
      cases hlb : h.lookup b with
      | none => rfl
      | some eb =>
          change (if a = o then f ea else ea).obj.keyEqualB
              (if b = o then f eb else eb).obj = ea.obj.keyEqualB eb.obj
          by_cases ha : a = o
          · have hea : ea = c := by
              rw [ha] at hla
              rw [hl] at hla
              exact (Option.some.inj hla).symm
            by_cases hb : b = o
            · have heb : eb = c := by
                rw [hb] at hlb
                rw [hl] at hlb
                exact (Option.some.inj hlb).symm
              rw [if_pos ha, if_pos hb, hea, heb, hf, hc]
              simp [PyObject.keyEqualB_dict_left]
            · rw [if_pos ha, if_neg hb, hea, hf, hc]
              simp [PyObject.keyEqualB_dict_left]
          · by_cases hb : b = o
            · have heb : eb = c := by
                rw [hb] at hlb
                rw [hl] at hlb
                exact (Option.some.inj hlb).symm
              rw [if_neg ha, if_pos hb, heb, hf, hc]
              simp [PyObject.keyEqualB_dict_right]
            · rw [if_neg ha, if_neg hb]

theorem Heap.keysDistinct_congr_keyEqualB {h h' : Heap} {es : List (ObjId × ObjId)}
    (hke : ∀ a b, h'.keyEqualB a b = h.keyEqualB a b) :
    h'.keysDistinct es = h.keysDistinct es := by
  unfold Heap.keysDistinct
  apply List.all_congr_mem
  intro p _
  apply List.all_congr_mem
  intro q _
  by_cases hpq : p.1 = q.1
  · rw [if_pos hpq, if_pos hpq]
  · rw [if_neg hpq, if_neg hpq, hke p.1 q.1]

theorem List.filter_append_singleton_self (xs : List ObjId) (a : ObjId) :
    (xs ++ [a]).filter (fun c => decide (c = a)) =
      xs.filter (fun c => decide (c = a)) ++ [a] := by
  rw [List.filter_append]
  simp

theorem List.length_filter_append_singleton_self (xs : List ObjId) (a : ObjId) :
    ((xs ++ [a]).filter (fun c => decide (c = a))).length =
      (xs.filter (fun c => decide (c = a))).length + 1 := by
  rw [List.filter_append_singleton_self]
  simp

theorem List.filter_append_singleton_of_ne (xs : List ObjId) {a x : ObjId} (hne : a ≠ x) :
    (xs ++ [a]).filter (fun c => decide (c = x)) =
      xs.filter (fun c => decide (c = x)) := by
  rw [List.filter_append]
  have hnil : [a].filter (fun c : ObjId => decide (c = x)) = [] := by
    rw [List.filter_cons_of_neg]
    · rfl
    · simp [hne]
  rw [hnil, List.append_nil]

theorem PyObject.children_dict_append (es : List (ObjId × ObjId)) (k v : ObjId) :
    PyObject.children (.dict (es ++ [(k, v)])) = PyObject.children (.dict es) ++ [k, v] := by
  simp [PyObject.children, List.flatMap_append]

theorem List.length_filter_pair (k v x : ObjId) :
    ([k, v].filter (fun c => decide (c = x))).length =
      (if x = k then 1 else 0) + (if x = v then 1 else 0) := by
  rw [List.filter_cons]
  by_cases hkx : decide (k = x) = true
  · have hk : k = x := of_decide_eq_true hkx
    have hxk : x = k := hk.symm
    rw [if_pos hkx, if_pos hxk, List.filter_cons]
    by_cases hvx : decide (v = x) = true
    · have hv : v = x := of_decide_eq_true hvx
      have hxv : x = v := hv.symm
      rw [if_pos hvx, if_pos hxv]; simp
    · have hxv : ¬ x = v := by
        intro h; exact hvx (by rw [h]; exact decide_eq_true rfl)
      rw [if_neg hvx, if_neg hxv]; simp
  · have hxk : ¬ x = k := by
      intro h; exact hkx (by rw [h]; exact decide_eq_true rfl)
    rw [if_neg hkx, if_neg hxk, List.filter_cons]
    by_cases hvx : decide (v = x) = true
    · have hv : v = x := of_decide_eq_true hvx
      have hxv : x = v := hv.symm
      rw [if_pos hvx, if_pos hxv]; simp
    · have hxv : ¬ x = v := by
        intro h; exact hvx (by rw [h]; exact decide_eq_true rfl)
      rw [if_neg hvx, if_neg hxv]; simp

theorem Heap.appendItem_cell {c : HeapObject} {xs : List ObjId} (hc : c.obj = .list xs)
    (item : ObjId) :
    (match c.obj with
      | .list ys => { c with obj := .list (ys ++ [item]) }
      | _ => c) = { c with obj := .list (xs ++ [item]) } := by
  rw [hc]

theorem Heap.dictInsert_cell {c : HeapObject} {es : List (ObjId × ObjId)}
    (hc : c.obj = .dict es) (k v : ObjId) :
    (match c.obj with
      | .dict es => { c with obj := .dict (es ++ [(k, v)]) }
      | _ => c) = { c with obj := .dict (es ++ [(k, v)]) } := by
  rw [hc]

theorem Heap.edgeCount_modify_of_lookup_add (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) {c : HeapObject} (hl : h.lookup o = some c)
    (x : ObjId) :
    (h.modify o f).edgeCount x +
        (c.obj.children.filter (fun c => decide (c = x))).length =
      h.edgeCount x +
        ((f c).obj.children.filter (fun c => decide (c = x))).length := by
  revert hl
  induction h with
  | nil =>
      intro hl
      simp [Heap.lookup] at hl
  | cons q rest ih =>
      intro hl
      obtain ⟨i, e⟩ := q
      by_cases hio : i = o
      · simp only [Heap.lookup] at hl
        rw [if_pos hio] at hl
        have hec : e = c := Option.some.inj hl
        rw [Heap.modify, if_pos hio]
        rw [hec]
        simp only [Heap.edgeCount, List.map_cons, List.sum_cons]
        omega
      · simp only [Heap.lookup] at hl
        rw [if_neg hio] at hl
        have hrest := ih hl
        simp only [Heap.edgeCount, List.map_cons, List.sum_cons] at hrest ⊢
        rw [Heap.modify, if_neg hio]
        simp only [Heap.edgeCount, List.map_cons, List.sum_cons]
        omega

/-- Well-formedness survives replacing one cell whose payload remains a
container of the same key-identity class, provided the per-cell obligations
for the replaced cell are met. -/
theorem Heap.WellFormed.modify_payload {S : Singletons} {h : Heap} {o : ObjId}
    {f : HeapObject → HeapObject} (hwf : Heap.WellFormed S h)
    {c : HeapObject} (hl : h.lookup o = some c)
    (hke : ∀ a b, (h.modify o f).keyEqualB a b = h.keyEqualB a b)
    (hnoNone : o ≠ S.none) (hnoTrue : o ≠ S.true) (hnoFalse : o ≠ S.false)
    (hwfB : (f c).obj.wellFormedB = true)
    (hpos : 0 < (f c).refcnt ∨ (f c).immortal = true)
    (hnone : (f c).obj = .none → o = S.none ∧ (f c).immortal = true)
    (htrue : (f c).obj = .bool true → o = S.true ∧ (f c).immortal = true)
    (hfalse : (f c).obj = .bool false → o = S.false ∧ (f c).immortal = true)
    (hchild : (f c).obj.children.all (fun x => (h.modify o f).live x) = true)
    (hdict : (f c).obj.dictEntries.all
        (fun p => (h.modify o f).live p.1 && (h.modify o f).live p.2) = true)
    (hkeynodup : ((f c).obj.dictEntries.map Prod.fst).Nodup)
    (hkeys : (h.modify o f).keysDistinct (f c).obj.dictEntries = true) :
    Heap.WellFormed S (h.modify o f) := by
  have hnd : h.objects.Nodup := hwf.objects_nodup
  have cell_eq : ∀ (e : ObjId × HeapObject), e ∈ h → e.1 = o → e.2 = c := by
    intro e he heo
    have hlook := Heap.lookup_eq_some_of_mem hnd he
    rw [heo, hl] at hlook
    exact (Option.some.inj hlook).symm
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
      exact hwfB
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
      exact hpos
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
      exact hnone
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
      exact htrue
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
      exact hfalse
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
      exact hchild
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
      exact hdict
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
      exact hkeynodup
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
      exact hkeys
    · rw [if_neg hio]
      rw [Heap.keysDistinct_congr_keyEqualB hke]
      exact List.all_eq_true.mp hwf.keys_distinct (i, ce) he

/-! ### Ownership-transfer laws -/

theorem appendItem_owned_spec {s : Invocation} {l item : ObjId} :
    (s.appendItem l item).owned = s.owned ∧
    (s.appendItem l item).borrowed = s.borrowed ∧
    (s.appendItem l item).err = s.err ∧
    (s.appendItem l item).heap = s.heap.appendItem l item :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem appendItem_edgeCount {s : Invocation} {l item : ObjId}
    {xs : List ObjId} {c : HeapObject}
    (hl : s.heap.lookup l = some c) (hc : c.obj = .list xs) :
    (s.appendItem l item).heap.edgeCount item = s.heap.edgeCount item + 1 ∧
    (∀ x, x ≠ item →
      (s.appendItem l item).heap.edgeCount x = s.heap.edgeCount x) := by
  constructor
  · have hmod := Heap.edgeCount_modify_of_lookup_add s.heap l
        (fun e => match e.obj with
          | .list ys => { e with obj := .list (ys ++ [item]) }
          | _ => e) hl item
    have hcell := Heap.appendItem_cell hc item
    rw [hcell] at hmod
    have hpre : (({ c with obj := .list (xs ++ [item]) } : HeapObject).obj.children.filter
        (fun c => decide (c = item))).length =
        (c.obj.children.filter (fun c => decide (c = item))).length + 1 := by
      rw [hc]
      simp only [PyObject.children]
      rw [List.length_filter_append_singleton_self]
    rw [hpre] at hmod
    show ((s.heap.modify l (fun e => match e.obj with
          | .list ys => { e with obj := .list (ys ++ [item]) }
          | _ => e)).incRef item).edgeCount item = s.heap.edgeCount item + 1
    rw [Heap.edgeCount_incRef]
    omega
  · intro x hx
    have hmod := Heap.edgeCount_modify_of_lookup_add s.heap l
        (fun e => match e.obj with
          | .list ys => { e with obj := .list (ys ++ [item]) }
          | _ => e) hl x
    have hcell := Heap.appendItem_cell hc item
    rw [hcell] at hmod
    have hpost : (({ c with obj := .list (xs ++ [item]) } : HeapObject).obj.children.filter
        (fun c => decide (c = x))).length =
        (c.obj.children.filter (fun c => decide (c = x))).length := by
      rw [hc]
      simp only [PyObject.children]
      rw [List.filter_append_singleton_of_ne xs (a := item) (x := x) (fun h => hx h.symm)]
    rw [hpost] at hmod
    show ((s.heap.modify l (fun e => match e.obj with
          | .list ys => { e with obj := .list (ys ++ [item]) }
          | _ => e)).incRef item).edgeCount x = s.heap.edgeCount x
    rw [Heap.edgeCount_incRef]
    omega

theorem appendItem_lookup {s : Invocation} {l item : ObjId}
    {xs : List ObjId} {c : HeapObject}
    (hl : s.heap.lookup l = some c) (hc : c.obj = .list xs)
    (hne : item ≠ l) :
    (s.appendItem l item).heap.lookup l =
      some { c with obj := .list (xs ++ [item]) } ∧
    (s.appendItem l item).heap.lookup item =
      (s.heap.lookup item).map (fun e => { e with refcnt := e.refcnt + 1 }) ∧
    (∀ x, x ≠ l → x ≠ item →
      (s.appendItem l item).heap.lookup x = s.heap.lookup x) := by
  have hli : ¬ l = item := fun h => hne h.symm
  constructor
  · show ((s.heap.modify l (fun e => match e.obj with
        | .list ys => { e with obj := .list (ys ++ [item]) }
        | _ => e)).incRef item).lookup l = some { c with obj := .list (xs ++ [item]) }
    have hm : (s.heap.modify l (fun e => match e.obj with
        | .list ys => { e with obj := .list (ys ++ [item]) }
        | _ => e)).lookup l = some (match c.obj with
        | .list ys => { c with obj := .list (ys ++ [item]) }
        | _ => c) := by
      rw [Heap.lookup_modify_map_some s.heap l _ hl]; simp
    rw [Heap.lookup_incRef_map_some _ _ _ hm]
    rw [if_neg hli]
    rw [Heap.appendItem_cell hc item]
  · constructor
    · show ((s.heap.modify l (fun e => match e.obj with
          | .list ys => { e with obj := .list (ys ++ [item]) }
          | _ => e)).incRef item).lookup item =
        (s.heap.lookup item).map (fun e => { e with refcnt := e.refcnt + 1 })
      rw [Heap.lookup_incRef_map]
      rw [Heap.lookup_modify_of_ne s.heap l _ hne]
      simp
    · intro x hxl hxi
      show ((s.heap.modify l (fun e => match e.obj with
            | .list ys => { e with obj := .list (ys ++ [item]) }
            | _ => e)).incRef item).lookup x = s.heap.lookup x
      rw [Heap.lookup_incRef_map, Heap.lookup_modify_of_ne s.heap l _ hxl]
      simp [hxi]

theorem appendItem_live {s : Invocation} {l item x : ObjId}
    (hlive : s.heap.live x = true) :
    (s.appendItem l item).heap.live x = true := by
  show ((s.heap.modify l (fun e => match e.obj with
        | .list ys => { e with obj := .list (ys ++ [item]) }
        | _ => e)).incRef item).live x = true
  rw [Heap.live_incRef, Heap.live_modify]
  exact hlive

theorem dictInsert_edgeCount {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)} {c : HeapObject}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es) :
    ∀ x, (s.dictInsert d k v).heap.edgeCount x =
      s.heap.edgeCount x + (if x = k then 1 else 0) +
        (if x = v then 1 else 0) := by
  intro x
  have hmod := Heap.edgeCount_modify_of_lookup_add s.heap d
      (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e) hd x
  have hcell := Heap.dictInsert_cell hc k v
  rw [hcell] at hmod
  have hpost : (({ c with obj := .dict (es ++ [(k, v)]) } : HeapObject).obj.children.filter
      (fun c => decide (c = x))).length =
      (c.obj.children.filter (fun c => decide (c = x))).length +
        (if x = k then 1 else 0) + (if x = v then 1 else 0) := by
    rw [hc]
    change (((PyObject.children (PyObject.dict (es ++ [(k, v)]))).filter
        (fun c => decide (c = x))).length =
      ((PyObject.children (PyObject.dict es)).filter (fun c => decide (c = x))).length +
        (if x = k then 1 else 0) + (if x = v then 1 else 0))
    rw [PyObject.children_dict_append, List.filter_append, List.length_append,
      List.length_filter_pair]
    omega
  rw [hpost] at hmod
  show (((s.heap.modify d (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e)).incRef k).incRef v).edgeCount x =
      s.heap.edgeCount x + (if x = k then 1 else 0) + (if x = v then 1 else 0)
  rw [Heap.edgeCount_incRef, Heap.edgeCount_incRef]
  omega

theorem dictInsert_lookup {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)} {c : HeapObject}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es) :
    (s.dictInsert d k v).heap.lookup d =
      some { obj := .dict (es ++ [(k, v)]),
             refcnt := c.refcnt + (if d = k then 1 else 0) + (if d = v then 1 else 0),
             immortal := c.immortal } ∧
    (∀ x, x ≠ d →
      (s.dictInsert d k v).heap.lookup x =
        (s.heap.lookup x).map
          (fun e => { e with refcnt := e.refcnt + (if x = k then 1 else 0) +
                                            (if x = v then 1 else 0) })) := by
  have hcell := Heap.dictInsert_cell hc k v
  constructor
  · show (((s.heap.modify d (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e)).incRef k).incRef v).lookup d =
      some { obj := .dict (es ++ [(k, v)]),
             refcnt := c.refcnt + (if d = k then 1 else 0) + (if d = v then 1 else 0),
             immortal := c.immortal }
    have h1 : (s.heap.modify d (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e)).lookup d = some (match c.obj with
        | .dict es => { c with obj := .dict (es ++ [(k, v)]) }
        | _ => c) := by
      rw [Heap.lookup_modify_map_some s.heap d _ hd]; simp
    rw [hcell] at h1
    have h2 : ((s.heap.modify d (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e)).incRef k).lookup d =
        some (if d = k then { { c with obj := .dict (es ++ [(k, v)]) } with
                refcnt := ({ c with obj := .dict (es ++ [(k, v)]) }).refcnt + 1 }
              else { c with obj := .dict (es ++ [(k, v)]) }) := by
      rw [Heap.lookup_incRef_map_some _ _ _ h1]
    rw [Heap.lookup_incRef_map_some _ _ _ h2]
    by_cases hdk : d = k <;> by_cases hdv : d = v
    · have hkv : k = v := hdk.symm.trans hdv
      simp [hdk, hdv, hkv]
    · subst hdk; simp [hdv]
    · subst hdv; simp [hdk]
    · simp [hdk, hdv]
  · intro x hxd
    show (((s.heap.modify d (fun e => match e.obj with
          | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
          | _ => e)).incRef k).incRef v).lookup x =
        (s.heap.lookup x).map
          (fun e => { e with refcnt := e.refcnt + (if x = k then 1 else 0) +
                                            (if x = v then 1 else 0) })
    rw [Heap.lookup_incRef_map, Heap.lookup_incRef_map,
      Heap.lookup_modify_of_ne s.heap d _ hxd]
    cases hl : s.heap.lookup x with
    | none => simp [hl]
    | some e =>
        by_cases hxk : x = k <;> by_cases hxv : x = v
        · have hkv : k = v := hxk.symm.trans hxv
          simp [hl, hxk, hxv, hkv]
        · subst hxk; simp [hxv]
        · subst hxv; simp [hxk]
        · simp [hl, hxk, hxv]

theorem dictInsert_live {s : Invocation} {d k v x : ObjId}
    (hlive : s.heap.live x = true) :
    (s.dictInsert d k v).heap.live x = true := by
  show (((s.heap.modify d (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e)).incRef k).incRef v).live x = true
  rw [Heap.live_incRef, Heap.live_incRef, Heap.live_modify]
  exact hlive

theorem replaceKey_spec {es : List (ObjId × ObjId)} {k v old : ObjId}
    {es' : List (ObjId × ObjId)}
    (h : List.replaceKey es k v = (es', some old))
    (hes : (es.map Prod.fst).Nodup) :
    es'.map Prod.fst = es.map Prod.fst ∧
    (k, old) ∈ es ∧ (k, v) ∈ es' ∧
    (∀ p, p ∈ es' → p.1 = k → p = (k, v)) := by
  induction es generalizing es' old with
  | nil =>
      simp [List.replaceKey] at h
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      have hes' : (k' :: rest.map Prod.fst).Nodup := by simpa [List.map_cons] using hes
      have hcons := List.nodup_cons.mp hes'
      have hk' : k' ∉ rest.map Prod.fst := hcons.1
      have hnd : (rest.map Prod.fst).Nodup := hcons.2
      by_cases hkk : k' = k
      · simp only [List.replaceKey, if_pos hkk] at h
        injection h with h1 h2
        have hold : v' = old := by injection h2
        subst k'
        subst old
        subst es'
        refine ⟨by simp, by simp, by simp, ?_⟩
        intro p hp hp1
        rcases List.mem_cons.mp hp with rfl | hprest
        · rfl
        · exfalso
          exact hk' (by rw [← hp1]; exact List.mem_map_of_mem (f := Prod.fst) hprest)
      · simp only [List.replaceKey, if_neg hkk] at h
        cases hrec : List.replaceKey rest k v with
        | mk rest' oldOpt =>
            rw [hrec] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            cases oldOpt with
            | none => simp at h2
            | some ov =>
                have hold : ov = old := by injection h2
                subst old
                subst es'
                have hrec' : List.replaceKey rest k v = (rest', some ov) := by rw [hrec]
                obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (es' := rest') (old := ov) hrec' hnd
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp [ih1]
                · exact List.mem_cons_of_mem _ ih2
                · exact List.mem_cons_of_mem _ ih3
                · intro p hp hp1
                  rcases List.mem_cons.mp hp with rfl | hprest
                  · exact False.elim (hkk hp1)
                  · exact ih4 p hprest hp1

theorem List.all_map_fst_eq {α : Type} (l : List (ObjId × α)) (f : ObjId → Bool) :
    l.all (fun p => f p.1) = (l.map Prod.fst).all f := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [ih]

theorem Heap.keysDistinct_eq_fst (h : Heap) (l : List (ObjId × ObjId)) :
    h.keysDistinct l =
      (l.map Prod.fst).all (fun a => (l.map Prod.fst).all
        (fun b => if a = b then true else h.keyEqualB a b == false)) := by
  unfold Heap.keysDistinct
  calc l.all (fun p₁ => l.all (fun p₂ =>
        if p₁.1 = p₂.1 then true else h.keyEqualB p₁.1 p₂.1 == false))
      = l.all (fun p₁ => (l.map Prod.fst).all (fun b =>
          if p₁.1 = b then true else h.keyEqualB p₁.1 b == false)) := by
        apply List.all_congr_mem
        intro p _
        exact List.all_map_fst_eq l (fun b =>
          if p.1 = b then true else h.keyEqualB p.1 b == false)
    _ = (l.map Prod.fst).all (fun a => (l.map Prod.fst).all (fun b =>
          if a = b then true else h.keyEqualB a b == false)) := by
        exact List.all_map_fst_eq l (fun a => (l.map Prod.fst).all (fun b =>
          if a = b then true else h.keyEqualB a b == false))

theorem Heap.keysDistinct_congr_fst {h : Heap} {es es' : List (ObjId × ObjId)}
    (hmap : es.map Prod.fst = es'.map Prod.fst) :
    h.keysDistinct es = h.keysDistinct es' := by
  rw [Heap.keysDistinct_eq_fst, Heap.keysDistinct_eq_fst, hmap]

theorem Heap.dictReplace_lookup {s : Invocation} {d k v : ObjId}
    {es es' : List (ObjId × ObjId)} {old : ObjId} {c : HeapObject}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', some old))
    (hnotSelf : old ≠ d) :
    ∃ c', (s.dictReplace d k v).heap.lookup d = some c' ∧ c'.obj = .dict es' := by
  have h1 : (s.heap.modify d (fun e => { e with obj := .dict es' })).lookup d =
      some { c with obj := .dict es' } := by
    rw [Heap.lookup_modify_map_some s.heap d _ hd]; simp
  have h2 : ((s.heap.modify d (fun e => { e with obj := .dict es' })).incRef v).lookup d =
      some (if d = v then { { c with obj := .dict es' } with
              refcnt := ({ c with obj := .dict es' }).refcnt + 1 }
            else { c with obj := .dict es' }) := by
    rw [Heap.lookup_incRef_map_some _ _ _ h1]
  refine ⟨if d = v then { { c with obj := .dict es' } with
              refcnt := ({ c with obj := .dict es' }).refcnt + 1 }
            else { c with obj := .dict es' }, ?_, ?_⟩
  · simp only [Invocation.dictReplace, Heap.dictReplace, hd, hc, hfind]
    rw [Heap.lookup_dropEdge_of_ne _ (fun hh => hnotSelf hh.symm)]
    rw [h2]
  · by_cases hdv : d = v <;> simp [hdv]

theorem dictReplace_missing_eq_insert {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)} {c : HeapObject}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hmiss : List.replaceKey es k v = (es ++ [(k, v)], none)) :
    s.dictReplace d k v = s.dictInsert d k v := by
  have hmod : s.heap.modify d (fun e => { e with obj := .dict (es ++ [(k, v)]) }) =
      s.heap.modify d (fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e) :=
    Heap.modify_congr_of_lookup (f := fun e => { e with obj := .dict (es ++ [(k, v)]) })
      (g := fun e => match e.obj with
        | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
        | _ => e) hd (by rw [hc])
  simp only [Invocation.dictReplace, Heap.dictReplace, Invocation.dictInsert,
    Heap.dictInsert, hd, hc, hmiss, hmod]

theorem Heap.incRef_refcnt {h : Heap} {x v : ObjId} {e : HeapObject}
    (he : (h.incRef v).lookup x = some e) :
    ∃ e0, h.lookup x = some e0 ∧
      e.refcnt = e0.refcnt + (if x = v then 1 else 0) ∧
      e.immortal = e0.immortal := by
  rw [Heap.lookup_incRef_map] at he
  cases h0 : h.lookup x with
  | none => rw [h0] at he; simp at he
  | some e0 =>
      rw [h0] at he
      simp only [Option.map_some] at he
      have he' : e = if x = v then { e0 with refcnt := e0.refcnt + 1 } else e0 :=
        (Option.some.inj he).symm
      refine ⟨e0, rfl, ?_, ?_⟩
      · rw [he']
        split <;> simp_all
      · rw [he']
        split <;> simp_all

theorem Heap.modify_refcnt_eq {h : Heap} {o x : ObjId} {f : HeapObject → HeapObject}
    (hf : ∀ e, (f e).refcnt = e.refcnt ∧ (f e).immortal = e.immortal)
    {e1 : HeapObject} (hm : (h.modify o f).lookup x = some e1) :
    ∃ e0, h.lookup x = some e0 ∧
      e1.refcnt = e0.refcnt ∧ e1.immortal = e0.immortal := by
  rw [Heap.lookup_modify_map] at hm
  cases h0 : h.lookup x with
  | none => rw [h0] at hm; simp at hm
  | some e0 =>
      rw [h0] at hm
      simp only [Option.map_some] at hm
      have hm' : (if x = o then f e0 else e0) = e1 := Option.some.inj hm
      refine ⟨e0, rfl, ?_, ?_⟩
      · rw [← hm']
        split
        · exact (hf e0).1
        · rfl
      · rw [← hm']
        split
        · exact (hf e0).2
        · rfl

theorem Heap.appendItem_refcnt {h : Heap} {l item : ObjId} {xs : List ObjId}
    {c : HeapObject} (hl : h.lookup l = some c) (hc : c.obj = .list xs)
    (x : ObjId) {e : HeapObject}
    (he : (h.appendItem l item).lookup x = some e) :
    ∃ e0, h.lookup x = some e0 ∧
      e.refcnt = e0.refcnt + (if x = item then 1 else 0) ∧
      e.immortal = e0.immortal := by
  let f : HeapObject → HeapObject := fun e =>
    match e.obj with
    | .list ys => { e with obj := .list (ys ++ [item]) }
    | _ => e
  have hf : ∀ e, (f e).refcnt = e.refcnt ∧ (f e).immortal = e.immortal := by
    intro e
    cases h : e.obj <;> simp [f, h]
  have he' : ((h.modify l f).incRef item).lookup x = some e := by
    simpa [Heap.appendItem, f] using he
  obtain ⟨e1, hlook1, hr1, hi1⟩ := Heap.incRef_refcnt he'
  obtain ⟨e0, hlook0, hr0, hi0⟩ := Heap.modify_refcnt_eq hf hlook1
  refine ⟨e0, hlook0, ?_, ?_⟩
  · rw [hr1, hr0]
  · rw [hi1, hi0]

theorem Heap.dictInsert_refcnt {h : Heap} {d k v : ObjId}
    {es : List (ObjId × ObjId)} {c : HeapObject}
    (hd : h.lookup d = some c) (hc : c.obj = .dict es)
    (x : ObjId) {e : HeapObject}
    (he : (h.dictInsert d k v).lookup x = some e) :
    ∃ e0, h.lookup x = some e0 ∧
      e.refcnt = e0.refcnt + (if x = k then 1 else 0) + (if x = v then 1 else 0) ∧
      e.immortal = e0.immortal := by
  let g : HeapObject → HeapObject := fun e =>
    match e.obj with
    | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
    | _ => e
  have hg : ∀ e, (g e).refcnt = e.refcnt ∧ (g e).immortal = e.immortal := by
    intro e
    cases h : e.obj <;> simp [g, h]
  have he1 : (((h.modify d g).incRef k).incRef v).lookup x = some e := by
    simpa [Heap.dictInsert, g] using he
  obtain ⟨e1, hlook1, hr1, hi1⟩ := Heap.incRef_refcnt he1
  obtain ⟨e2, hlook2, hr2, hi2⟩ := Heap.incRef_refcnt hlook1
  obtain ⟨e0, hlook0, hr0, hi0⟩ := Heap.modify_refcnt_eq hg hlook2
  refine ⟨e0, hlook0, ?_, ?_⟩
  · rw [hr1, hr2, hr0]
  · rw [hi1, hi2, hi0]

theorem appendItem_wellFormed {S : Singletons} {s : Invocation}
    {l item : ObjId} {xs : List ObjId} {c : HeapObject}
    (hsafe : Invocation.Safe S s)
    (hl : s.heap.lookup l = some c) (hc : c.obj = .list xs)
    (hitem : s.heap.live item = true) :
    Invocation.Safe S (s.appendItem l item) := by
  let f : HeapObject → HeapObject := fun e =>
    match e.obj with
    | .list ys => { e with obj := .list (ys ++ [item]) }
    | _ => e
  have hmemc : (l, c) ∈ s.heap := Heap.mem_of_lookup hl
  have hfc : f c = { c with obj := .list (xs ++ [item]) } := Heap.appendItem_cell hc item
  have hnoNone : l ≠ S.none := by
    intro hln
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hln.symm ▸ hsafe.1.heap.singleton_none)
    rw [hl] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .none := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoTrue : l ≠ S.true := by
    intro hln
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hln.symm ▸ hsafe.1.heap.singleton_true)
    rw [hl] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool true := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoFalse : l ≠ S.false := by
    intro hln
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hln.symm ▸ hsafe.1.heap.singleton_false)
    rw [hl] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool false := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hwfB : (f c).obj.wellFormedB = true := by
    rw [hfc]; rfl
  have hpos : 0 < (f c).refcnt ∨ (f c).immortal = true := by
    have hp := of_decide_eq_true
      (List.all_eq_true.mp hsafe.1.heap.all_pos (l, c) hmemc)
    rw [hfc]; simpa using hp
  have hnone : (f c).obj = .none → l = S.none ∧ (f c).immortal = true := by
    intro h
    rw [hfc] at h
    exact absurd h (by simp)
  have htrue : (f c).obj = .bool true → l = S.true ∧ (f c).immortal = true := by
    intro h
    rw [hfc] at h
    exact absurd h (by simp)
  have hfalse : (f c).obj = .bool false → l = S.false ∧ (f c).immortal = true := by
    intro h
    rw [hfc] at h
    exact absurd h (by simp)
  have hcl := List.all_eq_true.mp
    (List.all_eq_true.mp hsafe.1.heap.children_live (l, c) hmemc)
  have hchild : (f c).obj.children.all (fun x => (s.heap.modify l f).live x) = true := by
    rw [hfc, List.all_eq_true]
    intro x hx
    have hx' : x ∈ xs ++ [item] := hx
    rw [Heap.live_modify]
    rcases List.mem_append.mp hx' with hxs | hsingle
    · have hxc : x ∈ c.obj.children := by rw [hc]; exact hxs
      exact hcl x hxc
    · rw [List.mem_singleton] at hsingle
      subst hsingle
      exact hitem
  have hdict : (f c).obj.dictEntries.all
      (fun p => (s.heap.modify l f).live p.1 && (s.heap.modify l f).live p.2) = true := by
    rw [hfc]; rfl
  have hkeynodup : ((f c).obj.dictEntries.map Prod.fst).Nodup := by
    rw [hfc]; simp [PyObject.dictEntries]
  have hkeys : (s.heap.modify l f).keysDistinct (f c).obj.dictEntries = true := by
    rw [hfc]; rfl
  have hke : ∀ a b, (s.heap.modify l f).keyEqualB a b = s.heap.keyEqualB a b :=
    fun a b => Heap.keyEqualB_modify_list s.heap l f hl hc (by rw [hfc]) a b
  have hwf1 : Heap.WellFormed S (s.heap.modify l f) :=
    Heap.WellFormed.modify_payload (hwf := hsafe.1.heap) hl hke hnoNone hnoTrue
      hnoFalse hwfB hpos hnone htrue hfalse hchild hdict hkeynodup hkeys
  have hwf' : Heap.WellFormed S ((s.heap.modify l f).incRef item) :=
    Heap.WellFormed.incRef hwf1
  have hobj' : (s.appendItem l item).heap.objects = s.heap.objects := by
    simp only [Invocation.appendItem, Heap.appendItem, Heap.incRef, Heap.objects_modify]
  have hexc : (s.appendItem l item).exceptionRefsLive := by
    have hs := hsafe.1.exceptionRefsLive
    unfold Invocation.exceptionRefsLive at hs ⊢
    have herr : (s.appendItem l item).err = s.err := rfl
    rw [herr]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at hs
        simp only at hs
        dsimp only
        constructor
        · cases hv : e.value with
          | none => trivial
          | some v =>
              simp only [hv] at hs ⊢
              exact appendItem_live hs.1
        · cases ht : e.traceback with
          | none => trivial
          | some t =>
              simp only [ht] at hs ⊢
              exact appendItem_live hs.2
  have hedge : ∀ x, (s.appendItem l item).heap.edgeCount x =
      s.heap.edgeCount x + (if x = item then 1 else 0) := by
    intro x
    by_cases hx : x = item
    · rw [hx, if_pos rfl]; exact (appendItem_edgeCount hl hc).1
    · rw [if_neg hx]; exact (appendItem_edgeCount hl hc).2 x hx
  have hbound' : (s.appendItem l item).heap.all
      (fun e => decide ((s.appendItem l item).referenceCount e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true)) = true := by
    have hnd' : (s.appendItem l item).heap.objects.Nodup := by
      rw [hobj']; exact hsafe.1.heap.objects_nodup
    have hbound0 := hsafe.1.bound
    rw [List.all_eq_true] at hbound0 ⊢
    intro e he
    have hlooke : (s.appendItem l item).heap.lookup e.1 = some e.2 :=
      Heap.lookup_eq_some_of_mem hnd' he
    obtain ⟨e0, hlook0, hrefcnt, himm⟩ := Heap.appendItem_refcnt hl hc e.1 hlooke
    have hmem0 : (e.1, e0) ∈ s.heap := Heap.mem_of_lookup hlook0
    have hb := of_decide_eq_true (hbound0 (e.1, e0) hmem0)
    have hb' : s.referenceCount e.1 ≤ e0.refcnt ∨ e0.immortal = true := hb
    have hrc : (s.appendItem l item).referenceCount e.1 =
        s.referenceCount e.1 + (if e.1 = item then 1 else 0) := by
      unfold Invocation.referenceCount
      have ho : (s.appendItem l item).owned = s.owned := rfl
      rw [ho, hedge e.1]
      omega
    rw [decide_eq_true_eq, hrc, hrefcnt, himm]
    rcases hb' with hle | him
    · left; omega
    · right; exact him
  refine ⟨⟨hwf', hexc, hsafe.1.owned_nodup, ?_, ?_, hbound'⟩, ?_⟩
  · have hown := hsafe.1.owned_live
    rw [List.all_eq_true] at hown ⊢
    intro o ho
    exact appendItem_live (hown o ho)
  · have hborl := hsafe.1.borrowed_live
    rw [List.all_eq_true] at hborl ⊢
    intro o ho
    exact appendItem_live (hborl o ho)
  · refine ⟨hsafe.2.1, ?_, hsafe.2.2.2⟩
    have hborl := hsafe.2.2.1
    rw [List.all_eq_true] at hborl ⊢
    intro o ho
    exact appendItem_live (hborl o ho)

theorem dictInsert_wellFormed {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es : List (ObjId × ObjId)} {c : HeapObject}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hk : s.heap.live k = true) (hv : s.heap.live v = true)
    (hkeys : ((es ++ [(k, v)]).map Prod.fst).Nodup)
    (hdistinct : s.heap.keysDistinct (es ++ [(k, v)]) = true) :
    Invocation.Safe S (s.dictInsert d k v) := by
  let g : HeapObject → HeapObject := fun e =>
    match e.obj with
    | .dict es => { e with obj := .dict (es ++ [(k, v)]) }
    | _ => e
  have hmemc : (d, c) ∈ s.heap := Heap.mem_of_lookup hd
  have hgc : g c = { c with obj := .dict (es ++ [(k, v)]) } := Heap.dictInsert_cell hc k v
  have hnoNone : d ≠ S.none := by
    intro hdn
    obtain ⟨e, hle, hk', -⟩ :=
      Heap.singletonShape_some (hdn.symm ▸ hsafe.1.heap.singleton_none)
    rw [hd] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .none := by rw [hce]; exact hk'
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoTrue : d ≠ S.true := by
    intro hdn
    obtain ⟨e, hle, hk', -⟩ :=
      Heap.singletonShape_some (hdn.symm ▸ hsafe.1.heap.singleton_true)
    rw [hd] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool true := by rw [hce]; exact hk'
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoFalse : d ≠ S.false := by
    intro hdn
    obtain ⟨e, hle, hk', -⟩ :=
      Heap.singletonShape_some (hdn.symm ▸ hsafe.1.heap.singleton_false)
    rw [hd] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool false := by rw [hce]; exact hk'
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hwfB : (g c).obj.wellFormedB = true := by rw [hgc]; rfl
  have hpos : 0 < (g c).refcnt ∨ (g c).immortal = true := by
    have hp := of_decide_eq_true
      (List.all_eq_true.mp hsafe.1.heap.all_pos (d, c) hmemc)
    rw [hgc]; simpa using hp
  have hnone : (g c).obj = .none → d = S.none ∧ (g c).immortal = true := by
    intro h; rw [hgc] at h; exact absurd h (by simp)
  have htrue : (g c).obj = .bool true → d = S.true ∧ (g c).immortal = true := by
    intro h; rw [hgc] at h; exact absurd h (by simp)
  have hfalse : (g c).obj = .bool false → d = S.false ∧ (g c).immortal = true := by
    intro h; rw [hgc] at h; exact absurd h (by simp)
  have hcl := List.all_eq_true.mp
    (List.all_eq_true.mp hsafe.1.heap.children_live (d, c) hmemc)
  have hdl := List.all_eq_true.mp
    (List.all_eq_true.mp hsafe.1.heap.dict_live (d, c) hmemc)
  have hchild : (g c).obj.children.all (fun x => (s.heap.modify d g).live x) = true := by
    rw [hgc, List.all_eq_true]
    intro x hx
    have hx' : x ∈ PyObject.children (.dict es) ++ [k, v] := by
      rw [← PyObject.children_dict_append]
      exact hx
    rw [Heap.live_modify]
    rcases List.mem_append.mp hx' with hxc | hkv
    · have hxc' : x ∈ c.obj.children := by rw [hc]; exact hxc
      exact hcl x hxc'
    · rcases List.mem_cons.mp hkv with hxk | hxv
      · subst hxk; exact hk
      · rw [List.mem_singleton] at hxv; subst hxv; exact hv
  have hdict : (g c).obj.dictEntries.all
      (fun p => (s.heap.modify d g).live p.1 && (s.heap.modify d g).live p.2) = true := by
    rw [hgc, List.all_eq_true]
    intro p hp
    have hp' : p ∈ es ++ [(k, v)] := hp
    rw [Heap.live_modify, Heap.live_modify]
    rcases List.mem_append.mp hp' with hpe | hpn
    · have hpe' : p ∈ c.obj.dictEntries := by rw [hc]; exact hpe
      exact hdl p hpe'
    · rw [List.mem_singleton] at hpn
      subst hpn
      simp only [Bool.and_eq_true]
      exact ⟨hk, hv⟩
  have hkeynodup : ((g c).obj.dictEntries.map Prod.fst).Nodup := by
    rw [hgc]; exact hkeys
  have hke : ∀ a b, (s.heap.modify d g).keyEqualB a b = s.heap.keyEqualB a b :=
    fun a b => Heap.keyEqualB_modify_dict s.heap d g hd hc (by rw [hgc]) a b
  have hkeysD : (s.heap.modify d g).keysDistinct (g c).obj.dictEntries = true := by
    rw [hgc]
    rw [Heap.keysDistinct_congr_keyEqualB hke]
    exact hdistinct
  have hwf1 : Heap.WellFormed S (s.heap.modify d g) :=
    Heap.WellFormed.modify_payload (hwf := hsafe.1.heap) hd hke hnoNone hnoTrue
      hnoFalse hwfB hpos hnone htrue hfalse hchild hdict hkeynodup hkeysD
  have hwf2 : Heap.WellFormed S ((s.heap.modify d g).incRef k) :=
    Heap.WellFormed.incRef hwf1
  have hwf' : Heap.WellFormed S (((s.heap.modify d g).incRef k).incRef v) :=
    Heap.WellFormed.incRef hwf2
  have hobj' : (s.dictInsert d k v).heap.objects = s.heap.objects := by
    simp only [Invocation.dictInsert, Heap.dictInsert, Heap.incRef, Heap.objects_modify]
  have hexc : (s.dictInsert d k v).exceptionRefsLive := by
    have hs := hsafe.1.exceptionRefsLive
    unfold Invocation.exceptionRefsLive at hs ⊢
    have herr : (s.dictInsert d k v).err = s.err := rfl
    rw [herr]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at hs
        simp only at hs
        dsimp only
        constructor
        · cases hv' : e.value with
          | none => trivial
          | some x =>
              simp only [hv'] at hs ⊢
              exact dictInsert_live hs.1
        · cases ht : e.traceback with
          | none => trivial
          | some t =>
              simp only [ht] at hs ⊢
              exact dictInsert_live hs.2
  have hedge : ∀ x, (s.dictInsert d k v).heap.edgeCount x =
      s.heap.edgeCount x + (if x = k then 1 else 0) + (if x = v then 1 else 0) :=
    dictInsert_edgeCount hd hc
  have hbound' : (s.dictInsert d k v).heap.all
      (fun e => decide ((s.dictInsert d k v).referenceCount e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true)) = true := by
    have hnd' : (s.dictInsert d k v).heap.objects.Nodup := by
      rw [hobj']; exact hsafe.1.heap.objects_nodup
    have hbound0 := hsafe.1.bound
    rw [List.all_eq_true] at hbound0 ⊢
    intro e he
    have hlooke : (s.dictInsert d k v).heap.lookup e.1 = some e.2 :=
      Heap.lookup_eq_some_of_mem hnd' he
    obtain ⟨e0, hlook0, hrefcnt, himm⟩ := Heap.dictInsert_refcnt hd hc e.1 hlooke
    have hmem0 : (e.1, e0) ∈ s.heap := Heap.mem_of_lookup hlook0
    have hb := of_decide_eq_true (hbound0 (e.1, e0) hmem0)
    have hb' : s.referenceCount e.1 ≤ e0.refcnt ∨ e0.immortal = true := hb
    have hrc : (s.dictInsert d k v).referenceCount e.1 =
        s.referenceCount e.1 + (if e.1 = k then 1 else 0) + (if e.1 = v then 1 else 0) := by
      unfold Invocation.referenceCount
      have ho : (s.dictInsert d k v).owned = s.owned := rfl
      rw [ho, hedge e.1]
      omega
    rw [decide_eq_true_eq, hrc, hrefcnt, himm]
    rcases hb' with hle | him
    · left; omega
    · right; exact him
  refine ⟨⟨hwf', hexc, hsafe.1.owned_nodup, ?_, ?_, hbound'⟩, ?_⟩
  · have hown := hsafe.1.owned_live
    rw [List.all_eq_true] at hown ⊢
    intro o ho
    exact dictInsert_live (hown o ho)
  · have hborl := hsafe.1.borrowed_live
    rw [List.all_eq_true] at hborl ⊢
    intro o ho
    exact dictInsert_live (hborl o ho)
  · refine ⟨hsafe.2.1, ?_, hsafe.2.2.2⟩
    have hborl := hsafe.2.2.1
    rw [List.all_eq_true] at hborl ⊢
    intro o ho
    exact dictInsert_live (hborl o ho)


theorem Heap.lookup_eraseId_self (h : Heap) (o : ObjId) :
    (h.eraseId o).lookup o = none := by
  induction h with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨i, e⟩ := p
      by_cases hio : i = o
      · subst hio
        rw [Heap.eraseId, List.filter_cons_of_neg]
        · exact ih
        · simp
      · rw [Heap.eraseId, List.filter_cons_of_pos]
        · simp only [Heap.lookup]
          rw [if_neg hio]
          exact ih
        · simp [hio]

theorem List.replaceKey_spec_split {es : List (ObjId × ObjId)} {k v old : ObjId}
    {es' : List (ObjId × ObjId)}
    (h : List.replaceKey es k v = (es', some old)) :
    ∃ pre post, es = pre ++ (k, old) :: post ∧ es' = pre ++ (k, v) :: post := by
  revert es' old
  induction es with
  | nil =>
      intro old es' h
      simp [List.replaceKey] at h
  | cons q rest ih =>
      intro old es' h
      obtain ⟨k', v'⟩ := q
      by_cases hkk : k' = k
      · subst hkk
        simp only [List.replaceKey] at h
        injection h with h1 h2
        have hold : old = v' := (Option.some.inj h2).symm
        subst hold
        subst h1
        exact ⟨[], rest, rfl, rfl⟩
      · simp only [List.replaceKey, if_neg hkk] at h
        cases hrec : List.replaceKey rest k v with
        | mk rest' old' =>
            rw [hrec] at h
            change ((k', v') :: rest', old') = (es', some old) at h
            injection h with h1 h2
            have hrec' : List.replaceKey rest k v = (rest', some old) := by
              rw [hrec, h2]
            obtain ⟨pre, post, hpre, hpost⟩ := ih hrec'
            refine ⟨(k', v') :: pre, post, ?_, ?_⟩
            · rw [hpre]; simp
            · rw [← h1, hpost]; simp

theorem PyObject.children_dict_append_cons (pre post : List (ObjId × ObjId))
    (a b : ObjId) :
    PyObject.children (.dict (pre ++ (a, b) :: post)) =
      PyObject.children (.dict pre) ++ [a, b] ++ PyObject.children (.dict post) := by
  simp [PyObject.children, List.flatMap_append]

theorem List.length_filter_children_dict_split (pre post : List (ObjId × ObjId))
    (a b x : ObjId) :
    ((PyObject.children (.dict pre) ++ [a, b] ++ PyObject.children (.dict post)).filter
        (fun c => decide (c = x))).length =
      ((PyObject.children (.dict pre)).filter (fun c => decide (c = x))).length +
        ((if x = a then 1 else 0) + (if x = b then 1 else 0)) +
      ((PyObject.children (.dict post)).filter (fun c => decide (c = x))).length := by
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
    List.length_filter_pair]

theorem Heap.edgeCount_modify_dict_le {h : Heap} {d k v old : ObjId}
    {c : HeapObject} {es es' pre post : List (ObjId × ObjId)}
    (hd : h.lookup d = some c) (hc : c.obj = .dict es)
    (hpre : es = pre ++ (k, old) :: post) (hpost : es' = pre ++ (k, v) :: post)
    (x : ObjId) :
    (h.modify d (fun e => { e with obj := .dict es' })).edgeCount x ≤
      h.edgeCount x + (if x = v then 1 else 0) := by
  have hmod := Heap.edgeCount_modify_of_lookup_add h d
    (fun e => { e with obj := .dict es' }) hd x
  have hlen_pre : (c.obj.children.filter (fun c => decide (c = x))).length =
      ((PyObject.children (.dict pre)).filter (fun c => decide (c = x))).length +
        ((if x = k then 1 else 0) + (if x = old then 1 else 0)) +
      ((PyObject.children (.dict post)).filter (fun c => decide (c = x))).length := by
    rw [hc, hpre, PyObject.children_dict_append_cons,
      List.length_filter_children_dict_split]
  have hlen_post : (({ c with obj := .dict es' } : HeapObject).obj.children.filter
      (fun c => decide (c = x))).length =
      ((PyObject.children (.dict pre)).filter (fun c => decide (c = x))).length +
        ((if x = k then 1 else 0) + (if x = v then 1 else 0)) +
      ((PyObject.children (.dict post)).filter (fun c => decide (c = x))).length := by
    rw [hpost, PyObject.children_dict_append_cons,
      List.length_filter_children_dict_split]
  have hL : (({ c with obj := .dict es' } : HeapObject).obj.children.filter
      (fun c => decide (c = x))).length ≤
      (c.obj.children.filter (fun c => decide (c = x))).length +
        (if x = v then 1 else 0) := by
    rw [hlen_pre, hlen_post]
    omega
  omega

theorem Heap.edgeCount_modify_dict_old {h : Heap} {d k v old : ObjId}
    {c : HeapObject} {es es' pre post : List (ObjId × ObjId)}
    (hd : h.lookup d = some c) (hc : c.obj = .dict es)
    (hpre : es = pre ++ (k, old) :: post) (hpost : es' = pre ++ (k, v) :: post) :
    (h.modify d (fun e => { e with obj := .dict es' })).edgeCount old =
      h.edgeCount old - (if v = old then 0 else 1) := by
  have hmod := Heap.edgeCount_modify_of_lookup_add h d
    (fun e => { e with obj := .dict es' }) hd old
  have hlen_pre : (c.obj.children.filter (fun c => decide (c = old))).length =
      ((PyObject.children (.dict pre)).filter (fun c => decide (c = old))).length +
        ((if old = k then 1 else 0) + 1) +
      ((PyObject.children (.dict post)).filter (fun c => decide (c = old))).length := by
    rw [hc, hpre, PyObject.children_dict_append_cons,
      List.length_filter_children_dict_split]
    simp
  have hlen_post : (({ c with obj := .dict es' } : HeapObject).obj.children.filter
      (fun c => decide (c = old))).length =
      ((PyObject.children (.dict pre)).filter (fun c => decide (c = old))).length +
        ((if old = k then 1 else 0) + (if old = v then 1 else 0)) +
      ((PyObject.children (.dict post)).filter (fun c => decide (c = old))).length := by
    rw [hpost, PyObject.children_dict_append_cons,
      List.length_filter_children_dict_split]
  have hid : (c.obj.children.filter (fun c => decide (c = old))).length +
        (if old = v then 1 else 0) =
      (({ c with obj := .dict es' } : HeapObject).obj.children.filter
        (fun c => decide (c = old))).length + 1 := by
    rw [hlen_pre, hlen_post]
    omega
  have hmain : (h.modify d (fun e => { e with obj := .dict es' })).edgeCount old + 1 =
      h.edgeCount old + (if old = v then 1 else 0) := by
    omega
  by_cases hvo : v = old
  · have hg : (if old = v then 1 else 0) = 1 := by simp [hvo]
    rw [hg] at hmain
    simp [hvo]
    omega
  · have hov : ¬ old = v := fun h => hvo h.symm
    have hg : (if old = v then 1 else 0) = 0 := by simp [hov]
    rw [hg] at hmain
    simp [hvo]
    omega

theorem Heap.modify_incRef_refcnt {h : Heap} {o v : ObjId}
    {f : HeapObject → HeapObject}
    (hf : ∀ e, (f e).refcnt = e.refcnt ∧ (f e).immortal = e.immortal)
    (x : ObjId) {e : HeapObject}
    (he : ((h.modify o f).incRef v).lookup x = some e) :
    ∃ e0, h.lookup x = some e0 ∧
      e.refcnt = e0.refcnt + (if x = v then 1 else 0) ∧ e.immortal = e0.immortal := by
  rw [Heap.lookup_incRef_map] at he
  cases hm : (h.modify o f).lookup x with
  | none => rw [hm] at he; simp at he
  | some e1 =>
      rw [hm] at he
      simp only [Option.map_some] at he
      have he' : (if x = v then { e1 with refcnt := e1.refcnt + 1 } else e1) = e :=
        Option.some.inj he
      rw [← he']
      rw [Heap.lookup_modify_map] at hm
      cases h0 : h.lookup x with
      | none => rw [h0] at hm; simp at hm
      | some e0 =>
          rw [h0] at hm
          simp only [Option.map_some] at hm
          have hm' : (if x = o then f e0 else e0) = e1 := Option.some.inj hm
          rw [← hm']
          refine ⟨e0, rfl, ?_, ?_⟩
          · have hfr : (f e0).refcnt = e0.refcnt := (hf e0).1
            have hfi : (f e0).immortal = e0.immortal := (hf e0).2
            by_cases hxv : x = v
            · subst hxv
              by_cases hxo : x = o <;> simp [hxo, hfr, hfi]
            · by_cases hxo : x = o
              · subst hxo; simp [hxv, hfr, hfi]
              · simp [hxv, hxo, hfr, hfi]
          · have hfr : (f e0).refcnt = e0.refcnt := (hf e0).1
            have hfi : (f e0).immortal = e0.immortal := (hf e0).2
            by_cases hxv : x = v
            · subst hxv
              by_cases hxo : x = o <;> simp [hxo, hfr, hfi]
            · by_cases hxo : x = o
              · subst hxo; simp [hxv, hfr, hfi]
              · simp [hxv, hxo, hfr, hfi]

theorem Invocation.safe_of_heap_live {S : Singletons} {s t : Invocation}
    (hsafe : Invocation.Safe S s)
    (hheap : Heap.WellFormed S t.heap)
    (howned : t.owned = s.owned) (hborrowed : t.borrowed = s.borrowed)
    (herr : t.err = s.err)
    (hlive : ∀ x, t.heap.live x = s.heap.live x)
    (hbound : t.heap.all
      (fun e => decide (t.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true) :
    Invocation.Safe S t := by
  refine ⟨⟨hheap, ?_, ?_, ?_, ?_, hbound⟩, ?_⟩
  · have hs := hsafe.1.exceptionRefsLive
    unfold Invocation.exceptionRefsLive at hs ⊢
    rw [herr]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at hs
        simp only at hs
        dsimp only
        constructor
        · cases hv : e.value with
          | none => trivial
          | some x =>
              simp only [hv] at hs ⊢
              rw [hlive x]
              exact hs.1
        · cases ht : e.traceback with
          | none => trivial
          | some x =>
              simp only [ht] at hs ⊢
              rw [hlive x]
              exact hs.2
  · rw [howned]; exact hsafe.1.owned_nodup
  · rw [howned]
    have hown := hsafe.1.owned_live
    rw [List.all_eq_true] at ⊢
    intro o ho
    rw [hlive o]; exact List.all_eq_true.mp hown o ho
  · rw [hborrowed]
    have hbvl := hsafe.1.borrowed_live
    rw [List.all_eq_true] at ⊢
    intro o ho
    rw [hlive o]; exact List.all_eq_true.mp hbvl o ho
  · refine ⟨?_, ?_, ?_⟩
    · rw [hborrowed]; exact hsafe.2.1
    · rw [hborrowed]
      have hbvl := hsafe.2.2.1
      rw [List.all_eq_true] at ⊢
      intro o ho
      rw [hlive o]; exact List.all_eq_true.mp hbvl o ho
    · rw [howned, hborrowed]; exact hsafe.2.2.2

theorem Invocation.safe_of_drop {S : Singletons} {s t : Invocation} {old : ObjId}
    (hsafe : Invocation.Safe S s)
    (hheap : Heap.WellFormed S t.heap)
    (howned : t.owned = s.owned) (hborrowed : t.borrowed = s.borrowed)
    (herr : t.err = s.err)
    (hlive : ∀ x, x ≠ old → t.heap.live x = s.heap.live x)
    (hno : old ∉ s.owned) (hnb : old ∉ s.borrowed) (hne : old ∉ s.errRefs)
    (hbound : t.heap.all
      (fun e => decide (t.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true) :
    Invocation.Safe S t := by
  refine ⟨⟨hheap, ?_, ?_, ?_, ?_, hbound⟩, ?_⟩
  · have hs := hsafe.1.exceptionRefsLive
    unfold Invocation.exceptionRefsLive at hs ⊢
    rw [herr]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at hs
        simp only at hs
        dsimp only
        constructor
        · cases hv : e.value with
          | none => trivial
          | some x =>
              have hxmem : x ∈ s.errRefs := by
                unfold Invocation.errRefs; rw [hse]; simp [hv]
              simp only [hv] at hs ⊢
              rw [hlive x (fun h => hne (h ▸ hxmem))]
              exact hs.1
        · cases ht : e.traceback with
          | none => trivial
          | some x =>
              have hxmem : x ∈ s.errRefs := by
                unfold Invocation.errRefs; rw [hse]; simp [ht]
              simp only [ht] at hs ⊢
              rw [hlive x (fun h => hne (h ▸ hxmem))]
              exact hs.2
  · rw [howned]; exact hsafe.1.owned_nodup
  · rw [howned]
    have hown := hsafe.1.owned_live
    rw [List.all_eq_true] at ⊢
    intro o ho
    rw [hlive o (fun h => hno (h ▸ ho))]
    exact List.all_eq_true.mp hown o ho
  · rw [hborrowed]
    have hbvl := hsafe.1.borrowed_live
    rw [List.all_eq_true] at ⊢
    intro o ho
    rw [hlive o (fun h => hnb (h ▸ ho))]
    exact List.all_eq_true.mp hbvl o ho
  · refine ⟨?_, ?_, ?_⟩
    · rw [hborrowed]; exact hsafe.2.1
    · rw [hborrowed]
      have hbvl := hsafe.2.2.1
      rw [List.all_eq_true] at ⊢
      intro o ho
      rw [hlive o (fun h => hnb (h ▸ ho))]
      exact List.all_eq_true.mp hbvl o ho
    · rw [howned, hborrowed]; exact hsafe.2.2.2

theorem dictReplace_wellFormed {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es es' : List (ObjId × ObjId)} {old : ObjId} {c : HeapObject}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', some old))
    (hv : s.heap.live v = true)
    (hnotSelf : old ≠ d)
    (hbor : old ∉ s.borrowed)
    (herr : old ∉ s.errRefs) :
    Invocation.Safe S (s.dictReplace d k v) := by
  obtain ⟨pre, post, hes, hes'⟩ := List.replaceKey_spec_split hfind
  have hmemc : (d, c) ∈ s.heap := Heap.mem_of_lookup hd
  have hnd_es : (es.map Prod.fst).Nodup := by
    have h := List.all_eq_true.mp hsafe.1.heap.key_nodup (d, c) hmemc
    rw [hc] at h
    exact of_decide_eq_true h
  obtain ⟨hmap, holdmem, _hkv, _huniq⟩ := replaceKey_spec hfind hnd_es
  let f : HeapObject → HeapObject := fun e => { e with obj := .dict es' }
  let h1 : Heap := s.heap.modify d f
  let h2 : Heap := h1.incRef v
  let h3 : Heap := h2.dropEdge old
  have hfc : f c = { c with obj := .dict es' } := rfl
  have hnoNone : d ≠ S.none := by
    intro hdn
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hdn.symm ▸ hsafe.1.heap.singleton_none)
    rw [hd] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .none := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoTrue : d ≠ S.true := by
    intro hdn
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hdn.symm ▸ hsafe.1.heap.singleton_true)
    rw [hd] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool true := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoFalse : d ≠ S.false := by
    intro hdn
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hdn.symm ▸ hsafe.1.heap.singleton_false)
    rw [hd] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool false := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hwfB : (f c).obj.wellFormedB = true := by rw [hfc]; rfl
  have hpos : 0 < (f c).refcnt ∨ (f c).immortal = true := by
    have hp := of_decide_eq_true
      (List.all_eq_true.mp hsafe.1.heap.all_pos (d, c) hmemc)
    rw [hfc]; simpa using hp
  have hnone : (f c).obj = .none → d = S.none ∧ (f c).immortal = true := by
    intro h; rw [hfc] at h; exact absurd h (by simp)
  have htrue : (f c).obj = .bool true → d = S.true ∧ (f c).immortal = true := by
    intro h; rw [hfc] at h; exact absurd h (by simp)
  have hfalse : (f c).obj = .bool false → d = S.false ∧ (f c).immortal = true := by
    intro h; rw [hfc] at h; exact absurd h (by simp)
  have hcl := List.all_eq_true.mp
    (List.all_eq_true.mp hsafe.1.heap.children_live (d, c) hmemc)
  have hdl := List.all_eq_true.mp
    (List.all_eq_true.mp hsafe.1.heap.dict_live (d, c) hmemc)
  have hold_child : old ∈ c.obj.children := by
    rw [hc]
    exact List.mem_flatMap.mpr ⟨(k, old), holdmem, by simp⟩
  have hold_live : s.heap.live old = true := hcl old hold_child
  have holdpos : 0 < s.heap.edgeCount old :=
    Heap.edgeCount_pos_of_mem_child hmemc hold_child
  obtain ⟨eold, holdlook⟩ : ∃ e, s.heap.lookup old = some e := by
    cases h : s.heap.lookup old with
    | none => simp [Heap.live, h] at hold_live
    | some e => exact ⟨e, rfl⟩
  have holdbound : s.referenceCount old ≤ eold.refcnt ∨ eold.immortal = true :=
    of_decide_eq_true
      (List.all_eq_true.mp hsafe.1.bound (old, eold) (Heap.mem_of_lookup holdlook))
  have hchild : (f c).obj.children.all (fun x => h1.live x) = true := by
    rw [hfc, List.all_eq_true]
    intro x hx
    have hx' : x ∈ PyObject.children (PyObject.dict pre) ++ [k, v] ++
        PyObject.children (PyObject.dict post) := by
      rw [← PyObject.children_dict_append_cons]
      rw [← hes']
      exact hx
    rw [show h1.live x = s.heap.live x from Heap.live_modify s.heap d f x]
    rcases List.mem_append.mp hx' with hxp | hxq
    · rcases List.mem_append.mp hxp with hxp | hkv
      · have hxc : x ∈ c.obj.children := by
          rw [hc, hes, PyObject.children_dict_append_cons]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hxp)))
        exact hcl x hxc
      · rcases List.mem_cons.mp hkv with hxk | hxv
        · rw [hxk]
          have hkc : k ∈ c.obj.children := by
            rw [hc, hes, PyObject.children_dict_append_cons]
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
          exact hcl k hkc
        · rw [List.mem_singleton] at hxv
          rw [hxv]
          exact hv
    · have hxc : x ∈ c.obj.children := by
        rw [hc, hes, PyObject.children_dict_append_cons]
        exact List.mem_append.mpr (Or.inr hxq)
      exact hcl x hxc
  have hdict : (f c).obj.dictEntries.all
      (fun p => h1.live p.1 && h1.live p.2) = true := by
    rw [hfc, hes', List.all_eq_true]
    intro p hp
    change p ∈ pre ++ (k, v) :: post at hp
    rw [show h1.live p.1 = s.heap.live p.1 from Heap.live_modify s.heap d f p.1,
      show h1.live p.2 = s.heap.live p.2 from Heap.live_modify s.heap d f p.2]
    rcases List.mem_append.mp hp with hpp | hrest
    · have hpe : p ∈ c.obj.dictEntries := by
        rw [hc, hes]; exact List.mem_append.mpr (Or.inl hpp)
      exact hdl p hpe
    · rcases List.mem_cons.mp hrest with hpk | hpq
      · subst hpk
        rw [Bool.and_eq_true]
        refine ⟨?_, hv⟩
        have hkc : k ∈ c.obj.children := by
          rw [hc, hes, PyObject.children_dict_append_cons]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
        exact hcl k hkc
      · have hpe : p ∈ c.obj.dictEntries := by
          rw [hc, hes]
          exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpq))
        exact hdl p hpe
  have hkeynodup : ((f c).obj.dictEntries.map Prod.fst).Nodup := by
    rw [hfc]
    change (es'.map Prod.fst).Nodup
    rw [hmap]
    have hk := List.all_eq_true.mp hsafe.1.heap.key_nodup (d, c) hmemc
    rw [hc] at hk
    exact of_decide_eq_true hk
  have hke : ∀ a b, h1.keyEqualB a b = s.heap.keyEqualB a b :=
    fun a b => Heap.keyEqualB_modify_dict s.heap d f hd hc (by rw [hfc]) a b
  have hkeys : h1.keysDistinct (f c).obj.dictEntries = true := by
    rw [hfc]
    change h1.keysDistinct es' = true
    rw [Heap.keysDistinct_congr_fst (h := h1) (es := es') (es' := es) hmap]
    rw [Heap.keysDistinct_congr_keyEqualB hke]
    have h := List.all_eq_true.mp hsafe.1.heap.keys_distinct (d, c) hmemc
    rw [hc] at h
    exact of_decide_eq_true h
  have hwf1 : Heap.WellFormed S h1 :=
    Heap.WellFormed.modify_payload (hwf := hsafe.1.heap) hd hke hnoNone hnoTrue
      hnoFalse hwfB hpos hnone htrue hfalse hchild hdict hkeynodup hkeys
  have hwf2 : Heap.WellFormed S h2 := Heap.WellFormed.incRef hwf1
  have hlive1 : ∀ x, h1.live x = s.heap.live x := fun x => Heap.live_modify s.heap d f x
  have hlive2 : ∀ x, h2.live x = s.heap.live x := fun x => by
    show (h1.incRef v).live x = s.heap.live x
    rw [Heap.live_incRef, hlive1 x]
  have hobj2 : h2.objects = s.heap.objects := by
    simp only [h2, h1, Heap.incRef, Heap.objects_modify]
  have hbound2 : h2.all (fun e => decide (h2.edgeCount e.1 +
        (if e.1 ∈ s.owned then 1 else 0) ≤ e.2.refcnt ∨ e.2.immortal = true)) = true := by
    have hnd2 : h2.objects.Nodup := by
      rw [hobj2]; exact hsafe.1.heap.objects_nodup
    have hb0 := hsafe.1.bound
    rw [List.all_eq_true] at hb0 ⊢
    intro e he
    have hlooke : h2.lookup e.1 = some e.2 := Heap.lookup_eq_some_of_mem hnd2 he
    obtain ⟨e0, hlook0, hrefcnt, himm⟩ :=
      Heap.modify_incRef_refcnt (h := s.heap) (o := d) (v := v) (f := f)
        (fun e => ⟨rfl, rfl⟩) e.1 hlooke
    have hmem0 : (e.1, e0) ∈ s.heap := Heap.mem_of_lookup hlook0
    have hb := of_decide_eq_true (hb0 (e.1, e0) hmem0)
    have hb' : s.referenceCount e.1 ≤ e0.refcnt ∨ e0.immortal = true := hb
    have hedge : h2.edgeCount e.1 ≤ s.heap.edgeCount e.1 + (if e.1 = v then 1 else 0) := by
      show (h1.incRef v).edgeCount e.1 ≤ _
      rw [Heap.edgeCount_incRef]
      exact Heap.edgeCount_modify_dict_le hd hc hes hes' e.1
    rw [decide_eq_true_eq, hrefcnt, himm]
    rcases hb' with hle | him
    · left
      unfold Invocation.referenceCount at hle
      omega
    · right; exact him
  have hfinal_eq : s.dictReplace d k v = { s with heap := h3 } := by
    simp only [Invocation.dictReplace, h3, h2, h1, f, Heap.dictReplace, hd, hc, hfind]
  rw [hfinal_eq]
  cases hlo : h2.lookup old with
  | none =>
      have h3eq : h3 = h2 := by simp [h3, Heap.dropEdge, hlo]
      rw [h3eq]
      exact Invocation.safe_of_heap_live hsafe hwf2 rfl rfl rfl
        (fun x => hlive2 x) (by
          show h2.all (fun e => decide (h2.edgeCount e.1 +
            (if e.1 ∈ s.owned then 1 else 0) ≤ e.2.refcnt ∨ e.2.immortal = true)) = true
          exact hbound2)
  | some e =>
      have h2look : h2.lookup old = (s.heap.lookup old).map
          (fun e => if old = v then { e with refcnt := e.refcnt + 1 } else e) := by
        show (h1.incRef v).lookup old = _
        rw [Heap.lookup_incRef_map, Heap.lookup_modify_of_ne s.heap d f hnotSelf]
      have helem : e = (if old = v then { eold with refcnt := eold.refcnt + 1 } else eold) := by
        rw [hlo] at h2look
        rw [holdlook] at h2look
        simp only [Option.map_some] at h2look
        exact Option.some.inj h2look
      have heimm : e.immortal = eold.immortal := by
        rw [helem]
        by_cases h : old = v <;> simp [h]
      by_cases himm : e.immortal = true
      · have h3eq : h3 = h2 := by simp [h3, Heap.dropEdge, hlo, himm]
        rw [h3eq]
        exact Invocation.safe_of_heap_live hsafe hwf2 rfl rfl rfl
          (fun x => hlive2 x) (by
            show h2.all (fun e => decide (h2.edgeCount e.1 +
              (if e.1 ∈ s.owned then 1 else 0) ≤ e.2.refcnt ∨ e.2.immortal = true)) = true
            exact hbound2)
      · have himmf : e.immortal = false := by
          cases h : e.immortal with
          | false => rfl
          | true => exact absurd h himm
        have heold_imm : eold.immortal = false := by
          rw [← heimm]; exact himmf
        have hposold : 0 < eold.refcnt := by
          have hp := of_decide_eq_true
            (List.all_eq_true.mp hsafe.1.heap.all_pos (old, eold) (Heap.mem_of_lookup holdlook))
          rcases hp with h | h
          · exact h
          · rw [heold_imm] at h; simp at h
        by_cases hle : e.refcnt ≤ 1
        · have h3eq : h3 = h2.eraseId old := by simp [h3, Heap.dropEdge, hlo, himm, hle]
          rw [h3eq]
          have hvold : v ≠ old := by
            intro hvo
            have hee : e.refcnt = eold.refcnt + 1 := by
              rw [helem]; rw [if_pos (show old = v from hvo.symm)]
            omega
          have heq : e.refcnt = eold.refcnt := by
            rw [helem]; rw [if_neg (show ¬ old = v from fun h => hvold h.symm)]
          have hle' : s.heap.edgeCount old + (if old ∈ s.owned then 1 else 0) ≤ eold.refcnt := by
            rcases holdbound with h | h
            · unfold Invocation.referenceCount at h; exact h
            · rw [heold_imm] at h; simp at h
          have hnew : old ∉ s.owned := by
            intro hold
            rw [if_pos hold] at hle'
            omega
          have hedge2 : h2.edgeCount old = s.heap.edgeCount old - 1 := by
            show (h1.incRef v).edgeCount old = s.heap.edgeCount old - 1
            rw [Heap.edgeCount_incRef, Heap.edgeCount_modify_dict_old hd hc hes hes', if_neg hvold]
          have hzero : h2.edgeCount old = 0 := by omega
          have h3wf : Heap.WellFormed S (h2.eraseId old) := by
            apply Heap.WellFormed.eraseId hwf2
            · intro e' he'
              have hee : e' = e := by
                rw [hlo] at he'
                exact (Option.some.inj he').symm
              rw [hee]; exact himmf
            · exact hzero
          have hbound3 : (h2.eraseId old).all (fun e' => decide
              ((h2.eraseId old).edgeCount e'.1 + (if e'.1 ∈ s.owned then 1 else 0) ≤
                e'.2.refcnt ∨ e'.2.immortal = true)) = true := by
            have hnd3 : (h2.eraseId old).objects.Nodup := by
              rw [Heap.objects_eraseId]
              exact List.nodup_filter (fun i => decide (i ≠ old))
                (by rw [hobj2]; exact hsafe.1.heap.objects_nodup)
            rw [List.all_eq_true]
            intro e' he'
            have hlooke' : (h2.eraseId old).lookup e'.1 = some e'.2 :=
              Heap.lookup_eq_some_of_mem hnd3 he'
            have hxold : e'.1 ≠ old := by
              intro hx
              rw [hx, Heap.lookup_eraseId_self] at hlooke'
              simp at hlooke'
            rw [Heap.lookup_eraseId_of_ne h2 hxold] at hlooke'
            have hmem2 : e' ∈ h2 := Heap.mem_of_lookup hlooke'
            have hb2 := of_decide_eq_true (List.all_eq_true.mp hbound2 e' hmem2)
            have hedge := Heap.edgeCount_eraseId_le h2 old e'.1
            rw [decide_eq_true_eq]
            rcases hb2 with hle2 | him2
            · left; omega
            · right; exact him2
          refine Invocation.safe_of_drop (old := old) hsafe h3wf rfl rfl rfl ?_ hnew hbor herr ?_
          · intro x hx
            rw [Heap.live_eraseId_of_ne h2 hx, hlive2 x]
          · show (h2.eraseId old).all (fun e' => decide
              ((h2.eraseId old).edgeCount e'.1 + (if e'.1 ∈ s.owned then 1 else 0) ≤
                e'.2.refcnt ∨ e'.2.immortal = true)) = true
            exact hbound3
        · have h3eq : h3 = h2.decRef old := by simp [h3, Heap.dropEdge, hlo, himm, hle]
          rw [h3eq]
          have h3wf : Heap.WellFormed S (h2.decRef old) := by
            apply Heap.WellFormed.decRef hwf2
            rw [hlo]
            exact Or.inl (by omega)
          have hlive3 : ∀ x, (h2.decRef old).live x = s.heap.live x := by
            intro x
            rw [show (h2.decRef old).live x = h2.live x from by
              unfold Heap.decRef; exact Heap.live_modify h2 old _ x]
            exact hlive2 x
          have hbound3 : (h2.decRef old).all (fun e' => decide
              ((h2.decRef old).edgeCount e'.1 + (if e'.1 ∈ s.owned then 1 else 0) ≤
                e'.2.refcnt ∨ e'.2.immortal = true)) = true := by
            have hnd3 : (h2.decRef old).objects.Nodup := by
              rw [show (h2.decRef old).objects = h2.objects from by
                unfold Heap.decRef; exact Heap.objects_modify h2 old _]
              rw [hobj2]; exact hsafe.1.heap.objects_nodup
            rw [List.all_eq_true]
            intro e' he'
            have hlooke' : (h2.decRef old).lookup e'.1 = some e'.2 :=
              Heap.lookup_eq_some_of_mem hnd3 he'
            by_cases hxo : e'.1 = old
            · rw [hxo] at hlooke' ⊢
              have hedge0 : (h2.decRef old).edgeCount old = h2.edgeCount old := by
                unfold Heap.decRef
                exact Heap.edgeCount_modify_of_obj
                  (f := fun e => { e with refcnt := e.refcnt - 1 }) (fun e => rfl) old
              rw [hedge0]
              have hdec : (h2.decRef old).lookup old =
                  some { e with refcnt := e.refcnt - 1 } := by
                unfold Heap.decRef
                rw [Heap.lookup_modify_self, hlo]; simp
              rw [hdec] at hlooke'
              have hee : e'.2 = { e with refcnt := e.refcnt - 1 } :=
                (Option.some.inj hlooke').symm
              rw [hee]
              dsimp only
              have hedge2 : h2.edgeCount old =
                  s.heap.edgeCount old - (if v = old then 0 else 1) := by
                show (h1.incRef v).edgeCount old = _
                rw [Heap.edgeCount_incRef, Heap.edgeCount_modify_dict_old hd hc hes hes']
              have hb : s.heap.edgeCount old + (if old ∈ s.owned then 1 else 0) ≤
                  eold.refcnt := by
                rcases holdbound with h | h
                · unfold Invocation.referenceCount at h; exact h
                · rw [heold_imm] at h; simp at h
              rw [decide_eq_true_eq]
              by_cases hvo : v = old
              · rw [if_pos hvo] at hedge2
                have heq : e.refcnt = eold.refcnt + 1 := by
                  rw [helem]; rw [if_pos hvo.symm]
                omega
              · rw [if_neg hvo] at hedge2
                have heq : e.refcnt = eold.refcnt := by
                  rw [helem]; rw [if_neg (fun h => hvo h.symm)]
                omega
            · rw [show (h2.decRef old).lookup e'.1 = h2.lookup e'.1 from by
                unfold Heap.decRef; exact Heap.lookup_modify_of_ne h2 old _ hxo] at hlooke'
              have hmem2 : e' ∈ h2 := Heap.mem_of_lookup hlooke'
              have hb2 := of_decide_eq_true (List.all_eq_true.mp hbound2 e' hmem2)
              have hedge : (h2.decRef old).edgeCount e'.1 = h2.edgeCount e'.1 := by
                unfold Heap.decRef
                exact Heap.edgeCount_modify_of_obj
                  (f := fun e => { e with refcnt := e.refcnt - 1 }) (fun e => rfl) e'.1
              rw [decide_eq_true_eq, hedge]
              exact hb2
          refine Invocation.safe_of_heap_live hsafe h3wf rfl rfl rfl hlive3 ?_
          · show (h2.decRef old).all (fun e' => decide
              ((h2.decRef old).edgeCount e'.1 + (if e'.1 ∈ s.owned then 1 else 0) ≤
                e'.2.refcnt ∨ e'.2.immortal = true)) = true
            exact hbound3

theorem cacheKey_spec {s : Invocation} {k : ObjId} :
    (s.cacheKey k).owned = k :: s.owned ∧
    (s.cacheKey k).borrowed = List.removeId s.borrowed k ∧
    (s.cacheKey k).heap = s.heap.incRef k ∧
    (s.cacheKey k).err = s.err :=
  acquire_spec

theorem cacheKey_wellFormed {S : Singletons} {s : Invocation} {k : ObjId}
    (hsafe : Invocation.Safe S s)
    (hlive : s.heap.live k = true) (hfresh : k ∉ s.owned) :
    Invocation.Safe S (s.cacheKey k) :=
  acquire_wellFormed hsafe hlive hfresh

end Zjson.CPython

