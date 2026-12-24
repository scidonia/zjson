/-
Concrete C18 non-vacuity helpers for the parser entry witnesses.

The module supplies:

* fresh-id allocation lemmas for the source empty-list and empty-dict DOM
  constructors over arbitrary instrumented invocations;
* concrete `listOk`/`dictOk` `FusedEndDenotes` witnesses and their pushed
  `ParserValueDenotes` states for `[]`, `[1]`, `{"a":true}`, `[[{}]]` and
  `[true,false]`;
* transport and constructor facts used to relate a chosen successful
  container-close result to the source-built list/dict denotation.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntryFrameLemmas
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.ModelFused.Entry
import Zjson.ParserProof.ModelFused.Exact
import Zjson.ParserProof.ModelFused.Fused

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Fresh ids and the source empty constructors -/

private theorem nat_le_foldr_max {l : List Nat} {x : Nat} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.le_max_left x (t.foldr max 0)
      · exact Nat.le_trans (ih ht) (Nat.le_max_right a (t.foldr max 0))

/-- Every invocation has an object id outside its heap, owned and borrowed
sets. -/
theorem exists_fresh_objId (inv : Invocation) :
    ∃ o : ObjId,
      o ∉ inv.heap.objects ∧ o ∉ inv.owned ∧ o ∉ inv.borrowed := by
  let l : List ObjId :=
    (inv.heap.objects ++ inv.owned) ++ inv.borrowed
  let o : ObjId := l.foldr max 0 + 1
  have hnot : o ∉ l := by
    intro hmem
    have hle := nat_le_foldr_max (l := l) (x := o) hmem
    dsimp [o] at hle
    omega
  refine ⟨o, ?_, ?_, ?_⟩
  · intro hm
    exact hnot (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inl hm))))
  · intro hm
    exact hnot (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inr hm))))
  · intro hm
    exact hnot (List.mem_append.mpr (Or.inr hm))

/-- `NewEmptyListCall` at a fresh object id over an arbitrary parser state. -/
theorem newEmptyListCall_exists_of_fresh {E : Env} {s : ParserState}
    {o : ObjId}
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects)
    (hown : o ∉ s.snk.base.refs.inv.owned)
    (hbor : o ∉ s.snk.base.refs.inv.borrowed) :
    ∃ s' : ParserState, NewEmptyListCall E s s' (.ok o) := by
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with
              inv := s.snk.base.refs.inv.alloc o (.list []) } } } }
  refine ⟨s', ?_⟩
  refine ⟨{
    doc_eq := rfl, n_eq := rfl, i_eq := rfl, stackPtr_eq := rfl,
    cachePtr_eq := rfl, cacheElemSize_eq := rfl, stackCap_eq := rfl,
    onHeap_eq := rfl, frames_eq := rfl, pending_eq := rfl,
    scratch_eq := rfl, keyCacheSlot_eq := rfl, cacheEnabled_eq := rfl,
    refsCache_eq := rfl, refsStack_eq := rfl, refsRoot_eq := rfl,
    inv_eq := rfl, mem_eq := rfl, sawHigh_eq := rfl, refusal_eq := rfl,
    cacheOn_eq := rfl, keyCache_eq := rfl }, ?_⟩
  left
  refine ⟨[], ?_⟩
  unfold listNew
  exact ⟨⟨o, rfl, hfresh, hown, hbor, rfl⟩, rfl⟩

/-- `NewEmptyDictCall` at a fresh object id over an arbitrary parser state. -/
theorem newEmptyDictCall_exists_of_fresh {E : Env} {s : ParserState}
    {o : ObjId}
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects)
    (hown : o ∉ s.snk.base.refs.inv.owned)
    (hbor : o ∉ s.snk.base.refs.inv.borrowed) :
    ∃ s' : ParserState, NewEmptyDictCall E s s' (.ok o) := by
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with
              inv := s.snk.base.refs.inv.alloc o (.dict []) } } } }
  refine ⟨s', ?_⟩
  refine ⟨{
    doc_eq := rfl, n_eq := rfl, i_eq := rfl, stackPtr_eq := rfl,
    cachePtr_eq := rfl, cacheElemSize_eq := rfl, stackCap_eq := rfl,
    onHeap_eq := rfl, frames_eq := rfl, pending_eq := rfl,
    scratch_eq := rfl, keyCacheSlot_eq := rfl, cacheEnabled_eq := rfl,
    refsCache_eq := rfl, refsStack_eq := rfl, refsRoot_eq := rfl,
    inv_eq := rfl, mem_eq := rfl, sawHigh_eq := rfl, refusal_eq := rfl,
    cacheOn_eq := rfl, keyCache_eq := rfl }, ?_⟩
  left
  refine ⟨[], ?_⟩
  unfold dictNew
  exact ⟨⟨o, rfl, hfresh, hown, hbor, rfl⟩, rfl⟩

/-- Some fresh object id has a successful source empty-list call from any
parser state. -/
theorem newEmptyListCall_exists (E : Env) (s : ParserState) :
    ∃ s' o, NewEmptyListCall E s s' (.ok o) := by
  obtain ⟨o, hf, ho, hb⟩ := exists_fresh_objId s.snk.base.refs.inv
  obtain ⟨s', hs'⟩ := newEmptyListCall_exists_of_fresh (E := E) hf ho hb
  exact ⟨s', o, hs'⟩

/-- Some fresh object id has a successful source empty-dict call from any
parser state. -/
theorem newEmptyDictCall_exists (E : Env) (s : ParserState) :
    ∃ s' o, NewEmptyDictCall E s s' (.ok o) := by
  obtain ⟨o, hf, ho, hb⟩ := exists_fresh_objId s.snk.base.refs.inv
  obtain ⟨s', hs'⟩ := newEmptyDictCall_exists_of_fresh (E := E) hf ho hb
  exact ⟨s', o, hs'⟩

@[reducible] def c18Inv_emptyList : Invocation :=
  listInstall (sampleInvocation.alloc 9 (.list [])) 9 []

@[reducible] def c18Inv_emptyDict : Invocation :=
  sampleInvocation.alloc 9 (.dict [])

/-! ## List build facts -/

/-- Splitting append-single lists is injective. -/
theorem append_single_inj {α : Type} {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : l₁ = l₂ ∧ a = b := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp at h; exact ⟨rfl, h⟩
      | cons y ys => simp at h
  | cons x xs ih =>
      cases l₂ with
      | nil => simp at h
      | cons y ys =>
          simp only [List.cons_append] at h
          injection h with hxy hrest
          obtain ⟨hxs, hab⟩ := ih hrest
          exact ⟨by rw [hxy, hxs], hab⟩

/-- A successful `newListFromRefsDenotes` cell at the freshly allocated list
id has the installed children. -/
theorem newListFromRefsDenotes_newRef_cell {E : Env} {s t : Invocation}
    {slots : List (Option ObjId)} {l : ObjId}
    (h : newListFromRefsDenotes E s slots (.newRef l) t) :
    CellIs t l (.list (listSlotChildren slots)) := by
  unfold newListFromRefsDenotes at h
  rcases h with ⟨out, e, herr⟩ | ⟨out, l₀, t₀, hok, hcell0, hdisj, ht, hr⟩
  · unfold listNew at herr
    obtain ⟨hrnull, -⟩ := herr
    cases hrnull
  · have hll : l₀ = l := by
      injection hr with hEq
      exact hEq.symm
    subst l₀
    obtain ⟨c₀, hlook0, hcobj0, -⟩ := hcell0
    refine ⟨{ c₀ with obj := .list (listSlotChildren slots) }, ?_, rfl⟩
    rw [ht]
    unfold listInstall
    rw [Heap.lookup_modify_map_some t₀.heap l
      (fun c => { c with obj := .list (listSlotChildren slots) }) hlook0]
    simp

/-- A successful `newListFromRefsDenotes` leaves every other heap lookup
unchanged. -/
theorem newListFromRefsDenotes_lookup_of_ne {E : Env} {s t : Invocation}
    {slots : List (Option ObjId)} {l : ObjId} {x : ObjId}
    (h : newListFromRefsDenotes E s slots (.newRef l) t)
    (hxl : x ≠ l) :
    t.heap.lookup x = s.heap.lookup x := by
  unfold newListFromRefsDenotes at h
  rcases h with ⟨out, e, herr⟩ | ⟨out, l₀, t₀, hok, hcell0, hdisj, ht, hr⟩
  · unfold listNew at herr
    obtain ⟨hrnull, -⟩ := herr
    cases hrnull
  · have hll : l₀ = l := by
      injection hr with hEq
      exact hEq.symm
    subst l₀
    unfold listNew at hok
    obtain ⟨hpost, -⟩ := hok
    unfold AllocPost at hpost
    obtain ⟨o, hrref, hfresh, hown, hbor, ht0⟩ := hpost
    have hlo : o = l := by
      injection hrref with hEq
      exact hEq.symm
    subst o
    have hbase : (s.heap ++
        [(l, ({ obj := .list [], refcnt := 1, immortal := false } : HeapObject))]).lookup x =
        s.heap.lookup x := by
      cases hl : s.heap.lookup x with
      | some e =>
          exact Heap.lookup_append_of_some hl _
      | none =>
          rw [Heap.lookup_append_of_none hl]
          simp [hxl]
    rw [ht, ht0]
    unfold listInstall Invocation.alloc
    dsimp only
    rw [Heap.lookup_modify_of_ne
      (s.heap ++ [(l, ({ obj := .list [], refcnt := 1, immortal := false } : HeapObject))])
      l (fun c => { c with obj := .list (listSlotChildren slots) }) hxl]
    exact hbase

/-- A successful list build leaves the input heap absent at the fresh list
id. -/
theorem newListFromRefsDenotes_fresh_lookup {E : Env} {s t : Invocation}
    {slots : List (Option ObjId)} {l : ObjId}
    (h : newListFromRefsDenotes E s slots (.newRef l) t) :
    s.heap.lookup l = none := by
  unfold newListFromRefsDenotes at h
  rcases h with ⟨out, e, herr⟩ | ⟨out, l₀, t₀, hok, hcell0, hdisj, ht, hr⟩
  · unfold listNew at herr
    obtain ⟨hrnull, -⟩ := herr
    cases hrnull
  · have hll : l₀ = l := by
      injection hr with hEq
      exact hEq.symm
    subst l₀
    unfold listNew at hok
    obtain ⟨hpost, -⟩ := hok
    unfold AllocPost at hpost
    obtain ⟨o, hrref, hfresh, hown, hbor, ht0⟩ := hpost
    have hlo : o = l := by
      injection hrref with hEq
      exact hEq.symm
    subst o
    exact Heap.lookup_eq_none_of_not_mem_objects hfresh

/-- The list child IDs are disjoint from the fresh list id. -/
theorem newListFromRefsDenotes_id_not_in_children {E : Env}
    {s t : Invocation} {slots : List (Option ObjId)} {l : ObjId}
    (h : newListFromRefsDenotes E s slots (.newRef l) t) :
    l ∉ listSlotChildren slots := by
  unfold newListFromRefsDenotes at h
  rcases h with ⟨out, e, herr⟩ | ⟨out, l₀, t₀, hok, hcell0, hdisj, ht, hr⟩
  · unfold listNew at herr
    obtain ⟨hrnull, -⟩ := herr
    cases hrnull
  · have hll : l₀ = l := by
      injection hr with hEq
      exact hEq.symm
    subst l₀
    exact hdisj

/-- `CellIs` is preserved by heap lookup agreement away from one id. -/
private theorem CellIs_of_lookup_eq {s s' : Invocation} {l o : ObjId}
    {k : PyObject} (h : CellIs s o k)
    (hmiss : s.heap.lookup l = none)
    (hlook : ∀ x, x ≠ l → s'.heap.lookup x = s.heap.lookup x) :
    CellIs s' o k := by
  rcases h with ⟨c, hl, hc⟩
  have hne : o ≠ l := by
    intro heq
    subst o
    rw [hl] at hmiss
    cases hmiss
  exact ⟨c, (hlook o hne).trans hl, hc⟩

mutual
/-- Transport a value denotation along heap lookup agreement outside one
absent id. -/
theorem ParserValueDenotes.transport_of_ne {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {l : ObjId}
    (hmiss : st.base.refs.inv.heap.lookup l = none)
    (hlook : ∀ x, x ≠ l →
      st'.base.refs.inv.heap.lookup x = st.base.refs.inv.heap.lookup x)
    (hpend : st'.base.pending = st.base.pending)
    {slot : Option ObjId} {v : LeanLLVM.JSON.Value}
    (h : ParserValueDenotes S m st slot v) :
    ParserValueDenotes S m' st' slot v :=
  match h with
  | .null hp =>
      ParserValueDenotes.null ⟨hp.1, by rw [hpend]; exact hp.2⟩
  | .nullObject o ho hcell =>
      ParserValueDenotes.nullObject o ho
        (CellIs_of_lookup_eq hcell hmiss hlook)
  | .string o ps cs hcell hcp =>
      ParserValueDenotes.string o ps cs
        (CellIs_of_lookup_eq hcell hmiss hlook) hcp
  | .number o lex py hcell hnum =>
      ParserValueDenotes.number o lex py
        (CellIs_of_lookup_eq hcell hmiss hlook) hnum
  | .bool o b ho hcell =>
      ParserValueDenotes.bool o b ho
        (CellIs_of_lookup_eq hcell hmiss hlook)
  | .array o ids vs hcell hvs =>
      ParserValueDenotes.array o ids vs
        (CellIs_of_lookup_eq hcell hmiss hlook)
        (ParserValuesDenote.transport_of_ne hmiss hlook hpend hvs)
  | .object o entries ms hcell hent =>
      ParserValueDenotes.object o entries ms
        (CellIs_of_lookup_eq hcell hmiss hlook)
        (ParserObjectEntriesDenote.transport_of_ne hmiss hlook hpend hent)

/-- Transport element-wise list denotations along lookup agreement. -/
theorem ParserValuesDenote.transport_of_ne {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {l : ObjId}
    (hmiss : st.base.refs.inv.heap.lookup l = none)
    (hlook : ∀ x, x ≠ l →
      st'.base.refs.inv.heap.lookup x = st.base.refs.inv.heap.lookup x)
    (hpend : st'.base.pending = st.base.pending)
    {ids : List ObjId} {vs : List LeanLLVM.JSON.Value}
    (h : ParserValuesDenote S m st ids vs) :
    ParserValuesDenote S m' st' ids vs :=
  match h with
  | .nil => ParserValuesDenote.nil
  | .cons hv hvs =>
      ParserValuesDenote.cons
        (ParserValueDenotes.transport_of_ne hmiss hlook hpend hv)
        (ParserValuesDenote.transport_of_ne hmiss hlook hpend hvs)

/-- Transport member-wise dict denotations along lookup agreement. -/
theorem ParserObjectEntriesDenote.transport_of_ne {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {l : ObjId}
    (hmiss : st.base.refs.inv.heap.lookup l = none)
    (hlook : ∀ x, x ≠ l →
      st'.base.refs.inv.heap.lookup x = st.base.refs.inv.heap.lookup x)
    (hpend : st'.base.pending = st.base.pending)
    {entries : List (ObjId × ObjId)}
    {ms : List (List Nat × LeanLLVM.JSON.Value)}
    (h : ParserObjectEntriesDenote S m st entries ms) :
    ParserObjectEntriesDenote S m' st' entries ms :=
  match h with
  | .nil => ParserObjectEntriesDenote.nil
  | .cons hkey hv hrest => by
      refine ParserObjectEntriesDenote.cons ?_ ?_ ?_
      · rcases hkey with ⟨kps, hcell, hcp⟩
        exact ⟨kps, CellIs_of_lookup_eq hcell hmiss hlook, hcp⟩
      · exact ParserValueDenotes.transport_of_ne hmiss hlook hpend hv
      · exact ParserObjectEntriesDenote.transport_of_ne hmiss hlook hpend hrest
end

/-- An inline sink over an arbitrary invocation, stack and frame list. -/
def c18Sink (inv : Invocation) (stack : List (Option ObjId))
    (frames : List FusedFrame) : FusedDomState :=
  { witnessSink stack frames with
      base := { (witnessSink stack frames).base with
        refs := { (witnessSink stack frames).base.refs with inv := inv } } }

/-- A root-frame sink with the given stack and invocation. -/
def c18RootSink (inv : Invocation) (stack : List (Option ObjId)) :
    FusedDomState :=
  c18Sink inv stack []

/-- A final root value sink (no frames, root is `o`, empty stack). -/
def c18ValSink (inv : Invocation) (o : ObjId) : FusedDomState :=
  { witnessSink [] [] with
      base := { (witnessSink [] []).base with
        refs := { (witnessSink [] []).base.refs with
          inv := inv
          root := some o } } }

/-- The array frame opened at the source end position. -/
@[reducible] def c18ArrayFrame : FusedFrame :=
  { isObject := false, start := 0, failed := false }

/-- The object frame opened at the source end position. -/
@[reducible] def c18ObjectFrame : FusedFrame :=
  { isObject := true, start := 0, failed := false }

/-- The pre-close sink for an open array or object frame. -/
def c18EndSink (inv : Invocation) (stack : List (Option ObjId))
    (isObject : Bool) : FusedDomState :=
  c18Sink inv stack
    [if isObject then c18ObjectFrame else c18ArrayFrame]

@[reducible] def c18OnePreInv : Invocation :=
  sampleInvocation.alloc 9 (.int (PyLong.ofInt 1))

@[reducible] def c18Inv_one : Invocation :=
  listInstall (c18OnePreInv.alloc 10 (.list [])) 10 [some 9]

@[reducible] def c18Inv_bools : Invocation :=
  listInstall (sampleInvocation.alloc 9 (.list [])) 9 [some 1, some 2]

@[reducible] def c18ObjHeap : Heap :=
  sampleHeap ++
    [(9, { obj := .str { kind := .ascii, codePoints := [0x61] },
           refcnt := 1, immortal := false }),
     (10, { obj := .dict [(9, 1)], refcnt := 1, immortal := false })]

@[reducible] def c18Inv_obj : Invocation :=
  { heap := c18ObjHeap, owned := [10, 3], borrowed := [], err := none }

@[reducible] def c18NestedHeap : Heap :=
  sampleHeap ++
    [(9, { obj := .dict [], refcnt := 1, immortal := false }),
     (10, { obj := .list [9], refcnt := 1, immortal := false }),
     (11, { obj := .list [10], refcnt := 1, immortal := false })]

@[reducible] def c18Inv_nested : Invocation :=
  { heap := c18NestedHeap, owned := [11, 3], borrowed := [], err := none }

theorem c18_newListFromRefsDenotes_empty :
    newListFromRefsDenotes dictEnv sampleInvocation [] (.newRef 9)
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) := by
  right
  refine ⟨[], 9, sampleInvocation.alloc 9 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · unfold listNew
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl,
      by decide⟩
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects (by decide))]
    simp
  · simp [listSlotChildren]

theorem c18_newListFromRefsDenotes_one :
    newListFromRefsDenotes dictEnv c18OnePreInv [some 9] (.newRef 10)
      c18Inv_one := by
  right
  refine ⟨[], 10, c18OnePreInv.alloc 10 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · unfold listNew
    exact ⟨⟨10, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl,
      by decide⟩
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects (by decide))]
    simp
  · decide

theorem c18_newListFromRefsDenotes_bools :
    newListFromRefsDenotes dictEnv sampleInvocation [some 1, some 2]
      (.newRef 9) c18Inv_bools := by
  right
  refine ⟨[], 9, sampleInvocation.alloc 9 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · unfold listNew
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl,
      by decide⟩
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects (by decide))]
    simp
  · decide

private theorem c18Early_cell_of_lookup {s s' : Invocation} {o : ObjId}
    {k : PyObject} (h : CellIs s o k)
    (hl : s'.heap.lookup o = s.heap.lookup o) :
    CellIs s' o k := by
  rcases h with ⟨c, hc, hk⟩
  exact ⟨c, hl.trans hc, hk⟩

private theorem c18Early_cell_one_pre_9 :
    CellIs c18OnePreInv 9 (.int (PyLong.ofInt 1)) := by
  unfold CellIs
  refine ⟨{ obj := .int (PyLong.ofInt 1), refcnt := 1, immortal := false },
    ?_, rfl⟩
  unfold c18OnePreInv Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects (by decide : 9 ∉ sampleInvocation.heap.objects))]
  simp

private theorem c18Early_cell_sample_true :
    CellIs sampleInvocation 1 (.bool true) := by
  unfold CellIs
  refine ⟨{ obj := .bool true, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [sampleInvocation, sampleHeap, Heap.lookup]

private theorem c18Early_cell_sample_false :
    CellIs sampleInvocation 2 (.bool false) := by
  unfold CellIs
  refine ⟨{ obj := .bool false, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [sampleInvocation, sampleHeap, Heap.lookup]

private theorem c18Early_cell_one_9 :
    CellIs c18Inv_one 9 (.int (PyLong.ofInt 1)) := by
  have hlook := newListFromRefsDenotes_lookup_of_ne
    (E := dictEnv) (s := c18OnePreInv) (t := c18Inv_one)
    (slots := [some 9]) (l := 10) (x := 9) c18_newListFromRefsDenotes_one
    (by decide)
  exact c18Early_cell_of_lookup c18Early_cell_one_pre_9 hlook

private theorem c18Early_cell_bool_1 :
    CellIs c18Inv_bools 1 (.bool true) := by
  have hlook := newListFromRefsDenotes_lookup_of_ne
    (E := dictEnv) (s := sampleInvocation) (t := c18Inv_bools)
    (slots := [some 1, some 2]) (l := 9) (x := 1)
    c18_newListFromRefsDenotes_bools (by decide)
  exact c18Early_cell_of_lookup c18Early_cell_sample_true hlook

private theorem c18Early_cell_bool_2 :
    CellIs c18Inv_bools 2 (.bool false) := by
  have hlook := newListFromRefsDenotes_lookup_of_ne
    (E := dictEnv) (s := sampleInvocation) (t := c18Inv_bools)
    (slots := [some 1, some 2]) (l := 9) (x := 2)
    c18_newListFromRefsDenotes_bools (by decide)
  exact c18Early_cell_of_lookup c18Early_cell_sample_false hlook

private theorem c18EarlyValue_empty_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_emptyList 9) (some 9) (.array []) := by
  have hcell := newListFromRefsDenotes_newRef_cell c18_newListFromRefsDenotes_empty
  obtain ⟨c, hc, hk⟩ := hcell
  refine ParserValueDenotes.array_nil (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_emptyList 9) (o := 9) ?_
  refine ⟨c, ?_, hk⟩
  simpa [c18ValSink, witnessSink, c18Inv_emptyList] using hc

private theorem c18EarlyValue_one_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_one 10) (some 10)
      (.array [.number (ByteString.literal [0x31])]) := by
  have hcell0 := newListFromRefsDenotes_newRef_cell
    c18_newListFromRefsDenotes_one
  have hcell : CellIs (c18ValSink c18Inv_one 10).base.refs.inv 10
      (.list [9]) := by
    simpa [c18ValSink, witnessSink, listSlotChildren, c18Inv_one] using hcell0
  have hnum : ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31])) (.int (PyLong.ofInt 1)) := by
    refine ParserNumberObjectDenotes.signed
      (lex := ByteString.literal [0x31]) (v := 1) ?_ ?_ ?_
    · intro hEq
      have hlen : (ByteString.literal [0x31]).length = 1 := by decide
      rw [hEq] at hlen
      have hzero : (ByteString.empty : Bytes).length = 0 := rfl
      rw [hzero] at hlen
      omega
    · have hlist : (ByteString.literal [0x31]).toList = [0x31] := by
        simp
      change parseDecimalLong ((ByteString.literal [0x31]).toList ++ [0]) = .ok 1
      rw [hlist]
      decide
    · decide
  have hv : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_one 10) (some 9)
      (.number (ByteString.literal [0x31])) := by
    refine ParserValueDenotes.number (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_one 10) (o := 9)
      (lex := ByteString.literal [0x31]) (py := .int (PyLong.ofInt 1)) ?_ hnum
    simpa [c18ValSink, witnessSink] using c18Early_cell_one_9
  exact ParserValueDenotes.array_single (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_one 10) (o := 10) (id := 9)
    (v := .number (ByteString.literal [0x31])) hcell hv

private theorem c18EarlyValue_true_false_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_bools 9) (some 9)
      (.array [.bool true, .bool false]) := by
  have hcell0 := newListFromRefsDenotes_newRef_cell
    c18_newListFromRefsDenotes_bools
  have hcell : CellIs (c18ValSink c18Inv_bools 9).base.refs.inv 9
      (.list [1, 2]) := by
    simpa [c18ValSink, witnessSink, listSlotChildren, c18Inv_bools] using hcell0
  have hv1 : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_bools 9) (some 1) (.bool true) := by
    refine ParserValueDenotes.bool (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_bools 9) (o := 1) (b := true) rfl ?_
    simpa [c18ValSink, witnessSink] using c18Early_cell_bool_1
  have hv2 : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_bools 9) (some 2) (.bool false) := by
    refine ParserValueDenotes.bool (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_bools 9) (o := 2) (b := false) rfl ?_
    simpa [c18ValSink, witnessSink] using c18Early_cell_bool_2
  exact ParserValueDenotes.array_pair (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_bools 9) (o := 9) (id1 := 1) (id2 := 2)
    (v1 := .bool true) (v2 := .bool false) hcell hv1 hv2

/-- Concrete empty-list `FusedEndDenotes.listOk` end witness, with its pushed
root value denotation. -/
theorem witness_c18_listOk_empty :
    let st := c18EndSink sampleInvocation [] false
    let out := FusedEndResult.ok (c18ValSink c18Inv_emptyList 9) Mem.empty
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty st false out ∧
      FusedEndSuccessResult out ∧
      ParserRootSlot (c18ValSink c18Inv_emptyList 9) (some 9) ∧
      ParserValueDenotes sampleSingletons Mem.empty
        (c18ValSink c18Inv_emptyList 9) (some 9) (.array []) := by
  dsimp only
  let st := c18EndSink sampleInvocation [] false
  let t := c18Inv_emptyList
  let pre := fusedBuildPre (popLastFrame st) t 0
  let final := pre.setRoot (some 9)
  have hframes : st.base.frames = [] ++ [c18ArrayFrame] := rfl
  have hbuild : FusedBuildListDenotes dictEnv (popLastFrame st).base 0 0
      (.newRef 9) t := by
    unfold FusedBuildListDenotes
    refine ⟨?_, ?_⟩
    · simp [st, c18EndSink, c18Sink, witnessSink, c18ArrayFrame, popLastFrame]
    · simpa [st, c18EndSink, c18Sink, witnessSink, c18ArrayFrame,
        popLastFrame, fusedStackSlice, t] using c18_newListFromRefsDenotes_empty
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty pre (some 9) =
      .ok final Mem.empty := by
    have hfr : pre.base.frames = [] := by
      simp [pre, fusedBuildPre, popLastFrame, popLast, st, c18EndSink, c18Sink,
        witnessSink, c18ArrayFrame]
    unfold FusedPushDenotes
    rw [if_pos hfr]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      st false (.ok final Mem.empty) := by
    have hbuild' : FusedBuildListDenotes dictEnv (popLastFrame st).base
        c18ArrayFrame.start (st.base.refs.stack.length - c18ArrayFrame.start)
        (.newRef 9) t := by
      simpa [c18ArrayFrame, st, c18EndSink, c18Sink, witnessSink] using hbuild
    have hc := FusedEndDenotes.listOk (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := Mem.empty) ([] : List FusedFrame) c18ArrayFrame
      9 t hframes rfl rfl rfl hbuild'
    rw [hpush] at hc
    simpa [FusedEndResult.ofPush, final, pre, t] using hc
  have hfinal : final = c18ValSink c18Inv_emptyList 9 := by
    simp [final, pre, fusedBuildPre, popLastFrame, popLast,
      FusedDomState.setRoot, st, c18EndSink, c18Sink, witnessSink, t,
      c18Inv_emptyList, c18ValSink]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hfinal] using hden
  · unfold FusedEndSuccessResult
    dsimp only
    exact ⟨rfl, 9, Or.inl rfl⟩
  · have hfr : (c18ValSink c18Inv_emptyList 9).base.frames = [] := rfl
    rw [ParserRootSlot.root hfr]
    rfl
  · exact c18EarlyValue_empty_array

/-- Concrete one-number-list `FusedEndDenotes.listOk` end witness. -/
theorem witness_c18_listOk_one :
    let st := c18EndSink c18OnePreInv [some 9] false
    let out := FusedEndResult.ok (c18ValSink c18Inv_one 10) Mem.empty
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty st false out ∧
      FusedEndSuccessResult out ∧
      ParserRootSlot (c18ValSink c18Inv_one 10) (some 10) ∧
      ParserValueDenotes sampleSingletons Mem.empty
        (c18ValSink c18Inv_one 10) (some 10)
        (.array [.number (ByteString.literal [0x31])]) := by
  dsimp only
  let st := c18EndSink c18OnePreInv [some 9] false
  let t := c18Inv_one
  let pre := fusedBuildPre (popLastFrame st) t 0
  let final := pre.setRoot (some 10)
  have hframes : st.base.frames = [] ++ [c18ArrayFrame] := rfl
  have hbuild : FusedBuildListDenotes dictEnv (popLastFrame st).base 0 1
      (.newRef 10) t := by
    unfold FusedBuildListDenotes
    refine ⟨?_, ?_⟩
    · simp [st, c18EndSink, c18Sink, witnessSink, c18ArrayFrame, popLastFrame]
    · simpa [st, c18EndSink, c18Sink, witnessSink, c18ArrayFrame,
        popLastFrame, fusedStackSlice, t] using c18_newListFromRefsDenotes_one
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty pre (some 10) =
      .ok final Mem.empty := by
    have hfr : pre.base.frames = [] := by
      simp [pre, fusedBuildPre, popLastFrame, popLast, st, c18EndSink, c18Sink,
        witnessSink, c18ArrayFrame]
    unfold FusedPushDenotes
    rw [if_pos hfr]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      st false (.ok final Mem.empty) := by
    have hbuild' : FusedBuildListDenotes dictEnv (popLastFrame st).base
        c18ArrayFrame.start (st.base.refs.stack.length - c18ArrayFrame.start)
        (.newRef 10) t := by
      simpa [c18ArrayFrame, st, c18EndSink, c18Sink, witnessSink] using hbuild
    have hc := FusedEndDenotes.listOk (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := Mem.empty) ([] : List FusedFrame) c18ArrayFrame
      10 t hframes rfl rfl rfl hbuild'
    rw [hpush] at hc
    simpa [FusedEndResult.ofPush, final, pre, t] using hc
  have hfinal : final = c18ValSink c18Inv_one 10 := by
    simp [final, pre, fusedBuildPre, popLastFrame, popLast,
      FusedDomState.setRoot, st, c18EndSink, c18Sink, witnessSink, t,
      c18Inv_one, c18OnePreInv, c18ValSink]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hfinal] using hden
  · unfold FusedEndSuccessResult
    dsimp only
    exact ⟨rfl, 10, Or.inl rfl⟩
  · have hfr : (c18ValSink c18Inv_one 10).base.frames = [] := rfl
    rw [ParserRootSlot.root hfr]
    rfl
  · exact c18EarlyValue_one_array

/-- Concrete boolean-array (`[true,false]`) `FusedEndDenotes.listOk` end
witness. -/
theorem witness_c18_listOk_true_false :
    let st := c18EndSink sampleInvocation [some 1, some 2] false
    let out := FusedEndResult.ok (c18ValSink c18Inv_bools 9) Mem.empty
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty st false out ∧
      FusedEndSuccessResult out ∧
      ParserRootSlot (c18ValSink c18Inv_bools 9) (some 9) ∧
      ParserValueDenotes sampleSingletons Mem.empty
        (c18ValSink c18Inv_bools 9) (some 9)
        (.array [.bool true, .bool false]) := by
  dsimp only
  let st := c18EndSink sampleInvocation [some 1, some 2] false
  let t := c18Inv_bools
  let pre := fusedBuildPre (popLastFrame st) t 0
  let final := pre.setRoot (some 9)
  have hframes : st.base.frames = [] ++ [c18ArrayFrame] := rfl
  have hbuild : FusedBuildListDenotes dictEnv (popLastFrame st).base 0 2
      (.newRef 9) t := by
    unfold FusedBuildListDenotes
    refine ⟨?_, ?_⟩
    · simp [st, c18EndSink, c18Sink, witnessSink, c18ArrayFrame, popLastFrame]
    · simpa [st, c18EndSink, c18Sink, witnessSink, c18ArrayFrame,
        popLastFrame, fusedStackSlice, t] using
          c18_newListFromRefsDenotes_bools
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty pre (some 9) =
      .ok final Mem.empty := by
    have hfr : pre.base.frames = [] := by
      simp [pre, fusedBuildPre, popLastFrame, popLast, st, c18EndSink, c18Sink,
        witnessSink, c18ArrayFrame]
    unfold FusedPushDenotes
    rw [if_pos hfr]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      st false (.ok final Mem.empty) := by
    have hbuild' : FusedBuildListDenotes dictEnv (popLastFrame st).base
        c18ArrayFrame.start (st.base.refs.stack.length - c18ArrayFrame.start)
        (.newRef 9) t := by
      simpa [c18ArrayFrame, st, c18EndSink, c18Sink, witnessSink] using hbuild
    have hc := FusedEndDenotes.listOk (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := Mem.empty) ([] : List FusedFrame) c18ArrayFrame
      9 t hframes rfl rfl rfl hbuild'
    rw [hpush] at hc
    simpa [FusedEndResult.ofPush, final, pre, t] using hc
  have hfinal : final = c18ValSink c18Inv_bools 9 := by
    simp [final, pre, fusedBuildPre, popLastFrame, popLast,
      FusedDomState.setRoot, st, c18EndSink, c18Sink, witnessSink, t,
      c18Inv_bools, c18ValSink]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hfinal] using hden
  · unfold FusedEndSuccessResult
    dsimp only
    exact ⟨rfl, 9, Or.inl rfl⟩
  · have hfr : (c18ValSink c18Inv_bools 9).base.frames = [] := rfl
    rw [ParserRootSlot.root hfr]
    rfl
  · exact c18EarlyValue_true_false_array

/-! ## Push-result simplification -/

theorem FusedPushDenotes_some_of_frames_nil {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {l : ObjId}
    (hp : FusedPushDenotes A E m st (some l) = .ok st' m')
    (hframes : st.base.frames = []) :
    st' = st.setRoot (some l) ∧ m' = m := by
  unfold FusedPushDenotes at hp
  rw [if_pos hframes] at hp
  injection hp with hst hm
  exact ⟨hst.symm, hm.symm⟩

theorem FusedPushDenotes_some_of_frames_ne {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {l : ObjId}
    (hp : FusedPushDenotes A E m st (some l) = .ok st' m')
    (hframes : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap) :
    st' = st.pushStack (some l) ∧
      m' = writeStackSlotMem st m st.base.refs.stack.length := by
  unfold FusedPushDenotes at hp
  rw [if_neg hframes, if_pos hlt] at hp
  injection hp with hst hm
  exact ⟨hst.symm, hm.symm⟩

private theorem append_some_ne_single_none {pre : List (Option ObjId)} {o : ObjId} :
    pre ++ [some o] ≠ [none] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hpre : pre.length = 0 := by omega
  have hpre' : pre = [] := List.length_eq_zero_iff.mp hpre
  rw [hpre'] at h
  simp at h

theorem pushStack_none_stack {st : FusedDomState} :
    (st.pushStack none).base.refs.stack = st.base.refs.stack ++ [none] := rfl

theorem pushStack_none_root {st : FusedDomState} :
    (st.pushStack none).base.refs.root = st.base.refs.root := rfl

theorem pushStack_none_frames {st : FusedDomState} :
    (st.pushStack none).base.frames =
      (if st.base.frames = [] then [] else markLastFailed st.base.frames) := rfl

theorem setRoot_none_root {st : FusedDomState} :
    (st.setRoot none).base.refs.root = none := rfl

theorem setRoot_none_stack {st : FusedDomState} :
    (st.setRoot none).base.refs.stack = st.base.refs.stack := rfl

theorem setRoot_some_root {st : FusedDomState} {o : ObjId} :
    (st.setRoot (some o)).base.refs.root = some o := rfl

theorem setRoot_some_stack {st : FusedDomState} {o : ObjId} :
    (st.setRoot (some o)).base.refs.stack = st.base.refs.stack := rfl

/-- Pushing `none` cannot satisfy `FusedEndSuccessResult` when the state has
nonempty frames, an empty stack, root `none`, nonempty capacity and a
successful push. -/
theorem FusedPushDenotes_none_ok_not_success {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState}
    (hp : FusedPushDenotes A E m st none = .ok st' m')
    (hframes : st.base.frames ≠ [])
    (hstack : st.base.refs.stack = [])
    (hroot : st.base.refs.root = none)
    (hcap : 0 < st.base.stackCap) :
    ¬ FusedEndSuccessResult (.ok st' m') := by
  intro hs
  have hlt : st.base.refs.stack.length < st.base.stackCap := by
    rw [hstack]; simpa using hcap
  have hp' : st' = st.pushStack none ∧
      m' = writeStackSlotMem st m st.base.refs.stack.length := by
    unfold FusedPushDenotes at hp
    rw [if_neg hframes, if_pos hlt] at hp
    injection hp with hst hm
    exact ⟨hst.symm, hm.symm⟩
  obtain ⟨hst, -⟩ := hp'
  obtain ⟨-, o, hor | ⟨pre, hpre⟩⟩ := hs
  · rw [hst] at hor
    rw [pushStack_none_root, hroot] at hor
    cases hor
  · rw [hst] at hpre
    have hs' : (st.pushStack none).base.refs.stack = [none] := by
      simp [pushStack_none_stack, hstack]
    rw [hs'] at hpre
    exact append_some_ne_single_none hpre.symm

private theorem frames_split_ne_nil {rest : List FusedFrame} {f : FusedFrame}
    (h : rest ++ [f] = []) : False := by
  cases rest <;> simp at h

/-- Pushing `none` cannot produce a successful container-close result when the
pre-state has an empty stack, no root, and positive inline capacity. -/
theorem FusedPushDenotes_none_ok_not_success' {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState}
    (hp : FusedPushDenotes A E m st none = .ok st' m')
    (hstack : st.base.refs.stack = [])
    (hroot : st.base.refs.root = none)
    (hcap : 0 < st.base.stackCap) :
    ¬ FusedEndSuccessResult (.ok st' m') := by
  by_cases hframes : st.base.frames = []
  · intro hs
    unfold FusedPushDenotes at hp
    rw [if_pos hframes] at hp
    injection hp with hst hm
    obtain ⟨-, o, hor | ⟨pre, hpre⟩⟩ := hs
    · rw [← hst] at hor
      rw [setRoot_none_root] at hor
      cases hor
    · rw [← hst] at hpre
      rw [setRoot_none_stack, hstack] at hpre
      have hlen := congrArg List.length hpre
      simp at hlen
  · exact FusedPushDenotes_none_ok_not_success hp hframes hstack hroot hcap

/-- A successful array `Fused.end` result whose chosen outcome is denoted by
`FusedEndDenotes` pushes the source-built list and carries the array value
denotation of its child stack slots. -/
theorem FusedEndDenotes_listOk_value {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {out : FusedEndResult}
    {rest : List FusedFrame} {f : FusedFrame}
    {slots : List (Option ObjId)} {vs : List LeanLLVM.JSON.Value}
    (hden : FusedEndDenotes S A E m st false out)
    (hsucc : FusedEndSuccessResult out)
    (hf : st.base.frames = rest ++ [f])
    (hobj : f.isObject = false)
    (hfailed : f.failed = false)
    (hstart : f.start = 0)
    (hstack : st.base.refs.stack = slots)
    (hroot : st.base.refs.root = none)
    (hpending : st.base.pending = none)
    (hcap : st.base.stackCap = fusedInlineNodes)
    (hv : ParserValuesDenote S m st (listSlotChildren slots) vs) :
    ∃ (st' : FusedDomState) (m' : Mem) (l : ObjId),
      out = .ok st' m' ∧
      ParserRootSlot st' (some l) ∧
      ParserValueDenotes S m' st' (some l) (.array vs) := by
  classical
  cases hden with
  | depthBad hf0 =>
      exact (frames_split_ne_nil (hf.symm.trans hf0)).elim
  | frameMismatch rest' f' hf' hne =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      exact (hne hobj).elim
  | oddObject rest' f' hf' hmatch hisObj hfailed' hodd =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      exact (by rw [hobj] at hisObj; cases hisObj)
  | frameFailed rest' f' hf' hmatch hfailed' hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hfailed] at hfailed'
      cases hfailed'
  | listOk rest' f' l t hf' hobj' hisObj' hfailed' hbuild =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      have hbuild' : FusedBuildListDenotes E (popLastFrame st).base 0
          slots.length (.newRef l) t := by
        simpa [FusedBuildListDenotes, hstart, hstack, popLastFrame] using hbuild
      unfold FusedBuildListDenotes at hbuild'
      obtain ⟨hb, hnd⟩ := hbuild'
      have hnd' : newListFromRefsDenotes E (popLastFrame st).base.refs.inv
          slots (.newRef l) t := by
        simpa [popLastFrame, hstack] using hnd
      have hcell_t : CellIs t l (.list (listSlotChildren slots)) :=
        newListFromRefsDenotes_newRef_cell hnd'
      have hmiss_t : st.base.refs.inv.heap.lookup l = none := by
        have h := newListFromRefsDenotes_fresh_lookup hnd'
        simpa [popLastFrame] using h
      have hlook_t : ∀ x, x ≠ l →
          t.heap.lookup x = st.base.refs.inv.heap.lookup x := by
        intro x hx
        have h := newListFromRefsDenotes_lookup_of_ne hnd' hx
        simpa [popLastFrame] using h
      have hpop : popLastFrame st = { st with base := { st.base with frames := rest } } :=
        popLastFrame_of_split hf
      let pre := fusedBuildPre (popLastFrame st) t f.start
      have hpre_frames : pre.base.frames = rest := by
        simp [pre, fusedBuildPre, hpop]
      have hpre_stack : pre.base.refs.stack = [] := by
        simp [pre, fusedBuildPre, hpop, hstart, hstack]
      have hpre_root : pre.base.refs.root = none := by
        simp [pre, fusedBuildPre, hpop, hroot]
      have hpre_cap : pre.base.stackCap = fusedInlineNodes := by
        simp [pre, fusedBuildPre, hpop, hcap]
      have hpre_inv : pre.base.refs.inv = t := rfl
      cases hpush : FusedPushDenotes A E m pre (some l) with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs0 : st0.base.pending = none ∧
              (∃ o : ObjId, st0.base.refs.root = some o ∨
                ∃ pre : List (Option ObjId),
                  st0.base.refs.stack = pre ++ [some o]) := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          obtain ⟨hpend0, -⟩ := hs0
          have hpend_eq : st0.base.pending = st.base.pending := by
            rw [hpend0, hpending]
          by_cases hrest : rest = []
          · subst hrest
            have hpre_frames_nil : pre.base.frames = [] := by
              rw [hpre_frames]
            obtain ⟨hst0, -⟩ := FusedPushDenotes_some_of_frames_nil hpush
              hpre_frames_nil
            have hframes0 : st0.base.frames = [] := by
              rw [hst0]
              simp [FusedDomState.setRoot, hpre_frames_nil]
            have hroot0 : st0.base.refs.root = some l := by
              rw [hst0]
              simp [FusedDomState.setRoot]
            have hrootSlot : ParserRootSlot st0 (some l) := by
              rw [ParserRootSlot.root hframes0]
              exact hroot0
            have hinv0 : st0.base.refs.inv = t := by
              rw [hst0]
              simp [FusedDomState.setRoot, pre, fusedBuildPre]
            have hcell0 : CellIs st0.base.refs.inv l
                (.list (listSlotChildren slots)) := by
              rw [hinv0]
              exact hcell_t
            have hlook0 : ∀ x, x ≠ l →
                st0.base.refs.inv.heap.lookup x =
                  st.base.refs.inv.heap.lookup x := by
              intro x hx
              rw [hinv0]
              exact hlook_t x hx
            have hv0 : ParserValuesDenote S m0 st0
                (listSlotChildren slots) vs :=
              ParserValuesDenote.transport_of_ne (m := m) (m' := m0)
                hmiss_t hlook0 hpend_eq hv
            refine ⟨st0, m0, l, ?_, hrootSlot,
              ParserValueDenotes.array l (listSlotChildren slots) vs
                hcell0 hv0⟩
            simp [FusedEndResult.ofPush, hpush]
          · have hne_pre : pre.base.frames ≠ [] := by
              rw [hpre_frames]
              exact hrest
            have hlt_pre : pre.base.refs.stack.length < pre.base.stackCap := by
              rw [hpre_stack, hpre_cap]
              decide
            obtain ⟨hst0, -⟩ := FusedPushDenotes_some_of_frames_ne hpush
              hne_pre hlt_pre
            have hframes0 : st0.base.frames = rest := by
              rw [hst0]
              simp [FusedDomState.pushStack, hpre_frames]
            have hstack0 : st0.base.refs.stack = [some l] := by
              rw [hst0]
              simp [FusedDomState.pushStack, hpre_stack]
            have hne0 : st0.base.frames ≠ [] := by
              rw [hframes0]
              exact hrest
            have hrootSlot : ParserRootSlot st0 (some l) := by
              rw [ParserRootSlot.stack hne0, hstack0]
              simp
            have hinv0 : st0.base.refs.inv = t := by
              rw [hst0]
              simp [FusedDomState.pushStack, pre, fusedBuildPre]
            have hcell0 : CellIs st0.base.refs.inv l
                (.list (listSlotChildren slots)) := by
              rw [hinv0]
              exact hcell_t
            have hlook0 : ∀ x, x ≠ l →
                st0.base.refs.inv.heap.lookup x =
                  st.base.refs.inv.heap.lookup x := by
              intro x hx
              rw [hinv0]
              exact hlook_t x hx
            have hv0 : ParserValuesDenote S m0 st0
                (listSlotChildren slots) vs :=
              ParserValuesDenote.transport_of_ne (m := m) (m' := m0)
                hmiss_t hlook0 hpend_eq hv
            refine ⟨st0, m0, l, ?_, hrootSlot,
              ParserValueDenotes.array l (listSlotChildren slots) vs
                hcell0 hv0⟩
            simp [FusedEndResult.ofPush, hpush]
  | listFail rest' f' t hf' hobj' hisObj' hfailed' hbuild hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      have hrel_stack : (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.refs.stack = [] := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedListFailNote, popLastFrame,
          popLast, hstart, hstack]
      have hrel_root : (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.refs.root = none := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedListFailNote, FusedDomState.noteInvDom,
          popLastFrame, popLast, hroot]
      have hrel_cap : 0 < (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.stackCap := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedListFailNote, FusedDomState.noteInvDom,
          popLastFrame, popLast, hcap]
        decide
      cases hpush : FusedPushDenotes A E m
          (fusedReleaseTruncate (fusedListFailNote st t) f.start
            (st.base.refs.stack.length - f.start)) none with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs : FusedEndSuccessResult (.ok st0 m0) := by
            simpa [FusedEndResult.ofPush] using hsucc
          have hnot := FusedPushDenotes_none_ok_not_success'
            (st := fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)) hpush
            hrel_stack hrel_root hrel_cap
          exact (hnot hs).elim
  | dictOk rest' f' d t outSlots hf' hobj' hisObj' hfailed' heven hden houtlen =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'
  | dictFail rest' f' t outSlots hf' hobj' hisObj' hfailed' heven hden houtlen hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'

/-! ## Concrete C18 witness states and value denotations -/

private theorem cellIs_onePreInv_9 :
    CellIs c18OnePreInv 9 (.int (PyLong.ofInt 1)) := by
  unfold CellIs
  refine ⟨{ obj := .int (PyLong.ofInt 1), refcnt := 1, immortal := false },
    ?_, rfl⟩
  unfold c18OnePreInv Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects (by decide : 9 ∉ sampleInvocation.heap.objects))]
  simp

private theorem cellIs_sample_true :
    CellIs sampleInvocation 1 (.bool true) := by
  unfold CellIs
  refine ⟨{ obj := .bool true, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [sampleInvocation, sampleHeap, Heap.lookup]

private theorem cellIs_sample_false :
    CellIs sampleInvocation 2 (.bool false) := by
  unfold CellIs
  refine ⟨{ obj := .bool false, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [sampleInvocation, sampleHeap, Heap.lookup]

private theorem cellIs_of_lookup_eq_inv {s s' : Invocation} {o : ObjId}
    {k : PyObject} (h : CellIs s o k)
    (hl : s'.heap.lookup o = s.heap.lookup o) :
    CellIs s' o k := by
  rcases h with ⟨c, hc, hk⟩
  exact ⟨c, hl.trans hc, hk⟩

private theorem c18Inv_one_cell_9 :
    CellIs c18Inv_one 9 (.int (PyLong.ofInt 1)) := by
  have hlook := newListFromRefsDenotes_lookup_of_ne
    (E := dictEnv) (s := c18OnePreInv) (t := c18Inv_one)
    (slots := [some 9]) (l := 10) (x := 9) c18_newListFromRefsDenotes_one
    (by decide)
  exact cellIs_of_lookup_eq_inv cellIs_onePreInv_9 hlook

private theorem c18Inv_bools_cell_1 :
    CellIs c18Inv_bools 1 (.bool true) := by
  have hlook := newListFromRefsDenotes_lookup_of_ne
    (E := dictEnv) (s := sampleInvocation) (t := c18Inv_bools)
    (slots := [some 1, some 2]) (l := 9) (x := 1)
    c18_newListFromRefsDenotes_bools (by decide)
  exact cellIs_of_lookup_eq_inv cellIs_sample_true hlook

private theorem c18Inv_bools_cell_2 :
    CellIs c18Inv_bools 2 (.bool false) := by
  have hlook := newListFromRefsDenotes_lookup_of_ne
    (E := dictEnv) (s := sampleInvocation) (t := c18Inv_bools)
    (slots := [some 1, some 2]) (l := 9) (x := 2)
    c18_newListFromRefsDenotes_bools (by decide)
  exact cellIs_of_lookup_eq_inv cellIs_sample_false hlook

private theorem c18Inv_obj_cell_9 :
    CellIs c18Inv_obj 9 (.str { kind := .ascii, codePoints := [0x61] }) := by
  unfold CellIs
  refine ⟨{ obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }, ?_, rfl⟩
  simp [c18Inv_obj, c18ObjHeap, sampleHeap, Heap.lookup]

private theorem c18Inv_obj_cell_10 :
    CellIs c18Inv_obj 10 (.dict [(9, 1)]) := by
  unfold CellIs
  refine ⟨{ obj := .dict [(9, 1)], refcnt := 1, immortal := false },
    ?_, rfl⟩
  simp [c18Inv_obj, c18ObjHeap, sampleHeap, Heap.lookup]

private theorem c18Inv_obj_cell_1 :
    CellIs c18Inv_obj 1 (.bool true) := by
  unfold CellIs
  refine ⟨{ obj := .bool true, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [c18Inv_obj, c18ObjHeap, sampleHeap, Heap.lookup]

private theorem c18Inv_nested_cell_9 :
    CellIs c18Inv_nested 9 (.dict []) := by
  unfold CellIs
  refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
  simp [c18Inv_nested, c18NestedHeap, sampleHeap, Heap.lookup]

private theorem c18Inv_nested_cell_10 :
    CellIs c18Inv_nested 10 (.list [9]) := by
  unfold CellIs
  refine ⟨{ obj := .list [9], refcnt := 1, immortal := false }, ?_, rfl⟩
  simp [c18Inv_nested, c18NestedHeap, sampleHeap, Heap.lookup]

private theorem c18Inv_nested_cell_11 :
    CellIs c18Inv_nested 11 (.list [10]) := by
  unfold CellIs
  refine ⟨{ obj := .list [10], refcnt := 1, immortal := false }, ?_, rfl⟩
  simp [c18Inv_nested, c18NestedHeap, sampleHeap, Heap.lookup]

theorem witness_c18_ParserValueDenotes_empty_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_emptyList 9) (some 9) (.array []) := by
  have hcell := newListFromRefsDenotes_newRef_cell c18_newListFromRefsDenotes_empty
  obtain ⟨c, hc, hk⟩ := hcell
  -- `listSlotChildren []` is definitionally empty.
  refine ParserValueDenotes.array_nil (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_emptyList 9) (o := 9) ?_
  refine ⟨c, ?_, hk⟩
  simpa [c18ValSink, witnessSink, c18Inv_emptyList] using hc

theorem witness_c18_ParserValueDenotes_one_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_one 10) (some 10)
      (.array [.number (ByteString.literal [0x31])]) := by
  have hcell0 := newListFromRefsDenotes_newRef_cell
    c18_newListFromRefsDenotes_one
  have hcell : CellIs (c18ValSink c18Inv_one 10).base.refs.inv 10
      (.list [9]) := by
    simpa [c18ValSink, witnessSink, listSlotChildren, c18Inv_one] using hcell0
  have hnum : ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31])) (.int (PyLong.ofInt 1)) := by
    refine ParserNumberObjectDenotes.signed
      (lex := ByteString.literal [0x31]) (v := 1) ?_ ?_ ?_
    · intro hEq
      have hlen : (ByteString.literal [0x31]).length = 1 := by decide
      rw [hEq] at hlen
      have hzero : (ByteString.empty : Bytes).length = 0 := rfl
      rw [hzero] at hlen
      omega
    · have hlist : (ByteString.literal [0x31]).toList = [0x31] := by
        simp
      change parseDecimalLong ((ByteString.literal [0x31]).toList ++ [0]) = .ok 1
      rw [hlist]
      decide
    · decide
  have hv : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_one 10) (some 9)
      (.number (ByteString.literal [0x31])) := by
    refine ParserValueDenotes.number (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_one 10) (o := 9)
      (lex := ByteString.literal [0x31]) (py := .int (PyLong.ofInt 1)) ?_ hnum
    simpa [c18ValSink, witnessSink] using c18Inv_one_cell_9
  exact ParserValueDenotes.array_single (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_one 10) (o := 10) (id := 9)
    (v := .number (ByteString.literal [0x31])) hcell hv

theorem witness_c18_ParserValueDenotes_true_false_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_bools 9) (some 9)
      (.array [.bool true, .bool false]) := by
  have hcell0 := newListFromRefsDenotes_newRef_cell
    c18_newListFromRefsDenotes_bools
  have hcell : CellIs (c18ValSink c18Inv_bools 9).base.refs.inv 9
      (.list [1, 2]) := by
    simpa [c18ValSink, witnessSink, listSlotChildren, c18Inv_bools] using hcell0
  have hv1 : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_bools 9) (some 1) (.bool true) := by
    refine ParserValueDenotes.bool (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_bools 9) (o := 1) (b := true) rfl ?_
    simpa [c18ValSink, witnessSink] using c18Inv_bools_cell_1
  have hv2 : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_bools 9) (some 2) (.bool false) := by
    refine ParserValueDenotes.bool (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_bools 9) (o := 2) (b := false) rfl ?_
    simpa [c18ValSink, witnessSink] using c18Inv_bools_cell_2
  exact ParserValueDenotes.array_pair (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_bools 9) (o := 9) (id1 := 1) (id2 := 2)
    (v1 := .bool true) (v2 := .bool false) hcell hv1 hv2

theorem witness_c18_ParserValueDenotes_object_true :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_obj 10) (some 10)
      (.object [([0x61], .bool true)]) := by
  have hcell : CellIs (c18ValSink c18Inv_obj 10).base.refs.inv 10
      (.dict [(9, 1)]) := by
    simpa [c18ValSink, witnessSink] using c18Inv_obj_cell_10
  have hkey : ∃ kps : PyStr,
      CellIs (c18ValSink c18Inv_obj 10).base.refs.inv 9 (.str kps) ∧
        kps.codePoints = [0x61] := by
    refine ⟨{ kind := .ascii, codePoints := [0x61] }, ?_, rfl⟩
    simpa [c18ValSink, witnessSink] using c18Inv_obj_cell_9
  have hval : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_obj 10) (some 1) (.bool true) := by
    refine ParserValueDenotes.bool (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_obj 10) (o := 1) (b := true) rfl ?_
    simpa [c18ValSink, witnessSink] using c18Inv_obj_cell_1
  exact ParserValueDenotes.object_single (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_obj 10) (o := 10) (k := 9) (v := 1)
    (key := [0x61]) (val := .bool true) hcell hkey hval

/-- An empty-slot successful `newDictFromRefsDenotes` produces a fresh dict cell
with no entries. -/
theorem newDictFromRefsDenotes_empty_newRef_cell {S : Singletons} {E : Env}
    {s t : Invocation} {d : ObjId}
    (h : newDictFromRefsDenotes S E s [] (.newRef d) t []) :
    CellIs t d (.dict []) := by
  unfold newDictFromRefsDenotes at h
  rcases h with ⟨out, e, hzero, herr, hout⟩ |
    ⟨out, e, hnz, herr, hout⟩ |
    ⟨sp, d0, t0, t', out, hcre, hpairs, htrace, hr, ht, hout⟩ |
    ⟨sp, pref, rest, k, v, d0, t0, t', hsplit, hcre, hpairs, htrace, hr, ht, hout⟩
  · unfold dictNew at herr
    obtain ⟨hrnull, -⟩ := herr
    cases hrnull
  · unfold dictNewPresized at herr
    obtain ⟨hrnull, -⟩ := herr
    cases hrnull
  · have hd0 : d0 = d := by
      injection hr with hEq
      exact hEq.symm
    subst d0
    rcases sp with ⟨pairs, tail, hsplit, htailLen⟩
    have hpairs : pairs = [] := by
      cases pairs with
      | nil => rfl
      | cons p ps => simp [livePairSlots] at hsplit
    subst pairs
    have htEq : t' = t0 := by
      cases htrace
      rfl
    rcases hcre with ⟨-, -, -, c, hlook, hobj⟩
    refine ⟨c, ?_, hobj⟩
    simpa [ht, htEq] using hlook
  · cases hr

/-- A successful empty-object `Fused.end` result pushes the fresh empty dict
and denotes the empty JSON object. -/
theorem FusedEndDenotes_dictOk_empty_value {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState} {out : FusedEndResult}
    {rest : List FusedFrame} {f : FusedFrame}
    (hden : FusedEndDenotes S A E m st true out)
    (hsucc : FusedEndSuccessResult out)
    (hf : st.base.frames = rest ++ [f])
    (hobj : f.isObject = true)
    (hfailed : f.failed = false)
    (hstart : f.start = 0)
    (hstack : st.base.refs.stack = [])
    (hroot : st.base.refs.root = none)
    (hcap : st.base.stackCap = fusedInlineNodes) :
    ∃ (st' : FusedDomState) (m' : Mem) (d : ObjId),
      out = .ok st' m' ∧
      ParserRootSlot st' (some d) ∧
      ParserValueDenotes S m' st' (some d) (.object []) := by
  classical
  cases hden with
  | depthBad hf0 =>
      exact (frames_split_ne_nil (hf.symm.trans hf0)).elim
  | frameMismatch rest' f' hf' hne =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      exact (hne hobj).elim
  | oddObject rest' f' hf' hmatch hisObj hfailed' hodd =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hstack, hstart] at hodd
      exact (hodd (by decide)).elim
  | frameFailed rest' f' hf' hmatch hfailed' hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hfailed] at hfailed'
      cases hfailed'
  | listOk rest' f' l t hf' hobj' hisObj' hfailed' hbuild =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'
  | listFail rest' f' t hf' hobj' hisObj' hfailed' hbuild hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'
  | dictOk rest' f' d t outSlots hf' hobj' hisObj' hfailed' heven hbuild houtlen =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      have hbuild' : FusedBuildDictDenotes S E (popLastFrame st).base 0 0
          (.newRef d) t outSlots := by
        simpa [FusedBuildDictDenotes, hstart, hstack, popLastFrame] using hbuild
      unfold FusedBuildDictDenotes at hbuild'
      obtain ⟨hb, hnd⟩ := hbuild'
      have houtnil : outSlots = [] := by
        have hlen : outSlots.length = 0 := by
          simpa [hstart, hstack] using houtlen
        exact List.length_eq_zero_iff.mp hlen
      subst outSlots
      have hnd' : newDictFromRefsDenotes S E (popLastFrame st).base.refs.inv
          [] (.newRef d) t [] := by
        simpa [popLastFrame, hstack] using hnd
      have hcell_t : CellIs t d (.dict []) :=
        newDictFromRefsDenotes_empty_newRef_cell hnd'
      have hpop : popLastFrame st = { st with base := { st.base with frames := rest } } :=
        popLastFrame_of_split hf
      let pre := fusedBuildPre (popLastFrame st) t f.start
      have hpre_frames : pre.base.frames = rest := by
        simp [pre, fusedBuildPre, hpop]
      have hpre_stack : pre.base.refs.stack = [] := by
        simp [pre, fusedBuildPre, hpop, hstart, hstack]
      have hpre_root : pre.base.refs.root = none := by
        simp [pre, fusedBuildPre, hpop, hroot]
      have hpre_cap : pre.base.stackCap = fusedInlineNodes := by
        simp [pre, fusedBuildPre, hpop, hcap]
      cases hpush : FusedPushDenotes A E m pre (some d) with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs0 : st0.base.pending = none ∧
              (∃ o : ObjId, st0.base.refs.root = some o ∨
                ∃ pre : List (Option ObjId),
                  st0.base.refs.stack = pre ++ [some o]) := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          by_cases hrest : rest = []
          · subst hrest
            have hpre_frames_nil : pre.base.frames = [] := by
              rw [hpre_frames]
            obtain ⟨hst0, -⟩ := FusedPushDenotes_some_of_frames_nil hpush
              hpre_frames_nil
            have hframes0 : st0.base.frames = [] := by
              rw [hst0]
              simp [FusedDomState.setRoot, hpre_frames_nil]
            have hroot0 : st0.base.refs.root = some d := by
              rw [hst0]
              simp [FusedDomState.setRoot]
            have hrootSlot : ParserRootSlot st0 (some d) := by
              rw [ParserRootSlot.root hframes0]
              exact hroot0
            have hinv0 : st0.base.refs.inv = t := by
              rw [hst0]
              simp [FusedDomState.setRoot, pre, fusedBuildPre]
            have hcell0 : CellIs st0.base.refs.inv d (.dict []) := by
              rw [hinv0]
              exact hcell_t
            refine ⟨st0, m0, d, ?_, hrootSlot,
              ParserValueDenotes.object_nil (S := S) (m := m0)
                (st := st0) (o := d) hcell0⟩
            simp [FusedEndResult.ofPush, hpush]
          · have hne_pre : pre.base.frames ≠ [] := by
              rw [hpre_frames]
              exact hrest
            have hlt_pre : pre.base.refs.stack.length < pre.base.stackCap := by
              rw [hpre_stack, hpre_cap]
              decide
            obtain ⟨hst0, -⟩ := FusedPushDenotes_some_of_frames_ne hpush
              hne_pre hlt_pre
            have hframes0 : st0.base.frames = rest := by
              rw [hst0]
              simp [FusedDomState.pushStack, hpre_frames]
            have hstack0 : st0.base.refs.stack = [some d] := by
              rw [hst0]
              simp [FusedDomState.pushStack, hpre_stack]
            have hne0 : st0.base.frames ≠ [] := by
              rw [hframes0]
              exact hrest
            have hrootSlot : ParserRootSlot st0 (some d) := by
              rw [ParserRootSlot.stack hne0, hstack0]
              simp
            have hinv0 : st0.base.refs.inv = t := by
              rw [hst0]
              simp [FusedDomState.pushStack, pre, fusedBuildPre]
            have hcell0 : CellIs st0.base.refs.inv d (.dict []) := by
              rw [hinv0]
              exact hcell_t
            refine ⟨st0, m0, d, ?_, hrootSlot,
              ParserValueDenotes.object_nil (S := S) (m := m0)
                (st := st0) (o := d) hcell0⟩
            simp [FusedEndResult.ofPush, hpush]
  | dictFail rest' f' t outSlots hf' hobj' hisObj' hfailed' heven hbuild houtlen hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      have houtnil : outSlots = [] := by
        have hlen : outSlots.length = 0 := by
          simpa [hstart, hstack] using houtlen
        exact List.length_eq_zero_iff.mp hlen
      have hrel_stack : (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
          f.start (st.base.refs.stack.length - f.start)).base.refs.stack = [] := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote, FusedDomState.noteInvDom,
          fusedSliceReplace, FusedDomState.setStackDom, FusedDomState.setInvDom,
          popLastFrame, popLast, hstart, hstack, houtnil]
      have hrel_root : (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
          f.start (st.base.refs.stack.length - f.start)).base.refs.root = none := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote, FusedDomState.noteInvDom,
          fusedSliceReplace, FusedDomState.setStackDom, FusedDomState.setInvDom,
          popLastFrame, popLast, hroot]
      have hrel_cap : 0 < (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
          f.start (st.base.refs.stack.length - f.start)).base.stackCap := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote, FusedDomState.noteInvDom,
          fusedSliceReplace, FusedDomState.setStackDom, FusedDomState.setInvDom,
          popLastFrame, popLast, hcap]
        decide
      cases hpush : FusedPushDenotes A E m
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)) none with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs0 : st0.base.pending = none ∧
              (∃ o : ObjId, st0.base.refs.root = some o ∨
                ∃ pre : List (Option ObjId),
                  st0.base.refs.stack = pre ++ [some o]) := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          have hs : FusedEndSuccessResult (.ok st0 m0) := by
            simpa [FusedEndResult.ofPush] using hsucc
          have hnot := FusedPushDenotes_none_ok_not_success'
            (st := fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
              f.start (st.base.refs.stack.length - f.start)) hpush
            hrel_stack hrel_root hrel_cap
          exact (hnot hs).elim

theorem c18_newDictFromRefsDenotes_empty :
    newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation [] (.newRef 9)
      (sampleInvocation.alloc 9 (.dict [])) [] := by
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, 9,
    sampleInvocation.alloc 9 (.dict []), sampleInvocation.alloc 9 (.dict []), [],
    ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Or.inl ⟨rfl, [], ?_⟩, rfl, by decide, ?_⟩
    · unfold dictNew
      dsimp only
      exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
    · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
      simp [sampleInvocation, Invocation.alloc, Heap.lookup]
  · intro p hp
    cases hp
  · exact DictLoopTrace.nil _
  · simp [clearedSlots, clearedPairsSlots]

private theorem cellIs_emptyDictInv_9 :
    CellIs c18Inv_emptyDict 9 (.dict []) := by
  unfold CellIs
  refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
  unfold c18Inv_emptyDict Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects
      (by decide : 9 ∉ sampleInvocation.heap.objects))]
  simp

theorem witness_c18_ParserValueDenotes_empty_object :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_emptyDict 9) (some 9) (.object []) := by
  refine ParserValueDenotes.object_nil (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_emptyDict 9) (o := 9) ?_
  simpa [c18ValSink, witnessSink] using cellIs_emptyDictInv_9

theorem witness_c18_dictOk_empty :
    let st := c18EndSink sampleInvocation [] true
    let out := FusedEndResult.ok (c18ValSink c18Inv_emptyDict 9) Mem.empty
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty st true out ∧
      FusedEndSuccessResult out ∧
      ParserRootSlot (c18ValSink c18Inv_emptyDict 9) (some 9) ∧
      ParserValueDenotes sampleSingletons Mem.empty
        (c18ValSink c18Inv_emptyDict 9) (some 9) (.object []) := by
  dsimp only
  let st := c18EndSink sampleInvocation [] true
  let t := c18Inv_emptyDict
  let pre := fusedBuildPre (popLastFrame st) t 0
  let final := pre.setRoot (some 9)
  have hframes : st.base.frames = [] ++ [c18ObjectFrame] := rfl
  have hbuild : FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame st).base 0 0 (.newRef 9) t [] := by
    unfold FusedBuildDictDenotes
    refine ⟨?_, ?_⟩
    · simp [st, c18EndSink, c18Sink, witnessSink, c18ObjectFrame,
        popLastFrame]
    · simpa [st, c18EndSink, c18Sink, witnessSink, c18ObjectFrame,
        popLastFrame, fusedStackSlice, t, c18Inv_emptyDict] using
          c18_newDictFromRefsDenotes_empty
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty pre (some 9) =
      .ok final Mem.empty := by
    have hfr : pre.base.frames = [] := by
      simp [pre, fusedBuildPre, popLastFrame, popLast, st, c18EndSink, c18Sink,
        witnessSink, c18ObjectFrame]
    unfold FusedPushDenotes
    rw [if_pos hfr]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      st true (.ok final Mem.empty) := by
    have hbuild' : FusedBuildDictDenotes sampleSingletons dictEnv
        (popLastFrame st).base c18ObjectFrame.start
        ((st.base.refs.stack.length - c18ObjectFrame.start) / 2)
        (.newRef 9) t [] := by
      simpa [c18ObjectFrame, st, c18EndSink, c18Sink, witnessSink] using hbuild
    have hc := FusedEndDenotes.dictOk (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := Mem.empty) ([] : List FusedFrame) c18ObjectFrame
      9 t [] hframes rfl rfl rfl (by decide) hbuild' rfl
    rw [hpush] at hc
    simpa [FusedEndResult.ofPush, final, pre, t] using hc
  have hfinal : final = c18ValSink c18Inv_emptyDict 9 := by
    simp [final, pre, fusedBuildPre, popLastFrame, popLast,
      FusedDomState.setRoot, st, c18EndSink, c18Sink, witnessSink, t,
      c18Inv_emptyDict, c18ValSink]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hfinal] using hden
  · unfold FusedEndSuccessResult
    dsimp only
    exact ⟨rfl, 9, Or.inl rfl⟩
  · have hfr : (c18ValSink c18Inv_emptyDict 9).base.frames = [] := rfl
    rw [ParserRootSlot.root hfr]
    rfl
  · exact witness_c18_ParserValueDenotes_empty_object

theorem witness_c18_ParserValueDenotes_nested_array :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_nested 11) (some 11)
      (.array [.array [.object []]]) := by
  have hcell9 : CellIs (c18ValSink c18Inv_nested 11).base.refs.inv 9
      (.dict []) := by
    simpa [c18ValSink, witnessSink] using c18Inv_nested_cell_9
  have hobj : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_nested 11) (some 9) (.object []) :=
    ParserValueDenotes.object_nil (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_nested 11) (o := 9) hcell9
  have hcell10 : CellIs (c18ValSink c18Inv_nested 11).base.refs.inv 10
      (.list [9]) := by
    simpa [c18ValSink, witnessSink] using c18Inv_nested_cell_10
  have hinner : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_nested 11) (some 10)
      (.array [.object []]) :=
    ParserValueDenotes.array_single (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18Inv_nested 11) (o := 10) (id := 9)
      (v := .object []) hcell10 hobj
  have hcell11 : CellIs (c18ValSink c18Inv_nested 11).base.refs.inv 11
      (.list [10]) := by
    simpa [c18ValSink, witnessSink] using c18Inv_nested_cell_11
  exact ParserValueDenotes.array_single (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_nested 11) (o := 11) (id := 10)
    (v := .array [.object []]) hcell11 hinner

@[reducible] def c18StrEscHeap : Heap :=
  sampleHeap ++
    [(9, { obj := .str { kind := .ascii, codePoints := [0x41] },
           refcnt := 1, immortal := false })]

@[reducible] def c18Inv_strEsc : Invocation :=
  { heap := c18StrEscHeap, owned := [9, 3], borrowed := [], err := none }

@[reducible] def c18StrHighHeap : Heap :=
  sampleHeap ++
    [(9, { obj := .str { kind := .bmp, codePoints := [0xE9] },
           refcnt := 1, immortal := false })]

@[reducible] def c18Inv_strHigh : Invocation :=
  { heap := c18StrHighHeap, owned := [9, 3], borrowed := [], err := none }

theorem witness_c18_ParserValueDenotes_string_a :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink sampleInvocation 4) (some 4) (.string [0x61]) := by
  refine ParserValueDenotes.string (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink sampleInvocation 4) (o := 4)
    (ps := { kind := .ascii, codePoints := [0x61] }) (cs := [0x61]) ?_ rfl
  refine ⟨{ obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }, ?_, ?_⟩
  · simp [c18ValSink, witnessSink, sampleInvocation, sampleHeap, Heap.lookup]
  · rfl

theorem witness_c18_ParserValueDenotes_string_escaped :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_strEsc 9) (some 9) (.string [0x41]) := by
  refine ParserValueDenotes.string (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_strEsc 9) (o := 9)
    (ps := { kind := .ascii, codePoints := [0x41] }) (cs := [0x41]) ?_ rfl
  refine ⟨{ obj := .str { kind := .ascii, codePoints := [0x41] }, refcnt := 1, immortal := false }, ?_, ?_⟩
  · simp [c18ValSink, witnessSink, c18Inv_strEsc, c18StrEscHeap, sampleHeap,
      Heap.lookup]
  · rfl

theorem witness_c18_ParserValueDenotes_string_high :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18Inv_strHigh 9) (some 9) (.string [0xE9]) := by
  refine ParserValueDenotes.string (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18Inv_strHigh 9) (o := 9)
    (ps := { kind := .bmp, codePoints := [0xE9] }) (cs := [0xE9]) ?_ rfl
  refine ⟨{ obj := .str { kind := .bmp, codePoints := [0xE9] }, refcnt := 1, immortal := false }, ?_, ?_⟩
  · simp [c18ValSink, witnessSink, c18Inv_strHigh, c18StrHighHeap, sampleHeap,
      Heap.lookup]
  · rfl

theorem witness_c18_ParserValueDenotes_null :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink sampleInvocation 0) (some 0) .null := by
  refine ParserValueDenotes.nullObject (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink sampleInvocation 0) (o := 0) rfl ?_
  refine ⟨{ obj := .none, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [c18ValSink, witnessSink, sampleInvocation, sampleHeap, Heap.lookup]

@[reducible] def c18DictPreHeap : Heap :=
  sampleHeap ++
    [(9, { obj := .str { kind := .ascii, codePoints := [0x61] },
           refcnt := 1, immortal := false })]

@[reducible] def c18DictPreInv : Invocation :=
  { heap := c18DictPreHeap, owned := [9, 1], borrowed := [], err := none }

@[reducible] def c18DictT0 : Invocation :=
  c18DictPreInv.alloc 10 (.dict [])

@[reducible] def c18DictStep1 : Invocation :=
  c18DictT0.dictUpsert 10 9 1

@[reducible] def c18DictFinal : Invocation :=
  (c18DictStep1.releaseOne 9).releaseOne 1

private theorem c18list_mem_removeFirst_owned_of_ne {l : List ObjId} {k v : ObjId}
    (hv : v ∈ l) (hne : v ≠ k) : v ∈ l.removeFirstOwned k := by
  induction l with
  | nil => cases hv
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hk : a = k
      · rw [if_pos hk]
        rcases List.mem_cons.mp hv with h | h
        · exact absurd (h ▸ hk) hne
        · exact h
      · rw [if_neg hk]
        rcases List.mem_cons.mp hv with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem c18_releaseInlinePair_of_ne {s : Invocation} {k v : ObjId}
    (hkm : k ∈ s.owned) (hvm : v ∈ s.owned) (hne : k ≠ v)
    (hke : k ∉ s.errRefs) (hve : v ∉ s.errRefs) :
    ReleaseInlinePair s ((s.releaseOne k).releaseOne v) k v := by
  have hv' : v ∈ s.owned.removeFirstOwned k :=
    c18list_mem_removeFirst_owned_of_ne hvm (Ne.symm hne)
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

private theorem c18DictPreInv_lookup_9 :
    c18DictPreInv.heap.lookup 9 =
      some { obj := .str { kind := .ascii, codePoints := [0x61] },
             refcnt := 1, immortal := false } := by
  simp [c18DictPreInv, c18DictPreHeap, sampleHeap, Heap.lookup]

private theorem c18DictT0_lookup_9 :
    c18DictT0.heap.lookup 9 =
      some { obj := .str { kind := .ascii, codePoints := [0x61] },
             refcnt := 1, immortal := false } := by
  unfold c18DictT0 Invocation.alloc
  exact Heap.lookup_append_of_some c18DictPreInv_lookup_9 _

private theorem c18DictT0_lookup_10 :
    c18DictT0.heap.lookup 10 =
      some { obj := .dict [], refcnt := 1, immortal := false } := by
  unfold c18DictT0 Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects
      (by decide : 10 ∉ c18DictPreInv.heap.objects))]
  simp

theorem c18_newDictFromRefsDenotes_one_pair :
    newDictFromRefsDenotes sampleSingletons dictEnv c18DictPreInv
      [some 9, some 1] (.newRef 10) c18DictFinal [none, none] := by
  let sp : DictSlotSplit [some 9, some 1] :=
    { pairs := [(9, 1)], tail := [],
      split := by simp [livePairSlots], tailLen := by decide }
  have hcache : PyAsciiHashCacheLayout dictEnv.layout.unicode
      c18DictT0 9 97 := by
    refine ⟨by decide,
      { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false },
      c18DictT0_lookup_9,
      { kind := .ascii, codePoints := [0x61] }, rfl, Or.inr ?_⟩
    decide
  have hhash :
      (97 ≠ -1 ∧ (97 : Int) = 97) ∨
        (97 = -1 ∧ ∃ rH outH,
          (objectHash dictEnv).postOk c18DictT0 [.obj (some 9)] rH outH
            c18DictT0 ∧ rH = .int 97) :=
    Or.inl ⟨by decide, rfl⟩
  have hpre : (dictSetItemKnownHash dictEnv).pre c18DictT0
      [.obj (some 10), .obj (some 9), .obj (some 1), .num 97] := by
    unfold dictSetItemKnownHash
    dsimp only
    refine ⟨[], ⟨{ obj := .dict [], refcnt := 1, immortal := false },
      c18DictT0_lookup_10, rfl⟩, ?_, ?_, ?_⟩
    · decide
    · decide
    · rw [c18DictT0_lookup_9]
      decide
  have hpostSet : (dictSetItemKnownHash dictEnv).postOk c18DictT0
      [.obj (some 10), .obj (some 9), .obj (some 1), .num 97]
      (.int 0) [] c18DictStep1 := by
    unfold dictSetItemKnownHash
    dsimp only
    exact ⟨rfl, rfl⟩
  have hrel : ReleaseInlinePair c18DictStep1 c18DictFinal 9 1 :=
    c18_releaseInlinePair_of_ne (s := c18DictStep1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpairSuccess : DictMultiPairSuccess sampleSingletons 10 9 1
      c18DictT0 c18DictFinal := by
    have hpair : Invocation.MultiSafe sampleSingletons c18DictFinal ∧
        (c18DictStep1.releaseOne 9) = c18DictStep1.releaseOne 9 ∧
        c18DictFinal = (c18DictStep1.releaseOne 9).releaseOne 1 ∧
        c18DictFinal.owned.occurs 9 = c18DictStep1.owned.occurs 9 - 1 ∧
        c18DictFinal.owned.occurs 1 = c18DictStep1.owned.occurs 1 - 1 :=
      ⟨by decide, rfl, rfl, by decide, by decide⟩
    exact dictPairSuccess_multiSafe (rK := .int 0) (rK' := .null)
      (rV := .null) (outK := []) (outV := [])
      hpair hpostSet (by decide) (by decide) (by decide)
  have htrace : DictLoopTrace dictEnv sampleSingletons 10 c18DictT0
      [(9, 1)] c18DictFinal [none, none] :=
    DictLoopTrace.success c18DictT0 c18DictStep1 c18DictFinal
      c18DictFinal 9 1 97 97 [] [] hcache hhash hpre
      ⟨.int 0, [], hpostSet⟩ hrel hpairSuccess
      (DictLoopTrace.nil c18DictFinal)
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨sp, 10, c18DictT0, c18DictFinal, [], ?_, ?_, ?_, rfl, rfl, ?_⟩
  · change NewDictCreationPost dictEnv c18DictPreInv [(9, 1)] 10 c18DictT0
    refine ⟨Or.inr ⟨by decide, [], ?_⟩, rfl, by decide, ?_⟩
    · unfold dictNewPresized
      dsimp only
      exact ⟨⟨10, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
    · exact ⟨{ obj := .dict [], refcnt := 1, immortal := false },
        c18DictT0_lookup_10, rfl⟩
  · intro p hp
    have hp' : p = (9, 1) := by simpa [sp] using hp
    subst p
    exact ⟨{ obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false },
      c18DictPreInv_lookup_9,
      ⟨{ kind := .ascii, codePoints := [0x61] }, rfl⟩⟩
  · simpa [sp, clearedPairsSlots] using htrace
  · simp [sp, clearedSlots, clearedPairsSlots]

private theorem lookup_releaseOne_of_ne {s : Invocation} {o x : ObjId}
    (hne : x ≠ o) :
    (s.releaseOne o).heap.lookup x = s.heap.lookup x := by
  unfold Invocation.releaseOne
  exact Heap.lookup_dropEdge_of_ne s.heap hne

private theorem c18DictStep1_eq_insert :
    c18DictStep1 = c18DictT0.dictInsert 10 9 1 := by
  unfold c18DictStep1 Invocation.dictUpsert
  rw [c18DictT0_lookup_10]
  dsimp only
  simp [Heap.findKeyEqualB]

private theorem c18DictT0_lookup_1 :
    c18DictT0.heap.lookup 1 =
      some { obj := .bool true, refcnt := 1, immortal := true } := by
  unfold c18DictT0 Invocation.alloc
  simp [c18DictPreInv, c18DictPreHeap, sampleHeap, Heap.lookup]

private theorem c18DictFinal_cell_10 :
    CellIs c18DictFinal 10 (.dict [(9, 1)]) := by
  have hstep : c18DictStep1.heap.lookup 10 =
      some { obj := .dict [(9, 1)], refcnt := 1, immortal := false } := by
    rw [c18DictStep1_eq_insert]
    have h := (dictInsert_lookup (k := 9) (v := 1) c18DictT0_lookup_10 rfl).1
    simpa using h
  have hfinal : c18DictFinal.heap.lookup 10 =
      some { obj := .dict [(9, 1)], refcnt := 1, immortal := false } := by
    unfold c18DictFinal
    rw [lookup_releaseOne_of_ne (s := c18DictStep1.releaseOne 9)
      (by decide : (10 : ObjId) ≠ 1)]
    rw [lookup_releaseOne_of_ne (s := c18DictStep1)
      (by decide : (10 : ObjId) ≠ 9)]
    exact hstep
  unfold CellIs
  exact ⟨{ obj := .dict [(9, 1)], refcnt := 1, immortal := false },
    hfinal, rfl⟩

private theorem c18DictFinal_cell_9 :
    CellIs c18DictFinal 9 (.str { kind := .ascii, codePoints := [0x61] }) := by
  have hstep : c18DictStep1.heap.lookup 9 =
      some { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 2, immortal := false } := by
    rw [c18DictStep1_eq_insert]
    have h := (dictInsert_lookup (k := 9) (v := 1) c18DictT0_lookup_10 rfl).2 9
      (by decide : (9 : ObjId) ≠ 10)
    rw [c18DictT0_lookup_9] at h
    simpa using h
  have hafter9 : (c18DictStep1.releaseOne 9).heap.lookup 9 =
      some { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false } := by
    unfold Invocation.releaseOne
    dsimp only
    unfold Heap.dropEdge
    rw [hstep]
    dsimp only
    rw [if_neg (by decide : (false : Bool) ≠ true)]
    rw [if_neg (by decide : ¬ (2 : Nat) ≤ 1)]
    unfold Heap.decRef
    rw [Heap.lookup_modify_self]
    rw [hstep]
    simp
  have hfinal : c18DictFinal.heap.lookup 9 =
      some { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false } := by
    unfold c18DictFinal
    rw [lookup_releaseOne_of_ne (s := c18DictStep1.releaseOne 9)
      (by decide : (9 : ObjId) ≠ 1)]
    exact hafter9
  unfold CellIs
  exact ⟨{ obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false },
    hfinal, rfl⟩

private theorem c18DictFinal_cell_1 :
    CellIs c18DictFinal 1 (.bool true) := by
  have hstep : c18DictStep1.heap.lookup 1 =
      some { obj := .bool true, refcnt := 2, immortal := true } := by
    rw [c18DictStep1_eq_insert]
    have h := (dictInsert_lookup (k := 9) (v := 1) c18DictT0_lookup_10 rfl).2 1
      (by decide : (1 : ObjId) ≠ 10)
    rw [c18DictT0_lookup_1] at h
    simpa using h
  have hlook9 : (c18DictStep1.releaseOne 9).heap.lookup 1 =
      some { obj := .bool true, refcnt := 2, immortal := true } := by
    rw [lookup_releaseOne_of_ne (s := c18DictStep1)
      (by decide : (1 : ObjId) ≠ 9)]
    exact hstep
  have hdrop : (((c18DictStep1.releaseOne 9).heap.dropEdge 1).lookup 1) =
      (c18DictStep1.releaseOne 9).heap.lookup 1 := by
    unfold Heap.dropEdge
    rw [hlook9]
    simp
    exact hlook9
  have hfinal : c18DictFinal.heap.lookup 1 =
      some { obj := .bool true, refcnt := 2, immortal := true } := by
    unfold c18DictFinal Invocation.releaseOne
    change (((c18DictStep1.releaseOne 9).heap.dropEdge 1).lookup 1) =
      some { obj := .bool true, refcnt := 2, immortal := true }
    rw [hdrop]
    exact hlook9
  unfold CellIs
  exact ⟨{ obj := .bool true, refcnt := 2, immortal := true }, hfinal, rfl⟩

theorem witness_c18_ParserValueDenotes_object_true_final :
    ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18DictFinal 10) (some 10)
      (.object [([0x61], .bool true)]) := by
  have hcell : CellIs (c18ValSink c18DictFinal 10).base.refs.inv 10
      (.dict [(9, 1)]) := by
    simpa [c18ValSink, witnessSink] using c18DictFinal_cell_10
  have hkey : ∃ kps : PyStr,
      CellIs (c18ValSink c18DictFinal 10).base.refs.inv 9 (.str kps) ∧
        kps.codePoints = [0x61] := by
    refine ⟨{ kind := .ascii, codePoints := [0x61] }, ?_, rfl⟩
    simpa [c18ValSink, witnessSink] using c18DictFinal_cell_9
  have hval : ParserValueDenotes sampleSingletons Mem.empty
      (c18ValSink c18DictFinal 10) (some 1) (.bool true) := by
    refine ParserValueDenotes.bool (S := sampleSingletons) (m := Mem.empty)
      (st := c18ValSink c18DictFinal 10) (o := 1) (b := true) rfl ?_
    simpa [c18ValSink, witnessSink] using c18DictFinal_cell_1
  exact ParserValueDenotes.object_single (S := sampleSingletons) (m := Mem.empty)
    (st := c18ValSink c18DictFinal 10) (o := 10) (k := 9) (v := 1)
    (key := [0x61]) (val := .bool true) hcell hkey hval

theorem witness_c18_dictOk_object_true :
    let st := c18EndSink c18DictPreInv [some 9, some 1] true
    let out := FusedEndResult.ok (c18ValSink c18DictFinal 10) Mem.empty
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty st true out ∧
      FusedEndSuccessResult out ∧
      ParserRootSlot (c18ValSink c18DictFinal 10) (some 10) ∧
      ParserValueDenotes sampleSingletons Mem.empty
        (c18ValSink c18DictFinal 10) (some 10)
        (.object [([0x61], .bool true)]) := by
  dsimp only
  let st := c18EndSink c18DictPreInv [some 9, some 1] true
  let t := c18DictFinal
  let pre := fusedBuildPre (popLastFrame st) t 0
  let final := pre.setRoot (some 10)
  have hframes : st.base.frames = [] ++ [c18ObjectFrame] := rfl
  have hbuild : FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame st).base 0 1 (.newRef 10) t [none, none] := by
    unfold FusedBuildDictDenotes
    refine ⟨?_, ?_⟩
    · simp [st, c18EndSink, c18Sink, witnessSink, c18ObjectFrame,
        popLastFrame]
    · simpa [st, c18EndSink, c18Sink, witnessSink, c18ObjectFrame,
        popLastFrame, fusedStackSlice, t] using c18_newDictFromRefsDenotes_one_pair
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty pre (some 10) =
      .ok final Mem.empty := by
    have hfr : pre.base.frames = [] := by
      simp [pre, fusedBuildPre, popLastFrame, popLast, st, c18EndSink, c18Sink,
        witnessSink, c18ObjectFrame]
    unfold FusedPushDenotes
    rw [if_pos hfr]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      st true (.ok final Mem.empty) := by
    have hbuild' : FusedBuildDictDenotes sampleSingletons dictEnv
        (popLastFrame st).base c18ObjectFrame.start
        ((st.base.refs.stack.length - c18ObjectFrame.start) / 2)
        (.newRef 10) t [none, none] := by
      simpa [c18ObjectFrame, st, c18EndSink, c18Sink, witnessSink] using hbuild
    have hc := FusedEndDenotes.dictOk (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := Mem.empty) ([] : List FusedFrame) c18ObjectFrame
      10 t [none, none] hframes rfl rfl rfl (by decide) hbuild' rfl
    rw [hpush] at hc
    simpa [FusedEndResult.ofPush, final, pre, t] using hc
  have hfinal : final = c18ValSink c18DictFinal 10 := by
    simp [final, pre, fusedBuildPre, popLastFrame, popLast,
      FusedDomState.setRoot, st, c18EndSink, c18Sink, witnessSink, t,
      c18DictFinal, c18ValSink]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hfinal] using hden
  · unfold FusedEndSuccessResult
    dsimp only
    exact ⟨rfl, 10, Or.inl rfl⟩
  · have hfr : (c18ValSink c18DictFinal 10).base.frames = [] := rfl
    rw [ParserRootSlot.root hfr]
    rfl
  · exact witness_c18_ParserValueDenotes_object_true_final

/-! ## Generic fresh-id builders and close existence -/

theorem newListFromRefsDenotes_exists_newRef {E : Env} {s : Invocation}
    {slots : List (Option ObjId)} {l : ObjId}
    (hfresh : l ∉ s.heap.objects) (hown : l ∉ s.owned)
    (hbor : l ∉ s.borrowed) (hdisj : l ∉ listSlotChildren slots) :
    ∃ t : Invocation, newListFromRefsDenotes E s slots (.newRef l) t := by
  let t : Invocation := listInstall (s.alloc l (.list [])) l slots
  refine ⟨t, ?_⟩
  refine Or.inr ⟨[], l, s.alloc l (.list []), ?_, ?_, hdisj, rfl, rfl⟩
  · unfold listNew
    exact ⟨⟨l, rfl, hfresh, hown, hbor, rfl⟩, rfl⟩
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl,
      rfl, hown⟩
    change (s.alloc l (.list [])).heap.lookup l = _
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp

theorem newListFromRefsDenotes_exists_fresh {E : Env} {s : Invocation}
    {slots : List (Option ObjId)}
    (hchildren : ∀ o ∈ listSlotChildren slots, o ∈ s.heap.objects) :
    ∃ (l : ObjId) (t : Invocation),
      newListFromRefsDenotes E s slots (.newRef l) t := by
  obtain ⟨l, hfresh, hown, hbor⟩ := exists_fresh_objId s
  have hdisj : l ∉ listSlotChildren slots := by
    intro hm
    exact hfresh (hchildren l hm)
  obtain ⟨t, ht⟩ :=
    newListFromRefsDenotes_exists_newRef (E := E) hfresh hown hbor hdisj
  exact ⟨l, t, ht⟩

theorem newDictFromRefsDenotes_empty_exists_newRef {S : Singletons} {E : Env}
    {s : Invocation} {l : ObjId}
    (hfresh : l ∉ s.heap.objects) (hown : l ∉ s.owned)
    (hbor : l ∉ s.borrowed) :
    ∃ t : Invocation,
      newDictFromRefsDenotes S E s [] (.newRef l) t [] := by
  let t : Invocation := s.alloc l (.dict [])
  refine ⟨t, ?_⟩
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, l, t, t, [],
    ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Or.inl ⟨rfl, [], ?_⟩, rfl, hown, ?_⟩
    · unfold dictNew
      dsimp only
      exact ⟨⟨l, rfl, hfresh, hown, hbor, rfl⟩, rfl⟩
    · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false },
        ?_, rfl⟩
      dsimp only [t]
      unfold Invocation.alloc
      rw [Heap.lookup_append_of_none
        (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
      simp
  · intro p hp
    cases hp
  · exact DictLoopTrace.nil t
  · simp [clearedSlots, clearedPairsSlots]

theorem newDictFromRefsDenotes_empty_exists_fresh {S : Singletons} {E : Env}
    {s : Invocation} :
    ∃ (l : ObjId) (t : Invocation),
      newDictFromRefsDenotes S E s [] (.newRef l) t [] := by
  obtain ⟨l, hfresh, hown, hbor⟩ := exists_fresh_objId s
  obtain ⟨t, ht⟩ := newDictFromRefsDenotes_empty_exists_newRef
    (S := S) (E := E) hfresh hown hbor
  exact ⟨l, t, ht⟩

private theorem push_some_success {A : AllocOp} {E : Env} {m : Mem}
    {pre : FusedDomState} {l : ObjId}
    (hpend : pre.base.pending = none)
    (hspace : pre.base.frames = [] ∨
      pre.base.refs.stack.length < pre.base.stackCap) :
    FusedEndSuccessResult
      (FusedEndResult.ofPush (FusedPushDenotes A E m pre (some l))) := by
  by_cases hfr : pre.base.frames = []
  · have hp : FusedPushDenotes A E m pre (some l) =
        .ok (pre.setRoot (some l)) m := by
      unfold FusedPushDenotes
      rw [if_pos hfr]
    rw [hp]
    unfold FusedEndSuccessResult FusedEndResult.ofPush
    dsimp only
    refine ⟨?_, l, Or.inl ?_⟩
    · simpa [FusedDomState.setRoot, hpend]
    · rfl
  · have hlt : pre.base.refs.stack.length < pre.base.stackCap := by
      cases hspace with
      | inl hnil => exact absurd hnil hfr
      | inr hlt => exact hlt
    have hp : FusedPushDenotes A E m pre (some l) =
        .ok (pre.pushStack (some l))
          (writeStackSlotMem pre m pre.base.refs.stack.length) := by
      unfold FusedPushDenotes
      rw [if_neg hfr, if_pos hlt]
    rw [hp]
    unfold FusedEndSuccessResult FusedEndResult.ofPush
    dsimp only
    refine ⟨?_, l, Or.inr ⟨pre.base.refs.stack, ?_⟩⟩
    · simpa [FusedDomState.pushStack, hpend]
    · rfl

/-- Generic successful array close from an open-array end state with live
child cells. -/
theorem FusedEndDenotes_listOk_exists {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState}
    {rest : List FusedFrame} {f : FusedFrame}
    {slots : List (Option ObjId)}
    (hf : st.base.frames = rest ++ [f])
    (hobj : f.isObject = false) (hfailed : f.failed = false)
    (hstartLe : f.start ≤ st.base.refs.stack.length)
    (hslice : (st.base.refs.stack.drop f.start).take
        (st.base.refs.stack.length - f.start) = slots)
    (hpend : st.base.pending = none)
    (hchildren : ∀ o ∈ listSlotChildren slots,
      o ∈ st.base.refs.inv.heap.objects)
    (hspace : (popLastFrame st).base.frames = [] ∨
      ((popLastFrame st).base.refs.stack.take f.start).length <
        (popLastFrame st).base.stackCap) :
    ∃ out : FusedEndResult,
      FusedEndDenotes S A E m st false out ∧
        FusedEndSuccessResult out := by
  obtain ⟨l, hfresh, hown, hbor⟩ := exists_fresh_objId st.base.refs.inv
  have hdisj : l ∉ listSlotChildren slots := by
    intro hm
    exact hfresh (hchildren l hm)
  obtain ⟨t, hnd⟩ := newListFromRefsDenotes_exists_newRef
    (E := E) (s := st.base.refs.inv) (slots := slots) hfresh hown hbor hdisj
  have hbuild : FusedBuildListDenotes E (popLastFrame st).base f.start
      (st.base.refs.stack.length - f.start) (.newRef l) t := by
    unfold FusedBuildListDenotes
    refine ⟨?_, ?_⟩
    · show f.start + (st.base.refs.stack.length - f.start) ≤
          (popLastFrame st).base.refs.stack.length
      change f.start + (st.base.refs.stack.length - f.start) ≤
        st.base.refs.stack.length
      omega
    · simpa [popLastFrame, hslice] using hnd
  let pre := fusedBuildPre (popLastFrame st) t f.start
  let out : FusedEndResult :=
    FusedEndResult.ofPush (FusedPushDenotes A E m pre (some l))
  refine ⟨out, ?_, ?_⟩
  · exact FusedEndDenotes.listOk rest f l t hf hobj rfl hfailed hbuild
  · have hpre_pend : pre.base.pending = none := by
      simp [pre, fusedBuildPre, popLastFrame, hpend]
    have hpre_space : pre.base.frames = [] ∨
        pre.base.refs.stack.length < pre.base.stackCap := by
      cases hspace with
      | inl hnil =>
          exact Or.inl (by simpa [pre, fusedBuildPre] using hnil)
      | inr hlt =>
          exact Or.inr (by simpa [pre, fusedBuildPre] using hlt)
    exact push_some_success (A := A) (E := E) (m := m)
      (pre := pre) (l := l) hpre_pend hpre_space

/-- Generic successful object close from an explicit successful dict build. -/
theorem FusedEndDenotes_dictOk_exists_of_build {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState}
    {rest : List FusedFrame} {f : FusedFrame} {d : ObjId}
    {t : Invocation} {outSlots : List (Option ObjId)}
    (hf : st.base.frames = rest ++ [f])
    (hobj : f.isObject = true) (hfailed : f.failed = false)
    (heven : (st.base.refs.stack.length - f.start) % 2 = 0)
    (hpend : st.base.pending = none)
    (houtlen : outSlots.length = st.base.refs.stack.length - f.start)
    (hbuild : FusedBuildDictDenotes S E (popLastFrame st).base f.start
      ((st.base.refs.stack.length - f.start) / 2) (.newRef d) t outSlots)
    (hspace : (popLastFrame st).base.frames = [] ∨
      ((popLastFrame st).base.refs.stack.take f.start).length <
        (popLastFrame st).base.stackCap) :
    ∃ out : FusedEndResult,
      FusedEndDenotes S A E m st true out ∧
        FusedEndSuccessResult out := by
  let pre := fusedBuildPre (popLastFrame st) t f.start
  let out : FusedEndResult :=
    FusedEndResult.ofPush (FusedPushDenotes A E m pre (some d))
  refine ⟨out, ?_, ?_⟩
  · exact FusedEndDenotes.dictOk rest f d t outSlots hf hobj rfl hfailed
      heven hbuild houtlen
  · have hpre_pend : pre.base.pending = none := by
      simp [pre, fusedBuildPre, popLastFrame, hpend]
    have hpre_space : pre.base.frames = [] ∨
        pre.base.refs.stack.length < pre.base.stackCap := by
      cases hspace with
      | inl hnil =>
          exact Or.inl (by simpa [pre, fusedBuildPre] using hnil)
      | inr hlt =>
          exact Or.inr (by simpa [pre, fusedBuildPre] using hlt)
    exact push_some_success (A := A) (E := E) (m := m)
      (pre := pre) (l := d) hpre_pend hpre_space

/-- Generic successful empty-object close. -/
theorem FusedEndDenotes_dictOk_empty_exists {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState}
    {rest : List FusedFrame} {f : FusedFrame}
    (hf : st.base.frames = rest ++ [f])
    (hobj : f.isObject = true) (hfailed : f.failed = false)
    (hstartLe : f.start ≤ st.base.refs.stack.length)
    (hstacknil : (st.base.refs.stack.drop f.start).take
        (st.base.refs.stack.length - f.start) = [])
    (hpend : st.base.pending = none)
    (hspace : (popLastFrame st).base.frames = [] ∨
      ((popLastFrame st).base.refs.stack.take f.start).length <
        (popLastFrame st).base.stackCap) :
    ∃ out : FusedEndResult,
      FusedEndDenotes S A E m st true out ∧
        FusedEndSuccessResult out := by
  obtain ⟨d, hfresh, hown, hbor⟩ := exists_fresh_objId st.base.refs.inv
  obtain ⟨t, hnd⟩ := newDictFromRefsDenotes_empty_exists_newRef
    (S := S) (E := E) (s := st.base.refs.inv) (l := d)
    hfresh hown hbor
  have hlen : st.base.refs.stack.length - f.start = 0 := by
    have h := congrArg List.length hstacknil
    simp only [List.length_take, List.length_drop, List.length_nil] at h
    rw [Nat.min_self] at h
    omega
  have hbuild : FusedBuildDictDenotes S E (popLastFrame st).base f.start
      ((st.base.refs.stack.length - f.start) / 2) (.newRef d) t [] := by
    unfold FusedBuildDictDenotes
    refine ⟨?_, ?_⟩
    · show f.start + 2 * ((st.base.refs.stack.length - f.start) / 2) ≤
          (popLastFrame st).base.refs.stack.length
      change f.start + 2 * ((st.base.refs.stack.length - f.start) / 2) ≤
        st.base.refs.stack.length
      have hlen0 : st.base.refs.stack.length = f.start := by omega
      rw [hlen0]
      simp
    · simpa [popLastFrame, hstacknil, hlen] using hnd
  exact FusedEndDenotes_dictOk_exists_of_build (S := S) (A := A) (E := E)
    (m := m) (st := st) (rest := rest) (f := f) (d := d) (t := t)
    (outSlots := []) hf hobj hfailed (by simp [hlen]) hpend
    (by simp [hlen]) hbuild hspace

@[reducible] def c18DictT0Of (s : Invocation) (d : ObjId) : Invocation :=
  s.alloc d (.dict [])

@[reducible] def c18DictStep1Of (s : Invocation) (d k v : ObjId) : Invocation :=
  (c18DictT0Of s d).dictUpsert d k v

@[reducible] def c18DictFinalOf (s : Invocation) (d k v : ObjId) : Invocation :=
  ((c18DictStep1Of s d k v).releaseOne k).releaseOne v

private theorem dictAllocPost_of_fresh {s : Invocation} {d : ObjId}
    (hfresh : d ∉ s.heap.objects) (hown : d ∉ s.owned)
    (hbor : d ∉ s.borrowed) :
    AllocPost s (.dict []) (.newRef d) (s.alloc d (.dict [])) :=
  ⟨d, rfl, hfresh, hown, hbor, rfl⟩

private theorem lookup_alloc_some {s : Invocation} {d o : ObjId} {e : HeapObject}
    (h : s.heap.lookup o = some e) :
    (s.alloc d (.dict [])).heap.lookup o = some e := by
  unfold Invocation.alloc
  exact Heap.lookup_append_of_some h _

private theorem dictUpsert_owned_eq (s : Invocation) (d k v : ObjId) :
    (s.dictUpsert d k v).owned = s.owned := by
  unfold Invocation.dictUpsert
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

private theorem dictUpsert_err_eq (s : Invocation) (d k v : ObjId) :
    (s.dictUpsert d k v).err = s.err := by
  unfold Invocation.dictUpsert
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

private theorem dictUpsert_errRefs_eq (s : Invocation) (d k v : ObjId) :
    (s.dictUpsert d k v).errRefs = s.errRefs := by
  unfold Invocation.errRefs
  rw [dictUpsert_err_eq]

/-- Generic one-pair `newDictFromRefsDenotes` from a fresh dict id, a live
string key cell and a live value cell, under multiplicity safety. -/
theorem newDictFromRefsDenotes_one_pair_of_fresh {S : Singletons} {E : Env}
    {s : Invocation} {d k v : ObjId}
    (hL : E.layout.unicode.Assumptions)
    (hms : Invocation.MultiSafe S s)
    (hfresh : d ∉ s.heap.objects) (hown : d ∉ s.owned)
    (hbor : d ∉ s.borrowed)
    (hkey : ∃ kps : PyStr, CellIs s k (.str kps))
    (hvalLive : s.heap.live v = true)
    (hkOwn : k ∈ s.owned) (hvOwn : v ∈ s.owned)
    (hkErr : k ∉ s.errRefs) (hvErr : v ∉ s.errRefs)
    (hne : k ≠ v) :
    ∃ t : Invocation,
      newDictFromRefsDenotes S E s [some k, some v] (.newRef d) t
        [none, none] := by
  classical
  let t0 := c18DictT0Of s d
  let step1 := c18DictStep1Of s d k v
  let final := c18DictFinalOf s d k v
  let h : Int := hashScalar
    ((((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0))
  have hcell : ∃ c : HeapObject, s.heap.lookup k = some c ∧
      ∃ sk : PyStr, c.obj = .str sk := by
    rcases hkey with ⟨kps, c, hl, hc⟩
    exact ⟨c, hl, kps, hc⟩
  obtain ⟨ck, hlK, sk, hckObj⟩ := hcell
  have hkLive : s.heap.live k = true := by
    unfold Heap.live
    rw [hlK]
    rfl
  have hvalCell : ∃ e : HeapObject, s.heap.lookup v = some e := by
    unfold Heap.live at hvalLive
    cases hlV : s.heap.lookup v with
    | none => rw [hlV] at hvalLive; cases hvalLive
    | some e => exact ⟨e, rfl⟩
  obtain ⟨ev, hlV⟩ := hvalCell
  have ht0lookupD : t0.heap.lookup d =
      some { obj := .dict [], refcnt := 1, immortal := false } := by
    unfold t0 c18DictT0Of Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp
  have ht0lookupK : t0.heap.lookup k = some ck := lookup_alloc_some hlK
  have ht0Multi : Invocation.MultiSafe S t0 :=
    allocPost_multiSafe (S := S) hms (dictAllocPost_of_fresh hfresh hown hbor)
      (by decide : (PyObject.dict []).wellFormed)
      rfl rfl (by decide) (by decide) (by decide)
  have hh : hashScalar
      (((t0.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0) = h := by
    simp [h, hlK, ht0lookupK]
  have hkLive0 : t0.heap.live k = true := by
    unfold Heap.live
    rw [ht0lookupK]
    rfl
  have hvLive0 : t0.heap.live v = true := by
    unfold Heap.live
    rw [lookup_alloc_some (d := d) hlV]
    rfl
  have hcache : PyAsciiHashCacheLayout E.layout.unicode t0 k (-1) := by
    refine ⟨hL, ck, ht0lookupK, sk, hckObj, Or.inl rfl⟩
  have hhash :
      ((-1 : Int) ≠ -1 ∧ h = -1) ∨
        ((-1 : Int) = -1 ∧ ∃ rH outH,
          (objectHash E).postOk t0 [.obj (some k)] rH outH t0 ∧
            rH = .int h) := by
    refine Or.inr ⟨rfl, .int h, [], ?_, rfl⟩
    unfold objectHash
    dsimp only
    simp [h, hlK, ht0lookupK]
  have hpre : (dictSetItemKnownHash E).pre t0
      [.obj (some d), .obj (some k), .obj (some v), .num h] := by
    unfold dictSetItemKnownHash
    dsimp only
    refine ⟨[], ⟨{ obj := .dict [], refcnt := 1, immortal := false },
      ht0lookupD, rfl⟩, ?_, ?_, ?_⟩
    · exact hkLive0
    · exact hvLive0
    · exact hh.symm
  have hpostSet : (dictSetItemKnownHash E).postOk t0
      [.obj (some d), .obj (some k), .obj (some v), .num h]
      (.int 0) [] step1 := by
    unfold dictSetItemKnownHash
    dsimp only
    refine ⟨rfl, ?_⟩
    change step1 = t0.dictUpsert d k v
    rfl
  have hkIn0 : k ∈ t0.owned := by
    change k ∈ d :: s.owned
    exact List.mem_cons.mpr (Or.inr hkOwn)
  have hvIn0 : v ∈ t0.owned := by
    change v ∈ d :: s.owned
    exact List.mem_cons.mpr (Or.inr hvOwn)
  have hkErr0 : k ∉ t0.errRefs := by
    simpa [t0, c18DictT0Of, Invocation.alloc, Invocation.errRefs] using hkErr
  have hvErr0 : v ∉ t0.errRefs := by
    simpa [t0, c18DictT0Of, Invocation.alloc, Invocation.errRefs] using hvErr
  have hkIn1 : k ∈ step1.owned := by
    change k ∈ ((c18DictT0Of s d).dictUpsert d k v).owned
    rw [dictUpsert_owned_eq]
    exact hkIn0
  have hvIn1 : v ∈ step1.owned := by
    change v ∈ ((c18DictT0Of s d).dictUpsert d k v).owned
    rw [dictUpsert_owned_eq]
    exact hvIn0
  have hke1 : k ∉ step1.errRefs := by
    change k ∉ ((c18DictT0Of s d).dictUpsert d k v).errRefs
    rw [dictUpsert_errRefs_eq]
    exact hkErr0
  have hve1 : v ∉ step1.errRefs := by
    change v ∉ ((c18DictT0Of s d).dictUpsert d k v).errRefs
    rw [dictUpsert_errRefs_eq]
    exact hvErr0
  have hrel : ReleaseInlinePair step1 final k v := by
    unfold step1 final c18DictStep1Of c18DictFinalOf
    exact c18_releaseInlinePair_of_ne hkIn1 hvIn1 hne hke1 hve1
  have hdk : d ≠ k := by
    intro hEq
    apply hfresh
    rw [hEq]
    exact List.mem_map_of_mem (f := fun e : ObjId × HeapObject => e.1)
      (Heap.mem_of_lookup hlK)
  have hdv : d ≠ v := by
    intro hEq
    apply hfresh
    rw [hEq]
    exact List.mem_map_of_mem (f := fun x : ObjId × HeapObject => x.1)
      (Heap.mem_of_lookup hlV)
  have hfind : t0.heap.findKeyEqualB [] k = none := rfl
  have hreplace : List.replaceKey ([] : List (ObjId × ObjId)) k v =
      ([(k, v)], none) := rfl
  have hpostK : (decRefOne E).postOk step1 [.obj (some k)] .null []
      (step1.releaseOne k) := by
    unfold decRefOne
    dsimp only
    exact ⟨rfl, rfl⟩
  have hpostV : (decRefOne E).postOk (step1.releaseOne k)
      [.obj (some v)] .null [] final := by
    unfold decRefOne
    dsimp only
    exact ⟨rfl, rfl⟩
  have hpairRes := dictSource_pair_success_multiSafe (S := S) (E := E)
    (s := t0) (t := step1) (u := step1.releaseOne k)
    (v := final) (d := d) (k := k) (val := v) (h := h)
      (es := []) (es' := [(k, v)])
      (c := { obj := .dict [], refcnt := 1, immortal := false })
      (rK := .int 0) (rK' := .null)
    (rV := .null) (outK := []) (outV := [])
    ht0Multi ht0lookupD rfl hreplace hpre hfind hpostSet
    hkIn1 hvIn1 hne hke1 hve1 hpostK hpostV
  have hpairSuccess : DictMultiPairSuccess S d k v t0 final :=
    dictPairSuccess_multiSafe (S := S) (E := E) (s := t0) (t := step1)
      (u := step1.releaseOne k) (v := final) (d := d) (k := k) (val := v)
      (h := h) (rK := .int 0) (rK' := .null) (rV := .null)
      (outK := []) (outV := [])
      ⟨hpairRes.1, hpairRes.2.1, hpairRes.2.2.1,
        hpairRes.2.2.2.1, hpairRes.2.2.2.2⟩
      hpostSet hdk hdv hne
  have hpairKeys : DictPairKeys s [(k, v)] := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ck, hlK, sk, hckObj⟩
    · cases hp
  let sp : DictSlotSplit [some k, some v] :=
    { pairs := [(k, v)], tail := [],
      split := by simp [livePairSlots], tailLen := by decide }
  refine ⟨final, ?_⟩
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨sp, d, t0, final, [], ?_, ?_, ?_, rfl, rfl, ?_⟩
  · change NewDictCreationPost E s [(k, v)] d t0
    have hpostPresized : (dictNewPresized E).postOk s
        [.num (Int.ofNat 1)] (.newRef d) [] t0 := by
      unfold dictNewPresized
      dsimp only
      exact ⟨dictAllocPost_of_fresh hfresh hown hbor, rfl⟩
    refine ⟨Or.inr ⟨by simp, [], hpostPresized⟩, rfl, hown, ?_⟩
    exact ⟨{ obj := .dict [], refcnt := 1, immortal := false },
      ht0lookupD, rfl⟩
  · simpa [sp] using hpairKeys
  · simpa [sp, clearedPairsSlots] using
      (DictLoopTrace.success t0 step1 final final k v (-1) h [] []
        hcache hhash hpre ⟨.int 0, [], hpostSet⟩ hrel hpairSuccess
        (DictLoopTrace.nil final))
  · simp [sp, clearedSlots, clearedPairsSlots]

/-! ## Concrete literal-run stepping for the `[true,false]` C18 witness -/

@[reducible] def c18TrueFalseDoc : Bytes :=
  ByteString.literal
    [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
     0x5D]

/-- The parser state immediately after opening the array frame in the
`[true,false]` witness: cursor at the first literal, open array frame, empty
stack and the sample invocation. -/
@[reducible] def openArrayFrameState : ParserState :=
  witnessState c18TrueFalseDoc 1 (c18EndSink sampleInvocation [] false)

theorem literalRunPush_ok_of_lt {A : AllocOp} {m : Mem}
    {st : FusedDomState} {obj : ObjId}
    (hlt : st.base.refs.stack.length < st.base.stackCap) :
    literalRunPush A m st obj =
      .ok (retainPushStackState st obj)
        (writeStackSlotMem st m st.base.refs.stack.length) := by
  unfold literalRunPush
  rw [if_neg (by omega)]
  rfl

private theorem c18TF_lit1 :
    literalAtSource c18TrueFalseDoc 1 1 2 0 = .ok 5 1 := by
  unfold c18TrueFalseDoc
  decide

private theorem c18TF_next1 :
    literalRunNext c18TrueFalseDoc 5 = .cont 6 := by
  unfold c18TrueFalseDoc
  decide

private theorem c18TF_lit2 :
    literalAtSource c18TrueFalseDoc 6 1 2 0 = .ok 11 2 := by
  unfold c18TrueFalseDoc
  decide

private theorem c18TF_next2 :
    literalRunNext c18TrueFalseDoc 11 = .stop 11 := by
  unfold c18TrueFalseDoc
  decide

private theorem c18TF_push1 :
    literalRunPush m1Alloc Mem.empty openArrayFrameState.snk 1 =
      .ok (retainPushStackState openArrayFrameState.snk 1) Mem.empty := by
  apply literalRunPush_ok_of_lt
  have hlen : openArrayFrameState.snk.base.refs.stack.length = 0 := rfl
  have hcap : openArrayFrameState.snk.base.stackCap = fusedInlineNodes := rfl
  rw [hlen, hcap]
  decide

private theorem c18TF_push2 :
    literalRunPush m1Alloc Mem.empty
        (retainPushStackState openArrayFrameState.snk 1) 2 =
      .ok (retainPushStackState
        (retainPushStackState openArrayFrameState.snk 1) 2) Mem.empty := by
  apply literalRunPush_ok_of_lt
  have hlen : (retainPushStackState openArrayFrameState.snk 1).base.refs.stack.length = 1 := by
    simp [retainPushStackState, openArrayFrameState, c18EndSink, c18Sink,
      witnessState, witnessSink]
  have hcap : (retainPushStackState openArrayFrameState.snk 1).base.stackCap =
      fusedInlineNodes := rfl
  rw [hlen, hcap]
  decide

theorem witness_c18_parseLiteralRun_true_false :
    parseLiteralRunSource m1Alloc c18TrueFalseDoc 1
        openArrayFrameState.snk Mem.empty openArrayFrameState.refusal 1 2 0 =
      .ok 11
        (retainPushStackState
          (retainPushStackState openArrayFrameState.snk 1) 2)
        Mem.empty openArrayFrameState.refusal ∧
      (retainPushStackState
          (retainPushStackState openArrayFrameState.snk 1) 2).base.refs.stack =
        [some 1, some 2] ∧
      (retainPushStackState
          (retainPushStackState openArrayFrameState.snk 1) 2).base.frames =
        openArrayFrameState.snk.base.frames ∧
      (retainPushStackState
          (retainPushStackState openArrayFrameState.snk 1) 2).base.refs.root =
        none ∧
      (retainPushStackState
          (retainPushStackState openArrayFrameState.snk 1) 2).base.pending =
        none := by
  have hmodel : parseLiteralRunSource m1Alloc c18TrueFalseDoc 1
      openArrayFrameState.snk Mem.empty openArrayFrameState.refusal 1 2 0 =
      .ok 11
        (retainPushStackState
          (retainPushStackState openArrayFrameState.snk 1) 2)
        Mem.empty openArrayFrameState.refusal := by
    have hsize : c18TrueFalseDoc.size = 12 := by decide
    unfold parseLiteralRunSource
    rw [hsize]
    simp only [parseLiteralRunAux, c18TF_lit1, c18TF_next1, c18TF_lit2,
      c18TF_next2, c18TF_push1, c18TF_push2]
  refine ⟨hmodel, ?_, ?_, ?_, ?_⟩
  · simp [retainPushStackState, openArrayFrameState, c18EndSink, c18Sink,
      witnessState, witnessSink]
  · simp [retainPushStackState, openArrayFrameState, c18EndSink, c18Sink,
      witnessState, witnessSink]
  · simp [retainPushStackState, openArrayFrameState, c18EndSink, c18Sink,
      witnessState, witnessSink]
  · simp [retainPushStackState, openArrayFrameState, c18EndSink, c18Sink,
      witnessState, witnessSink]

@[reducible] def c18TF_postLitSink : FusedDomState :=
  retainPushStackState (retainPushStackState openArrayFrameState.snk 1) 2

@[reducible] def c18TF_postLitState : ParserState :=
  { openArrayFrameState with
      i := 11
      snk := c18TF_postLitSink
      mem := Mem.empty
      refusal := openArrayFrameState.refusal }

@[reducible] def c18TF_preEndState : ParserState :=
  { c18TF_postLitState with i := 12 }

private theorem c18_cell_true_of_multiSafe {inv : Invocation}
    (hm : Invocation.MultiSafe sampleSingletons inv) :
    CellIs inv 1 (.bool true) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_true
  exact ⟨e, hl, hk⟩

private theorem c18_cell_false_of_multiSafe {inv : Invocation}
    (hm : Invocation.MultiSafe sampleSingletons inv) :
    CellIs inv 2 (.bool false) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_false
  exact ⟨e, hl, hk⟩

/-- Concrete source `parseArray` witness for `[true,false]`: the array entry,
literal run, array tail and source end adapter compose to an accepted
two-boolean array with the exact DOM value denotation. -/
theorem witness_c18_parseArraySourceInv_true_false :
    let doc := ByteString.literal
      [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
       0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    ∃ (t : ParserState) (slot : Option ObjId),
      parseArraySourceInv H 0 s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.array [.bool true, .bool false]) := by
  dsimp only
  let doc : Bytes := ByteString.literal
    [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x5D]
  let s0 : ParserState := witnessState doc 0 witnessRootSink
  let H : ParserInvOps sampleSingletons := sourceFullInvOps sampleSingletons
    m1Alloc dictEnv m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  change ∃ (t : ParserState) (slot : Option ObjId),
    parseArraySourceInv H 0 s0 = .ok t ∧
    ParserInv sampleSingletons t ∧
    ParserRootSlot t.snk slot ∧
    ParserValueDenotes sampleSingletons t.mem t.snk slot
      (.array [.bool true, .bool false])
  have hsize : doc.size = 12 := by decide
  have hsizeTF : c18TrueFalseDoc.size = 12 := by decide
  let s1 : ParserState := { s0 with i := 1 }
  have hws : wsScanFrom s0.doc 1 = 1 := by
    change wsScanFrom doc 1 = 1
    decide
  have hopenState : openState s0 = s1 := by
    have hsi : s0.i = 0 := rfl
    have hsn : s0.n = 12 := by simp [s0, witnessState, hsize]
    unfold openState parserSkipWs s1
    simp [hsi, hsn, hws]
  have h1le : 1 ≤ doc.size := by omega
  have hinv_s1 : ParserInv sampleSingletons s1 := by
    simpa [s1, s0, witnessState] using
      witnessRootSink_parserInv doc 1 h1le
  have hbegin : sinkBeginCall false s1 = (openArrayFrameState, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    have hlen : s1.snk.base.frames.length ≠ maxFrames := by
      simp [s1, s0, doc, witnessState, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s1, s0, doc, openArrayFrameState, c18EndSink, c18Sink, c18ArrayFrame,
      witnessState, witnessRootSink, witnessSink]
  have hinv_open : ParserInv sampleSingletons openArrayFrameState := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_s1 false).1
    rw [hbegin] at h
    exact h
  have hstartOpen : openArrayFrameState.i < openArrayFrameState.n := by decide
  have hframesOpen : openArrayFrameState.snk.base.frames ≠ [] := by
    simp [openArrayFrameState, c18EndSink, c18Sink, witnessState, witnessSink]
  have hspecLit := parseLiteralRunAdapter_singletons (S := sampleSingletons)
    (A := m1Alloc) m1Alloc_admissible hinv_open hstartOpen hframesOpen
  have hsrc := witness_c18_parseLiteralRun_true_false
  obtain ⟨hsrcEq, hstackEq, hframesEq, hrootEq, hpendEq⟩ := hsrc
  have hsrc' : parseLiteralRunSource m1Alloc openArrayFrameState.doc
      openArrayFrameState.i openArrayFrameState.snk openArrayFrameState.mem
      openArrayFrameState.refusal sampleSingletons.true
      sampleSingletons.false sampleSingletons.none =
      .ok 11 c18TF_postLitSink Mem.empty openArrayFrameState.refusal := by
    simpa [openArrayFrameState, witnessState, c18TrueFalseDoc,
      sampleSingletons, c18TF_postLitSink] using hsrcEq
  have hadapter : parseLiteralRunAdapter m1Alloc sampleSingletons.true
      sampleSingletons.false sampleSingletons.none openArrayFrameState =
      .ok c18TF_postLitState := by
    rw [← parseLiteralRunSourceFull_eq_adapter]
    unfold parseLiteralRunSourceFull
    rw [hsrc']
    simp [adaptParseMethodOutcome, c18TF_postLitState, c18TF_postLitSink]
  have hinv_postLit : ParserInv sampleSingletons c18TF_postLitState := by
    have hinvOut := hspecLit.composed.inv
    simpa [hadapter, ScanOutcome.state] using hinvOut
  have hEq := sourceFullOps_parseLiteralRun_eq_source_of_frames_nonempty
    (S := sampleSingletons) (A := m1Alloc) (E := dictEnv)
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions)
    (s := openArrayFrameState) hframesOpen
  have hEqH : H.ops = sourceFullOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) := rfl
  have hparseLit : H.ops.parseLiteralRun openArrayFrameState =
      .ok c18TF_postLitState := by
    rw [hEqH, hEq]
    unfold parseLiteralRunSourceFull
    rw [hsrc']
    simp [adaptParseMethodOutcome, c18TF_postLitState, c18TF_postLitSink]
  have hcondTail : c18TF_postLitState.i < c18TF_postLitState.n ∧
      c18TF_postLitState.doc[c18TF_postLitState.i]? = some 0x5D := by decide
  have hstateEnd :
      ({ c18TF_postLitState with i := c18TF_postLitState.i + 1 } : ParserState) =
        c18TF_preEndState := by
    simp [c18TF_preEndState, c18TF_postLitState]
  have htail : arrayTailChoiceInv H c18TF_postLitState =
      .finish (applyEndResult c18TF_preEndState
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
          c18TF_preEndState)) := by
    unfold arrayTailChoiceInv
    dsimp only
    rw [if_pos hcondTail]
    rw [hstateEnd]
    have hend : H.ops.endArray c18TF_preEndState =
        sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
          c18TF_preEndState := rfl
    rw [hend]
  have hloop : parseArrayLoopInv H 25 0 openArrayFrameState =
      applyEndResult c18TF_preEndState
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
          c18TF_preEndState) := by
    simp only [parseArrayLoopInv]
    have hge : ¬ openArrayFrameState.i ≥ openArrayFrameState.n := by decide
    rw [if_neg hge]
    have hb : openArrayFrameState.doc[openArrayFrameState.i]? = some 0x74 := by
      decide
    rw [hb]
    dsimp only
    have hlead : ((0x74 : UInt8) = 0x74 ∨ (0x74 : UInt8) = 0x66 ∨
        (0x74 : UInt8) = 0x6E) := by decide
    rw [if_pos hlead]
    rw [hparseLit]
    dsimp only
    rw [htail]
  have hparseAux : parseArrayAuxInv H 26 0 s0 =
      applyEndResult c18TF_preEndState
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
          c18TF_preEndState) := by
    simp only [parseArrayAuxInv]
    rw [hopenState]
    have hs1get : s1.doc[s1.i]? = some 0x74 := by
      have hdoc_eq : s1.doc = c18TrueFalseDoc := rfl
      have hi : s1.i = 1 := rfl
      rw [hdoc_eq, hi]
      decide
    have hempty : ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) := by
      intro h
      have hb := h.2
      rw [hs1get] at hb
      cases hb
    rw [if_neg hempty]
    simp [tryFailCall, hbegin, hloop]
  have hinv_preEnd : ParserInv sampleSingletons c18TF_preEndState := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hinv_postLit.docShape
    · have hi : c18TF_preEndState.i = 12 := rfl
      have hn : c18TF_preEndState.n = 12 := by
        simp [c18TF_preEndState, c18TF_postLitState, openArrayFrameState,
          witnessState, c18TrueFalseDoc, hsizeTF]
      rw [hi, hn]
      exact Nat.le_refl 12
    · simpa [ParserRefusalWellFormed, c18TF_preEndState, c18TF_postLitState]
        using hinv_postLit.refusalWellFormed
    · simpa [c18TF_preEndState, c18TF_postLitState] using hinv_postLit.dom
    · simpa [c18TF_preEndState, c18TF_postLitState] using
        hinv_postLit.keyCacheValid
    · simpa [c18TF_preEndState, c18TF_postLitState] using
        hinv_postLit.combinedOwned
  have hmsPre : Invocation.MultiSafe sampleSingletons
      c18TF_preEndState.snk.base.refs.inv := hinv_preEnd.dom.valid.1.1
  have hcell1 : CellIs c18TF_preEndState.snk.base.refs.inv 1 (.bool true) :=
    c18_cell_true_of_multiSafe hmsPre
  have hcell2 : CellIs c18TF_preEndState.snk.base.refs.inv 2 (.bool false) :=
    c18_cell_false_of_multiSafe hmsPre
  have hv1 : ParserValueDenotes sampleSingletons c18TF_preEndState.mem
      c18TF_preEndState.snk (some 1) (.bool true) :=
    ParserValueDenotes.bool (S := sampleSingletons)
      (m := c18TF_preEndState.mem) (st := c18TF_preEndState.snk)
      (o := 1) (b := true) rfl hcell1
  have hv2 : ParserValueDenotes sampleSingletons c18TF_preEndState.mem
      c18TF_preEndState.snk (some 2) (.bool false) :=
    ParserValueDenotes.bool (S := sampleSingletons)
      (m := c18TF_preEndState.mem) (st := c18TF_preEndState.snk)
      (o := 2) (b := false) rfl hcell2
  have hv : ParserValuesDenote sampleSingletons c18TF_preEndState.mem
      c18TF_preEndState.snk [1, 2] [.bool true, .bool false] :=
    ParserValuesDenote.cons hv1 (ParserValuesDenote.cons hv2 ParserValuesDenote.nil)
  have hstack : c18TF_preEndState.snk.base.refs.stack = [some 1, some 2] := by
    simpa [c18TF_preEndState, c18TF_postLitState, c18TF_postLitSink] using hstackEq
  have hstackSink : c18TF_postLitSink.base.refs.stack = [some 1, some 2] := by
    simpa [c18TF_postLitSink] using hstackEq
  have hf : c18TF_preEndState.snk.base.frames = [] ++ [c18ArrayFrame] := by
    simpa [c18TF_preEndState, c18TF_postLitState, c18TF_postLitSink,
      openArrayFrameState, c18EndSink, c18Sink, c18ArrayFrame,
      witnessState, witnessSink] using hframesEq
  have hroot : c18TF_preEndState.snk.base.refs.root = none := by
    simpa [c18TF_preEndState, c18TF_postLitState, c18TF_postLitSink,
      openArrayFrameState, c18EndSink, c18Sink, witnessState, witnessSink]
      using hrootEq
  have hpend : c18TF_preEndState.snk.base.pending = none := by
    simpa [c18TF_preEndState, c18TF_postLitState, c18TF_postLitSink,
      openArrayFrameState, c18EndSink, c18Sink, witnessState, witnessSink]
      using hpendEq
  have hcap : c18TF_preEndState.snk.base.stackCap = fusedInlineNodes := by
    simp [c18TF_preEndState, c18TF_postLitState, c18TF_postLitSink,
      retainPushStackState, openArrayFrameState, c18EndSink, c18Sink,
      witnessState, witnessSink]
  have hmem1 : (1 : ObjId) ∈
      c18TF_preEndState.snk.base.refs.inv.heap.objects := by
    rcases hcell1 with ⟨e, hl, hk⟩
    exact List.mem_map_of_mem (f := fun x : ObjId × HeapObject => x.1)
      (Heap.mem_of_lookup hl)
  have hmem2 : (2 : ObjId) ∈
      c18TF_preEndState.snk.base.refs.inv.heap.objects := by
    rcases hcell2 with ⟨e, hl, hk⟩
    exact List.mem_map_of_mem (f := fun x : ObjId × HeapObject => x.1)
      (Heap.mem_of_lookup hl)
  have hchildren : ∀ o ∈ listSlotChildren ([some 1, some 2] : List (Option ObjId)),
      o ∈ c18TF_preEndState.snk.base.refs.inv.heap.objects := by
    intro o ho
    simp [listSlotChildren] at ho
    rcases ho with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hspace : (popLastFrame c18TF_preEndState.snk).base.frames = [] ∨
      ((popLastFrame c18TF_preEndState.snk).base.refs.stack.take
          c18ArrayFrame.start).length <
        (popLastFrame c18TF_preEndState.snk).base.stackCap := by
    left
    rw [popLastFrame_of_split hf]
  have hstartLe : c18ArrayFrame.start ≤ c18TF_preEndState.snk.base.refs.stack.length := by
    simp [c18ArrayFrame, hstack]
  have hslice : (c18TF_preEndState.snk.base.refs.stack.drop c18ArrayFrame.start).take
      (c18TF_preEndState.snk.base.refs.stack.length - c18ArrayFrame.start) =
        [some 1, some 2] := by
    simp [c18ArrayFrame, c18TF_preEndState, c18TF_postLitState,
      c18TF_postLitSink, hstackSink]
  have hsuccExist : ∃ out : FusedEndResult,
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
          c18TF_preEndState.mem c18TF_preEndState.snk false out ∧
        FusedEndSuccessResult out :=
    FusedEndDenotes_listOk_exists (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := c18TF_preEndState.mem)
      (st := c18TF_preEndState.snk) (rest := []) (f := c18ArrayFrame)
      (slots := [some 1, some 2]) hf rfl rfl hstartLe hslice hpend hchildren hspace
  have hpriority := sourceEndAdapter_success_priority (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) false c18TF_preEndState hsuccExist
  have hdenEnd : FusedEndDenotes sampleSingletons m1Alloc dictEnv
      c18TF_preEndState.mem c18TF_preEndState.snk false
      (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
        c18TF_preEndState) := hpriority.1
  have hsuccEnd : FusedEndSuccessResult
      (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
        c18TF_preEndState) := hpriority.2
  obtain ⟨stEnd, mEnd, l, houtEq, hrootSlot, hvalEnd⟩ :=
    FusedEndDenotes_listOk_value (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := c18TF_preEndState.mem)
      (st := c18TF_preEndState.snk)
      (out := sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
        c18TF_preEndState)
      (rest := []) (f := c18ArrayFrame) (slots := [some 1, some 2])
      (vs := [.bool true, .bool false])
      hdenEnd hsuccEnd hf rfl rfl rfl hstack hroot hpend hcap hv
  let t : ParserState := { c18TF_preEndState with snk := stEnd, mem := mEnd }
  have hparseArray : parseArraySourceInv H 0 s0 = .ok t := by
    have hfuel : 2 * (s0.n - s0.i + 1) = 26 := by
      have hn : s0.n = 12 := by simp [s0, witnessState, hsize]
      have hi : s0.i = 0 := rfl
      rw [hn, hi]
    unfold parseArraySourceInv
    rw [hfuel, hparseAux, houtEq]
    rfl
  have hspecEnd := sourceEndArrayAdapter_spec (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    c18TF_preEndState
    (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv c18TF_preEndState)
    hinv_preEnd rfl
  have hinv_t : ParserInv sampleSingletons t := by
    have hinvOut := hspecEnd.1.inv
    simpa [houtEq, t, applyEndResult, ScanOutcome.state] using hinvOut
  refine ⟨t, some l, hparseArray, hinv_t, ?_, ?_⟩
  · simpa [t] using hrootSlot
  · simpa [t] using hvalEnd

/-- Concrete `Parser.run` refusal on the empty document. -/
theorem witness_c18_parserRun_refuse_empty :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    ∃ t : ParserState,
      parserRunSourceInv H s0 = .error t .refused ∧
      t.refusal.reason = sinkReasonUnexpectedByte ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let H : ParserInvOps sampleSingletons := sourceFullInvOps sampleSingletons
    m1Alloc dictEnv m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let s0 : ParserState := witnessState (ByteString.literal []) 0 witnessRootSink
  change ∃ t : ParserState,
    parserRunSourceInv H s0 = .error t .refused ∧
    t.refusal.reason = sinkReasonUnexpectedByte ∧
    ParserInv sampleSingletons t
  have hinit_i : (parserRunInitInv s0).i = 0 := by
    simp [parserRunInitInv, parserSkipWs, s0, witnessState]
  have hinit_n : (parserRunInitInv s0).n = 0 := by
    simp [parserRunInitInv, parserSkipWs, s0, witnessState]
  have hrun : parserRunSourceInv H s0 =
      .error { parserRunInitInv s0 with refusal := { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } } .refused := by
    unfold parserRunSourceInv parseValueHereSourceInv parseValueHereAuxInv
    dsimp only
    rw [hinit_i, hinit_n]
    simp [returnErrorOutcome, parserFailSource]
    exact ⟨hinit_n, hinit_i⟩
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0, witnessState] using
      witnessRootSink_parserInv (ByteString.literal []) 0 (by decide)
  have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
    m1Alloc_admissible hinv0
  refine ⟨{ parserRunInitInv s0 with refusal := { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }, hrun, rfl, ?_⟩
  have hinvOut := hcontract.1.inv
  simpa [hrun, ScanOutcome.state] using hinvOut

/-- Concrete `Parser.run` refusal on the bare closing-bracket document. -/
theorem witness_c18_parserRun_refuse_bracket :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let s0 := witnessState (ByteString.literal [0x5D]) 0 witnessRootSink
    ∃ t : ParserState,
      parserRunSourceInv H s0 = .error t .refused ∧
      t.refusal.reason = sinkReasonUnexpectedByte ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let H : ParserInvOps sampleSingletons := sourceFullInvOps sampleSingletons
    m1Alloc dictEnv m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let s0 : ParserState :=
    witnessState (ByteString.literal [0x5D]) 0 witnessRootSink
  change ∃ t : ParserState,
    parserRunSourceInv H s0 = .error t .refused ∧
    t.refusal.reason = sinkReasonUnexpectedByte ∧
    ParserInv sampleSingletons t
  have hwsBracket : wsScanFrom (ByteString.literal [0x5D]) 0 = 0 := by decide
  have hinit_i : (parserRunInitInv s0).i = 0 := by
    simp [parserRunInitInv, parserSkipWs, s0, witnessState, hwsBracket]
  have hinit_n : (parserRunInitInv s0).n = 1 := by
    simp [parserRunInitInv, parserSkipWs, s0, witnessState]
  have hinit_doc : (parserRunInitInv s0).doc = ByteString.literal [0x5D] := by
    simp [parserRunInitInv, parserSkipWs, s0, witnessState]
  have hbyte : (ByteString.literal [0x5D])[0]? = some 0x5D := by decide
  have hrun : parserRunSourceInv H s0 =
      .error { parserRunInitInv s0 with refusal := { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } } .refused := by
    unfold parserRunSourceInv parseValueHereSourceInv parseValueHereAuxInv
    dsimp only
    rw [hinit_i, hinit_n, hinit_doc, hbyte]
    simp [returnErrorOutcome, parserFailSource]
    exact ⟨hinit_doc, hinit_n, hinit_i⟩
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0, witnessState] using
      witnessRootSink_parserInv (ByteString.literal [0x5D]) 0 (by decide)
  have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
    m1Alloc_admissible hinv0
  refine ⟨{ parserRunInitInv s0 with refusal := { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }, hrun, rfl, ?_⟩
  have hinvOut := hcontract.1.inv
  simpa [hrun, ScanOutcome.state] using hinvOut

end Zjson.ParserProof.FusedRefinement
