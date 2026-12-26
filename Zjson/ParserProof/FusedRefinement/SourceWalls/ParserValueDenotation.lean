/-
Shared value-denotation vocabulary for the parser DOM construction rows.

The parser pushes constructed CPython objects onto the fused DOM receiver and
records their source JSON values.  `ParserRootSlot` identifies the slot a
pushed value occupies (the root at depth zero or the last active stack slot),
`ParserNullPlaceholder` records the deferred-failure null push, and
`ParserValueDenotes` relates a pushed slot to the JSON value and the heap cell
it denotes.

The CPython heap is the invocation heap in `FusedDomState.base.refs.inv`, not
the M1 memory model `Mem`; `CellIs` is the invocation-heap lookup.  The
relation is erased (`Prop`), so it carries no runtime cost.
-/
import Zjson.ParserProof.ModelFused.Defs
import Zjson.ParserProof.ModelFused.Strings
import Zjson.ParserProof.ModelFused.Numbers
import Zjson.ParserProof.ModelFused.Fused
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.CPython.ConversionModel
import Zjson.CPython.Heap
import Zjson.CPython.Multiplicity
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.FusedRefinement.SourceWalls.DictContentDenotation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-- Decode cached raw key bytes to source string code points (cache entries
are plain non-special bodies; high UTF-8 keys are decoded, ASCII is identity). -/
def parserKeyBytesCodePoints? (bytes : List UInt8) : Option (List Nat) :=
  ModelFused.decodeBody (ByteString.literal bytes) 0 bytes.length

/-- Global key-cache entries and the receiver-local KeyCacheState entries
point at `.str` cells whose codePoints decode their stored key bytes, and
whose raw key bytes contain no noncharacter. -/
def ParserKeyCacheContent (s : ParserState) : Prop :=
  (∀ (i : Nat) (o : ObjId),
    s.keyCache.single.getD i none = some o →
      ∃ (c : HeapObject) (ps : PyStr),
        s.snk.base.refs.inv.heap.lookup o = some c ∧
        c.obj = .str ps ∧ ps.codePoints = [i] ∧
        ModelFused.bodyNonchar (ByteString.literal [UInt8.ofNat i]) 0 1 =
          none) ∧
  (∀ (slot : KeyCacheSlot), slot ∈ s.keyCache.table →
    ∀ (o : ObjId), slot.obj = some o →
      ∃ (c : HeapObject) (ps : PyStr),
        s.snk.base.refs.inv.heap.lookup o = some c ∧
        c.obj = .str ps ∧
        parserKeyBytesCodePoints? (slot.bytes.take slot.len) =
          some ps.codePoints ∧
        ModelFused.bodyNonchar (ByteString.literal (slot.bytes.take slot.len))
          0 slot.len = none) ∧
  (match s.snk.base.keyCache with
   | none => True
   | some kc =>
     ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
       ∃ (c : HeapObject) (ps : PyStr),
         s.snk.base.refs.inv.heap.lookup e.obj = some c ∧
         c.obj = .str ps ∧
         parserKeyBytesCodePoints? (e.bytes.take e.len) =
           some ps.codePoints ∧
         ModelFused.bodyNonchar (ByteString.literal (e.bytes.take e.len))
           0 e.len = none)

/-- The pushed slot of a parser DOM state: root when no frame is open, else the
last active stack slot. -/
def ParserRootSlot (st : FusedDomState) (slot : Option ObjId) : Prop :=
  match st.base.frames with
  | [] => st.base.refs.root = slot
  | _ :: _ => st.base.refs.stack.getLast? = some slot

/-- A failed construction placeholder is the source `null` on the stack. -/
def ParserNullPlaceholder (st : FusedDomState) (slot : Option ObjId) : Prop :=
  slot = none ∧ st.base.pending ≠ none

/-- CPython object denotation of an integer/float/bigint/lexeme source number.
The source constructors produce `PyLong` integers, `PyFloat` floats, and
decimal-lexeme floats; the relation binds the nonempty document lexeme to the
exact value produced by the repository's decimal conversion models
(`parseDecimalLong` for signed/unsigned/bigint and `floatOfDecimalBytes` for
floating/floatLexeme). -/
inductive ParserNumberObjectDenotes : LeanLLVM.JSON.Value → PyObject → Prop
  | signed (lex : Bytes) (v : Int) :
      lex ≠ ByteString.empty →
      parseDecimalLong (lex.toList ++ [0]) = .ok v →
      -(Int.ofNat (2 ^ 63)) ≤ v ∧ v < Int.ofNat (2 ^ 63) →
        ParserNumberObjectDenotes (.number lex) (.int (PyLong.ofInt v))
  | unsigned (lex : Bytes) (v : Nat) :
      lex ≠ ByteString.empty →
      parseDecimalLong (lex.toList ++ [0]) = .ok (Int.ofNat v) →
      (2 ^ 63 : Nat) ≤ v →
        ParserNumberObjectDenotes (.number lex) (.int (PyLong.ofNat v))
  | floating (lex : Bytes) (bits : UInt64) (f : Float) :
      lex ≠ ByteString.empty →
      floatOfDecimalBytes (lex.toList ++ [0]) = some f →
      bits = Float.toBits f →
        ParserNumberObjectDenotes (.number lex) (.float (Float.ofBits bits))
  | bigint (lex : Bytes) (v : Int) (n : PyLong) :
      lex ≠ ByteString.empty →
      parseDecimalLong (lex.toList ++ [0]) = .ok v →
      n = PyLong.ofInt v →
        ParserNumberObjectDenotes (.number lex) (.int n)
  | floatLexeme (lex : Bytes) (f : Float) :
      lex ≠ ByteString.empty →
      floatOfDecimalBytes (lex.toList ++ [0]) = some f →
        ParserNumberObjectDenotes (.number lex) (.float f)

/-- Insert/replace a key's value at its first-occurrence position; later
duplicate keys replace the value in place (source dict upsert last-wins,
preserving first insertion order). -/
def upsertObjectMember (k : List Nat) (v : LeanLLVM.JSON.Value) :
    List (List Nat × LeanLLVM.JSON.Value) → List (List Nat × LeanLLVM.JSON.Value)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k = k' then (k, v) :: rest
      else (k', v') :: upsertObjectMember k v rest

/-- Source-faithful object-member normalization: duplicate keys keep their
first position and take the last value. -/
def dedupObjectMembers :
    List (List Nat × LeanLLVM.JSON.Value) →
      List (List Nat × LeanLLVM.JSON.Value) :=
  fun ms => ms.foldl (fun acc m => upsertObjectMember m.1 m.2 acc) []

/-- First-occurrence value lookup in an object member list. -/
def lookupObjectMember (k : List Nat) :
    List (List Nat × LeanLLVM.JSON.Value) → Option LeanLLVM.JSON.Value
  | [] => none
  | (k', v) :: rest => if k = k' then some v else lookupObjectMember k rest

/-- Last-occurrence value lookup in the raw source member list. -/
def lastObjectMemberValue (k : List Nat) :
    List (List Nat × LeanLLVM.JSON.Value) → Option LeanLLVM.JSON.Value
  | [] => none
  | (k', v) :: rest =>
      match lastObjectMemberValue k rest with
      | some v' => some v'
      | none => if k = k' then some v else none

private theorem upsertObjectMember_of_not_mem {k : List Nat}
    {v : LeanLLVM.JSON.Value}
    {acc : List (List Nat × LeanLLVM.JSON.Value)}
    (h : ∀ p ∈ acc, p.1 ≠ k) :
    upsertObjectMember k v acc = acc ++ [(k, v)] := by
  induction acc with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      have hne : ¬ k = k' := by
        intro hk
        exact h (k', v') (by simp) hk.symm
      have hrest : ∀ q ∈ rest, q.1 ≠ k := by
        intro q hq
        exact h q (by simp [hq])
      rw [upsertObjectMember, if_neg hne]
      simp only [List.cons_append]
      rw [ih hrest]

theorem upsertObjectMember_lookup_self (k : List Nat)
    (v : LeanLLVM.JSON.Value)
    (acc : List (List Nat × LeanLLVM.JSON.Value)) :
    lookupObjectMember k (upsertObjectMember k v acc) = some v := by
  induction acc with
  | nil => simp [upsertObjectMember, lookupObjectMember]
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      by_cases h : k = k'
      · subst k'
        simp [upsertObjectMember, lookupObjectMember]
      · rw [upsertObjectMember, if_neg h]
        simp [lookupObjectMember, h, ih]

theorem upsertObjectMember_lookup_ne {k k' : List Nat}
    (hne : k ≠ k') (v : LeanLLVM.JSON.Value)
    (acc : List (List Nat × LeanLLVM.JSON.Value)) :
    lookupObjectMember k' (upsertObjectMember k v acc) =
      lookupObjectMember k' acc := by
  induction acc with
  | nil =>
      have hne' : k' ≠ k := fun h => hne h.symm
      simp [upsertObjectMember, lookupObjectMember, hne']
  | cons p rest ih =>
      obtain ⟨k0, v0⟩ := p
      by_cases h : k = k0
      · subst k0
        have hne' : k' ≠ k := fun hh => hne hh.symm
        simp [upsertObjectMember, lookupObjectMember, hne']
      · rw [upsertObjectMember, if_neg h]
        by_cases h2 : k' = k0
        · simp [lookupObjectMember, h2]
        · simp [lookupObjectMember, h2, ih]

theorem upsertObjectMember_keys (k : List Nat)
    (v : LeanLLVM.JSON.Value)
    (acc : List (List Nat × LeanLLVM.JSON.Value)) :
    (upsertObjectMember k v acc).map Prod.fst =
      if k ∈ acc.map Prod.fst then acc.map Prod.fst
      else acc.map Prod.fst ++ [k] := by
  induction acc with
  | nil => simp [upsertObjectMember]
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      by_cases h : k = k'
      · subst k'
        simp [upsertObjectMember]
      · rw [upsertObjectMember, if_neg h]
        simp only [List.map_cons]
        rw [ih]
        simp only [List.mem_cons]
        by_cases hr : k ∈ rest.map Prod.fst
        · simp [h, hr]
        · simp [h, hr, List.cons_append]

private theorem foldl_upsert_lookup
    (ms : List (List Nat × LeanLLVM.JSON.Value))
    (acc : List (List Nat × LeanLLVM.JSON.Value)) (k : List Nat) :
    lookupObjectMember k
        (ms.foldl (fun acc m => upsertObjectMember m.1 m.2 acc) acc) =
      match lastObjectMemberValue k ms with
      | some v => some v
      | none => lookupObjectMember k acc := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m rest ih =>
      obtain ⟨km, vm⟩ := m
      simp only [List.foldl_cons, lastObjectMemberValue]
      rw [ih (upsertObjectMember km vm acc)]
      cases hlast : lastObjectMemberValue k rest with
      | some v => rfl
      | none =>
          by_cases h : k = km
          · subst km
            simp [upsertObjectMember_lookup_self]
          · have hne : km ≠ k := fun hh => h hh.symm
            rw [upsertObjectMember_lookup_ne hne vm acc]
            simp [h]

theorem dedupObjectMembers_lookup_last_wins
    (ms : List (List Nat × LeanLLVM.JSON.Value)) (k : List Nat) :
    lookupObjectMember k (dedupObjectMembers ms) =
      lastObjectMemberValue k ms := by
  unfold dedupObjectMembers
  rw [foldl_upsert_lookup]
  cases lastObjectMemberValue k ms with
  | some v => rfl
  | none => simp [lookupObjectMember]

private theorem foldl_upsert_unique
    (ms acc : List (List Nat × LeanLLVM.JSON.Value))
    (hacc : (acc.map Prod.fst).Pairwise (· ≠ ·))
    (hms : (ms.map Prod.fst).Pairwise (· ≠ ·))
    (hdisj : ∀ a ∈ acc.map Prod.fst, ∀ b ∈ ms.map Prod.fst, a ≠ b) :
    ms.foldl (fun acc m => upsertObjectMember m.1 m.2 acc) acc =
      acc ++ ms := by
  induction ms generalizing acc with
  | nil => simp
  | cons m rest ih =>
      obtain ⟨km, vm⟩ := m
      simp only [List.map_cons] at hms
      rw [List.pairwise_cons] at hms
      obtain ⟨hmrest, hrestpair⟩ := hms
      have hmacc : ∀ p ∈ acc, p.1 ≠ km := by
        intro p hp
        exact hdisj p.1 (List.mem_map_of_mem (f := Prod.fst) hp) km (by simp)
      have hup : upsertObjectMember km vm acc = acc ++ [(km, vm)] :=
        upsertObjectMember_of_not_mem hmacc
      simp only [List.foldl_cons]
      rw [hup]
      have hacc' : ((acc ++ [(km, vm)]).map Prod.fst).Pairwise (· ≠ ·) := by
        rw [List.map_append]
        simp only [List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨hacc, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact hdisj a ha km (by simp)
      have hdisj' : ∀ a ∈ (acc ++ [(km, vm)]).map Prod.fst,
          ∀ b ∈ rest.map Prod.fst, a ≠ b := by
        intro a ha b hb
        rw [List.map_append] at ha
        simp only [List.mem_append, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha
        · have hbm : b ∈ ((km, vm) :: rest).map Prod.fst := by
            simp [hb]
          exact hdisj a ha b hbm
        · rw [ha]
          simpa using hmrest b hb
      rw [ih (acc ++ [(km, vm)]) hacc' hrestpair hdisj']
      simp [List.append_assoc]

theorem dedupObjectMembers_unique
    (ms : List (List Nat × LeanLLVM.JSON.Value))
    (h : (ms.map Prod.fst).Pairwise (· ≠ ·)) :
    dedupObjectMembers ms = ms := by
  unfold dedupObjectMembers
  have h' := foldl_upsert_unique ms [] (by simp) h (by intro a ha; cases ha)
  simpa using h'

private theorem foldl_upsert_keys
    (ms acc : List (List Nat × LeanLLVM.JSON.Value)) (k : List Nat) :
    k ∈ (ms.foldl (fun acc m => upsertObjectMember m.1 m.2 acc) acc).map Prod.fst ↔
      k ∈ ms.map Prod.fst ∨ k ∈ acc.map Prod.fst := by
  induction ms generalizing acc with
  | nil => simp
  | cons m rest ih =>
      obtain ⟨km, vm⟩ := m
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (upsertObjectMember km vm acc)]
      rw [upsertObjectMember_keys]
      simp only [List.mem_cons, List.mem_append, List.mem_singleton]
      by_cases hm : km ∈ acc.map Prod.fst
      · rw [if_pos hm]
        constructor
        · intro h
          rcases h with hrest | hacc
          · exact Or.inl (Or.inr hrest)
          · exact Or.inr hacc
        · intro h
          rcases h with (hkm | hrest) | hacc
          · right
            have : k ∈ acc.map Prod.fst := by rw [hkm]; exact hm
            exact this
          · left; exact hrest
          · right; exact hacc
      · rw [if_neg hm]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · intro h
          rcases h with hrest | haccEq
          · exact Or.inl (Or.inr hrest)
          · rcases haccEq with hacc | hkeq
            · exact Or.inr hacc
            · exact Or.inl (Or.inl hkeq)
        · intro h
          rcases h with (hkm | hrest) | hacc
          · exact Or.inr (Or.inr hkm)
          · exact Or.inl hrest
          · exact Or.inr (Or.inl hacc)

theorem dedupObjectMembers_keys
    (ms : List (List Nat × LeanLLVM.JSON.Value)) (k : List Nat) :
    k ∈ (dedupObjectMembers ms).map Prod.fst ↔ k ∈ ms.map Prod.fst := by
  unfold dedupObjectMembers
  have h := foldl_upsert_keys ms [] k
  simpa using h

mutual
/-- Source value denotation for a pushed parser object.  Scalar values look up
the CPython invocation heap cell through `CellIs`; arrays and objects
decompose the CPython list/dict cell image in source order and recurse through
their child edges.  The null placeholder is the pending-failure slot, and a
real JSON null is the `.none` singleton cell. -/
inductive ParserValueDenotes (S : Singletons) (m : Mem) (st : FusedDomState) :
    Option ObjId → LeanLLVM.JSON.Value → Prop where
  | null : ParserNullPlaceholder st none →
      ParserValueDenotes S m st none .null
  | nullObject (o : ObjId) :
      o = S.none →
      CellIs st.base.refs.inv o .none →
      ParserValueDenotes S m st (some o) .null
  | string (o : ObjId) (ps : PyStr) (cs : List Nat) :
      CellIs st.base.refs.inv o (.str ps) →
      ps.codePoints = cs →
      ParserValueDenotes S m st (some o) (.string cs)
  | number (o : ObjId) (lex : Bytes) (py : PyObject) :
      CellIs st.base.refs.inv o py →
      ParserNumberObjectDenotes (.number lex) py →
      ParserValueDenotes S m st (some o) (.number lex)
  | bool (o : ObjId) (b : Bool) :
      o = (if b then S.true else S.false) →
      CellIs st.base.refs.inv o (.bool b) →
      ParserValueDenotes S m st (some o) (.bool b)
  | array (o : ObjId) (ids : List ObjId)
      (vs : List LeanLLVM.JSON.Value) :
      CellIs st.base.refs.inv o (.list ids) →
      ParserValuesDenote S m st ids vs →
      ParserValueDenotes S m st (some o) (.array vs)
  | object (o : ObjId) (entries : List (ObjId × ObjId))
      (ms : List (List Nat × LeanLLVM.JSON.Value)) :
      CellIs st.base.refs.inv o (.dict entries) →
      ParserObjectEntriesDenote S m st entries (dedupObjectMembers ms) →
      ParserValueDenotes S m st (some o) (.object ms)

/-- Element-wise denotation of a list cell's items. -/
inductive ParserValuesDenote (S : Singletons) (m : Mem) (st : FusedDomState) :
    List ObjId → List LeanLLVM.JSON.Value → Prop where
  | nil : ParserValuesDenote S m st [] []
  | cons {id : ObjId} {ids : List ObjId}
      {v : LeanLLVM.JSON.Value} {vs : List LeanLLVM.JSON.Value} :
      ParserValueDenotes S m st (some id) v →
      ParserValuesDenote S m st ids vs →
      ParserValuesDenote S m st (id :: ids) (v :: vs)

/-- Member-wise denotation of a dict cell's entries. -/
inductive ParserObjectEntriesDenote (S : Singletons) (m : Mem) (st : FusedDomState) :
    List (ObjId × ObjId) → List (List Nat × LeanLLVM.JSON.Value) → Prop where
  | nil : ParserObjectEntriesDenote S m st [] []
  | cons {k v : ObjId} {entries : List (ObjId × ObjId)}
      {member : List Nat × LeanLLVM.JSON.Value}
      {members : List (List Nat × LeanLLVM.JSON.Value)} :
      (∃ kps : PyStr, CellIs st.base.refs.inv k (.str kps) ∧
        kps.codePoints = member.1) →
      ParserValueDenotes S m st (some v) member.2 →
      ParserObjectEntriesDenote S m st entries members →
      ParserObjectEntriesDenote S m st ((k, v) :: entries) (member :: members)
end
theorem cellIs_of_heap_obj_pres {inv inv' : Invocation}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      inv.heap.lookup x = some c ->
      ∃ c' : HeapObject, inv'.heap.lookup x = some c' ∧ c'.obj = c.obj)
    {o : ObjId} {k : PyObject} (h : CellIs inv o k) : CellIs inv' o k := by
  rcases h with ⟨c, hl, hobj⟩
  rcases hlook o c hl with ⟨c', hl', hobj'⟩
  exact ⟨c', hl', by rw [hobj']; exact hobj⟩

mutual
theorem ParserValueDenotes.transport_heap {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {slot : Option ObjId}
    {v : LeanLLVM.JSON.Value}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hpend : st'.base.pending = st.base.pending)
    (h : ParserValueDenotes S m st slot v) :
    ParserValueDenotes S m' st' slot v :=
  match h with
  | .null hp =>
      ParserValueDenotes.null (S := S) (m := m') (st := st')
        ⟨hp.1, by rw [hpend]; exact hp.2⟩
  | .nullObject o ho hcell =>
      ParserValueDenotes.nullObject o ho
        (cellIs_of_heap_obj_pres hlook hcell)
  | .string o ps cs hcell hcp =>
      ParserValueDenotes.string o ps cs
        (cellIs_of_heap_obj_pres hlook hcell) hcp
  | .number o lex py hcell hnum =>
      ParserValueDenotes.number o lex py
        (cellIs_of_heap_obj_pres hlook hcell) hnum
  | .bool o b ho hcell =>
      ParserValueDenotes.bool o b ho
        (cellIs_of_heap_obj_pres hlook hcell)
  | .array o ids vs hcell hvals =>
      ParserValueDenotes.array o ids vs
        (cellIs_of_heap_obj_pres hlook hcell)
        (ParserValuesDenote.transport_heap hlook hpend hvals)
  | .object o entries ms hcell hent =>
      ParserValueDenotes.object o entries ms
        (cellIs_of_heap_obj_pres hlook hcell)
        (ParserObjectEntriesDenote.transport_heap hlook hpend hent)

theorem ParserValuesDenote.transport_heap {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {ids : List ObjId}
    {vs : List LeanLLVM.JSON.Value}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hpend : st'.base.pending = st.base.pending)
    (h : ParserValuesDenote S m st ids vs) :
    ParserValuesDenote S m' st' ids vs :=
  match h with
  | .nil => ParserValuesDenote.nil
  | .cons hv hrest =>
      ParserValuesDenote.cons
        (ParserValueDenotes.transport_heap hlook hpend hv)
        (ParserValuesDenote.transport_heap hlook hpend hrest)

theorem ParserObjectEntriesDenote.transport_heap {S : Singletons}
    {m m' : Mem} {st st' : FusedDomState}
    {entries : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hpend : st'.base.pending = st.base.pending)
    (h : ParserObjectEntriesDenote S m st entries members) :
    ParserObjectEntriesDenote S m' st' entries members :=
  match h with
  | .nil => ParserObjectEntriesDenote.nil
  | .cons hk hv hrest =>
      ParserObjectEntriesDenote.cons
        (by
          rcases hk with ⟨kps, hcell, hcp⟩
          exact ⟨kps, cellIs_of_heap_obj_pres hlook hcell, hcp⟩)
        (ParserValueDenotes.transport_heap hlook hpend hv)
        (ParserObjectEntriesDenote.transport_heap hlook hpend hrest)
end

mutual
theorem ParserValueDenotes.transport_heap_some {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {slot : Option ObjId}
    {v : LeanLLVM.JSON.Value}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hsome : slot ≠ none)
    (h : ParserValueDenotes S m st slot v) :
    ParserValueDenotes S m' st' slot v :=
  match h with
  | .null hp => False.elim (hsome rfl)
  | .nullObject o ho hcell =>
      ParserValueDenotes.nullObject o ho
        (cellIs_of_heap_obj_pres hlook hcell)
  | .string o ps cs hcell hcp =>
      ParserValueDenotes.string o ps cs
        (cellIs_of_heap_obj_pres hlook hcell) hcp
  | .number o lex py hcell hnum =>
      ParserValueDenotes.number o lex py
        (cellIs_of_heap_obj_pres hlook hcell) hnum
  | .bool o b ho hcell =>
      ParserValueDenotes.bool o b ho
        (cellIs_of_heap_obj_pres hlook hcell)
  | .array o ids vs hcell hvals =>
      ParserValueDenotes.array o ids vs
        (cellIs_of_heap_obj_pres hlook hcell)
        (ParserValuesDenote.transport_heap_some hlook hvals)
  | .object o entries ms hcell hent =>
      ParserValueDenotes.object o entries ms
        (cellIs_of_heap_obj_pres hlook hcell)
        (ParserObjectEntriesDenote.transport_heap_some hlook hent)

theorem ParserValuesDenote.transport_heap_some {S : Singletons}
    {m m' : Mem} {st st' : FusedDomState} {ids : List ObjId}
    {vs : List LeanLLVM.JSON.Value}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (h : ParserValuesDenote S m st ids vs) :
    ParserValuesDenote S m' st' ids vs :=
  match h with
  | .nil => ParserValuesDenote.nil
  | .cons hv hrest =>
      ParserValuesDenote.cons
        (ParserValueDenotes.transport_heap_some hlook
          (by intro h; cases h) hv)
        (ParserValuesDenote.transport_heap_some hlook hrest)

theorem ParserObjectEntriesDenote.transport_heap_some {S : Singletons}
    {m m' : Mem} {st st' : FusedDomState}
    {entries : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c ->
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (h : ParserObjectEntriesDenote S m st entries members) :
    ParserObjectEntriesDenote S m' st' entries members :=
  match h with
  | .nil => ParserObjectEntriesDenote.nil
  | .cons hk hv hrest =>
      ParserObjectEntriesDenote.cons
        (by
          rcases hk with ⟨kps, hcell, hcp⟩
          exact ⟨kps, cellIs_of_heap_obj_pres hlook hcell, hcp⟩)
        (ParserValueDenotes.transport_heap_some hlook
          (by intro h; cases h) hv)
        (ParserObjectEntriesDenote.transport_heap_some hlook hrest)
end

/-! ## Predicate-restricted heap transport -/

private theorem cellIs_of_heap_obj_pres_on {st st' : FusedDomState}
    {x : ObjId} {k : PyObject} (P : ObjId → Prop)
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c → P x →
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hp : P x) (h : CellIs st.base.refs.inv x k) :
    CellIs st'.base.refs.inv x k := by
  rcases h with ⟨c, hlc, hobjc⟩
  rcases hlook x c hlc hp with ⟨c', hlc', hobj'⟩
  exact ⟨c', hlc', by rw [hobj']; exact hobjc⟩

/- Heap-payload preservation restricted to a predicate on cell ids, together
with closure of that predicate under heap child edges.  The recursive
transport lemmas are written as match-style mutual recursion over the
denotation derivations so Lean computes their structural termination. -/
mutual
theorem ParserValueDenotes.transport_heap_on {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {slot : Option ObjId}
    {v : LeanLLVM.JSON.Value} (P : ObjId → Prop)
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c → P x →
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hclos : ∀ (x : ObjId) (c : HeapObject) (y : ObjId),
      st.base.refs.inv.heap.lookup x = some c → P x →
      y ∈ c.obj.children → P y)
    (hpend : st'.base.pending = st.base.pending)
    (hroot : ∀ o : ObjId, slot = some o → P o)
    (h : ParserValueDenotes S m st slot v) :
    ParserValueDenotes S m' st' slot v :=
  match h with
  | .null hp =>
      ParserValueDenotes.null (S := S) (m := m') (st := st')
        ⟨hp.1, by rw [hpend]; exact hp.2⟩
  | .nullObject o ho hcell =>
      ParserValueDenotes.nullObject o ho
        (cellIs_of_heap_obj_pres_on P hlook (hroot o rfl) hcell)
  | .string o ps cs hcell hcp =>
      ParserValueDenotes.string o ps cs
        (cellIs_of_heap_obj_pres_on P hlook (hroot o rfl) hcell) hcp
  | .number o lex py hcell hnum =>
      ParserValueDenotes.number o lex py
        (cellIs_of_heap_obj_pres_on P hlook (hroot o rfl) hcell) hnum
  | .bool o b ho hcell =>
      ParserValueDenotes.bool o b ho
        (cellIs_of_heap_obj_pres_on P hlook (hroot o rfl) hcell)
  | .array o ids vs hcell hvals =>
      ParserValueDenotes.array o ids vs
        (cellIs_of_heap_obj_pres_on P hlook (hroot o rfl) hcell)
        (ParserValuesDenote.transport_heap_on P hlook hclos hpend
          (by
            intro id hid
            rcases hcell with ⟨c, hlookc, hobjc⟩
            apply hclos o c id hlookc (hroot o rfl)
            rw [hobjc]
            simpa [PyObject.children] using hid)
          hvals)
  | .object o entries ms hcell hent =>
      ParserValueDenotes.object o entries ms
        (cellIs_of_heap_obj_pres_on P hlook (hroot o rfl) hcell)
        (ParserObjectEntriesDenote.transport_heap_on P hlook hclos hpend
          (by
            intro p hp
            rcases hcell with ⟨c, hlookc, hobjc⟩
            constructor
            · apply hclos o c p.1 hlookc (hroot o rfl)
              rw [hobjc]
              exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
            · apply hclos o c p.2 hlookc (hroot o rfl)
              rw [hobjc]
              exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
          hent)

theorem ParserValuesDenote.transport_heap_on {S : Singletons} {m m' : Mem}
    {st st' : FusedDomState} {ids : List ObjId}
    {vs : List LeanLLVM.JSON.Value} (P : ObjId → Prop)
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c → P x →
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hclos : ∀ (x : ObjId) (c : HeapObject) (y : ObjId),
      st.base.refs.inv.heap.lookup x = some c → P x →
      y ∈ c.obj.children → P y)
    (hpend : st'.base.pending = st.base.pending)
    (hprot : ∀ id ∈ ids, P id)
    (h : ParserValuesDenote S m st ids vs) :
    ParserValuesDenote S m' st' ids vs :=
  match h with
  | .nil => ParserValuesDenote.nil
  | .cons (id := id) hv hrest =>
      ParserValuesDenote.cons
        (ParserValueDenotes.transport_heap_on P hlook hclos hpend
          (fun o ho => by
            injection ho with hio
            subst hio
            exact hprot id (by simp))
          hv)
        (ParserValuesDenote.transport_heap_on P hlook hclos hpend
          (fun id' hid' => hprot id' (by simp [hid']))
          hrest)

theorem ParserObjectEntriesDenote.transport_heap_on {S : Singletons}
    {m m' : Mem} {st st' : FusedDomState}
    {entries : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)} (P : ObjId → Prop)
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      st.base.refs.inv.heap.lookup x = some c → P x →
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hclos : ∀ (x : ObjId) (c : HeapObject) (y : ObjId),
      st.base.refs.inv.heap.lookup x = some c → P x →
      y ∈ c.obj.children → P y)
    (hpend : st'.base.pending = st.base.pending)
    (hprot : ∀ p ∈ entries, P p.1 ∧ P p.2)
    (h : ParserObjectEntriesDenote S m st entries members) :
    ParserObjectEntriesDenote S m' st' entries members :=
  match h with
  | .nil => ParserObjectEntriesDenote.nil
  | .cons (k := k) (v := v) hk hv hrest =>
      ParserObjectEntriesDenote.cons
        (by
          rcases hk with ⟨kps, hcell, hcp⟩
          exact ⟨kps, cellIs_of_heap_obj_pres_on P hlook
            (hprot (k, v) (by simp)).1 hcell, hcp⟩)
        (ParserValueDenotes.transport_heap_on P hlook hclos hpend
          (fun o ho => by
            injection ho with hio
            subst hio
            exact (hprot (k, v) (by simp)).2)
          hv)
        (ParserObjectEntriesDenote.transport_heap_on P hlook hclos hpend
          (fun p hp => hprot p (by simp [hp]))
          hrest)
end

/-! ## Basic laws -/

theorem ParserRootSlot.root {st : FusedDomState} {slot : Option ObjId}
    (h : st.base.frames = []) :
    ParserRootSlot st slot ↔ st.base.refs.root = slot := by
  simp [ParserRootSlot, h]

theorem ParserRootSlot.stack {st : FusedDomState} {slot : Option ObjId}
    (h : st.base.frames ≠ []) :
    ParserRootSlot st slot ↔ st.base.refs.stack.getLast? = some slot := by
  cases hf : st.base.frames with
  | nil =>
      exfalso
      exact h hf
  | cons f fs => simp [ParserRootSlot, hf]

theorem ParserNullPlaceholder.slot_eq_none {st : FusedDomState}
    {slot : Option ObjId} (h : ParserNullPlaceholder st slot) :
    slot = none := by
  exact h.1

theorem ParserNullPlaceholder.pending_ne_none {st : FusedDomState}
    {slot : Option ObjId} (h : ParserNullPlaceholder st slot) :
    st.base.pending ≠ none := by
  exact h.2

theorem ParserValueDenotes.null_iff (S : Singletons) (m : Mem)
    (st : FusedDomState) :
    ParserValueDenotes S m st none .null ↔ ParserNullPlaceholder st none := by
  constructor
  · intro h
    cases h with
    | null hp => exact hp
  · intro hp
    exact ParserValueDenotes.null hp

theorem ParserValueDenotes.string_cell {S : Singletons} {m : Mem}
    {st : FusedDomState} {slot : Option ObjId} {cs : List Nat}
    (h : ParserValueDenotes S m st slot (.string cs)) :
    ∃ o ps, slot = some o ∧ CellIs st.base.refs.inv o (.str ps) ∧
      ps.codePoints = cs := by
  cases h with
  | string o ps cs hcell hcp =>
      exact ⟨o, ps, rfl, hcell, hcp⟩

theorem ParserValueDenotes.number_cell {S : Singletons} {m : Mem}
    {st : FusedDomState} {slot : Option ObjId} {lex : Bytes}
    (h : ParserValueDenotes S m st slot (.number lex)) :
    ∃ o py, slot = some o ∧ CellIs st.base.refs.inv o py ∧
      ParserNumberObjectDenotes (.number lex) py := by
  cases h with
  | number o lex' py hcell hnum =>
      exact ⟨o, py, rfl, hcell, hnum⟩

theorem ParserValueDenotes.bool_cell {S : Singletons} {m : Mem}
    {st : FusedDomState} {slot : Option ObjId} {b : Bool}
    (h : ParserValueDenotes S m st slot (.bool b)) :
    ∃ o, slot = some o ∧ o = (if b then S.true else S.false) ∧
      CellIs st.base.refs.inv o (.bool b) := by
  cases h with
  | bool o b' hEq hcell =>
      exact ⟨o, rfl, hEq, hcell⟩

theorem ParserValueDenotes.nullObject_cell {S : Singletons} {m : Mem}
    {st : FusedDomState} {o : ObjId}
    (h : ParserValueDenotes S m st (some o) .null) :
    o = S.none ∧ CellIs st.base.refs.inv o .none := by
  cases h with
  | nullObject o' ho hcell =>
      exact ⟨ho, hcell⟩

/-! ## Concrete non-vacuity witnesses -/

/-- A concrete receiver state whose root slot holds the sample string cell
`sampleSingletons`, id `4`, code point `[0x61]`. -/
def witnessValueState : FusedDomState :=
  { base :=
      { refs := { inv := sampleInvocation, cache := [], stack := [],
                  root := some 4 }
        stackCap := 0
        onHeap := false
        frames := []
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := false }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

/-- A concrete receiver state with a pending failure and no root object: the
null placeholder slot. -/
def witnessNullState : FusedDomState :=
  { witnessValueState with
      base :=
        { witnessValueState.base with
            refs := { witnessValueState.base.refs with root := none },
            pending := some Fail.pyError } }

/-- A concrete receiver state whose root slot holds the `.none` singleton cell
`sampleSingletons.none`, id `0`. -/
def witnessNullObjectState : FusedDomState :=
  { witnessValueState with
      base :=
        { witnessValueState.base with
            refs := { witnessValueState.base.refs with
              root := some sampleSingletons.none } } }

theorem witness_ParserValueDenotes_string :
    ParserValueDenotes sampleSingletons Mem.empty witnessValueState (some 4)
      (.string [0x61]) := by
  refine ParserValueDenotes.string (o := 4) (ps := ⟨.ascii, [0x61]⟩)
    (cs := [0x61]) ?_ rfl
  unfold CellIs
  refine ⟨{ obj := .str { kind := .ascii, codePoints := [0x61] },
            refcnt := 1, immortal := false }, ?_, rfl⟩
  simp [witnessValueState, sampleInvocation, sampleHeap, Heap.lookup]

theorem witness_ParserValueDenotes_null :
    ParserRootSlot witnessNullState none ∧
    ParserValueDenotes sampleSingletons Mem.empty witnessNullState none .null := by
  constructor
  · simp [ParserRootSlot, witnessNullState, witnessValueState]
  · refine ParserValueDenotes.null ?_
    unfold ParserNullPlaceholder
    exact ⟨rfl, by simp [witnessNullState, witnessValueState]⟩

theorem witness_ParserValueDenotes_nullObject :
    ParserValueDenotes sampleSingletons Mem.empty witnessNullObjectState
      (some sampleSingletons.none) .null := by
  refine ParserValueDenotes.nullObject (o := sampleSingletons.none) ?_ ?_
  · rfl
  · unfold CellIs
    refine ⟨{ obj := .none, refcnt := 1, immortal := true }, ?_, rfl⟩
    simp [witnessNullObjectState, witnessValueState, sampleSingletons,
      sampleInvocation, sampleHeap, Heap.lookup]

/-! ## Dictionary construction denotation and duplicate-key normalization -/

theorem ParserObjectEntriesDenote.append {S : Singletons} {m : Mem}
    {st : FusedDomState} {entries₁ entries₂ : List (ObjId × ObjId)}
    {members₁ members₂ : List (List Nat × LeanLLVM.JSON.Value)}
    (h₁ : ParserObjectEntriesDenote S m st entries₁ members₁)
    (h₂ : ParserObjectEntriesDenote S m st entries₂ members₂) :
    ParserObjectEntriesDenote S m st (entries₁ ++ entries₂)
      (members₁ ++ members₂) := by
  revert members₁
  induction entries₁ with
  | nil =>
      intro members₁ h₁
      cases h₁ with
      | nil => simpa using h₂
  | cons p rest ih =>
      intro members₁ h₁
      cases h₁ with
      | cons hk hv hrest =>
          exact ParserObjectEntriesDenote.cons hk hv (ih hrest)

theorem ParserObjectEntriesDenote.snocPair {S : Singletons} {m : Mem}
    {st : FusedDomState} {entries : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    {k v : ObjId} {cs : List Nat} {val : LeanLLVM.JSON.Value}
    (h : ParserObjectEntriesDenote S m st entries members)
    (hk : ∃ ps : PyStr, CellIs st.base.refs.inv k (.str ps) ∧
      ps.codePoints = cs)
    (hv : ParserValueDenotes S m st (some v) val) :
    ParserObjectEntriesDenote S m st (entries ++ [(k, v)])
      (members ++ [(cs, val)]) := by
  simpa using ParserObjectEntriesDenote.append h
    (ParserObjectEntriesDenote.cons hk hv ParserObjectEntriesDenote.nil)

/-- Row facts extracted from an object-entry denotation: key code points from
the heap map, the value denotation, and the key string cell. -/
def ParserObjectKeyRows (S : Singletons) (m : Mem) (st : FusedDomState)
    (keyCP : ObjId → List Nat) :
    List (ObjId × ObjId) → List (List Nat × LeanLLVM.JSON.Value) → Prop
  | [], [] => True
  | (k, v) :: pairs, (cs, val) :: members =>
      keyCP k = cs ∧
      ParserValueDenotes S m st (some v) val ∧
      (∃ ps : PyStr, CellIs st.base.refs.inv k (.str ps) ∧
        ps.codePoints = cs) ∧
      ParserObjectKeyRows S m st keyCP pairs members
  | _, _ => False

theorem ParserObjectEntriesDenote.to_keyRows {S : Singletons} {m : Mem}
    {st : FusedDomState} {pairs : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    (h : ParserObjectEntriesDenote S m st pairs members) :
    ParserObjectKeyRows S m st
      (fun o => heapKeyCodePoints st.base.refs.inv.heap o) pairs members := by
  induction pairs generalizing members with
  | nil =>
      cases members with
      | nil => exact trivial
      | cons _ _ => cases h
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      cases members with
      | nil => cases h
      | cons mm ms =>
          obtain ⟨cs, val⟩ := mm
          cases h with
          | cons hk hv htail =>
              rcases hk with ⟨ps, hcell, hcp⟩
              have hkeyCP : heapKeyCodePoints st.base.refs.inv.heap k = cs := by
                rcases hcell with ⟨c, hlook, hobj⟩
                unfold heapKeyCodePoints
                rw [hlook]
                simp [hobj, hcp]
              exact ⟨hkeyCP, hv, ⟨ps, hcell, hcp⟩, ih htail⟩

/-- Value facts aligned with `dictEntriesUpsert`'s first-key/last-value
normalization: key code points and value denotation at the input heap. -/
def ParserObjectEntriesAligned (S : Singletons) (m : Mem)
    (st : FusedDomState) (keyCP : ObjId → List Nat) :
    List (ObjId × ObjId) → List (List Nat × LeanLLVM.JSON.Value) → Prop
  | [], [] => True
  | (k, v) :: entries, (cs, val) :: members =>
      keyCP k = cs ∧
      ParserValueDenotes S m st (some v) val ∧
      ParserObjectEntriesAligned S m st keyCP entries members
  | _, _ => False

private theorem ParserObjectEntriesAligned.upsert_step
    {S : Singletons} {m : Mem} {st : FusedDomState}
    {keyCP : ObjId → List Nat}
    {entries : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    {k v : ObjId} {cs : List Nat} {val : LeanLLVM.JSON.Value}
    (h : ParserObjectEntriesAligned S m st keyCP entries members)
    (hk : keyCP k = cs)
    (hv : ParserValueDenotes S m st (some v) val) :
    ParserObjectEntriesAligned S m st keyCP
      (upsertDictEntry keyCP entries (k, v))
      (upsertObjectMember cs val members) := by
  induction entries generalizing members with
  | nil =>
      cases members with
      | nil => exact ⟨hk, hv, trivial⟩
      | cons _ _ => simp [ParserObjectEntriesAligned] at h
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      cases members with
      | nil => simp [ParserObjectEntriesAligned] at h
      | cons mm ms =>
          obtain ⟨cs', val'⟩ := mm
          simp only [ParserObjectEntriesAligned] at h
          rcases h with ⟨hkey', hval', htail⟩
          by_cases hEq : keyCP k' = keyCP k
          · have hcs : cs = cs' := by
              rw [← hk, ← hEq, hkey']
            rw [upsertDictEntry, if_pos hEq, upsertObjectMember, if_pos hcs]
            refine ⟨?_, hv, htail⟩
            rw [hkey', ← hcs]
          · have hcs : ¬ cs = cs' := by
              intro heq
              exact hEq (by rw [hkey', ← heq, hk])
            rw [upsertDictEntry, if_neg hEq, upsertObjectMember, if_neg hcs]
            exact ⟨hkey', hval', ih htail⟩

/-- Processing object key/value rows through `dictEntriesUpsert` yields an
aligned entry list whose members are the source-faithful dedup/upsert of the
raw model member list. -/
theorem ParserObjectKeyRows.to_upsertAligned {S : Singletons} {m : Mem}
    {st : FusedDomState} {keyCP : ObjId → List Nat} :
    ∀ (pairs : List (ObjId × ObjId))
      (members : List (List Nat × LeanLLVM.JSON.Value))
      (accEntries : List (ObjId × ObjId))
      (accMembers : List (List Nat × LeanLLVM.JSON.Value)),
      ParserObjectKeyRows S m st keyCP pairs members →
      ParserObjectEntriesAligned S m st keyCP accEntries accMembers →
      ∃ entries : List (ObjId × ObjId),
        entries = pairs.foldl (fun acc p => upsertDictEntry keyCP acc p)
          accEntries ∧
        ParserObjectEntriesAligned S m st keyCP entries
          (members.foldl
            (fun acc mm => upsertObjectMember mm.1 mm.2 acc) accMembers) := by
  intro pairs
  induction pairs with
  | nil =>
      intro members accEntries accMembers h ha
      cases members with
      | nil => exact ⟨accEntries, rfl, ha⟩
      | cons _ _ => simp [ParserObjectKeyRows] at h
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      intro members accEntries accMembers h ha
      cases members with
      | nil => simp [ParserObjectKeyRows] at h
      | cons mm ms =>
          obtain ⟨cs, val⟩ := mm
          simp only [ParserObjectKeyRows] at h
          rcases h with ⟨hk, hv, _, htail⟩
          simp only [List.foldl_cons]
          have ha' := ParserObjectEntriesAligned.upsert_step ha hk hv
          exact ih ms (upsertDictEntry keyCP accEntries (k, v))
            (upsertObjectMember cs val accMembers) htail ha'

theorem ParserObjectEntriesDenote.to_upsertAligned
    {S : Singletons} {m : Mem} {st : FusedDomState}
    {pairs : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    (h : ParserObjectEntriesDenote S m st pairs members) :
    ∃ entries : List (ObjId × ObjId),
      entries = dictEntriesUpsert
        (fun o => heapKeyCodePoints st.base.refs.inv.heap o) pairs ∧
      ParserObjectEntriesAligned S m st
        (fun o => heapKeyCodePoints st.base.refs.inv.heap o)
        entries (dedupObjectMembers members) := by
  have hrows := h.to_keyRows (S := S) (m := m) (st := st)
  obtain ⟨entries, hentries, haligned⟩ :=
    ParserObjectKeyRows.to_upsertAligned pairs members [] [] hrows
      (by simp [ParserObjectEntriesAligned])
  refine ⟨entries, ?_, ?_⟩
  · simpa [dictEntriesUpsert] using hentries
  · simpa [dedupObjectMembers] using haligned

/-- Transport aligned dictionary entries to a final state on which the dict
cell lives: surviving entry cells keep their payload and key cells denote the
recorded code points. -/
theorem ParserObjectEntriesAligned.to_denote
    {S : Singletons} {m m' : Mem} {st st' : FusedDomState}
    {keyCP : ObjId → List Nat}
    {entries : List (ObjId × ObjId)}
    {members : List (List Nat × LeanLLVM.JSON.Value)}
    (hpay : ∀ (x : ObjId) (c c' : HeapObject),
      st.base.refs.inv.heap.lookup x = some c →
      st'.base.refs.inv.heap.lookup x = some c' → c'.obj = c.obj)
    (hwf : st'.base.refs.inv.heap.WellFormed S)
    (hpend : st'.base.pending = st.base.pending)
    (hlive : ∀ k v, (k, v) ∈ entries →
      st'.base.refs.inv.heap.live k = true ∧
        st'.base.refs.inv.heap.live v = true)
    (hkeys : ∀ k v, (k, v) ∈ entries →
      ∃ ps : PyStr, CellIs st'.base.refs.inv k (.str ps) ∧
        keyCP k = ps.codePoints) :
    ParserObjectEntriesAligned S m st keyCP entries members →
      ParserObjectEntriesDenote S m' st' entries members := by
  intro h
  induction entries generalizing members with
  | nil =>
      cases members with
      | nil => exact ParserObjectEntriesDenote.nil
      | cons _ _ => simp [ParserObjectEntriesAligned] at h
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      cases members with
      | nil => simp [ParserObjectEntriesAligned] at h
      | cons mm ms =>
          obtain ⟨cs, val⟩ := mm
          simp only [ParserObjectEntriesAligned] at h
          rcases h with ⟨hk, hv, htail⟩
          obtain ⟨ps, hcell, hcp⟩ := hkeys k v (by simp)
          have hcpEq : ps.codePoints = cs := hcp.symm.trans hk
          have hlivev := (hlive k v (by simp)).2
          have hvPost : ParserValueDenotes S m' st' (some v) val := by
            refine ParserValueDenotes.transport_heap_on
              (P := fun x => ∃ c', st'.base.refs.inv.heap.lookup x = some c')
              (m := m) (m' := m') (st := st) (st' := st')
              (by
                intro x c hc hxP
                rcases hxP with ⟨c', hx'⟩
                exact ⟨c', hx', hpay x c c' hc hx'⟩)
              (by
                intro x c y hc hxP hy
                rcases hxP with ⟨c', hx'⟩
                have hobj := hpay x c c' hc hx'
                have hmem := Heap.mem_of_lookup hx'
                have hy' : y ∈ c'.obj.children := by
                  rw [hobj]; exact hy
                have hall := List.all_eq_true.mp
                  (hwf.children_live) (x, c') hmem
                have hylive := List.all_eq_true.mp hall y hy'
                unfold Heap.live at hylive
                cases hyl : st'.base.refs.inv.heap.lookup y with
                | none => rw [hyl] at hylive; cases hylive
                | some cy => exact ⟨cy, rfl⟩)
              hpend
              (by
                intro o ho
                injection ho with hvo
                subst o
                have hvlive := (hlive k v (by simp)).2
                unfold Heap.live at hvlive
                cases hvl : st'.base.refs.inv.heap.lookup v with
                | none => rw [hvl] at hvlive; cases hvlive
                | some cv => exact ⟨cv, rfl⟩)
              hv
          exact ParserObjectEntriesDenote.cons ⟨ps, hcell, hcpEq⟩ hvPost
            (ih (fun k' v' hm => hlive k' v' (by simp [hm]))
              (fun k' v' hm => hkeys k' v' (by simp [hm])) htail)

#print axioms ParserObjectEntriesDenote.to_upsertAligned
#print axioms ParserObjectEntriesAligned.to_denote

end Zjson.ParserProof.FusedRefinement
