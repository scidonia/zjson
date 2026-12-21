/-
Core source-model, ownership, and CPython-constructor composition framework for
the bounded direct builder (`python/src/zigolean_tiny_ext.zig`).

The tiny builder is a recursive descent over a bounded document cursor that
keeps local slot arrays (`items`, `codes`) and composes reference-counted
CPython constructors (`newListFromRefs`, `newDictFromRefs`, `newAsciiString`,
`newUnicodeKnown`, `newUnicodeFromCodes`, the scalar constructors, and
`release`).  The existing per-constructor source contracts are stated over
`Invocation`/`Invocation.MultiSafe` and the M1 `Mem`/`Ptr` model; this module
supplies the reusable composition layer those contracts lacked:

* a source-state model (`TinyCursor`, `TinyBuilderState`) tying the document
  cursor, the CPython invocation, M1 memory, and the fixed local slot/code
  arrays together;
* the joint builder invariant (`TinyInvariant`) that carries
  `Invocation.MultiSafe`, M1 well-formedness, document-cell preservation,
  document readability, cursor bounds, slot/code capacities, the slot-to-owned
  occurrence bound, and the absence of slot references in the active exception;
* frame-update lemmas (`memFrame`, `invFrame`, `cursorPos`, `itemsFrame`,
  `codesFrame`) that every source method uses to preserve the invariant;
* slot-array ownership operations, including `slotReleaseAll_contract`, the
  generic `errdefer` release theorem built on `releaseOneAll_multiSafe`;
* the relational `TinyOp` denotation vocabulary with ok-sequence,
  error-propagating sequence, conditional, guard, and list-iteration
  composition lemmas;
* the componentized constructor portfolio (`TinyLeafPortfolio`,
  `TinyContainerPortfolio`, `TinyStringPortfolio`, `TinyNumberPortfolio`):
  the leaf component has a concrete `TinyLeafOps` adapter whose contract is
  proved from the shipped `BuilderSourceContracts`/`ReleaseInline` theorems,
  while the container/string/number components are typed schemas; the complete
  tiny-builder semantics in `BuilderSourceWalls/TinyRunClosure.lean`
  instantiate them for every tiny method and close the
  `zigolean_tiny_materialize` row with an empty builder/input manifest and
  empty `builderInputWallZ0Features` census.

The module is the core-enrichment layer; `TinyLiteralPilot.lean` supplies the
first exact source-pinned slice and its M1/CPython witness using this layer,
and `BuilderSourceWalls/TinyRunClosure.lean` composes the full builder
semantics that close the `zigolean_tiny_materialize` row.
-/
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.ReleaseInline
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.ModelFused

/-! ## Bounds and source errors -/

/-- `dom.tiny_document_bytes` (`python/src/zigolean_dom.zig:23`). -/
def tinyBoundBytes : Nat := 64

/-- `tiny_items = tiny_bound / 2 + 2` (`python/src/zigolean_tiny_ext.zig:37`). -/
def tinyItemCapacity : Nat := tinyBoundBytes / 2 + 2

/-- The escaped-string code buffer has `[tiny_bound]u32` slots. -/
def tinyCodeCapacity : Nat := tinyBoundBytes

theorem tinyBoundBytes_eq : tinyBoundBytes = 64 := by decide

theorem tinyItemCapacity_eq : tinyItemCapacity = 34 := by decide

/-- `TinyError = Fail || error{Fallback}` (`zigolean_tiny_ext.zig:39`). -/
inductive TinySourceError where
  | fallback
  | fail (f : Fail)
deriving DecidableEq, Repr

/-- The source result vocabulary: one value or a source error. -/
abbrev TinyResult (α : Type) := Except TinySourceError α

/-- The source `Fail` outcome lifted into `TinyResult`. -/
def TinyResult.ofFail {α : Type} (r : Except Fail α) : TinyResult α :=
  match r with
  | .ok v => .ok v
  | .error f => .error (.fail f)

theorem TinyResult.ofFail_ok {α : Type} {v : α} :
    TinyResult.ofFail (.ok v) = .ok v := rfl

theorem TinyResult.ofFail_error {α : Type} {f : Fail} :
    TinyResult.ofFail (α := α) (.error f) = .error (.fail f) := rfl

/-! ## The document cursor -/

/-- The pure cursor model of `Tiny`: the document byte view, its bound `n`,
and the current index `i`. -/
structure TinyCursor where
  bytes : Nat → UInt8
  n : Nat
  i : Nat

namespace TinyCursor

/-- The cursor is at the end of the document. -/
def AtEnd (c : TinyCursor) : Prop := c.n ≤ c.i

/-- The cursor has a byte at `k`. -/
def HasByte (c : TinyCursor) (k : Nat) : Prop := k < c.n

/-- Position the cursor at `k`. -/
def withPos (c : TinyCursor) (k : Nat) : TinyCursor := { c with i := k }

/-- Advance by `k` bytes without clamping. -/
def advance (c : TinyCursor) (k : Nat) : TinyCursor := { c with i := c.i + k }

/-- The byte at the cursor, when present. -/
def current? (c : TinyCursor) : Option UInt8 :=
  if c.i < c.n then some (c.bytes c.i) else none

end TinyCursor

/-- The document view of `Tiny` over an M1 pointer and memory. -/
def tinyCursorOfMem (m : Mem) (doc : Ptr) (n : Nat) : TinyCursor :=
  { bytes := fun k => utf8MemByte doc m k, n := n, i := 0 }

theorem tinyCursorOfMem_bytes (m : Mem) (doc : Ptr) (n k : Nat) :
    (tinyCursorOfMem m doc n).bytes k = utf8MemByte doc m k := rfl

/-! ## The builder state and invariant -/

/-- The combined source state: document cursor, CPython invocation, M1 memory,
the active local `items` slot array and `codes` code-point buffer. -/
structure TinyBuilderState where
  doc : Ptr
  cur : TinyCursor
  inv : Invocation
  mem : Mem
  items : List (Option ObjId)
  codes : List Nat

/-- The non-empty slot object ids of the local `items` array. -/
def slotIds (slots : List (Option ObjId)) : List ObjId :=
  slots.filterMap id

theorem slotIds_append (a b : List (Option ObjId)) :
    slotIds (a ++ b) = slotIds a ++ slotIds b := by
  simp [slotIds, List.filterMap_append]

theorem slotIds_cons_some (k : ObjId) (slots : List (Option ObjId)) :
    slotIds (some k :: slots) = k :: slotIds slots := rfl

theorem slotIds_cons_none (slots : List (Option ObjId)) :
    slotIds (none :: slots) = slotIds slots := rfl

theorem slotIds_singleton (k : ObjId) : slotIds [some k] = [k] := rfl

private theorem occurs_nil_local (o : ObjId) : ([] : List ObjId).occurs o = 0 := rfl

theorem occurs_append_local (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

theorem occurs_singleton_local (k o : ObjId) :
    ([k] : List ObjId).occurs o = if k = o then 1 else 0 := by
  rw [List.occurs_cons, occurs_nil_local]
  simp

/-- The joint builder invariant relative to the entry memory `m0`: CPython
multiplicity safety, M1 well-formedness, document-cell preservation, readable
and agreeing document bytes, cursor bounds, fixed-array capacities, the owned
occurrence bound for the active slots, and slot freedom from active exception
references. -/
structure TinyInvariant (S : Singletons) (m0 : Mem)
    (st : TinyBuilderState) : Prop where
  multiSafe : Invocation.MultiSafe S st.inv
  memWF : st.mem.WF
  docCells : st.mem.cells st.doc.prov.id = m0.cells st.doc.prov.id
  docReadable : ∀ k, k < st.cur.n → st.doc.Readable st.mem k
  bytesAgree : ∀ k, k < st.cur.n →
    st.cur.bytes k = utf8MemByte st.doc st.mem k
  posLe : st.cur.i ≤ st.cur.n
  itemsCap : st.items.length ≤ tinyItemCapacity
  codesCap : st.codes.length ≤ tinyCodeCapacity
  slotBound : ∀ x, (slotIds st.items).occurs x ≤ st.inv.owned.occurs x
  slotErr : ∀ o ∈ slotIds st.items, o ∉ st.inv.errRefs

namespace TinyInvariant

theorem docReadable_of_cells {S m0 st} (h : TinyInvariant S m0 st)
    {c : Cell} (hc : st.mem.cells st.doc.prov.id = some c) :
    ∀ k, k < st.cur.n → st.doc.Readable st.mem k := by
  intro k hk
  obtain ⟨c', hc', hgen, hb, hinit⟩ := h.docReadable k hk
  rw [hc] at hc'
  have hce : c' = c := (Option.some.inj hc').symm
  subst c'
  exact ⟨c, hc, hgen, hb, hinit⟩

/-- Updating the invocation when the new invocation is multiplicity-safe,
keeps the slot ownership bound and keeps slots outside the active error. -/
theorem invFrame {S m0 st} (h : TinyInvariant S m0 st) {inv' : Invocation}
    (hmulti : Invocation.MultiSafe S inv')
    (hbound : ∀ x, (slotIds st.items).occurs x ≤ inv'.owned.occurs x)
    (herr : ∀ o ∈ slotIds st.items, o ∉ inv'.errRefs) :
    TinyInvariant S m0 { st with inv := inv' } := by
  refine ⟨hmulti, h.memWF, h.docCells, h.docReadable, h.bytesAgree,
    h.posLe, h.itemsCap, h.codesCap, hbound, herr⟩

/-- Updating M1 memory by a frame that preserves well-formedness and the
document cell keeps the invariant and the document view. -/
theorem memFrame {S m0 st} (h : TinyInvariant S m0 st) {mem' : Mem}
    (hwf : mem'.WF)
    (hdoc : mem'.cells st.doc.prov.id = st.mem.cells st.doc.prov.id) :
    TinyInvariant S m0 { st with mem := mem' } := by
  refine ⟨h.multiSafe, hwf, ?_, ?_, ?_, h.posLe, h.itemsCap, h.codesCap,
    h.slotBound, h.slotErr⟩
  · rw [hdoc]; exact h.docCells
  · intro k hk
    have hread := h.docReadable k hk
    obtain ⟨c, hc, hgen, hb, hinit⟩ := hread
    rw [← hdoc] at hc
    exact ⟨c, hc, hgen, hb, hinit⟩
  · intro k hk
    rw [h.bytesAgree k hk]
    unfold utf8MemByte
    rw [hdoc]

/-- Updating the invocation and M1 memory together (used by constructor calls
that allocate both a CPython cell and its M1 image). -/
theorem invMemFrame {S m0 st} (h : TinyInvariant S m0 st)
    {inv' : Invocation} {mem' : Mem}
    (hmulti : Invocation.MultiSafe S inv')
    (hwf : mem'.WF)
    (hdoc : mem'.cells st.doc.prov.id = st.mem.cells st.doc.prov.id)
    (hbound : ∀ x, (slotIds st.items).occurs x ≤ inv'.owned.occurs x)
    (herr : ∀ o ∈ slotIds st.items, o ∉ inv'.errRefs) :
    TinyInvariant S m0 { st with inv := inv', mem := mem' } := by
  have hm := h.memFrame hwf hdoc
  exact hm.invFrame hmulti hbound herr

/-- Moving the cursor without changing the document view. -/
theorem cursorPos {S m0 st} (h : TinyInvariant S m0 st) {i' : Nat}
    (hi : i' ≤ st.cur.n) :
    TinyInvariant S m0 { st with cur := { st.cur with i := i' } } := by
  refine ⟨h.multiSafe, h.memWF, h.docCells, h.docReadable, h.bytesAgree,
    hi, h.itemsCap, h.codesCap, h.slotBound, h.slotErr⟩

/-- Replacing the local item slots while preserving capacities and ledger
bounds. -/
theorem itemsFrame {S m0 st} (h : TinyInvariant S m0 st)
    {items' : List (Option ObjId)}
    (hcap : items'.length ≤ tinyItemCapacity)
    (hbound : ∀ x, (slotIds items').occurs x ≤ st.inv.owned.occurs x)
    (herr : ∀ o ∈ slotIds items', o ∉ st.inv.errRefs) :
    TinyInvariant S m0 { st with items := items' } := by
  refine ⟨h.multiSafe, h.memWF, h.docCells, h.docReadable, h.bytesAgree,
    h.posLe, hcap, h.codesCap, hbound, herr⟩

/-- Replacing the local code buffer while preserving its capacity. -/
theorem codesFrame {S m0 st} (h : TinyInvariant S m0 st)
    {codes' : List Nat} (hcap : codes'.length ≤ tinyCodeCapacity) :
    TinyInvariant S m0 { st with codes := codes' } := by
  refine ⟨h.multiSafe, h.memWF, h.docCells, h.docReadable, h.bytesAgree,
    h.posLe, h.itemsCap, hcap, h.slotBound, h.slotErr⟩

end TinyInvariant

/-! ## Slot ownership vocabulary -/

/-- Append an owned object to the local slot array. -/
def slotPush (slots : List (Option ObjId)) (k : ObjId) :
    List (Option ObjId) :=
  slots ++ [some k]

theorem slotPush_length (slots : List (Option ObjId)) (k : ObjId) :
    (slotPush slots k).length = slots.length + 1 := by
  simp [slotPush]

theorem slotPush_ids (slots : List (Option ObjId)) (k : ObjId) :
    slotIds (slotPush slots k) = slotIds slots ++ [k] := by
  simp [slotPush, slotIds_append, slotIds]

/-- The slot bound composes with acquiring one owned occurrence for the pushed
object. -/
theorem slotPush_bound {slots : List (Option ObjId)} {inv inv' : Invocation}
    {k : ObjId}
    (hbound : ∀ x, (slotIds slots).occurs x ≤ inv.owned.occurs x)
    (hocc : ∀ x, inv'.owned.occurs x =
      inv.owned.occurs x + (if x = k then 1 else 0)) :
    ∀ x, (slotIds (slotPush slots k)).occurs x ≤ inv'.owned.occurs x := by
  intro x
  rw [slotPush_ids, occurs_append_local, occurs_singleton_local, hocc x]
  have hb := hbound x
  by_cases hkx : k = x
  · rw [if_pos hkx, if_pos hkx.symm]
    omega
  · rw [if_neg hkx]
    have hxk : ¬ x = k := fun h => hkx h.symm
    rw [if_neg hxk]
    omega

/-! ## Generic slot release (`errdefer` / trailing-junk unwind) -/

/-- The builder's generic slot release (`errdefer` / trailing-junk unwind)
composes `releaseOneAll_multiSafe` over the active slots, deriving the exact
owned-occurrence subtraction, the unchanged error slot, and the invariant
with the slot frame cleared. -/
theorem slotReleaseAll_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    let ids := slotIds st.items
    let inv' := releaseOneAll st.inv ids
    Invocation.MultiSafe S inv' ∧
      (∀ o, inv'.owned.occurs o = st.inv.owned.occurs o - ids.occurs o) ∧
      inv'.err = st.inv.err ∧
      TinyInvariant S m0 { st with inv := inv', items := [] } := by
  let ids := slotIds st.items
  let inv' := releaseOneAll st.inv ids
  have hrel : Invocation.MultiSafe S inv' ∧
      (∀ o, inv'.owned.occurs o = st.inv.owned.occurs o - ids.occurs o) ∧
      inv'.err = st.inv.err :=
    releaseOneAll_multiSafe (S := S) (s := st.inv) (ids := ids)
      hinv.multiSafe hinv.slotBound hinv.slotErr
  refine ⟨hrel.1, hrel.2.1, hrel.2.2, ?_⟩
  refine ⟨hrel.1, hinv.memWF, ?_, hinv.docReadable, hinv.bytesAgree,
    hinv.posLe, ?_, hinv.codesCap, ?_, ?_⟩
  · exact hinv.docCells
  · show ([] : List (Option ObjId)).length ≤ tinyItemCapacity
    simp [tinyItemCapacity]
  · intro x
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    rw [hz]
    exact Nat.zero_le _
  · intro o ho
    simp [slotIds] at ho

/-- The source `release` step on a single object, tied to the pinned inline
contract.  The caller supplies the ownership, error-freedom, heap cell and
refcount-word facts. -/
theorem tiny_release_contract {S : Singletons} {st : TinyBuilderState}
    (hmulti : Invocation.MultiSafe S st.inv) {o : ObjId} {c : HeapObject}
    {w : RefcountWord} (hown : o ∈ st.inv.owned)
    (herr : o ∉ st.inv.errRefs) (hl : st.inv.heap.lookup o = some c)
    (hword : ReleaseWordMatches w c) :
    Invocation.MultiSafe S (st.inv.releaseOne o) ∧
      (st.inv.releaseOne o).owned.occurs o = st.inv.owned.occurs o - 1 ∧
      (c.immortal = true → (st.inv.releaseOne o).heap.lookup o = some c) ∧
      (c.immortal = false ∧ 0 < c.refcnt →
        (c.refcnt = 1 → (st.inv.releaseOne o).heap.lookup o = none) ∧
        (1 < c.refcnt →
          (st.inv.releaseOne o).heap.lookup o =
            some { c with refcnt := c.refcnt - 1 })) :=
  release_inline_contract hmulti hown herr hl hword

/-- An immortal heap cell always supplies a matching release word. -/
theorem releaseWordMatches_of_immortal {c : HeapObject}
    (himm : c.immortal = true) :
    ReleaseWordMatches { low := refcountLaneMax, high := 0 } c := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact refcountLaneMax_lt_modulus
  · show 0 < refcountLaneModulus
    decide
  · intro _
    rfl
  · intro hfalse
    rw [himm] at hfalse
    cases hfalse
  · intro hfalse
    rw [himm] at hfalse
    cases hfalse

/-! ## Relational source denotations and composition -/

/-- A source function's denotation as a relation between builder states and
results. -/
def TinyOp (α : Type) :=
  TinyBuilderState → TinyResult α → TinyBuilderState → Prop

/-- A source function preserves the building invariant on every related
outcome. -/
def TinyOp.Preserves {α : Type} (Inv : TinyBuilderState → Prop) (p : TinyOp α) :
    Prop :=
  ∀ ⦃st res st'⦄, Inv st → p st res st' → Inv st'

/-- Sequential composition of source operations on the `ok` path. -/
def TinyOp.seq {α β : Type} (p : TinyOp α) (q : α → TinyOp β) : TinyOp β :=
  fun st res st' =>
    ∃ v st1, p st (.ok v) st1 ∧ q v st1 res st'

/-- Sequential composition that also propagates a source error from the first
operation unchanged. -/
def TinyOp.seqAll {α β : Type} (p : TinyOp α) (q : α → TinyOp β) : TinyOp β :=
  fun st res st' =>
    (∃ e : TinySourceError, p st (.error e) st' ∧ res = .error e) ∨
    (∃ v st1, p st (.ok v) st1 ∧ q v st1 res st')

theorem TinyOp.seqAll_preserves {α β : Type} {Inv : TinyBuilderState → Prop}
    {p : TinyOp α} {q : α → TinyOp β}
    (hp : TinyOp.Preserves Inv p)
    (hq : ∀ v, TinyOp.Preserves Inv (q v)) :
    TinyOp.Preserves Inv (TinyOp.seqAll p q) := by
  intro st res st' hinv h
  rcases h with ⟨e, hp1, _⟩ | ⟨v, st1, hp1, hq1⟩
  · exact hp hinv hp1
  · exact hq v (hp hinv hp1) hq1

/-- Finite list-iteration composition of source operations. -/
def TinyOp.forEach {α : Type} : List α → (α → TinyOp Unit) → TinyOp Unit
  | [], _ => fun st res st' => res = .ok () ∧ st' = st
  | a :: rest, body =>
      TinyOp.seqAll (body a) (fun _ => TinyOp.forEach rest body)

theorem TinyOp.forEach_preserves {α : Type} {Inv : TinyBuilderState → Prop}
    (items : List α) (body : α → TinyOp Unit)
    (hbody : ∀ a, TinyOp.Preserves Inv (body a)) :
    TinyOp.Preserves Inv (TinyOp.forEach items body) := by
  induction items with
  | nil =>
      intro st res st' hinv h
      rcases h with ⟨rfl, rfl⟩
      exact hinv
  | cons a rest ih =>
      exact TinyOp.seqAll_preserves (hbody a) (fun _ => ih)

/-- Sequential composition on the `ok` path preserves the invariant. -/
theorem TinyOp.seq_preserves {α β : Type} {Inv : TinyBuilderState → Prop}
    {p : TinyOp α} {q : α → TinyOp β}
    (hp : TinyOp.Preserves Inv p)
    (hq : ∀ v, TinyOp.Preserves Inv (q v)) :
    TinyOp.Preserves Inv (TinyOp.seq p q) := by
  intro st res st' hinv h
  rcases h with ⟨v, st1, hp1, hq1⟩
  exact hq v (hp hinv hp1) hq1

/-- Branching on a boolean condition computed from the source state. -/
def TinyOp.cond {α : Type} (c : TinyBuilderState → Bool)
    (t e : TinyOp α) : TinyOp α :=
  fun st res st' => if c st then t st res st' else e st res st'

theorem TinyOp.cond_preserves {α : Type} {Inv : TinyBuilderState → Prop}
    {c : TinyBuilderState → Bool} {t e : TinyOp α}
    (ht : TinyOp.Preserves Inv t) (he : TinyOp.Preserves Inv e) :
    TinyOp.Preserves Inv (TinyOp.cond c t e) := by
  intro st res st' hinv h
  unfold TinyOp.cond at h
  by_cases hc : c st = true
  · rw [if_pos hc] at h
    exact ht hinv h
  · rw [if_neg hc] at h
    exact he hinv h

/-- A result-only operation (leaving the state unchanged) packaged as a
`TinyOp`. -/
def TinyOp.pure {α : Type} (res : TinyResult α) : TinyOp α :=
  fun st res' st' => res' = res ∧ st' = st

theorem TinyOp.pure_preserves {α : Type} {Inv : TinyBuilderState → Prop}
    (res : TinyResult α) : TinyOp.Preserves Inv (TinyOp.pure res) := by
  intro st res' st' hinv h
  rcases h with ⟨rfl, rfl⟩
  exact hinv

/-- A state-preserving frame operation: source predicate over one state. -/
def TinyOp.guard (P : TinyBuilderState → Prop) : TinyOp Unit :=
  fun st res st' => res = .ok () ∧ st' = st ∧ P st

theorem TinyOp.guard_preserves {Inv : TinyBuilderState → Prop}
    (P : TinyBuilderState → Prop) : TinyOp.Preserves Inv (TinyOp.guard P) := by
  intro st res st' hinv h
  rcases h with ⟨-, rfl, -⟩
  exact hinv

/-! ## Leaf constructor operations and shipped spec -/

/-- The deterministic leaf operations used by the literal/scalar dispatch of
`Tiny`: singleton construction, cached retention, release, and error clear. -/
structure TinyLeafOps (S : Singletons) where
  newNone : TinyBuilderState → Except Fail ObjId × TinyBuilderState
  newTrue : TinyBuilderState → Except Fail ObjId × TinyBuilderState
  newFalse : TinyBuilderState → Except Fail ObjId × TinyBuilderState
  retainCached : ObjId → TinyBuilderState → Except Fail Unit × TinyBuilderState
  release : ObjId → TinyBuilderState → TinyBuilderState
  clearError : TinyBuilderState → TinyBuilderState

/-- The source-level equations of the shipped leaf operations. -/
structure TinyLeafOps.Spec (S : Singletons) (ops : TinyLeafOps S) : Prop where
  newNone_eq : ∀ st, ops.newNone st =
    (.ok S.none, { st with inv := st.inv.retainCachedModel S.none })
  newTrue_eq : ∀ st, ops.newTrue st =
    (.ok S.true, { st with inv := st.inv.retainCachedModel S.true })
  newFalse_eq : ∀ st, ops.newFalse st =
    (.ok S.false, { st with inv := st.inv.retainCachedModel S.false })
  retainCached_eq : ∀ o st, ops.retainCached o st =
    (.ok (), { st with inv := st.inv.retainCachedModel o })
  release_eq : ∀ o st, ops.release o st =
    { st with inv := st.inv.releaseOne o }
  clearError_eq : ∀ st, ops.clearError st =
    { st with inv := st.inv.clearErr }

def shippedTinyLeafOps (S : Singletons) : TinyLeafOps S :=
  { newNone := fun st => (.ok S.none, { st with inv := st.inv.retainCachedModel S.none })
    newTrue := fun st => (.ok S.true, { st with inv := st.inv.retainCachedModel S.true })
    newFalse := fun st => (.ok S.false, { st with inv := st.inv.retainCachedModel S.false })
    retainCached := fun o st => (.ok (), { st with inv := st.inv.retainCachedModel o })
    release := fun o st => { st with inv := st.inv.releaseOne o }
    clearError := fun st => { st with inv := st.inv.clearErr } }

theorem shippedTinyLeafOps_spec (S : Singletons) :
    TinyLeafOps.Spec S (shippedTinyLeafOps S) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩

/-! ## Generic constructor-portfolio design -/

/-- Lift a deterministic leaf operation into the relational `TinyOp`
vocabulary. -/
def TinyOp.ofDet {α : Type}
    (f : TinyBuilderState → Except Fail α × TinyBuilderState) : TinyOp α :=
  fun st res st' =>
    let r := f st
    res = TinyResult.ofFail r.1 ∧ st' = r.2

/-- Leaf constructors (`dom.newNone`, `newTrue`, `newFalse`, `retainCached`,
`release`, `clearError`). -/
structure TinyLeafPortfolio (S : Singletons) where
  newNone : TinyOp ObjId
  newTrue : TinyOp ObjId
  newFalse : TinyOp ObjId
  retainCached : ObjId → TinyOp Unit
  release : ObjId → TinyOp Unit
  clearError : TinyOp Unit

/-- Container constructors (`dom.newListFromRefs`, `dom.newDictFromRefs`). -/
structure TinyContainerPortfolio (S : Singletons) where
  newList : List (Option ObjId) → TinyOp ObjId
  newDict : List (Option ObjId) → TinyOp ObjId

/-- String constructors (`dom.newAsciiString`, `dom.newUnicodeKnown`,
`dom.newUnicodeFromCodes`). -/
structure TinyStringPortfolio (S : Singletons) where
  newAsciiString : Nat → Ptr → TinyOp ObjId
  newUnicodeKnown : Nat → Nat → Nat → Ptr → TinyOp ObjId
  newUnicodeFromCodes : Ptr → Nat → Nat → TinyOp ObjId

/-- Numeric constructors (`dom.newSigned`, `dom.newUnsigned`, `dom.newFloat`). -/
structure TinyNumberPortfolio (S : Singletons) where
  newSigned : Int → TinyOp ObjId
  newUnsigned : Nat → TinyOp ObjId
  newFloat : Int → TinyOp ObjId

/-- The full constructor portfolio bundled from its four components. -/
structure TinyConstructorPortfolio (S : Singletons) where
  leaf : TinyLeafPortfolio S
  container : TinyContainerPortfolio S
  string : TinyStringPortfolio S
  number : TinyNumberPortfolio S

/-- Ownership shape of a constructor that returns one new owned object and
leaves every other ownership count unchanged. -/
def TinyOwnedResult (S : Singletons) (st st' : TinyBuilderState) (k : ObjId) :
    Prop :=
  Invocation.MultiSafe S st'.inv ∧
  st'.inv.owned.occurs k = st.inv.owned.occurs k + 1 ∧
  (∀ x, x ≠ k → st'.inv.owned.occurs x = st.inv.owned.occurs x)

/-- Ownership shape of a container constructor that consumes the given slot
ids and returns one new owned container object. -/
def TinyContainerResult (S : Singletons) (slots : List (Option ObjId))
    (st st' : TinyBuilderState) (k : ObjId) : Prop :=
  Invocation.MultiSafe S st'.inv ∧
  (∀ x, st'.inv.owned.occurs x =
    st.inv.owned.occurs x - (slotIds slots).occurs x +
      (if x = k then 1 else 0))

/-- Composing a container constructor that consumes the active slot array with
a memory/code/cursor frame yields a builder invariant with the slot frame
emptied. -/
theorem TinyInvariant.containerConsume {S : Singletons} {m0 : Mem}
    {st st' : TinyBuilderState} {k : ObjId}
    (hinv : TinyInvariant S m0 st)
    (hres : TinyContainerResult S st.items st st' k)
    (hmem : st'.mem = st.mem) (hdoc : st'.doc = st.doc)
    (hcur : st'.cur = st.cur) (hcodes : st'.codes = st.codes) :
    TinyInvariant S m0 { st' with items := [] } := by
  rcases hres with ⟨hmulti, _hocc⟩
  refine ⟨hmulti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem]
    exact hinv.memWF
  · show st'.mem.cells st'.doc.prov.id = m0.cells st'.doc.prov.id
    rw [hmem, hdoc]
    exact hinv.docCells
  · intro j hj
    have hj' : j < st.cur.n := by
      rw [hcur] at hj
      exact hj
    have hread := hinv.docReadable j hj'
    have hstate : st'.doc.Readable st'.mem j := by
      rw [hdoc, hmem]
      exact hread
    exact hstate
  · intro j hj
    have hj' : j < st.cur.n := by
      rw [hcur] at hj
      exact hj
    have hagree := hinv.bytesAgree j hj'
    rw [hcur, hdoc, hmem]
    exact hagree
  · show st'.cur.i ≤ st'.cur.n
    rw [hcur]
    exact hinv.posLe
  · show ([] : List (Option ObjId)).length ≤ tinyItemCapacity
    simp [tinyItemCapacity]
  · rw [hcodes]
    exact hinv.codesCap
  · intro x
    change ([] : List ObjId).occurs x ≤ _
    have hz : ([] : List ObjId).occurs x = 0 := rfl
    rw [hz]
    exact Nat.zero_le _
  · intro o ho
    simp [slotIds] at ho

/-- The leaf-constructor contract shapes supplied to the tiny builder.  The
concrete `TinyLeafOps` adapter below discharges them from the shipped
`BuilderSourceContracts`, `RefcountLane` and `ReleaseInline` theorems. -/
structure TinyLeafContracts (S : Singletons) (p : TinyLeafPortfolio S) : Prop where
  newNone_spec : ∀ st k st',
    p.newNone st (.ok k) st' →
      k = S.none ∧ st' = { st with inv := st.inv.retainCachedModel S.none } ∧
        (Invocation.MultiSafe S st.inv → Invocation.MultiSafe S st'.inv)
  newTrue_spec : ∀ st k st',
    p.newTrue st (.ok k) st' →
      k = S.true ∧ st' = { st with inv := st.inv.retainCachedModel S.true } ∧
        (Invocation.MultiSafe S st.inv → Invocation.MultiSafe S st'.inv)
  newFalse_spec : ∀ st k st',
    p.newFalse st (.ok k) st' →
      k = S.false ∧ st' = { st with inv := st.inv.retainCachedModel S.false } ∧
        (Invocation.MultiSafe S st.inv → Invocation.MultiSafe S st'.inv)
  retainCached_spec : ∀ st o st',
    p.retainCached o st (.ok ()) st' →
      st' = { st with inv := st.inv.retainCachedModel o } ∧
        (Invocation.MultiSafe S st.inv → st.inv.heap.live o = true →
          Invocation.MultiSafe S st'.inv)
  release_spec : ∀ st o st',
    p.release o st (.ok ()) st' →
      st' = { st with inv := st.inv.releaseOne o } ∧
        (∀ (c : HeapObject) (w : RefcountWord),
          Invocation.MultiSafe S st.inv → o ∈ st.inv.owned →
          o ∉ st.inv.errRefs → st.inv.heap.lookup o = some c →
          ReleaseWordMatches w c → Invocation.MultiSafe S st'.inv)
  clearError_spec : ∀ st st',
    p.clearError st (.ok ()) st' →
      st' = { st with inv := st.inv.clearErr } ∧
        (Invocation.MultiSafe S st.inv → Invocation.MultiSafe S st'.inv)

/-- Container constructor contracts consume the active slot occurrences and
return one owned object while preserving the invariant. -/
structure TinyContainerContracts (S : Singletons)
    (p : TinyContainerPortfolio S) : Prop where
  newList_spec : ∀ slots st k st',
    p.newList slots st (.ok k) st' → TinyContainerResult S slots st st' k
  newDict_spec : ∀ slots st k st',
    p.newDict slots st (.ok k) st' → TinyContainerResult S slots st st' k

/-- String constructor contracts return one newly counted owned occurrence preserving
multiplicity safety. -/
structure TinyStringContracts (S : Singletons)
    (p : TinyStringPortfolio S) : Prop where
  newAsciiString_spec : ∀ len src st k st',
    p.newAsciiString len src st (.ok k) st' → TinyOwnedResult S st st' k
  newUnicodeKnown_spec : ∀ byteLen nchars maxchar src st k st',
    p.newUnicodeKnown byteLen nchars maxchar src st (.ok k) st' →
      TinyOwnedResult S st st' k
  newUnicodeFromCodes_spec : ∀ codes nchars maxchar st k st',
    p.newUnicodeFromCodes codes nchars maxchar st (.ok k) st' →
      TinyOwnedResult S st st' k

/-- Numeric constructor contracts return one newly counted owned occurrence preserving
multiplicity safety. -/
structure TinyNumberContracts (S : Singletons)
    (p : TinyNumberPortfolio S) : Prop where
  newSigned_spec : ∀ v st k st',
    p.newSigned v st (.ok k) st' → TinyOwnedResult S st st' k
  newUnsigned_spec : ∀ v st k st',
    p.newUnsigned v st (.ok k) st' → TinyOwnedResult S st st' k
  newFloat_spec : ∀ bits st k st',
    p.newFloat bits st (.ok k) st' → TinyOwnedResult S st st' k

/-- Componentwise contract package for the full constructor portfolio. -/
structure TinyConstructorContracts (S : Singletons)
    (p : TinyConstructorPortfolio S) : Prop where
  leaf : TinyLeafContracts S p.leaf
  container : TinyContainerContracts S p.container
  string : TinyStringContracts S p.string
  number : TinyNumberContracts S p.number

/-- The deterministic leaf operations packaged into the `TinyLeafPortfolio`
relational schema. -/
def TinyLeafOps.toPortfolio {S : Singletons} (ops : TinyLeafOps S) :
    TinyLeafPortfolio S :=
  { newNone := TinyOp.ofDet ops.newNone
    newTrue := TinyOp.ofDet ops.newTrue
    newFalse := TinyOp.ofDet ops.newFalse
    retainCached := fun o => TinyOp.ofDet (ops.retainCached o)
    release := fun o st res st' => res = .ok () ∧ st' = ops.release o st
    clearError := fun st res st' => res = .ok () ∧ st' = ops.clearError st }

/-! ## CPython ownership helper lemmas -/

/-- Positive occurrence count implies membership in the list. -/
theorem mem_of_occurs_pos_local {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · have hz := List.occurs_eq_zero_of_not_mem hm
    omega

/-- A multiplicity-safe invocation has its singleton cells live. -/
theorem multiSafe_none_live {S : Singletons} {s : Invocation}
    (h : Invocation.MultiSafe S s) : s.heap.live S.none = true := by
  have hshape := h.1.2.2.2.2.1
  unfold Heap.singletonShape at hshape
  cases hl : s.heap.lookup S.none with
  | none => rw [hl] at hshape; exact False.elim hshape
  | some e => simp [Heap.live, hl]

theorem multiSafe_true_live {S : Singletons} {s : Invocation}
    (h : Invocation.MultiSafe S s) : s.heap.live S.true = true := by
  have hshape := h.1.2.2.2.2.2.1
  unfold Heap.singletonShape at hshape
  cases hl : s.heap.lookup S.true with
  | none => rw [hl] at hshape; exact False.elim hshape
  | some e => simp [Heap.live, hl]

theorem multiSafe_false_live {S : Singletons} {s : Invocation}
    (h : Invocation.MultiSafe S s) : s.heap.live S.false = true := by
  have hshape := h.1.2.2.2.2.2.2.1
  unfold Heap.singletonShape at hshape
  cases hl : s.heap.lookup S.false with
  | none => rw [hl] at hshape; exact False.elim hshape
  | some e => simp [Heap.live, hl]

/-- The owned occurrence count after `retainCachedModel`: the retained object
gains one occurrence and every other object's count is unchanged. -/
theorem retainCachedModel_owned_occurs_all {s : Invocation} {k : ObjId}
    (hlive : s.heap.live k = true) (x : ObjId) :
    (s.retainCachedModel k).owned.occurs x =
      s.owned.occurs x + (if x = k then 1 else 0) := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none =>
      have hlive' : s.heap.live k = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hlive'] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        change (k :: s.owned).occurs x = _
        rw [List.occurs_cons]
        by_cases hxk : k = x
        · have hx : x = k := hxk.symm
          rw [if_pos hxk, if_pos hx]
          omega
        · have hx : ¬ x = k := fun hh => hxk hh.symm
          rw [if_neg hxk, if_neg hx]
          omega
      · simp only [himm, if_false]
        change (s.acquire k).owned.occurs x = _
        unfold Invocation.acquire
        change (k :: s.owned).occurs x = _
        rw [List.occurs_cons]
        by_cases hxk : k = x
        · have hx : x = k := hxk.symm
          rw [if_pos hxk, if_pos hx]
          omega
        · have hx : ¬ x = k := fun hh => hxk hh.symm
          rw [if_neg hxk, if_neg hx]
          omega

theorem retainCachedModel_err (s : Invocation) (k : ObjId) :
    (s.retainCachedModel k).err = s.err := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp [himm, Invocation.acquire]

theorem retainCachedModel_errRefs (s : Invocation) (k : ObjId) :
    (s.retainCachedModel k).errRefs = s.errRefs := by
  unfold Invocation.errRefs
  rw [retainCachedModel_err]

/-- Clearing the active exception preserves multiplicity safety. -/
theorem multiSafe_clearErr {S : Singletons} {s : Invocation}
    (h : Invocation.MultiSafe S s) :
    Invocation.MultiSafe S s.clearErr := by
  rcases h with ⟨hheap, herr, hown, hbor, hbound⟩
  refine ⟨hheap, ?_, hown, hbor, hbound⟩
  unfold Invocation.exceptionRefsLive Invocation.clearErr
  trivial

theorem TinyInvariant.clearErr {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (h : TinyInvariant S m0 st) :
    TinyInvariant S m0 { st with inv := st.inv.clearErr } := by
  refine h.invFrame (multiSafe_clearErr h.multiSafe) ?_ ?_
  · intro x
    unfold Invocation.clearErr
    exact h.slotBound x
  · intro o ho
    unfold Invocation.errRefs Invocation.clearErr
    simp

/-- Any singleton cell of a multiplicity-safe heap is immortal. -/
theorem singleton_cell_immortal {S : Singletons} {s : Invocation} {o : ObjId}
    (h : Invocation.MultiSafe S s)
    (ho : o = S.none ∨ o = S.true ∨ o = S.false)
    {c : HeapObject} (hl : s.heap.lookup o = some c) : c.immortal = true := by
  rcases ho with rfl | rfl | rfl
  · have hshape := h.1.2.2.2.2.1
    unfold Heap.singletonShape at hshape
    rw [hl] at hshape
    exact hshape.2
  · have hshape := h.1.2.2.2.2.2.1
    unfold Heap.singletonShape at hshape
    rw [hl] at hshape
    exact hshape.2
  · have hshape := h.1.2.2.2.2.2.2.1
    unfold Heap.singletonShape at hshape
    rw [hl] at hshape
    exact hshape.2

/-- Releasing one owned reference from a builder with an empty slot frame keeps
the invariant. -/
theorem TinyInvariant.releaseWithEmptyItems {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    (hitems : st.items = []) {o : ObjId}
    (hown : o ∈ st.inv.owned) (herr : o ∉ st.inv.errRefs) :
    TinyInvariant S m0 { st with inv := st.inv.releaseOne o } := by
  have hrel := Invocation.releaseOne_multiSafe (S := S) hinv.multiSafe hown herr
  refine hinv.invFrame hrel ?_ ?_
  · intro x
    have hz : (slotIds st.items).occurs x = 0 := by
      rw [hitems]
      rfl
    rw [hz]
    exact Nat.zero_le _
  · intro y hy
    rw [hitems] at hy
    simp [slotIds] at hy

/-- Retaining a live singleton cell keeps the builder invariant. -/
theorem TinyInvariant.retainSingleton {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (h : TinyInvariant S m0 st) {k : ObjId}
    (hlive : st.inv.heap.live k = true) :
    TinyInvariant S m0 { st with inv := st.inv.retainCachedModel k } := by
  have hret := retainCachedModel_multiSafe h.multiSafe hlive
  have herr : (st.inv.retainCachedModel k).errRefs = st.inv.errRefs :=
    retainCachedModel_errRefs st.inv k
  refine h.invFrame hret.1 ?_ ?_
  · intro x
    rw [retainCachedModel_owned_occurs_all hlive x]
    have hb := h.slotBound x
    by_cases hx : x = k
    · rw [if_pos hx]
      omega
    · rw [if_neg hx]
      omega
  · intro o ho
    rw [herr]
    exact h.slotErr o ho

/-- The shipped leaf operations satisfy the leaf-portfolio contract, with the
singleton, retention, release and error-clearing obligations discharged by
`newNone/newTrue/newFalse_denotation_multiSafe`,
`retainCached_denotation_multiSafe`, `release_inline_contract` and
`multiSafe_clearErr`. -/
theorem TinyLeafOps.toPortfolio_contracts {S : Singletons} (ops : TinyLeafOps S)
    (hspec : TinyLeafOps.Spec S ops) :
    TinyLeafContracts S (ops.toPortfolio) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st k st' h
    rcases h with ⟨hres, hst⟩
    simp only [hspec.newNone_eq, TinyResult.ofFail] at hres hst
    injection hres with hk
    refine ⟨hk, hst, ?_⟩
    intro hms
    rw [hst]
    have hden := newNone_denotation_multiSafe (S := S) (s := st.inv) hms
      (multiSafe_none_live hms)
    simpa [newNoneDenotes] using hden.1
  · intro st k st' h
    rcases h with ⟨hres, hst⟩
    simp only [hspec.newTrue_eq, TinyResult.ofFail] at hres hst
    injection hres with hk
    refine ⟨hk, hst, ?_⟩
    intro hms
    rw [hst]
    have hden := newTrue_denotation_multiSafe (S := S) (s := st.inv) hms
      (multiSafe_true_live hms)
    simpa [newTrueDenotes] using hden.1
  · intro st k st' h
    rcases h with ⟨hres, hst⟩
    simp only [hspec.newFalse_eq, TinyResult.ofFail] at hres hst
    injection hres with hk
    refine ⟨hk, hst, ?_⟩
    intro hms
    rw [hst]
    have hden := newFalse_denotation_multiSafe (S := S) (s := st.inv) hms
      (multiSafe_false_live hms)
    simpa [newFalseDenotes] using hden.1
  · intro st o st' h
    rcases h with ⟨hres, hst⟩
    simp only [hspec.retainCached_eq o st, TinyResult.ofFail] at hres hst
    refine ⟨hst, ?_⟩
    intro hms hlive
    rw [hst]
    have hden := retainCached_denotation_multiSafe (S := S) (s := st.inv)
      (o := o) hms hlive
    simpa [retainCachedDenotes] using hden.1
  · intro st o st' h
    rcases h with ⟨hres, hst⟩
    rw [hspec.release_eq o st] at hst
    refine ⟨hst, ?_⟩
    intro c w hms hown herr hl hword
    rw [hst]
    exact (release_inline_contract hms hown herr hl hword).1
  · intro st st' h
    rcases h with ⟨hres, hst⟩
    rw [hspec.clearError_eq st] at hst
    refine ⟨hst, ?_⟩
    intro hms
    rw [hst]
    exact multiSafe_clearErr hms

/-! ## M1 pointer-handle slide -/

/-- Allocate a fresh M1 handle cell for a CPython value under a caller memory.
This is the representation-layer bridge used by `TinyMaterializeOps`: the
CPython object semantics live in `Invocation`; the M1 memory only observes the
document cell and a fresh value handle. -/
def tinyAllocHandle (m : Mem) (valueId : Nat) : Ptr × Mem :=
  let a := m.alloc 1 .cpython
  let p := a.1
  let c : Cell :=
    { gen := p.prov.gen
      extent := 1
      bytes := fun j => if j = 0 then UInt8.ofNat (valueId % 256) else 0
      init := fun j => decide (j < 1)
      refs := 0
      borrows := 0
      owner := .cpython }
  (p, a.2.setCell p.prov.id c)

private theorem tinyAllocHandle_id_eq (m : Mem) (valueId : Nat) :
    (tinyAllocHandle m valueId).1.prov.id =
      (m.alloc 1 .cpython).1.prov.id := rfl

private theorem tinyAllocHandle_mem_alloc (m : Mem) (valueId : Nat) :
    (tinyAllocHandle m valueId).2 =
      (m.alloc 1 .cpython).2.setCell (m.alloc 1 .cpython).1.prov.id
        { gen := (m.alloc 1 .cpython).1.prov.gen
          extent := 1
          bytes := fun j => if j = 0 then UInt8.ofNat (valueId % 256) else 0
          init := fun j => decide (j < 1)
          refs := 0
          borrows := 0
          owner := .cpython } := rfl

theorem tinyAllocHandle_wf {m : Mem} (hwf : m.WF) (valueId : Nat) :
    (tinyAllocHandle m valueId).2.WF := by
  rw [tinyAllocHandle_mem_alloc]
  have hwf1 : (m.alloc 1 .cpython).2.WF := Mem.alloc_wf hwf 1 .cpython
  obtain ⟨c0, hc0, hgen0, _⟩ := Mem.alloc_cell m 1 .cpython
  refine Mem.setCell_wf (c := c0) hwf1 ?_ ?_
  · exact hc0
  · exact hgen0.symm

theorem tinyAllocHandle_live {m : Mem} (valueId : Nat) :
    (tinyAllocHandle m valueId).1.Live (tinyAllocHandle m valueId).2 := by
  unfold tinyAllocHandle
  dsimp only
  refine ⟨{ gen := (m.alloc 1 .cpython).1.prov.gen
            extent := 1
            bytes := fun j => if j = 0 then UInt8.ofNat (valueId % 256) else 0
            init := fun j => decide (j < 1)
            refs := 0
            borrows := 0
            owner := .cpython }, ?_, rfl⟩
  simp [Mem.setCell]

theorem tinyAllocHandle_doc_preserved {m : Mem} (hwf : m.WF)
    {docId : Nat} {c : Cell} (hdoc : m.cells docId = some c)
    (valueId : Nat) :
    (tinyAllocHandle m valueId).2.cells docId = some c := by
  rw [tinyAllocHandle_mem_alloc]
  have hnew : (m.alloc 1 .cpython).1.prov.id ≠ docId := by
    cases hfl : m.freeList with
    | nil =>
        have hlt := hwf.live_lt docId (by rw [hdoc]; exact Option.some_ne_none c)
        have hid : (m.alloc 1 .cpython).1.prov.id = m.nextId := by
          simp [Mem.alloc, hfl]
        rw [hid]
        exact Nat.ne_of_gt hlt
    | cons fid rest =>
        have hmem : fid ∈ m.freeList := by rw [hfl]; simp
        have hnone := hwf.freeList_dead fid hmem
        have hne : docId ≠ fid := by
          intro he
          rw [← he] at hnone
          rw [hdoc] at hnone
          cases hnone
        have hid : (m.alloc 1 .cpython).1.prov.id = fid := by
          simp [Mem.alloc, hfl]
        rw [hid]
        exact hne.symm
  have hstep : ((m.alloc 1 .cpython).2.setCell
        (m.alloc 1 .cpython).1.prov.id
        { gen := (m.alloc 1 .cpython).1.prov.gen
          extent := 1
          bytes := fun j => if j = 0 then UInt8.ofNat (valueId % 256) else 0
          init := fun j => decide (j < 1)
          refs := 0
          borrows := 0
          owner := .cpython }).cells docId =
      (m.alloc 1 .cpython).2.cells docId := by
    simp only [Mem.setCell]
    rw [if_neg (fun h => hnew h.symm)]
  rw [hstep]
  cases hfl : m.freeList with
  | nil =>
      have hid : (m.alloc 1 .cpython).1.prov.id = m.nextId := by
        simp [Mem.alloc, hfl]
      have hne : docId ≠ m.nextId := by
        have hlt := hwf.live_lt docId (by rw [hdoc]; exact Option.some_ne_none c)
        exact Nat.ne_of_lt hlt
      simp [Mem.alloc, hfl, hne, hdoc]
  | cons fid rest =>
      have hmem : fid ∈ m.freeList := by rw [hfl]; simp
      have hnone := hwf.freeList_dead fid hmem
      have hne : docId ≠ fid := by
        intro he
        rw [← he] at hnone
        rw [hdoc] at hnone
        cases hnone
      simp [Mem.alloc, hfl, hne, hdoc]

/-- The fresh handle identity is distinct from every live document cell. -/
theorem tinyAllocHandle_id_ne_doc {m : Mem} (hwf : m.WF) {docId : Nat}
    {c : Cell} (hdoc : m.cells docId = some c) (valueId : Nat) :
    (tinyAllocHandle m valueId).1.prov.id ≠ docId := by
  rw [tinyAllocHandle_id_eq]
  cases hfl : m.freeList with
  | nil =>
      have hlt := hwf.live_lt docId (by rw [hdoc]; exact Option.some_ne_none c)
      have hid : (m.alloc 1 .cpython).1.prov.id = m.nextId := by
        simp [Mem.alloc, hfl]
      rw [hid]
      exact Nat.ne_of_gt hlt
  | cons fid rest =>
      have hmem : fid ∈ m.freeList := by rw [hfl]; simp
      have hnone := hwf.freeList_dead fid hmem
      have hne : docId ≠ fid := by
        intro he
        rw [← he] at hnone
        rw [hdoc] at hnone
        cases hnone
      have hid : (m.alloc 1 .cpython).1.prov.id = fid := by
        simp [Mem.alloc, hfl]
      rw [hid]
      exact hne.symm

/-! ## Reusable exported-wrapper composition -/

/-- The source-run contract consumed by the exported `materializeTiny`
wrapper: a bounded, well-formed document run either returns a source error
(`TinyError`, including `Fallback` or a constructor `Fail`) with M1 memory and
the document cell framed, or returns one CPython object with the invariant
holding and a live document cell available for the representation handle. -/
structure TinyRunContract (S : Singletons) (m0 : Mem)
    (st st' : TinyBuilderState) (res : TinyResult ObjId) : Prop where
  outcome : (∃ e : TinySourceError, res = .error e) ∨ ∃ o, res = .ok o
  frameMem : st'.mem = st.mem
  frameDoc : st'.doc = st.doc
  successDocCell : ∀ o, res = .ok o →
    ∃ c : Cell, st'.mem.cells st'.doc.prov.id = some c
  invariant : TinyInvariant S m0 st'

/-- The exported `materializeTiny` wrapper over an arbitrary source run: the
wider-offer guard returns null untouched; otherwise the run starts from a
state tied to `(m, doc, n)`, and on success its returned CPython value obtains
a fresh M1 handle cell; on any source error the source `catch` calls
`clearError` before returning null. This model requires only the memory frame
of that step; source-level error-slot clearing is modeled separately. -/
def tinyMaterializeOpsOfRun (S : Singletons)
    (clearError : TinyBuilderState → TinyBuilderState)
    (start : Mem → Ptr → Nat → TinyBuilderState)
    (run : TinyBuilderState → TinyResult ObjId × TinyBuilderState) :
    TinyMaterializeOps :=
  { call := fun m doc n =>
      if tinyBoundBytes < n then (none, m)
      else
        let st := start m doc n
        let r := run st
        match r.1 with
        | .ok o =>
            let h := tinyAllocHandle r.2.mem o
            (some h.1, h.2)
        | .error _ =>
            let stc := clearError r.2
            (none, stc.mem) }

/-- Generic admissibility composition for the exported `materializeTiny`
wrapper: a source run obeying `TinyRunContract` over a start state carrying the
builder invariant, together with a `clearError` step that frames memory, yields
an admissible `TinyMaterializeOps`. -/
theorem tinyMaterializeOpsOfRun_admissible {S : Singletons}
    (clearError : TinyBuilderState → TinyBuilderState)
    (start : Mem → Ptr → Nat → TinyBuilderState)
    (run : TinyBuilderState → TinyResult ObjId × TinyBuilderState)
    (hstart : ∀ m doc n, m.WF →
      (∀ i, i < n → doc.Readable m i) →
      let st := start m doc n
      TinyInvariant S m st ∧ st.doc = doc ∧ st.mem = m)
    (hclear : ∀ st, (clearError st).mem = st.mem)
    (hrun : ∀ m doc n, m.WF →
      (∀ i, i < n → doc.Readable m i) →
      let st := start m doc n
      TinyRunContract S m st (run st).2 (run st).1) :
    (tinyMaterializeOpsOfRun S clearError start run).Admissible := by
  constructor
  · intro m doc n hn
    have hgt : tinyBoundBytes < n := by simpa [tinyBoundBytes] using hn
    simp only [tinyMaterializeOpsOfRun, if_pos hgt]
  · intro m doc n hwf hread hnle
    have hle : ¬ tinyBoundBytes < n := by
      simp [tinyBoundBytes]
      omega
    obtain ⟨hminv, hdocStart, hmemStart⟩ := hstart m doc n hwf hread
    let st := start m doc n
    have hrc : TinyRunContract S m st (run st).2 (run st).1 := by
      simpa [st] using hrun m doc n hwf hread
    cases hlit : run st with
    | mk res st' =>
      rw [hlit] at hrc
      dsimp only at hrc
      have hmem : st'.mem = m := by rw [hrc.frameMem, hmemStart]
      have hdocEq : st'.doc = doc := by rw [hrc.frameDoc, hdocStart]
      simp only [tinyMaterializeOpsOfRun, if_neg hle]
      rw [hlit]
      dsimp only
      rcases hrc.outcome with hfall | hok
      · rcases hfall with ⟨e, hfall⟩
        rw [hfall]
        dsimp only
        have hcmem : (clearError st').mem = st'.mem := hclear st'
        have hcmem' : (clearError st').mem = m := by
          rw [hcmem, hmem]
        refine ⟨?_, ?_, ?_⟩
        · rw [hcmem']
          exact hwf
        · intro c hc
          rw [hcmem']
          exact hc
        · intro v hv
          simp at hv
      · rcases hok with ⟨o, hres⟩
        rw [hres]
        dsimp only
        have hmemWF : st'.mem.WF := hrc.invariant.memWF
        have hdocCell : ∀ c : Cell, m.cells doc.prov.id = some c →
            st'.mem.cells doc.prov.id = some c := by
          intro c hc
          have hdc := hrc.invariant.docCells
          rw [hdocEq] at hdc
          rw [hdc]
          exact hc
        have hdocExists : ∃ c : Cell, st'.mem.cells doc.prov.id = some c := by
          obtain ⟨c, hc⟩ := hrc.successDocCell o hres
          rw [hdocEq] at hc
          exact ⟨c, hc⟩
        refine ⟨?_, ?_, ?_⟩
        · exact tinyAllocHandle_wf hmemWF o
        · intro c hc
          exact tinyAllocHandle_doc_preserved hmemWF (hdocCell c hc) o
        · intro v hv
          injection hv with hvp
          subst hvp
          refine ⟨?_, ?_⟩
          · intro hEq
            obtain ⟨c, hc⟩ := hdocExists
            exact (tinyAllocHandle_id_ne_doc hmemWF hc o) hEq
          · obtain ⟨c, hc, hgen⟩ := tinyAllocHandle_live o
            exact ⟨c, hc, hgen⟩

#print axioms TinyLeafOps.toPortfolio_contracts
#print axioms shippedTinyLeafOps_spec
#print axioms multiSafe_clearErr
#print axioms slotReleaseAll_contract
#print axioms tiny_release_contract
#print axioms TinyInvariant.releaseWithEmptyItems
#print axioms tinyMaterializeOpsOfRun_admissible

end Zjson.MemoryBridge
