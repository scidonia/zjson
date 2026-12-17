/-
The logical heap, its singleton identity, the error slot, the invocation state
and the three named invariant families.

Ownership here is *logical*, not a refcount observation.  `immortal` covers
CPython 3.12's static objects; external references may raise the actual count
above the model's lower bound.  `Py_DecRef` running an arbitrary deallocator is
not modeled — that belongs to C2/X4.  This module states vocabulary and
invariants only; the C2 laws quantify over them.

Every quantifier in the invariants is a `List.all` Bool check over the finite
heap or an ownership list, so each predicate is decidable on a concrete heap
and a `by decide` witness can close it.  This is not the `Zjson.Python`
builder state; that module is a denotational model of the JSON materializer and
is deliberately not imported.
-/
import Zjson.CPython.Object

set_option autoImplicit false

namespace Zjson.CPython

/-- A heap cell: denotation, observed count, and the 3.12 immortality bit. -/
structure HeapObject where
  obj : PyObject
  refcnt : Nat
  immortal : Bool
deriving Repr

/-- A heap is an association list of ids to cells. -/
abbrev Heap := List (ObjId × HeapObject)

/-- The only id-to-cell view.  Structural recursion keeps it a computation on
a concrete heap. -/
@[reducible] def Heap.lookup : Heap → ObjId → Option HeapObject
  | [], _ => none
  | (i, e) :: rest, o => if i = o then some e else Heap.lookup rest o

/-- Whether an id has a cell. -/
def Heap.live (h : Heap) (o : ObjId) : Bool := (h.lookup o).isSome

/-- The ids present in the heap. -/
def Heap.objects (h : Heap) : List ObjId := h.map (fun e => e.1)

/-- The child edges a heap holds into `o`; this is the lower bound the model
can justify, not an observed refcount. -/
def Heap.edgeCount (h : Heap) (o : ObjId) : Nat :=
  (h.map (fun e => (e.2.obj.children.filter (fun c => decide (c = o))).length)).sum

/-- Key identity lifted to ids: absent keys are never equal. -/
def Heap.keyEqualB (h : Heap) (k1 k2 : ObjId) : Bool :=
  match h.lookup k1, h.lookup k2 with
  | some a, some b => a.obj.keyEqualB b.obj
  | _, _ => false

@[reducible] def Heap.keyEqual (h : Heap) (k1 k2 : ObjId) : Prop := h.keyEqualB k1 k2 = true

/-- Row-pairwise key distinctness over a dict's entry list: two entries with
different key ids never denote equal keys. -/
def Heap.keysDistinct (h : Heap) (entries : List (ObjId × ObjId)) : Bool :=
  entries.all (fun p₁ => entries.all (fun p₂ =>
    if p₁.1 = p₂.1 then true else h.keyEqualB p₁.1 p₂.1 == false))

/-- The three static objects the 3.12 runtime guarantees. -/
structure Singletons where
  none : ObjId
  true : ObjId
  false : ObjId
deriving Repr, DecidableEq

/-- The three static ids are distinct. -/
@[reducible] def Singletons.Distinct (S : Singletons) : Prop :=
  S.none ≠ S.true ∧ S.none ≠ S.false ∧ S.true ≠ S.false

/-- The id denotes exactly this object and is immortal. -/
def Heap.singletonShape (h : Heap) (o : ObjId) (k : PyObject) : Prop :=
  match h.lookup o with
  | some e => e.obj = k ∧ e.immortal = true
  | none => False

/-- A match-headed proposition is not refuted by `DecidablePred` search, so the
shape is decided directly on the looked-up cell. -/
instance singletonShapeDecidable (h : Heap) (o : ObjId) (k : PyObject) :
    Decidable (h.singletonShape o k) := by
  unfold Heap.singletonShape
  cases h.lookup o <;> exact inferInstance

/-- The structural/type invariant plus refcount positivity.  The singleton
shapes and the three uniqueness implications pin *which* object each static id
denotes; `objects.Nodup` makes the heap a map; children and dict keys/values
must be live; one dict's key ids are `Nodup` and distinct ids never denote
`keyEqual` keys.  The `List.all` Bool checks are the single source of truth, so
a concrete heap is decidable by kernel evaluation. -/
@[reducible] def Heap.WellFormed (S : Singletons) (h : Heap) : Prop :=
  S.Distinct ∧
  h.objects.Nodup ∧
  h.all (fun e => e.2.obj.wellFormedB) = true ∧
  h.all (fun e => decide (0 < e.2.refcnt ∨ e.2.immortal = true)) = true ∧
  h.singletonShape S.none .none ∧
  h.singletonShape S.true (.bool true) ∧
  h.singletonShape S.false (.bool false) ∧
  h.all (fun e => decide (e.2.obj = .none → e.1 = S.none ∧ e.2.immortal = true)) = true ∧
  h.all (fun e => decide (e.2.obj = .bool true → e.1 = S.true ∧ e.2.immortal = true)) = true ∧
  h.all (fun e => decide (e.2.obj = .bool false → e.1 = S.false ∧ e.2.immortal = true)) = true ∧
  h.all (fun e => e.2.obj.children.all (fun c => h.live c)) = true ∧
  h.all (fun e => e.2.obj.dictEntries.all (fun p => h.live p.1 && h.live p.2)) = true ∧
  h.all (fun e => decide ((e.2.obj.dictEntries.map Prod.fst).Nodup)) = true ∧
  h.all (fun e => h.keysDistinct e.2.obj.dictEntries) = true

/-- The exception classes the Zig surfaces can leave active. -/
inductive PyExcClass where
  | memory | type | value | buffer | attribute | overflow | jsonDecode | limit | runtime
deriving DecidableEq, Repr

/-- An active exception.  `message` is data, not a proof. -/
structure PyErr where
  cls : PyExcClass
  message : String
  value : Option ObjId
  traceback : Option ObjId
deriving Repr, DecidableEq

/-- An invocation: the heap, the owned reference set, the borrowed set, the
active exception slot, and the active buffer-export ledger. -/
structure Invocation where
  heap : Heap
  owned : List ObjId
  borrowed : List ObjId
  err : Option PyErr
  buffers : List BufferExport := []
deriving Repr

/-- This invocation holds an owned reference to `o`. -/
def Invocation.owns (s : Invocation) (o : ObjId) : Prop := o ∈ s.owned

/-- This invocation holds a borrowed reference to `o`. -/
def Invocation.borrows (s : Invocation) (o : ObjId) : Prop := o ∈ s.borrowed

/-- The justified lower bound: heap edges plus this invocation's own owned
reference.  Never the observed count. -/
def Invocation.referenceCount (s : Invocation) (o : ObjId) : Nat :=
  s.heap.edgeCount o + (if o ∈ s.owned then 1 else 0)

/-- An active exception's value and traceback are live.  Written as `match`es
so a concrete invocation reduces it by cases. -/
def Invocation.exceptionRefsLive (s : Invocation) : Prop :=
  match s.err with
  | none => True
  | some e =>
      (match e.value with | none => True | some v => s.heap.live v = true) ∧
      (match e.traceback with | none => True | some t => s.heap.live t = true)

/-- A match-headed proposition is not refuted by `DecidablePred` search, so
exception liveness is decided directly on the error slot. -/
instance exceptionRefsLiveDecidable (s : Invocation) : Decidable s.exceptionRefsLive := by
  unfold Invocation.exceptionRefsLive
  cases s.err with
  | none => exact isTrue trivial
  | some e =>
      dsimp only
      cases e.value with
      | none =>
          dsimp only
          cases e.traceback with
          | none => dsimp only; exact inferInstance
          | some t => dsimp only; exact inferInstance
      | some v =>
          dsimp only
          cases e.traceback with
          | none => dsimp only; exact inferInstance
          | some t => dsimp only; exact inferInstance

/-- The heap invariant plus the invocation's ownership discipline and the
exception-liveness clause.  The owned/borrowed liveness sets and the refcount
lower bound are `List.all` Bool checks, decidable on a concrete invocation. -/
@[reducible] def Invocation.WellFormed (S : Singletons) (s : Invocation) : Prop :=
  s.heap.WellFormed S ∧
  s.exceptionRefsLive ∧
  s.owned.Nodup ∧
  s.owned.all (fun o => s.heap.live o) = true ∧
  s.borrowed.all (fun o => s.heap.live o) = true ∧
  s.heap.all (fun e => decide (s.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true

/-- The payload/singleton/children part. -/
@[reducible] def TypeInvariant (S : Singletons) (s : Invocation) : Prop :=
  s.heap.WellFormed S

/-- The owned-set discipline and the refcount lower bound. -/
@[reducible] def OwnershipInvariant (s : Invocation) : Prop :=
  s.owned.Nodup ∧
  s.owned.all (fun o => s.heap.live o) = true ∧
  s.heap.all (fun e => decide (s.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true

/-- The borrowed-set discipline and owned/borrowed disjointness. -/
@[reducible] def BorrowInvariant (s : Invocation) : Prop :=
  s.borrowed.Nodup ∧
  s.borrowed.all (fun o => s.heap.live o) = true ∧
  s.owned.all (fun o => decide (o ∉ s.borrowed)) = true

/-- The three families bundled.  Deliberately omits the exception conjunct so
C2 can state ownership laws independent of the error slot. -/
@[reducible] def Invariants (S : Singletons) (s : Invocation) : Prop :=
  TypeInvariant S s ∧ OwnershipInvariant s ∧ BorrowInvariant s

end Zjson.CPython
