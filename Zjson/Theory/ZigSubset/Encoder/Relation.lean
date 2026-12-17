/-
The source-level refinement vocabulary for the shipped `dumps` encoder
(`python/src/zigolean_dumps.zig` and its adapter in
`python/src/zigolean_json_ext.zig`).

This module fixes what a source-to-model refinement obligation means for one
encoder operation.  A source operation is a `SourceProc`: pinned source text
and digest, an input precondition over the M1 memory, and a total run relation
returning a `SourceOutcome` carrying the resulting memory (or a proposed
memory on a fault).  `Refines` says:

* every successful run from a well-formed M1 memory writes the bytes the pure
  D1 model demands (`obs`), preserves M1 well-formedness, and satisfies the
  operation's memory postcondition (`post`, including the allocation frame and
  ownership/refcount preservation);
* every source error maps through `SourceError.toDumpsError?` to the model's
  refusal (the generic adapter `PyFailure` is not identified with a specific
  pure-model constructor, and `NeedsSnapshot` is a retry signal; the
  lone-surrogate `unicodeEncodeError` case remains a separate adapter path);
* no reachable run from a well-formed memory under the precondition is a
  semantic fault.

The relation is a definition, not an axiom.  The concrete escape-writer
instance is proved in `Encoder.EscapeSource`.  The adapter snapshot target
`SnapshotSpec` is stated here and remains an obligation until the CPython
boundary (`N4`/C7) supplies its retain/release contract.

Pinning convention: because `Zjson.JsonSurface.Syntax.parse` and
`DenoteExt.denote` do not cover the encoder's error unions, optionals, structs,
methods, global comptime tables, SIMD, floats, or externs, source slices are
pinned by exact text/hash anchors beside a faithful M1 transcription
(`Encoder.Checks` checks the anchors against the working file).  This module
does not claim that the transcription is produced by a verified parser.
-/
import Zjson.Python.Dumps
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Source errors and outcomes -/

/-- The shipped `EncodeError` constructors plus the two adapter-only failures
that occur at the CPython boundary (`python/src/zigolean_json_ext.zig`). -/
inductive SourceError where
  | noMemory
  | unsupportedType (name : String)
  | nonStringKey (name : String)
  | nonStringKeyType
  | intKeyRange
  | strictInteger
  | circularReference
  | depthExceeded
  | nonFiniteFloat
  | unbalancedContainer
  | defaultRecursionLimit
  | timeTzinfoSet
  | pyFailure
  | needsSnapshot
deriving DecidableEq, Repr

/-- The pure-model refusal for each source error that has one.  `PyFailure`
is a generic adapter failure kept outside the pure-model constructor set until
a specific CPython cause is modelled, and `NeedsSnapshot` is an adapter retry
signal rather than a refusal. -/
def SourceError.toDumpsError? : SourceError → Option DumpsError
  | .noMemory => some .noMemory
  | .unsupportedType n => some (.unsupportedType n)
  | .nonStringKey n => some (.nonStringKey n)
  | .nonStringKeyType => some .nonStringKeyType
  | .intKeyRange => some .intKeyRange
  | .strictInteger => some .strictInteger
  | .circularReference => some .circularReference
  | .depthExceeded => some .depthExceeded
  | .nonFiniteFloat => some .nonFiniteFloat
  | .unbalancedContainer => some .unbalancedContainer
  | .defaultRecursionLimit => some .defaultRecursionLimit
  | .timeTzinfoSet => some .timeTzinfoSet
  | .pyFailure => none
  | .needsSnapshot => none

/-- The mapping sends every pure encoder error to the matching D1 refusal and
leaves only the two adapter signals unmapped. -/
theorem sourceError_toDumpsError?_eq_some
    (e : SourceError) (h : e ≠ .pyFailure) (h' : e ≠ .needsSnapshot) :
    ∃ d : DumpsError, e.toDumpsError? = some d := by
  cases e <;> simp [SourceError.toDumpsError?] at h h' ⊢

/-- The observable result of a source operation: a normal value with the
resulting memory, a Zig refusal with the resulting memory, or a semantic fault
(the verification semantics' report that the source left its admitted domain). -/
inductive SourceOutcome (α : Type) where
  | ok (v : α) (m' : Mem)
  | error (e : SourceError) (m' : Mem)
  | fault (f : Fault) (m' : Mem)

/-! ## M1 frames and ownership -/

/-- A single-allocation write frame: every allocation other than `id` is
unchanged, the memory metadata is unchanged, if the cell at `id` remains live it
keeps its shape and ownership/refcount fields, and bytes/initialization outside
`[base, base+len)` are unchanged.  The escape refinement pairs this with
`WrittenRow`, which supplies the live-cell persistence. -/
structure Frame (m m' : Mem) (id : AllocId) (base len : Nat) : Prop where
  other_cells : ∀ j, j ≠ id → m'.cells j = m.cells j
  gens_eq : m'.gens = m.gens
  nextId_eq : m'.nextId = m.nextId
  freeList_eq : m'.freeList = m.freeList
  cell_shape : ∀ c c', m.cells id = some c → m'.cells id = some c' →
    c'.gen = c.gen ∧ c'.extent = c.extent ∧ c'.owner = c.owner ∧
      c'.refs = c.refs ∧ c'.borrows = c.borrows
  bytes_outside : ∀ c c' j, m.cells id = some c → m'.cells id = some c' →
    ¬ (base ≤ j ∧ j < base + len) → c'.bytes j = c.bytes j
  init_outside : ∀ c c' j, m.cells id = some c → m'.cells id = some c' →
    ¬ (base ≤ j ∧ j < base + len) → c'.init j = c.init j

/-- Ownership, reference count, and borrow count are preserved for every
live allocation. -/
def OwnershipPreserved (m m' : Mem) : Prop :=
  ∀ id c c', m.cells id = some c → m'.cells id = some c' →
    c'.owner = c.owner ∧ c'.refs = c.refs ∧ c'.borrows = c.borrows

theorem ownershipPreserved_of_frame {m m' : Mem} {id : AllocId} {base len : Nat}
    (h : Frame m m' id base len) : OwnershipPreserved m m' := by
  intro j c c' hc hc'
  by_cases hj : j = id
  · subst hj
    obtain ⟨_, _, hown, hrefs, hborrows⟩ := h.cell_shape c c' hc hc'
    exact ⟨hown, hrefs, hborrows⟩
  · have hcell : m'.cells j = m.cells j := h.other_cells j hj
    rw [hcell] at hc'
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst hcc
    exact ⟨rfl, rfl, rfl⟩

/-! ## Source procedures and the refinement relation -/

/-- A source operation: its pinned source text/digest, a precondition over the
M1 memory and input, and its total run relation. -/
structure SourceProc (In Out : Type) where
  sourceText : String
  sourceSha256 : String
  pre : Mem → In → Prop
  run : Mem → In → SourceOutcome Out

/-- A source text/digest pin for a procedure.  `Checks` additionally checks that
the text occurs in the pinned working source file; the digest is verified out
of band because the parser/denotation does not cover the encoder slice. -/
def SourceProc.Pinned {In Out : Type} (p : SourceProc In Out)
    (text sha256 : String) : Prop :=
  p.sourceText = text ∧ p.sourceSha256 = sha256

/-- Source refinement of an operation against a pure model: successful runs
observe the model bytes and satisfy the memory postcondition, refusals map to
model errors, and no admitted well-formed run faults. -/
structure Refines {In Out DOut : Type}
    (p : SourceProc In Out)
    (model : In → Except DumpsError DOut)
    (obs : Out → Mem → DOut → Prop)
    (post : Mem → In → Out → Mem → Prop) : Prop where
  ok_sound : ∀ m x, m.WF → p.pre m x → ∀ y m',
    p.run m x = .ok y m' →
      ∃ d, model x = .ok d ∧ obs y m' d ∧ m'.WF ∧ post m x y m'
  error_sound : ∀ m x, m.WF → p.pre m x → ∀ e m',
    p.run m x = .error e m' →
      ∃ de, e.toDumpsError? = some de ∧ model x = .error de ∧ m'.WF
  no_fault : ∀ m x, m.WF → p.pre m x → ∀ f m',
    p.run m x ≠ .fault f m'

/-- Refinement together with the procedure's source text/digest pin. -/
structure RefinesWithPin {In Out DOut : Type}
    (p : SourceProc In Out) (text sha256 : String)
    (model : In → Except DumpsError DOut)
    (obs : Out → Mem → DOut → Prop)
    (post : Mem → In → Out → Mem → Prop) extends Refines p model obs post where
  pinned : p.Pinned text sha256

/-- The bytes in the written prefix `[p.offset, p.offset + len)` equal `bs`
and every byte of that prefix is initialized. -/
def ObservedPrefix (m : Mem) (p : Ptr) (len : Nat) (bs : List UInt8) : Prop :=
  len ≤ bs.length ∧
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      ∀ k, k < len →
        c.bytes (p.offset + k) = bs.getD k 0 ∧
        c.init (p.offset + k) = true

/-! ## Deferred adapter snapshot target -/

/-- Number of occurrences of an allocation identity in a member list.  A
container snapshot counts references per list entry, not per distinct object. -/
def countRef (id : AllocId) : List AllocId → Nat
  | [] => 0
  | x :: xs => (if x = id then 1 else 0) + countRef id xs

theorem witness_countRef_duplicates : countRef 0 [0, 1, 0] = 2 := by
  decide

/-- A container snapshot retains one reference per copied member occurrence:
`snapshotRefs` calls `Py_IncRef` for every list index, so an identity repeated
`n` times gains `n` references, and it remains the same live allocation (same
owner, extent and generation).  The matching release obligation is the inverse
per-occurrence decrement and is not included here. -/
structure SnapshotSpec (m m' : Mem) (members : List AllocId) : Prop where
  retained : ∀ id, 0 < countRef id members →
    ∃ c c', m.cells id = some c ∧ m'.cells id = some c' ∧
      c'.owner = c.owner ∧ c'.refs = c.refs + countRef id members ∧
      c'.extent = c.extent ∧ c'.gen = c.gen

/-- The non-vacuity witness of the relation: the empty transcript preserves an
empty memory and observes its empty output. -/
theorem witness_refines_empty :
    let p : SourceProc Unit Unit :=
      { sourceText := ""
        sourceSha256 := ""
        pre := fun _ _ => True
        run := fun m _ => .ok () m }
    Refines p (fun _ => .ok ()) (fun _ _ _ => True) (fun m _ _ m' => m' = m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x _ _ y m' h
    cases h
    exact ⟨(), rfl, trivial, by assumption, rfl⟩
  · intro m x _ _ e m' h
    cases h
  · intro m x _ _ f m' h
    cases h

#print axioms sourceError_toDumpsError?_eq_some
#print axioms ownershipPreserved_of_frame
#print axioms witness_refines_empty
#print axioms witness_countRef_duplicates

end Zjson.Theory.ZigSubset.Encoder
