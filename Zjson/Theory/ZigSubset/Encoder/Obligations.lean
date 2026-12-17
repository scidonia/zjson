/-
Formal obligation vocabulary for the encoder source paths not yet proved.

Nothing in this module asserts the remaining encoder obligations.  It names
their target predicates so that the proved escape/options slice is not mistaken
for D3 closure:

* `BufferState` / `BufferWellFormed` / `BufferEnsurePost` / `BufferEnsureTarget`
  and `BufferDeinitObligation` / `BufferDeinitTarget`: `Buffer` bounds, growth,
  and deinit lifetime (`python/src/zigolean_dumps.zig:82-213`).  The SIMD
  `copyBytes` (`:1061-1087`), `malloc`/`free`, and the `Owner` vtable remain
  outside the repository source denotation; `BufferSource.lean` is the planned
  proof.  `BufferEnsurePost` states only the clauses it literally lists; the
  frame, release-vs-owner handoff, and byte-prefix-across-heap clauses still
  belong to `BufferSource`/`OwnerContract`.
* `GuardView` / `guardPush` / `guardPop`: the abstract cycle/depth interface
  contract matching `Guard.push` (`:868-927`: depth checked before cycle,
  `max_depth = 1024`).  This is not a proof of the shipped bucket-chain
  implementation: `bucketOf` uses `*%` and shifts, and `prepareBuckets` uses
  `@memset`, all outside the current source denotation.
* `OwnerContract` and `SnapshotReleaseSpec`: the `Owner.grow`/`release` vtable
  and the release half of the adapter snapshot
  (`python/src/zigolean_json_ext.zig:3033-3052`, `:4474-4495`).
  `CPython.Options.ADenote.snapshot_stable` is the model side; the CPython ABI
  side waits on N4/C7.
* `AdapterOptionObligation`: the adapter's `optionFromObject`
  (`zigolean_json_ext.zig:1419-1450`) relation to source option bits and the
  `Invalid opts` refusal; the CPython argument inspection is a CPython boundary
  obligation.
* `D3Obligations`: a parameterized register of the closure targets.  Supplying
  the source operations and proving its fields is future work; D3 is not
  claimed.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.EscapeSource
import Zjson.Theory.ZigSubset.Encoder.OptionsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Core (AllocId)
open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Buffer bounds and lifetime -/

/-- The writer's `Buffer` live fields (`dumps:82-213`).  `storage` is the inline
512-byte span; `heap` is the optional grown allocation; `owner` records the
caller vtable installation; `len ≤ cap` is part of well-formedness. -/
structure BufferState where
  storage : Nat → UInt8
  heap : Option Ptr
  owner : Option Nat
  len : Nat
  cap : Nat

def bufferInlineCap : Nat := 512

/-- Buffer well-formedness over M1: the length is within capacity, the capacity
is at least the inline 512, a live heap span starts at offset zero, has extent
at least `cap`, and its first `len` bytes are initialized. -/
structure BufferWellFormed (m : Mem) (b : BufferState) : Prop where
  lenLeCap : b.len ≤ b.cap
  inlineCap : b.cap ≥ bufferInlineCap
  heapLive : ∀ p, b.heap = some p → p.Live m
  heapOffset : ∀ p, b.heap = some p → p.offset = 0
  heapExtent : ∀ p c, b.heap = some p → m.cells p.prov.id = some c →
    c.gen = p.prov.gen → b.cap ≤ c.extent
  heapPrefixInitialized : ∀ p c, b.heap = some p → m.cells p.prov.id = some c →
    c.gen = p.prov.gen → ∀ k, k < b.len → c.init (p.offset + k) = true

/-- The postcondition of one `Buffer.ensure` growth step requesting `extra`
(`dumps:134-159`) as far as this slice states it: no overflow, capacity reaches
length plus extra and never shrinks, the length is unchanged, the result is
well formed, inline storage keeps its prefix, and an existing heap span either
grows in place or moves to a different allocation identity.  Frame clauses for
non-buffer allocations, old-span free, and owner handoff are not in this
predicate and remain obligations of `BufferSource`/`OwnerContract`. -/
def BufferEnsurePost (m : Mem) (b : BufferState) (extra : Nat)
    (m' : Mem) (b' : BufferState) : Prop :=
  b.len + extra < 2 ^ 64 →
    b.len ≤ b.cap →
    bufferInlineCap ≤ b.cap →
    b.len + extra ≤ b'.cap ∧
      b'.len = b.len ∧
      b.cap ≤ b'.cap ∧
      BufferWellFormed m' b' ∧
      (∀ k, k < b.len → b'.storage k = b.storage k) ∧
      (match b.heap, b'.heap with
       | none, none => True
       | none, some _ => True
       | some old, some new =>
           new.prov = old.prov ∨ new.prov.id ≠ old.prov.id
       | some _, none => False)

/-- The target contract for a supplied `Buffer.ensure` operation: every
admitted call's result satisfies `BufferEnsurePost`. -/
def BufferEnsureTarget
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) : Prop :=
  ∀ m b extra m' b', m.WF → BufferWellFormed m b →
    b.len + extra < 2 ^ 64 → b.len ≤ b.cap → bufferInlineCap ≤ b.cap →
    ensure m b extra = some (m', b') → BufferEnsurePost m b extra m' b'

/-- `Buffer.deinit`'s lifetime obligation (`dumps:202-212`): the live fields
reset; with no owner a live heap allocation is freed once with the same memory
result; with an owner this predicate only records that memory is left to the
owner callback (`OwnerContract` names that callback's effect). -/
structure BufferDeinitObligation (m m' : Mem) (b b' : BufferState) : Prop where
  reset : b'.len = 0 ∧ b'.cap = bufferInlineCap ∧ b'.heap = none ∧ b'.owner = none
  unownedFree : b.owner = none → ∀ p, b.heap = some p →
    ∃ m'', m.free? p = .ok m'' ∧ m' = m''
  ownedRelease : b.owner ≠ none → m' = m

/-- The target contract for a supplied `Buffer.deinit` operation. -/
def BufferDeinitTarget
    (deinit : Mem → BufferState → Option (Mem × BufferState)) : Prop :=
  ∀ m b m' b', m.WF → BufferWellFormed m b →
    deinit m b = some (m', b') → BufferDeinitObligation m m' b b'

/-! ## Cycle and depth guard interface -/

/-- The abstract state of the open-container stack, outermost first.  The
source `Guard` maintains this stack plus the bucket chains that make repeated
identity checks exact (`dumps:868-927`). -/
structure GuardView where
  openKeys : List Nat

def GuardView.depth (g : GuardView) : Nat := g.openKeys.length

/-- Depth-before-cycle push ordering, matching `Guard.push` and D1's
`encodeRef`: at depth 1024 a container is refused before the cycle scan. -/
inductive GuardPushError where
  | depthExceeded
  | circularReference
deriving DecidableEq, Repr

def guardPush (g : GuardView) (key : Nat) : Except GuardPushError GuardView :=
  if g.depth ≥ 1024 then .error .depthExceeded
  else if key ∈ g.openKeys then .error .circularReference
  else .ok { openKeys := g.openKeys ++ [key] }

def guardPop (g : GuardView) : GuardView :=
  { openKeys := match g.openKeys.reverse with
      | _ :: rest => rest.reverse
      | [] => [] }

theorem guardPush_depth_before_cycle (g : GuardView) (key : Nat)
    (hdepth : g.depth ≥ 1024) :
    guardPush g key = .error .depthExceeded := by
  simp [guardPush, hdepth]

theorem guardPush_cycle (g : GuardView) (key : Nat)
    (hdepth : ¬ g.depth ≥ 1024) (hcyc : key ∈ g.openKeys) :
    guardPush g key = .error .circularReference := by
  simp [guardPush, hdepth, hcyc]

theorem guardPush_new (g : GuardView) (key : Nat)
    (hdepth : ¬ g.depth ≥ 1024) (hfresh : key ∉ g.openKeys) :
    ∃ g', guardPush g key = .ok g' ∧ g'.openKeys = g.openKeys ++ [key] := by
  refine ⟨{ openKeys := g.openKeys ++ [key] }, ?_, rfl⟩
  simp [guardPush, hdepth, hfresh]

theorem guardPop_push (g : GuardView) (key : Nat) :
    guardPop { openKeys := g.openKeys ++ [key] } = g := by
  simp [guardPop]

/-- The abstract guard contract: depth is checked before the cycle scan, a
repeat at admissible depth is a circular reference, and a fresh key appends to
the open stack. -/
def GuardPushContract : Prop :=
  (∀ g key, g.depth ≥ 1024 → guardPush g key = .error .depthExceeded) ∧
  (∀ g key, g.depth < 1024 → key ∈ g.openKeys →
    guardPush g key = .error .circularReference) ∧
  (∀ g key, g.depth < 1024 → key ∉ g.openKeys →
    ∃ g', guardPush g key = .ok g' ∧ g'.openKeys = g.openKeys ++ [key])

theorem guardPush_contract : GuardPushContract := by
  refine ⟨guardPush_depth_before_cycle, ?_, ?_⟩
  · intro g key hlt hcyc
    have hnd : ¬ g.depth ≥ 1024 := by omega
    exact guardPush_cycle g key hnd hcyc
  · intro g key hlt hfresh
    have hnd : ¬ g.depth ≥ 1024 := by omega
    exact guardPush_new g key hnd hfresh

theorem witness_guardPush :
    guardPush { openKeys := [] } 7 = .ok { openKeys := [7] } ∧
    guardPush { openKeys := [7] } 7 = .error .circularReference ∧
    guardPush { openKeys := List.replicate 1024 0 } 1 = .error .depthExceeded := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [guardPush, GuardView.depth]

/-! ## Ownership / adapter snapshot -/

/-- An owner-vtable contract for `Buffer.grow`/`release`: `grow` receives the
memory, preserves the first `len` bytes of the old heap span in the new live
writable span of capacity at least `newCap`, and fails with `none` otherwise;
`release` keeps well-formedness and leaves every foreign allocation intact.
This is the interface N4 must instantiate from the CPython bytes-resize/owner
contract. -/
structure OwnerContract
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem) : Prop where
  grow_live : ∀ m0 old len newCap p m1,
    m0.WF → grow m0 old len newCap = some (p, m1) →
      p.Live m1 ∧ p.width = 1 ∧ p.offset = 0 ∧ p.isConst = false
  grow_cap : ∀ m0 old len newCap p m1 c,
    m0.WF → grow m0 old len newCap = some (p, m1) →
      m1.cells p.prov.id = some c → c.gen = p.prov.gen ∧ c.extent ≥ newCap
  grow_prefix : ∀ m0 old len newCap p m1 q c0 c1 k,
    m0.WF → grow m0 old len newCap = some (p, m1) →
      old = some q → m0.cells q.prov.id = some c0 →
      m1.cells p.prov.id = some c1 → c0.gen = q.prov.gen →
      c1.gen = p.prov.gen → k < len →
        c1.bytes (p.offset + k) = c0.bytes (q.offset + k)
  release_live : ∀ m0 p m1,
    m0.WF → release m0 p = some m1 →
      m1.WF ∧ ∀ j c, j ≠ p.prov.id → m0.cells j = some c → m1.cells j = some c

/-- The release half of the adapter snapshot: each member occurrence is
decremented once, so an identity repeated `n` times loses `n` references and
remains the same live allocation (same owner, extent and generation). -/
structure SnapshotReleaseSpec (m m' : Mem) (members : List AllocId) : Prop where
  released : ∀ id, 0 < countRef id members →
    ∃ c c', m.cells id = some c ∧ m'.cells id = some c' ∧
      c'.owner = c.owner ∧ c.refs ≥ countRef id members ∧
      c'.refs = c.refs - countRef id members ∧
      c'.extent = c.extent ∧ c'.gen = c.gen

/-- The target contract for a supplied snapshot pair: a capture step retains
each member (`SnapshotSpec`) and the matching release step restores the
reference counts (`SnapshotReleaseSpec`). -/
def SnapshotTarget (snapshotOp : Mem → List AllocId → Option (Mem × Mem)) : Prop :=
  ∀ m members m1 m2, snapshotOp m members = some (m1, m2) →
    SnapshotSpec m m1 members ∧ SnapshotReleaseSpec m1 m2 members

/-- The adapter's `optionFromObject` result vocabulary
(`zigolean_json_ext.zig:1419-1450`): accepted bits reach `Options.fromBits`,
otherwise the TypeError `Invalid opts` is raised. -/
inductive AdapterOptionResult where
  | bits (value : Nat)
  | invalidOpts

/-- The relation between an adapter option-decoding result and its pure model:
accepted bits are handed to the source `Options.fromBits`, whose refinement is
proved in `OptionsSource`. -/
def AdapterOptionRefines (r : AdapterOptionResult)
    (model : Except DumpsError SourceOptions) : Prop :=
  match r with
  | .bits b => model = .ok (SourceOptions.fromBits b)
  | .invalidOpts => model = .error (DumpsError.unsupportedType "Invalid opts")

/-- The target contract for a supplied adapter option decoder and model
operation. -/
def AdapterOptionObligation
    (decodeOp : Option Nat → AdapterOptionResult)
    (modelOp : Option Nat → Except DumpsError SourceOptions) : Prop :=
  ∀ input, AdapterOptionRefines (decodeOp input) (modelOp input)

/-! ## The D3 closure register (not proved) -/

/-- The full encoder closure targets, parameterized by the source operations
that a future `BufferSource`/`GuardSource`/`AdapterSource` proof must define.
This structure is a register of obligations; it is not asserted and D3 remains
open until those source operations are supplied and every field is proved. -/
structure D3Obligations
    (ensureOp : Mem → BufferState → Nat → Option (Mem × BufferState))
    (deinitOp : Mem → BufferState → Option (Mem × BufferState))
    (snapshotOp : Mem → List AllocId → Option (Mem × Mem))
    (decodeOp : Option Nat → AdapterOptionResult)
    (decodeModel : Option Nat → Except DumpsError SourceOptions) : Prop where
  escapeTable : ∀ b : UInt8, (sourceEscapeRow b).length = 8
  escapeWriter : ∀ (m : Mem) (p : Ptr) (b : UInt8),
    m.WF → writeEscapePre m (p, b) →
      ∃ m', sourceWriteEscape m (p, b) = .ok (rowLen b) m' ∧ m'.WF
  optionsBits : ∀ bits : Nat,
    (SourceOptions.fromBits bits).toModel =
      Zjson.Python.Dumps.Options.ofBits bits
  bufferEnsure : BufferEnsureTarget ensureOp
  bufferDeinit : BufferDeinitTarget deinitOp
  guardPushContract : GuardPushContract
  snapshot : SnapshotTarget snapshotOp
  adapterOptions : AdapterOptionObligation decodeOp decodeModel

#print axioms guardPush_depth_before_cycle
#print axioms guardPush_cycle
#print axioms guardPush_new
#print axioms guardPop_push
#print axioms guardPush_contract
#print axioms witness_guardPush

end Zjson.Theory.ZigSubset.Encoder
