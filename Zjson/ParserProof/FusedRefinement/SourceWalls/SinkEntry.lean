/-
Sink entry and adapter source walls from `python/src/zigolean_sink.zig`.

The `sink.ensureEntryTable` row is closed below by an exact source pin, a
sequential denotation, and an explicit concurrent interleaving model covering
the acquire atomic load, the non-atomic extern `leanllvm_json_entry_table`
fill boundary, the release atomic store, happens-before visibility and the
data race on the shared `entry_table_fill` buffer when two fills execute
without a happens-before edge.  `sink.valueAtToken` is closed by the source-level
certificate in `SinkValueAtTokenClosure` over `SinkWalkRecursiveClosure`.  The
remaining sink entry and adapter slice is `sink.materializeWith`, with its
exact source anchor and blocker.  `sink.Ctx`, `sink.sinkFail`, and
`sink.materialize` are closed by `SourceClosure.SinkEntryClosures`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.Theory.ZigSubset.SourceClosure.AtomicClosure
import Zjson.ParserProof.FusedRefinement.SinkValueAtTokenClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Exact source pins for `sink.ensureEntryTable` -/

/-- Exact text of the extern fill declaration
(`python/src/zigolean_sink.zig:142`), sha256
`55238f9a9940958c4e081fac88f69760add02270402ccc38324ad032c4641579`. -/
def ensureEntryTableExternSourceText : String :=
  "extern fn leanllvm_json_entry_table(dst: [*]u32) void;\n"

def ensureEntryTableExternSha256 : String :=
  "55238f9a9940958c4e081fac88f69760add02270402ccc38324ad032c4641579"

/-- Exact text of `python/src/zigolean_sink.zig:174-182`, covering the two
module globals and the complete `ensureEntryTable` function, sha256
`a25aedae0447113ef702dde3c66a6c83a4264c90fd77ed7829d436f7a59323d0`. -/
def ensureEntryTableSourceText : String :=
  "var entry_table_ready: bool = false;\n" ++
  "var entry_table_fill: [256 * 8]u32 = undefined;\n" ++
  "\n" ++
  "fn ensureEntryTable() void {\n" ++
  "    if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {\n" ++
  "        leanllvm_json_entry_table(&entry_table_fill);\n" ++
  "        @atomicStore(bool, &entry_table_ready, true, .release);\n" ++
  "    }\n" ++
  "}\n"

def ensureEntryTableSha256 : String :=
  "a25aedae0447113ef702dde3c66a6c83a4264c90fd77ed7829d436f7a59323d0"

def ensureEntryTablePins : List SourcePin :=
  [ ⟨"sink.ensureEntryTable extern", "python/src/zigolean_sink.zig",
      142, 142, ensureEntryTableExternSourceText,
      ensureEntryTableExternSha256⟩,
    ⟨"sink.ensureEntryTable globals/function", "python/src/zigolean_sink.zig",
      174, 182, ensureEntryTableSourceText, ensureEntryTableSha256⟩ ]

private def ensureEntryTableDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem ensureEntryTablePins_count : ensureEntryTablePins.length = 2 := by
  decide

theorem ensureEntryTablePins_digests :
    ensureEntryTablePins.all
      (fun p => ensureEntryTableDigestShape p.sha256) = true := by
  decide

theorem ensureEntryTable_source_pin :
    ensureEntryTableSha256 =
        "a25aedae0447113ef702dde3c66a6c83a4264c90fd77ed7829d436f7a59323d0" ∧
      ensureEntryTableExternSha256 =
        "55238f9a9940958c4e081fac88f69760add02270402ccc38324ad032c4641579" ∧
      ensureEntryTableSha256.length = 64 ∧
      ensureEntryTableExternSha256.length = 64 := by
  decide

#eval do
  for p in ensureEntryTablePins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError
        s!"ensureEntryTable source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError
        s!"ensureEntryTable source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println
    s!"ensureEntryTable source pins: {ensureEntryTablePins.length} slices occur verbatim at their recorded line ranges"

/-! ## Globals, fill op, and sequential (externally serialized) denotation -/

/-- The 2048-entry `u32` fill buffer. -/
abbrev EntryTableFill := List UInt32

/-- The two module globals: the publication flag and the 2048-entry fill
buffer.  The source `undefined` initial contents are represented by an
arbitrary 2048-`u32` list; the function never reads them before the extern
fill. -/
structure EntryTableState where
  ready : Bool
  fill : List UInt32
deriving Repr, DecidableEq

/-- `256 * 8` entries in `entry_table_fill`. -/
def entryTableFillLen : Nat := 256 * 8

def entryTableInit (fill : List UInt32) : EntryTableState :=
  ⟨false, fill⟩

def entryTableInitZeros : EntryTableState :=
  ⟨false, List.replicate entryTableFillLen 0⟩

/-- The explicit `leanllvm_json_entry_table(&entry_table_fill)` extern
boundary over the 2048-entry buffer.  `fill` is the source's complete effect
on the shared `entry_table_fill` storage; the boundary is non-atomic and writes
every entry in `entryTableFillWriteSet`, so two calls touch the same locations.
Length preservation is part of the boundary contract. -/
structure EntryTableFillOp where
  fill : List UInt32 → List UInt32
  length_fill : ∀ xs, (fill xs).length = xs.length

/-- The non-atomic extern fill call's write footprint: all 2048 `u32` slots of
`entry_table_fill`. -/
def entryTableFillWriteSet : List Nat := List.range entryTableFillLen

theorem entryTableFillWriteSet_length :
    entryTableFillWriteSet.length = 2048 := by
  simp [entryTableFillWriteSet, entryTableFillLen]

theorem entryTableFillWriteSet_zero_mem :
    0 ∈ entryTableFillWriteSet := by
  simp [entryTableFillWriteSet, entryTableFillLen]

/-- One serialized call of the source body: the acquire load observes
`st.ready`; when ready is true the body skips both the extern fill and the
release store; otherwise the extern fill runs once and the release store sets
`ready := true`.  The second result component counts extern fill calls. -/
def ensureEntryTableStep (F : EntryTableFillOp) (st : EntryTableState) :
    EntryTableState × Nat :=
  if st.ready then
    (st, 0)
  else
    (⟨true, F.fill st.fill⟩, 1)

theorem ensureEntryTable_ready_true_noop (F : EntryTableFillOp)
    (st : EntryTableState) (hready : st.ready = true) :
    ensureEntryTableStep F st = (st, 0) := by
  simp [ensureEntryTableStep, hready]

theorem ensureEntryTable_ready_false_fill_store (F : EntryTableFillOp)
    (st : EntryTableState) (hready : st.ready = false) :
    ensureEntryTableStep F st = (⟨true, F.fill st.fill⟩, 1) := by
  simp [ensureEntryTableStep, hready]

theorem ensureEntryTable_ready_after (F : EntryTableFillOp)
    (st : EntryTableState) :
    (ensureEntryTableStep F st).1.ready = true := by
  unfold ensureEntryTableStep
  by_cases h : st.ready <;> simp [h]

theorem ensureEntryTable_idempotent (F : EntryTableFillOp)
    (st : EntryTableState) :
    (ensureEntryTableStep F (ensureEntryTableStep F st).1).1 =
        (ensureEntryTableStep F st).1 ∧
      (ensureEntryTableStep F (ensureEntryTableStep F st).1).2 = 0 := by
  have hready := ensureEntryTable_ready_after F st
  constructor
  · rw [ensureEntryTable_ready_true_noop F _ hready]
  · rw [ensureEntryTable_ready_true_noop F _ hready]

theorem ensureEntryTable_fill_length (F : EntryTableFillOp)
    (st : EntryTableState)
    (hst : st.fill.length = 2048) :
    (ensureEntryTableStep F st).1.fill.length = 2048 := by
  unfold ensureEntryTableStep
  by_cases h : st.ready
  · simp [h, hst]
  · simp [h, F.length_fill st.fill, hst]

theorem ensureEntryTable_init_ready_false (fill : List UInt32) :
    (entryTableInit fill).ready = false := rfl

theorem ensureEntryTable_initZeros_fill_length :
    entryTableInitZeros.fill.length = 2048 := by
  change (List.replicate (256 * 8) (0 : UInt32)).length = 2048
  rw [List.length_replicate]

/-- Serialized repeat of the source call: after the first completed call the
published flag is true and every later call is a no-op with zero extern fills. -/
def ensureEntryTableSeq (F : EntryTableFillOp) :
    Nat → EntryTableState → EntryTableState
  | 0, st => st
  | n + 1, st => ensureEntryTableSeq F n (ensureEntryTableStep F st).1

theorem ensureEntryTableSeq_ready_true (F : EntryTableFillOp)
    (fillVal : List UInt32) (n : Nat) :
    ensureEntryTableSeq F n ⟨true, fillVal⟩ = ⟨true, fillVal⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnoop := ensureEntryTable_ready_true_noop F ⟨true, fillVal⟩ rfl
      simp [ensureEntryTableSeq, hnoop, ih]

theorem ensureEntryTableSeq_succ_ready (F : EntryTableFillOp)
    (st : EntryTableState) (n : Nat) :
    (ensureEntryTableSeq F (n + 1) st).ready = true := by
  induction n generalizing st with
  | zero => exact ensureEntryTable_ready_after F st
  | succ n ih =>
      unfold ensureEntryTableSeq
      exact ih (ensureEntryTableStep F st).1

theorem ensureEntryTableSeq_positive (F : EntryTableFillOp)
    (initialFill : List UInt32) (n : Nat) (hn : 0 < n) :
    ensureEntryTableSeq F n (entryTableInit initialFill) =
      ⟨true, F.fill initialFill⟩ := by
  cases n with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          simp [ensureEntryTableSeq, ensureEntryTableStep, entryTableInit]
      | succ k =>
          change ensureEntryTableSeq F (k + 1)
            (ensureEntryTableStep F (entryTableInit initialFill)).1 =
              ⟨true, F.fill initialFill⟩
          have hstep : (ensureEntryTableStep F
              (entryTableInit initialFill)).1 = ⟨true, F.fill initialFill⟩ := by
            simp [ensureEntryTableStep, entryTableInit]
          rw [hstep]
          exact ensureEntryTableSeq_ready_true F (F.fill initialFill) (k + 1)

/-- Under the sequential (mutually excluded) execution order, a nonempty
batch of calls from the source initial state produces exactly one extern fill,
publishes `true`, and every later call is a no-op with zero extern fills. -/
theorem entryTable_serialized_safe (F : EntryTableFillOp)
    (initialFill : List UInt32) (n : Nat) (hn : 0 < n) :
    ensureEntryTableSeq F n (entryTableInit initialFill) =
        ⟨true, F.fill initialFill⟩ ∧
      (ensureEntryTableSeq F n (entryTableInit initialFill)).ready = true ∧
      ensureEntryTableStep F
          (ensureEntryTableSeq F n (entryTableInit initialFill)) =
        (ensureEntryTableSeq F n (entryTableInit initialFill), 0) := by
  have hseq := ensureEntryTableSeq_positive F initialFill n hn
  refine ⟨hseq, ?_, ?_⟩
  · rw [hseq]
  · rw [hseq]
    exact ensureEntryTable_ready_true_noop F ⟨true, F.fill initialFill⟩ rfl

/-- The source reads `entry_table_ready` with `.acquire` and writes `true`
with `.release`; the landed `AtomicClosure` denotations establish the
sequential atomic-load/store forms and the acquire/release ordering tags. -/
theorem ensureEntryTable_atomic_forms :
    (atomicLoadExprText =
      "@atomicLoad(bool, &entry_table_ready, .acquire)") ∧
    (atomicStoreExprText =
      "@atomicStore(bool, &entry_table_ready, true, .release)") ∧
    (atomicLoadSinkSourceText =
      "    if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {\n") ∧
    (atomicStoreSinkSourceText =
      "        @atomicStore(bool, &entry_table_ready, true, .release);\n") ∧
    (AtomicOrder.loadOK .acquire = true) ∧
    (AtomicOrder.storeOK .release = true) ∧
    (atomicElemOK Ty.bool = true) ∧
    atomicLoadProgram.wf = true ∧
    atomicStoreProgram.wf = true ∧
    (∀ init : Bool,
      runRaw atomicLoadProgram ExternOracle.never 32
          [.scalar (.bool init)] =
        (.ok (.scalar (.bool init)) (atomicLoadFinalState init) :
          Zjson.Theory.ZigSubset.RunRes) ∧
      runRaw atomicStoreProgram ExternOracle.never 32
          [.scalar (.bool init)] =
        (.ok (.scalar (.bool true)) (atomicStoreFinalState init) :
          Zjson.Theory.ZigSubset.RunRes)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, atomicLoad_program_wf,
    atomicStore_program_wf, ?_⟩
  intro init
  exact ⟨atomicLoad_program_denotation init,
    (atomicStore_program_denotation init).1⟩

/-! ## Concurrent interleaving model -/

/-- Per-thread program counter for `ensureEntryTable`: fresh, after the
acquire load observes false (`fillPending`), after the extern fill
(`storePending`), or completed. -/
inductive EntryTablePC where
  | start
  | fillPending
  | storePending
  | done
deriving DecidableEq, Repr

/-- A trace event: an acquire atomic load of `entry_table_ready` with its
observed value and the release store it synchronizes with (if any), the
non-atomic extern fill call, or a release atomic store of `true`. -/
inductive EntryTableEvent where
  | load (id : Nat) (value : Bool) (fromStore : Option Nat)
  | externFill (id : Nat)
  | storeTrue (id : Nat)
deriving DecidableEq, Repr

def EntryTableEvent.threadId : EntryTableEvent → Nat
  | .load id _ _ => id
  | .externFill id => id
  | .storeTrue id => id

/-- The shared non-atomic write footprint of an event.  An extern fill writes
every slot of `entry_table_fill`; the atomic events write no non-atomic slot. -/
def EntryTableEvent.fillWrites : EntryTableEvent → List Nat
  | .externFill _ => entryTableFillWriteSet
  | _ => []

/-- A concurrent machine state: the two globals, the per-thread program
counters, the thread set and the interleaved trace prefix. -/
structure EntryTableMachine where
  ready : Bool
  initialReady : Bool
  fill : EntryTableFill
  lastStore : Option Nat
  pcs : Nat → EntryTablePC
  active : List Nat
  events : List EntryTableEvent

def entryTableMachineInit (ids : List Nat) (initialReady : Bool)
    (initialFill : EntryTableFill) : EntryTableMachine :=
  { ready := initialReady, initialReady := initialReady,
    fill := initialFill, lastStore := none,
    pcs := fun _ => .start, active := ids, events := [] }

def entryTableSetPC (pcs : Nat → EntryTablePC) (id : Nat)
    (pc : EntryTablePC) : Nat → EntryTablePC :=
  fun x => if x = id then pc else pcs x

theorem entryTableSetPC_self (pcs : Nat → EntryTablePC) (id : Nat)
    (pc : EntryTablePC) :
    entryTableSetPC pcs id pc id = pc := by
  simp [entryTableSetPC]

theorem entryTableSetPC_ne (pcs : Nat → EntryTablePC) (id : Nat)
    (pc : EntryTablePC) {x : Nat} (h : x ≠ id) :
    entryTableSetPC pcs id pc x = pcs x := by
  simp [entryTableSetPC, h]

/-- One source-level step by one active thread:
* `loadTrue`/`loadFalse`: the acquire load reads the atomic flag; an observed
  `true` synchronizes with the release store recorded in `fromStore`.  With the
  source initial flag false, an acquire load without a happens-before edge may
  still read the initial `false` even after another thread's release store (a
  stale acquire load); `loadFalse` is therefore enabled whenever `ready` is
  false or `initialReady` is false, while an initially-true flag never admits
  a false load;
* `fillCall`: the non-atomic extern fill replaces the shared buffer;
* `storeTrue`: the release store publishes `true` and becomes the latest
  release store. -/
inductive EntryTableStep (F : EntryTableFillOp) :
    EntryTableMachine → EntryTableMachine → Prop where
  | loadTrue (m : EntryTableMachine) (id : Nat)
      (hmem : id ∈ m.active) (hpc : m.pcs id = .start)
      (hready : m.ready = true) :
      EntryTableStep F m
        { m with
          pcs := entryTableSetPC m.pcs id .done
          events := m.events ++ [EntryTableEvent.load id true m.lastStore] }
  | loadFalse (m : EntryTableMachine) (id : Nat)
      (hmem : id ∈ m.active) (hpc : m.pcs id = .start)
      (hready : m.ready = false ∨ m.initialReady = false) :
      EntryTableStep F m
        { m with
          pcs := entryTableSetPC m.pcs id .fillPending
          events := m.events ++ [EntryTableEvent.load id false none] }
  | fillCall (m : EntryTableMachine) (id : Nat)
      (hmem : id ∈ m.active) (hpc : m.pcs id = .fillPending) :
      EntryTableStep F m
        { m with
          fill := F.fill m.fill
          pcs := entryTableSetPC m.pcs id .storePending
          events := m.events ++ [EntryTableEvent.externFill id] }
  | storeTrue (m : EntryTableMachine) (id : Nat)
      (hmem : id ∈ m.active) (hpc : m.pcs id = .storePending) :
      EntryTableStep F m
        { m with
          ready := true
          lastStore := some id
          pcs := entryTableSetPC m.pcs id .done
          events := m.events ++ [EntryTableEvent.storeTrue id] }

inductive EntryTableSteps (F : EntryTableFillOp) :
    EntryTableMachine → EntryTableMachine → Prop where
  | refl (m : EntryTableMachine) : EntryTableSteps F m m
  | tail {m m' m'' : EntryTableMachine}
      (h : EntryTableSteps F m m')
      (s : EntryTableStep F m' m'') : EntryTableSteps F m m''

def EntryTableComplete (m : EntryTableMachine) : Prop :=
  ∀ id ∈ m.active, m.pcs id = .done

/-! ## Per-thread trace invariant -/

def EntryTableThreadEvents (events : List EntryTableEvent) (id : Nat) :
    List EntryTableEvent :=
  match events with
  | [] => []
  | e :: es =>
      if e.threadId = id then e :: EntryTableThreadEvents es id
      else EntryTableThreadEvents es id

theorem entryTableThreadEvents_append (events : List EntryTableEvent)
    (e : EntryTableEvent) (id : Nat) :
    EntryTableThreadEvents (events ++ [e]) id =
      EntryTableThreadEvents events id ++
        (if e.threadId = id then [e] else []) := by
  induction events with
  | nil => simp [EntryTableThreadEvents]
  | cons x xs ih =>
      by_cases hx : x.threadId = id
      · simp [EntryTableThreadEvents, hx, ih, List.cons_append]
      · simp [EntryTableThreadEvents, hx, ih, List.cons_append]

theorem entryTableThreadEvents_append_same (events : List EntryTableEvent)
    (e : EntryTableEvent) (id : Nat) (h : e.threadId = id) :
    EntryTableThreadEvents (events ++ [e]) id =
      EntryTableThreadEvents events id ++ [e] := by
  rw [entryTableThreadEvents_append]
  simp [h]

theorem entryTableThreadEvents_append_other (events : List EntryTableEvent)
    (e : EntryTableEvent) (id : Nat) (h : e.threadId ≠ id) :
    EntryTableThreadEvents (events ++ [e]) id =
      EntryTableThreadEvents events id := by
  rw [entryTableThreadEvents_append]
  simp [h]

theorem entryTableThreadEvents_subset (events : List EntryTableEvent)
    (id : Nat) (e : EntryTableEvent)
    (h : e ∈ EntryTableThreadEvents events id) : e ∈ events := by
  induction events with
  | nil => simp [EntryTableThreadEvents] at h
  | cons x xs ih =>
      by_cases hx : x.threadId = id
      · simp [EntryTableThreadEvents, hx] at h
        rcases h with h_eq | h_mem
        · subst h_eq; simp
        · exact List.mem_cons_of_mem _ (ih h_mem)
      · simp [EntryTableThreadEvents, hx] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem entryTableThreadEvents_mem_of_mem (events : List EntryTableEvent)
    (id : Nat) (e : EntryTableEvent)
    (he : e ∈ events) (hid : e.threadId = id) :
    e ∈ EntryTableThreadEvents events id := by
  induction events with
  | nil => simp at he
  | cons x xs ih =>
      by_cases hx : x.threadId = id
      · have hgoal : e ∈ x :: EntryTableThreadEvents xs id := by
          rcases List.mem_cons.mp he with h_eq | h_mem
          · rw [List.mem_cons]
            exact Or.inl h_eq
          · rw [List.mem_cons]
            exact Or.inr (ih h_mem)
        simpa [EntryTableThreadEvents, hx] using hgoal
      · have hmem : e ∈ EntryTableThreadEvents xs id := by
          apply ih
          rcases List.mem_cons.mp he with h_eq | h_mem
          · subst h_eq; exact (hx hid).elim
          · exact h_mem
        simpa [EntryTableThreadEvents, hx] using hmem

/-- Each thread's event subsequence is exactly the source program path implied
by its program counter: fresh has no events, `fillPending` has the false
acquire load, `storePending` has load then extern fill, and `done` has either
the true acquire load (observer) or load/fill/release store (filler). -/
def EntryTableThreadTrace (m : EntryTableMachine) (id : Nat) : Prop :=
  match m.pcs id with
  | .start => EntryTableThreadEvents m.events id = []
  | .fillPending =>
      EntryTableThreadEvents m.events id =
        [EntryTableEvent.load id false none]
  | .storePending =>
      EntryTableThreadEvents m.events id =
        [EntryTableEvent.load id false none, EntryTableEvent.externFill id]
  | .done =>
      (∃ fromStore : Option Nat,
        EntryTableThreadEvents m.events id =
          [EntryTableEvent.load id true fromStore]) ∨
      EntryTableThreadEvents m.events id =
        [EntryTableEvent.load id false none, EntryTableEvent.externFill id,
          EntryTableEvent.storeTrue id]

theorem entryTableThreadTrace_congr {m m' : EntryTableMachine} {x : Nat}
    (hpc : m'.pcs x = m.pcs x)
    (hev : EntryTableThreadEvents m'.events x =
      EntryTableThreadEvents m.events x)
    (htr : EntryTableThreadTrace m x) :
    EntryTableThreadTrace m' x := by
  unfold EntryTableThreadTrace at *
  rw [hpc, hev]
  exact htr

/-- Machine-wide invariant: exact per-thread traces; the atomic flag equals the
initial flag or `lastStore.isSome`; any recorded latest store has its fill and
store events in the trace; every event belongs to an active thread; a true
load's recorded store source has its release store and extern fill in the
trace; and under the false initial flag every true load carries a store
source. -/
def EntryTableMachineInvariant (initialReady : Bool)
    (m : EntryTableMachine) : Prop :=
  (∀ id ∈ m.active, EntryTableThreadTrace m id) ∧
  (m.ready = (initialReady || m.lastStore.isSome)) ∧
  (∀ s, m.lastStore = some s →
    EntryTableEvent.storeTrue s ∈ m.events ∧
      EntryTableEvent.externFill s ∈ m.events) ∧
  (∀ e ∈ m.events, e.threadId ∈ m.active) ∧
  (∀ id fromStore s,
    EntryTableEvent.load id true fromStore ∈ m.events →
      fromStore = some s →
        EntryTableEvent.storeTrue s ∈ m.events ∧
          EntryTableEvent.externFill s ∈ m.events) ∧
  (initialReady = false →
    ∀ id fromStore,
      EntryTableEvent.load id true fromStore ∈ m.events →
        fromStore.isSome = true)

theorem entryTableStep_preserves_invariant {F : EntryTableFillOp}
    {initialReady : Bool} {m m' : EntryTableMachine}
    (hs : EntryTableStep F m m')
    (hinv : EntryTableMachineInvariant initialReady m) :
    EntryTableMachineInvariant initialReady m' := by
  rcases hinv with ⟨htr, hreadyEq, hlastStore, hactive, hloadSrc, hfalseSome⟩
  cases hs with
  | loadTrue id hmem hpc hready =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxid : x = id
        · subst hxid
          have htrx : EntryTableThreadEvents m.events x = [] := by
            have h := htr x hmem
            unfold EntryTableThreadTrace at h
            rw [hpc] at h
            exact h
          have hev :
              EntryTableThreadEvents
                (m.events ++
                  [EntryTableEvent.load x true m.lastStore]) x =
                [EntryTableEvent.load x true m.lastStore] := by
            rw [entryTableThreadEvents_append_same _ _ x rfl]
            simp [htrx]
          unfold EntryTableThreadTrace
          simp only [entryTableSetPC_self, hev]
          exact Or.inl ⟨m.lastStore, rfl⟩
        · have hxact : x ∈ m.active := by simpa using hx
          apply entryTableThreadTrace_congr
          · exact entryTableSetPC_ne m.pcs id .done (x := x) hxid
          · rw [entryTableThreadEvents_append_other _ _ _
              (by simp [EntryTableEvent.threadId]; exact Ne.symm hxid)]
          · exact htr x hxact
      · simpa using hreadyEq
      · intro s hs'
        have hold := hlastStore s hs'
        refine ⟨List.mem_append.mpr (Or.inl hold.1),
          List.mem_append.mpr (Or.inl hold.2)⟩
      · intro e he
        rcases List.mem_append.mp he with h_old | h_new
        · exact hactive e h_old
        · simp only [List.mem_singleton] at h_new
          subst h_new
          exact hmem
      · intro x fromStore s hload hsome
        rcases List.mem_append.mp hload with h_old | h_new
        · rcases hloadSrc x fromStore s h_old hsome with ⟨hstore, hfill⟩
          exact ⟨List.mem_append.mpr (Or.inl hstore),
            List.mem_append.mpr (Or.inl hfill)⟩
        · simp only [List.mem_singleton] at h_new
          cases h_new
          have hls : m.lastStore = some s := hsome
          have hold := hlastStore s hls
          refine ⟨List.mem_append.mpr (Or.inl hold.1),
            List.mem_append.mpr (Or.inl hold.2)⟩
      · intro hfalse x fromStore hload
        rcases List.mem_append.mp hload with h_old | h_new
        · exact hfalseSome hfalse x fromStore h_old
        · simp only [List.mem_singleton] at h_new
          cases h_new
          have hreadyEq' := hreadyEq
          rw [hready] at hreadyEq'
          have hsome : m.lastStore.isSome = true := by
            simpa [hfalse] using hreadyEq'.symm
          exact hsome
  | loadFalse id hmem hpc hready =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxid : x = id
        · subst hxid
          have htrx : EntryTableThreadEvents m.events x = [] := by
            have h := htr x hmem
            unfold EntryTableThreadTrace at h
            rw [hpc] at h
            exact h
          have hev :
              EntryTableThreadEvents
                (m.events ++
                  [EntryTableEvent.load x false none]) x =
                [EntryTableEvent.load x false none] := by
            rw [entryTableThreadEvents_append_same _ _ x rfl]
            simp [htrx]
          unfold EntryTableThreadTrace
          simp only [entryTableSetPC_self, hev]
        · have hxact : x ∈ m.active := by simpa using hx
          apply entryTableThreadTrace_congr
          · exact entryTableSetPC_ne m.pcs id .fillPending (x := x) hxid
          · rw [entryTableThreadEvents_append_other _ _ _
              (by simp [EntryTableEvent.threadId]; exact Ne.symm hxid)]
          · exact htr x hxact
      · simpa using hreadyEq
      · intro s hs'
        have hold := hlastStore s hs'
        refine ⟨List.mem_append.mpr (Or.inl hold.1),
          List.mem_append.mpr (Or.inl hold.2)⟩
      · intro e he
        rcases List.mem_append.mp he with h_old | h_new
        · exact hactive e h_old
        · simp only [List.mem_singleton] at h_new
          subst h_new
          exact hmem
      · intro x fromStore s hload hsome
        rcases List.mem_append.mp hload with h_old | h_new
        · rcases hloadSrc x fromStore s h_old hsome with ⟨hstore, hfill⟩
          exact ⟨List.mem_append.mpr (Or.inl hstore),
            List.mem_append.mpr (Or.inl hfill)⟩
        · simp only [List.mem_singleton] at h_new
          cases h_new
      · intro hfalse x fromStore hload
        rcases List.mem_append.mp hload with h_old | h_new
        · exact hfalseSome hfalse x fromStore h_old
        · simp only [List.mem_singleton] at h_new
          cases h_new
  | fillCall id hmem hpc =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxid : x = id
        · subst hxid
          have hmemfill : EntryTableThreadEvents m.events x =
              [EntryTableEvent.load x false none] := by
            have h := htr x hmem
            unfold EntryTableThreadTrace at h
            rw [hpc] at h
            exact h
          have hev :
              EntryTableThreadEvents
                (m.events ++ [EntryTableEvent.externFill x]) x =
                [EntryTableEvent.load x false none,
                  EntryTableEvent.externFill x] := by
            rw [entryTableThreadEvents_append_same _ _ x rfl]
            simp [hmemfill]
          unfold EntryTableThreadTrace
          simp only [entryTableSetPC_self, hev]
        · have hxact : x ∈ m.active := by simpa using hx
          apply entryTableThreadTrace_congr
          · exact entryTableSetPC_ne m.pcs id .storePending (x := x) hxid
          · rw [entryTableThreadEvents_append_other _ _ _
              (by simp [EntryTableEvent.threadId]; exact Ne.symm hxid)]
          · exact htr x hxact
      · simpa using hreadyEq
      · intro s hs'
        have hold := hlastStore s hs'
        refine ⟨List.mem_append.mpr (Or.inl hold.1),
          List.mem_append.mpr (Or.inl hold.2)⟩
      · intro e he
        rcases List.mem_append.mp he with h_old | h_new
        · exact hactive e h_old
        · simp only [List.mem_singleton] at h_new
          subst h_new
          exact hmem
      · intro x fromStore s hload hsome
        rcases List.mem_append.mp hload with h_old | h_new
        · rcases hloadSrc x fromStore s h_old hsome with ⟨hstore, hfill⟩
          exact ⟨List.mem_append.mpr (Or.inl hstore),
            List.mem_append.mpr (Or.inl hfill)⟩
        · simp only [List.mem_singleton] at h_new
          cases h_new
      · intro hfalse x fromStore hload
        rcases List.mem_append.mp hload with h_old | h_new
        · exact hfalseSome hfalse x fromStore h_old
        · simp only [List.mem_singleton] at h_new
          cases h_new
  | storeTrue id hmem hpc =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxid : x = id
        · subst hxid
          have hmemfill : EntryTableThreadEvents m.events x =
              [EntryTableEvent.load x false none,
                EntryTableEvent.externFill x] := by
            have h := htr x hmem
            unfold EntryTableThreadTrace at h
            rw [hpc] at h
            exact h
          have hev :
              EntryTableThreadEvents
                (m.events ++ [EntryTableEvent.storeTrue x]) x =
                [EntryTableEvent.load x false none,
                  EntryTableEvent.externFill x,
                  EntryTableEvent.storeTrue x] := by
            rw [entryTableThreadEvents_append_same _ _ x rfl]
            simp [hmemfill]
          unfold EntryTableThreadTrace
          simp [entryTableSetPC_self, hev]
        · have hxact : x ∈ m.active := by simpa using hx
          apply entryTableThreadTrace_congr
          · exact entryTableSetPC_ne m.pcs id .done (x := x) hxid
          · rw [entryTableThreadEvents_append_other _ _ _
              (by simp [EntryTableEvent.threadId]; exact Ne.symm hxid)]
          · exact htr x hxact
      · simp
      · intro s hs'
        simp only [Option.some.injEq] at hs'
        subst hs'
        have hmemfill : EntryTableThreadEvents m.events id =
            [EntryTableEvent.load id false none,
              EntryTableEvent.externFill id] := by
          have h := htr id hmem
          unfold EntryTableThreadTrace at h
          rw [hpc] at h
          exact h
        have hfillInThreads :
            EntryTableEvent.externFill id ∈
              EntryTableThreadEvents m.events id := by
          rw [hmemfill]
          simp
        have hfillMem : EntryTableEvent.externFill id ∈ m.events :=
          entryTableThreadEvents_subset _ _ _ hfillInThreads
        refine ⟨?_, ?_⟩
        · exact List.mem_append.mpr (Or.inr (by simp))
        · exact List.mem_append.mpr (Or.inl hfillMem)
      · intro e he
        rcases List.mem_append.mp he with h_old | h_new
        · exact hactive e h_old
        · simp only [List.mem_singleton] at h_new
          subst h_new
          exact hmem
      · intro x fromStore s hload hsome
        rcases List.mem_append.mp hload with h_old | h_new
        · rcases hloadSrc x fromStore s h_old hsome with ⟨hstore, hfill⟩
          exact ⟨List.mem_append.mpr (Or.inl hstore),
            List.mem_append.mpr (Or.inl hfill)⟩
        · simp only [List.mem_singleton] at h_new
          cases h_new
      · intro hfalse x fromStore hload
        rcases List.mem_append.mp hload with h_old | h_new
        · exact hfalseSome hfalse x fromStore h_old
        · simp only [List.mem_singleton] at h_new
          cases h_new

theorem entryTableSteps_invariant {F : EntryTableFillOp}
    {initialReady : Bool} {ids : List Nat} {initialFill : EntryTableFill}
    {m : EntryTableMachine}
    (hsteps : EntryTableSteps F
      (entryTableMachineInit ids initialReady initialFill) m) :
    EntryTableMachineInvariant initialReady m := by
  induction hsteps with
  | refl =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro id _
        simp [EntryTableThreadTrace, EntryTableThreadEvents,
          entryTableMachineInit]
      · simp [entryTableMachineInit]
      · intro s hs
        simp [entryTableMachineInit] at hs
      · intro e he
        simp [entryTableMachineInit] at he
      · intro id fromStore s hload
        simp [entryTableMachineInit] at hload
      · intro hfalse id fromStore hload
        simp [entryTableMachineInit] at hload
  | tail _ s ih => exact entryTableStep_preserves_invariant s ih

theorem entryTableSteps_active_eq {F : EntryTableFillOp}
    {initialReady : Bool} {ids : List Nat} {initialFill : EntryTableFill}
    {m : EntryTableMachine}
    (hsteps : EntryTableSteps F
      (entryTableMachineInit ids initialReady initialFill) m) :
    m.active = ids := by
  induction hsteps with
  | refl => rfl
  | tail _ s ih =>
      cases s with
      | loadTrue _ _ _ _ => simpa using ih
      | loadFalse _ _ _ _ => simpa using ih
      | fillCall _ _ _ => simpa using ih
      | storeTrue _ _ _ => simpa using ih

theorem entryTableSteps_store_lastStore_isSome {F : EntryTableFillOp}
    {initialReady : Bool} {ids : List Nat} {initialFill : EntryTableFill}
    {m : EntryTableMachine}
    (hsteps : EntryTableSteps F
      (entryTableMachineInit ids initialReady initialFill) m)
    {s : Nat} (hs : EntryTableEvent.storeTrue s ∈ m.events) :
    m.lastStore.isSome = true := by
  induction hsteps with
  | refl =>
      simp [entryTableMachineInit] at hs
  | tail _ step ih =>
      cases step with
      | loadTrue id hmem hpc hready =>
          dsimp only at hs ⊢
          rcases List.mem_append.mp hs with h_old | h_new
          · simpa using ih h_old
          · simp only [List.mem_singleton] at h_new
            cases h_new
      | loadFalse id hmem hpc hready =>
          dsimp only at hs ⊢
          rcases List.mem_append.mp hs with h_old | h_new
          · simpa using ih h_old
          · simp only [List.mem_singleton] at h_new
            cases h_new
      | fillCall id hmem hpc =>
          dsimp only at hs ⊢
          rcases List.mem_append.mp hs with h_old | h_new
          · simpa using ih h_old
          · simp only [List.mem_singleton] at h_new
            cases h_new
      | storeTrue id hmem hpc =>
          dsimp only at hs ⊢
          rcases List.mem_append.mp hs with h_old | h_new
          · simp
          · simp

/-! ## Happens-before, visibility and data-race semantics -/

def EntryTableEvent.isPO : EntryTableEvent → EntryTableEvent → Prop
  | .load id false _, .externFill id' => id = id'
  | .externFill id, .storeTrue id' => id = id'
  | _, _ => False

def EntryTableEvent.isSW : EntryTableEvent → EntryTableEvent → Prop
  | .storeTrue s, .load _ true (some s') => s = s'
  | _, _ => False

inductive EntryTableHB (events : List EntryTableEvent) :
    EntryTableEvent → EntryTableEvent → Prop where
  | refl {e} (he : e ∈ events) : EntryTableHB events e e
  | po {e1 e2} (h1 : e1 ∈ events) (h2 : e2 ∈ events)
      (h : e1.isPO e2) : EntryTableHB events e1 e2
  | sw {e1 e2} (h1 : e1 ∈ events) (h2 : e2 ∈ events)
      (h : e1.isSW e2) : EntryTableHB events e1 e2
  | trans {e1 e2 e3} (h12 : EntryTableHB events e1 e2)
      (h23 : EntryTableHB events e2 e3) : EntryTableHB events e1 e3

/-- Events reachable from a fill of thread `a`: the fill itself, that thread's
release store, or an observer acquire load that synchronized with `a`'s
release store. -/
def EntryTableEvent.fromFillAhead (e : EntryTableEvent) (a : Nat) : Prop :=
  match e with
  | .externFill id => id = a
  | .storeTrue id => id = a
  | .load _ true (some s) => s = a
  | _ => False

theorem entryTable_fromFillAhead_po {a : Nat} {e1 e2 : EntryTableEvent}
    (h1 : e1.fromFillAhead a) (h2 : e1.isPO e2) :
    e2.fromFillAhead a := by
  cases e1 with
  | load id v fs =>
      cases v <;> cases fs <;> cases e2 <;>
        simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isPO] at h1 h2 ⊢
  | externFill id =>
      cases e2 <;>
        simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isPO] at h1 h2 ⊢
      exact h2.symm.trans h1
  | storeTrue id =>
      cases e2 <;>
        simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isPO] at h1 h2 ⊢

theorem entryTable_fromFillAhead_sw {a : Nat} {e1 e2 : EntryTableEvent}
    (h1 : e1.fromFillAhead a) (h2 : e1.isSW e2) :
    e2.fromFillAhead a := by
  cases e1 with
  | load id v fs =>
      cases v <;> cases fs <;> cases e2 <;>
        simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢
  | externFill id =>
      cases e2 <;>
        simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢
  | storeTrue id =>
      cases e2 with
      | load id' v' fs' =>
          cases v' with
          | false =>
              simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢
          | true =>
              cases fs' with
              | none =>
                  simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢
              | some s' =>
                  simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢
                  exact h2.symm.trans h1
      | externFill id' =>
          simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢
      | storeTrue id' =>
          simp [EntryTableEvent.fromFillAhead, EntryTableEvent.isSW] at h1 h2 ⊢

theorem entryTable_fromFillAhead_hb {events : List EntryTableEvent}
    {e1 e2 : EntryTableEvent}
    (h : EntryTableHB events e1 e2) :
    ∀ {a : Nat}, e1.fromFillAhead a → e2.fromFillAhead a := by
  induction h with
  | refl _ => intro a h1; exact h1
  | po _ _ hpo => intro a h1; exact entryTable_fromFillAhead_po h1 hpo
  | sw _ _ hsw => intro a h1; exact entryTable_fromFillAhead_sw h1 hsw
  | trans _ _ ih12 ih23 =>
      intro a h1
      exact ih23 (ih12 h1)

theorem entryTable_fill_hb_fill_eq {events : List EntryTableEvent}
    {a b : Nat}
    (h : EntryTableHB events
      (EntryTableEvent.externFill a) (EntryTableEvent.externFill b)) :
    b = a := by
  have hfa : EntryTableEvent.fromFillAhead
      (EntryTableEvent.externFill b) a :=
    entryTable_fromFillAhead_hb (events := events) h (a := a)
      (by simp [EntryTableEvent.fromFillAhead])
  simpa [EntryTableEvent.fromFillAhead] using hfa

/-- Conflicting non-atomic writes to the same `entry_table_fill` slot by two
threads, unordered by happens-before. -/
def EntryTableRace (events : List EntryTableEvent) : Prop :=
  ∃ (e1 e2 : EntryTableEvent) (i : Nat),
    e1 ∈ events ∧ e2 ∈ events ∧
    e1.threadId ≠ e2.threadId ∧
    i ∈ e1.fillWrites ∧ i ∈ e2.fillWrites ∧
    ¬ EntryTableHB events e1 e2 ∧
    ¬ EntryTableHB events e2 e1

/-- Two extern fill calls by distinct threads race on every slot of the shared
`entry_table_fill` buffer, because no happens-before edge can order two fill
events of different threads (the only synchronization edge targets an observer
acquire load, which has no fill). -/
theorem entryTable_race_of_two_fills {events : List EntryTableEvent}
    {a b : Nat} (hne : a ≠ b)
    (ha : EntryTableEvent.externFill a ∈ events)
    (hb : EntryTableEvent.externFill b ∈ events) :
    EntryTableRace events := by
  refine ⟨EntryTableEvent.externFill a, EntryTableEvent.externFill b, 0,
    ha, hb, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [EntryTableEvent.threadId] using hne
  · simpa [EntryTableEvent.fillWrites] using entryTableFillWriteSet_zero_mem
  · simpa [EntryTableEvent.fillWrites] using entryTableFillWriteSet_zero_mem
  · intro h
    exact hne (entryTable_fill_hb_fill_eq h).symm
  · intro h
    exact hne (entryTable_fill_hb_fill_eq h)

theorem entryTable_race_implies_two_fills {events : List EntryTableEvent}
    (hr : EntryTableRace events) :
    ∃ a b : Nat, a ≠ b ∧
      EntryTableEvent.externFill a ∈ events ∧
      EntryTableEvent.externFill b ∈ events := by
  rcases hr with ⟨e1, e2, i, h1mem, h2mem, hne, h1w, h2w, _, _⟩
  cases e1 with
  | load _ _ _ => simp [EntryTableEvent.fillWrites] at h1w
  | storeTrue _ => simp [EntryTableEvent.fillWrites] at h1w
  | externFill a =>
      cases e2 with
      | load _ _ _ => simp [EntryTableEvent.fillWrites] at h2w
      | storeTrue _ => simp [EntryTableEvent.fillWrites] at h2w
      | externFill b =>
          refine ⟨a, b, ?_, h1mem, h2mem⟩
          simpa [EntryTableEvent.threadId] using hne

/-- Release/acquire visibility: a true acquire load records the release store
it synchronizes with; the producer's extern fill is happens-before the
consumer's load and every event happens-after that load. -/
theorem entryTable_true_load_visibility {events : List EntryTableEvent}
    {id s : Nat} (hload : EntryTableEvent.load id true (some s) ∈ events)
    (hfill : EntryTableEvent.externFill s ∈ events)
    (hstore : EntryTableEvent.storeTrue s ∈ events) :
    EntryTableHB events (EntryTableEvent.externFill s)
        (EntryTableEvent.load id true (some s)) ∧
      ∀ e : EntryTableEvent,
        EntryTableHB events (EntryTableEvent.load id true (some s)) e →
        EntryTableHB events (EntryTableEvent.externFill s) e := by
  have hfillStore : EntryTableHB events
      (EntryTableEvent.externFill s) (EntryTableEvent.storeTrue s) :=
    EntryTableHB.po hfill hstore (by simp [EntryTableEvent.isPO])
  have hstoreLoad : EntryTableHB events
      (EntryTableEvent.storeTrue s)
      (EntryTableEvent.load id true (some s)) :=
    EntryTableHB.sw hstore hload (by simp [EntryTableEvent.isSW])
  have hvis := EntryTableHB.trans hfillStore hstoreLoad
  exact ⟨hvis, fun e he => EntryTableHB.trans hvis he⟩

/-! ## Reachable-execution classification and witnesses -/

/-- A reachable state with initial flag true only ever executes acquire loads:
no thread enters the fill or store phase, so there is no fill, no store, no
non-atomic fill access and no race. -/
theorem entryTable_initialReady_true_reachable {F : EntryTableFillOp}
    {ids : List Nat} {initialFill : EntryTableFill}
    {m : EntryTableMachine}
    (hsteps : EntryTableSteps F
      (entryTableMachineInit ids true initialFill) m) :
    m.ready = true ∧ m.initialReady = true ∧ m.lastStore = none ∧
      (∀ id ∈ m.active,
        m.pcs id = .start ∨ m.pcs id = .done) ∧
      (∀ e ∈ m.events,
        ∃ id fromStore, e = EntryTableEvent.load id true fromStore) ∧
      (∀ e ∈ m.events, e.threadId ∈ m.active) := by
  induction hsteps with
  | refl =>
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro id _; left; rfl
      · intro e he; simp [entryTableMachineInit] at he
      · intro e he; simp [entryTableMachineInit] at he
  | tail hstep s ih =>
      obtain ⟨hready, hinitial, hlast, hpcs, hev, hact⟩ := ih
      cases s with
      | loadTrue id hmem hpc hready' =>
          refine ⟨hready, hinitial, hlast, ?_, ?_, ?_⟩
          · intro x hx
            by_cases hxid : x = id
            · subst hxid
              right
              simp [entryTableSetPC_self]
            · rcases hpcs x (by simpa using hx) with h | h
              · left
                simpa [entryTableSetPC_ne _ id .done (x := x) hxid] using h
              · right
                simpa [entryTableSetPC_ne _ id .done (x := x) hxid] using h
          · intro e he
            rcases List.mem_append.mp he with h_old | h_new
            · exact hev e h_old
            · simp only [List.mem_singleton] at h_new
              exact ⟨id, _, h_new⟩
          · intro e he
            rcases List.mem_append.mp he with h_old | h_new
            · exact hact e h_old
            · simp only [List.mem_singleton] at h_new
              rw [h_new]
              exact hmem
      | loadFalse id hmem hpc hfalse =>
          rcases hfalse with hfalse | hfalse
          · rw [hready] at hfalse
            cases hfalse
          · rw [hinitial] at hfalse
            cases hfalse
      | fillCall id hmem hpc =>
          rcases hpcs id hmem with h | h <;> rw [h] at hpc <;> cases hpc
      | storeTrue id hmem hpc =>
          rcases hpcs id hmem with h | h <;> rw [h] at hpc <;> cases hpc

/-- Fill-update invariant: the shared buffer equals `F.fill` applied in trace
order to the initial buffer. -/
def entryTableApplyFills (F : EntryTableFillOp) (initial : List UInt32) :
    List EntryTableEvent → List UInt32
  | [] => initial
  | e :: es =>
      match e with
      | EntryTableEvent.externFill _ =>
          entryTableApplyFills F (F.fill initial) es
      | _ => entryTableApplyFills F initial es

theorem entryTableApplyFills_append (F : EntryTableFillOp)
    (initial : List UInt32) (events : List EntryTableEvent)
    (e : EntryTableEvent) :
    entryTableApplyFills F initial (events ++ [e]) =
      match e with
      | EntryTableEvent.externFill _ =>
          F.fill (entryTableApplyFills F initial events)
      | _ => entryTableApplyFills F initial events := by
  induction events generalizing initial with
  | nil =>
      cases e <;> rfl
  | cons x xs ih =>
      cases x with
      | load _ _ _ => simpa [entryTableApplyFills] using ih initial
      | storeTrue _ => simpa [entryTableApplyFills] using ih initial
      | externFill _ => simpa [entryTableApplyFills] using ih (F.fill initial)

def entryTableFillEvents : List EntryTableEvent → List EntryTableEvent
  | [] => []
  | e :: es =>
      match e with
      | EntryTableEvent.externFill _ => e :: entryTableFillEvents es
      | _ => entryTableFillEvents es

theorem entryTableApplyFills_eq_fillEvents (F : EntryTableFillOp)
    (initial : List UInt32) (events : List EntryTableEvent) :
    entryTableApplyFills F initial events =
      entryTableApplyFills F initial (entryTableFillEvents events) := by
  induction events generalizing initial with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | load _ _ _ =>
          simpa [entryTableApplyFills, entryTableFillEvents] using ih initial
      | storeTrue _ =>
          simpa [entryTableApplyFills, entryTableFillEvents] using ih initial
      | externFill _ =>
          simpa [entryTableApplyFills, entryTableFillEvents]
            using ih (F.fill initial)

theorem entryTableFillEvents_eq_threadEvents (events : List EntryTableEvent)
    (s : Nat)
    (honly : ∀ e ∈ events, ∀ id : Nat,
      e = EntryTableEvent.externFill id → id = s) :
    entryTableFillEvents events =
      entryTableFillEvents (EntryTableThreadEvents events s) := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
      have ih' := ih (fun e he id h =>
        honly e (List.mem_cons_of_mem x he) id h)
      by_cases hx : x.threadId = s
      · cases x with
        | load id v fs =>
            simpa [EntryTableThreadEvents, hx, entryTableFillEvents] using ih'
        | storeTrue id =>
            simpa [EntryTableThreadEvents, hx, entryTableFillEvents] using ih'
        | externFill id =>
            have hid : id = s :=
              honly (EntryTableEvent.externFill id) (by simp) id rfl
            subst hid
            simpa [EntryTableThreadEvents, hx, entryTableFillEvents] using ih'
      · cases x with
        | load id v fs =>
            simpa [EntryTableThreadEvents, hx, entryTableFillEvents] using ih'
        | storeTrue id =>
            simpa [EntryTableThreadEvents, hx, entryTableFillEvents] using ih'
        | externFill id =>
            have hid : id = s :=
              honly (EntryTableEvent.externFill id) (by simp) id rfl
            exact (hx (by rw [hid]; rfl)).elim

theorem entryTableSteps_fill_invariant {F : EntryTableFillOp}
    {ids : List Nat} {initialReady : Bool} {initialFill : EntryTableFill}
    {m : EntryTableMachine}
    (hsteps : EntryTableSteps F
      (entryTableMachineInit ids initialReady initialFill) m) :
    m.fill = entryTableApplyFills F initialFill m.events := by
  induction hsteps with
  | refl => simp [entryTableMachineInit, entryTableApplyFills]
  | tail _ s ih =>
      cases s with
      | loadTrue _ _ _ _ =>
          dsimp only
          rw [entryTableApplyFills_append]
          simpa [entryTableApplyFills] using ih
      | loadFalse _ _ _ _ =>
          dsimp only
          rw [entryTableApplyFills_append]
          simpa [entryTableApplyFills] using ih
      | fillCall id _ _ =>
          dsimp only
          rw [entryTableApplyFills_append]
          simp only [entryTableApplyFills]
          rw [ih]
      | storeTrue _ _ _ =>
          dsimp only
          rw [entryTableApplyFills_append]
          simpa [entryTableApplyFills] using ih

theorem nodup_filter_bool {α : Type} (p : α → Bool) {l : List α}
    (h : l.Nodup) : (l.filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist h

def EntryTableFillerIds (m : EntryTableMachine) : List Nat :=
  m.active.filter (fun id =>
    decide (EntryTableThreadEvents m.events id =
      [EntryTableEvent.load id false none,
        EntryTableEvent.externFill id,
        EntryTableEvent.storeTrue id]))

theorem entryTableFillerIds_mem {m : EntryTableMachine} {id : Nat} :
    id ∈ EntryTableFillerIds m ↔
      id ∈ m.active ∧
        EntryTableThreadEvents m.events id =
          [EntryTableEvent.load id false none,
            EntryTableEvent.externFill id,
            EntryTableEvent.storeTrue id] := by
  simp [EntryTableFillerIds]

theorem entryTableFillerIds_active {m : EntryTableMachine} {id : Nat}
    (h : id ∈ EntryTableFillerIds m) : id ∈ m.active :=
  (entryTableFillerIds_mem.mp h).1

theorem entryTableFillerIds_fill_mem {m : EntryTableMachine} {id : Nat}
    (h : id ∈ EntryTableFillerIds m) :
    EntryTableEvent.externFill id ∈ m.events := by
  have htrace := (entryTableFillerIds_mem.mp h).2
  have hin : EntryTableEvent.externFill id ∈
      EntryTableThreadEvents m.events id := by
    rw [htrace]
    simp
  exact entryTableThreadEvents_subset _ _ _ hin

theorem entryTableFillerIds_store_mem {m : EntryTableMachine} {id : Nat}
    (h : id ∈ EntryTableFillerIds m) :
    EntryTableEvent.storeTrue id ∈ m.events := by
  have htrace := (entryTableFillerIds_mem.mp h).2
  have hin : EntryTableEvent.storeTrue id ∈
      EntryTableThreadEvents m.events id := by
    rw [htrace]
    simp
  exact entryTableThreadEvents_subset _ _ _ hin

theorem entryTableComplete_done_cases {m : EntryTableMachine} {id : Nat}
    (htr : EntryTableThreadTrace m id) (hpc : m.pcs id = .done) :
    (∃ fs : Option Nat,
      EntryTableThreadEvents m.events id =
        [EntryTableEvent.load id true fs]) ∨
    EntryTableThreadEvents m.events id =
      [EntryTableEvent.load id false none, EntryTableEvent.externFill id,
        EntryTableEvent.storeTrue id] := by
  unfold EntryTableThreadTrace at htr
  rw [hpc] at htr
  exact htr

theorem entryTableComplete_fill_mem_fillerIds {initialReady : Bool}
    {m : EntryTableMachine}
    (hinv : EntryTableMachineInvariant initialReady m)
    (hcomplete : EntryTableComplete m)
    {a : Nat} (ha : EntryTableEvent.externFill a ∈ m.events) :
    a ∈ EntryTableFillerIds m := by
  rcases hinv with ⟨htr, _, _, hactive, _, _⟩
  have hact : a ∈ m.active := by
    have h := hactive _ ha
    simpa [EntryTableEvent.threadId] using h
  have htrace := htr a hact
  have hpc := hcomplete a hact
  rcases entryTableComplete_done_cases htrace hpc with ⟨fs, hobs⟩ | hfill
  · have hin : EntryTableEvent.externFill a ∈
        EntryTableThreadEvents m.events a :=
      entryTableThreadEvents_mem_of_mem _ _ _ ha rfl
    rw [hobs] at hin
    simp at hin
  · rw [entryTableFillerIds_mem]
    exact ⟨hact, hfill⟩

theorem entryTableComplete_initialReady_false_fillers_nonempty
    {m : EntryTableMachine}
    (hinv : EntryTableMachineInvariant false m)
    (hcomplete : EntryTableComplete m)
    (hnonempty : m.active ≠ []) :
    EntryTableFillerIds m ≠ [] := by
  intro hempty
  rcases hinv with ⟨htr, _, _, hactive, hloadSrc, hfalseSome⟩
  cases hlist : m.active with
  | nil => exact hnonempty hlist
  | cons a rest =>
      have hact : a ∈ m.active := by simp [hlist]
      have htrace := htr a hact
      have hpc := hcomplete a hact
      rcases entryTableComplete_done_cases htrace hpc with ⟨fs, hobs⟩ | hfill
      · have hload : EntryTableEvent.load a true fs ∈ m.events := by
          have hin : EntryTableEvent.load a true fs ∈
              EntryTableThreadEvents m.events a := by
            rw [hobs]; simp
          exact entryTableThreadEvents_subset _ _ _ hin
        have hsome := hfalseSome rfl a fs hload
        cases fs with
        | none => simp at hsome
        | some s =>
            obtain ⟨hstore, hfillEv⟩ := hloadSrc a (some s) s hload rfl
            have hsact : s ∈ m.active := by
              have h := hactive _ hfillEv
              simpa [EntryTableEvent.threadId] using h
            have hstTrace := htr s hsact
            have hstpc := hcomplete s hsact
            rcases entryTableComplete_done_cases hstTrace hstpc with
              ⟨fs2, hobs2⟩ | hfill2
            · have hin : EntryTableEvent.storeTrue s ∈
                  EntryTableThreadEvents m.events s :=
                entryTableThreadEvents_mem_of_mem _ _ _ hstore rfl
              rw [hobs2] at hin
              simp at hin
            · have hmem := entryTableFillerIds_mem.mpr ⟨hsact, hfill2⟩
              rw [hempty] at hmem
              simp at hmem
      · have hmem := entryTableFillerIds_mem.mpr ⟨hact, hfill⟩
        rw [hempty] at hmem
        simp at hmem

/-- Complete concurrent execution classification over arbitrary thread sets:
with the source initial flag false and at least one active call, the run
publishes `true`; its filler set is a duplicate-free nonempty subset of the
active threads; and exactly one of the following holds:

* one filler thread `s`: no data race, every true acquire load carries the
  source store `s`, and the producer's extern fill is happens-before every
  observer's acquire load (and transitively before anything after it);
* at least two distinct filler threads: the two non-atomic extern fills
  conflict on the shared `entry_table_fill` buffer with no happens-before
  edge between them, i.e. a data race.

The classification quantifies over every reachable complete trace, including
stale acquire loads that read the initial `false` after another thread's
release store (those loads become additional fillers and are classified in the
race branch, as witnessed by `witness_entryTable_stale_load_race`). -/
theorem entryTable_concurrent_complete_classification
    {F : EntryTableFillOp} {ids : List Nat} {initialFill : EntryTableFill}
    {m : EntryTableMachine}
    (hsteps : EntryTableSteps F
      (entryTableMachineInit ids false initialFill) m)
    (hcomplete : EntryTableComplete m)
    (hnonempty : m.active ≠ [])
    (hids : ids.Nodup) :
    m.ready = true ∧
      (EntryTableFillerIds m).Nodup ∧
      EntryTableFillerIds m ≠ [] ∧
      ((∃ s : Nat, EntryTableFillerIds m = [s] ∧
          m.fill = F.fill initialFill ∧
          ¬ EntryTableRace m.events ∧
          (∀ t fromStore,
            EntryTableEvent.load t true fromStore ∈ m.events →
              fromStore = some s) ∧
          (∀ t,
            EntryTableEvent.load t true (some s) ∈ m.events →
              EntryTableHB m.events (EntryTableEvent.externFill s)
                  (EntryTableEvent.load t true (some s)) ∧
                ∀ e : EntryTableEvent,
                  EntryTableHB m.events
                      (EntryTableEvent.load t true (some s)) e →
                    EntryTableHB m.events
                      (EntryTableEvent.externFill s) e)) ∨
        (∃ a b : Nat,
          a ∈ EntryTableFillerIds m ∧
            b ∈ EntryTableFillerIds m ∧
            a ≠ b ∧ EntryTableRace m.events)) := by
  have hinv := entryTableSteps_invariant hsteps
  have hinvFull := hinv
  have hactiveEq := entryTableSteps_active_eq hsteps
  have hnd : (EntryTableFillerIds m).Nodup := by
    unfold EntryTableFillerIds
    exact nodup_filter_bool _ (by simpa [hactiveEq] using hids)
  have hnon : EntryTableFillerIds m ≠ [] :=
    entryTableComplete_initialReady_false_fillers_nonempty hinv hcomplete hnonempty
  have hready : m.ready = true := by
    cases hfillids : EntryTableFillerIds m with
    | nil => exact absurd hfillids hnon
    | cons s rest =>
        have hs : s ∈ EntryTableFillerIds m := by
          rw [hfillids]; simp
        have hstore := entryTableFillerIds_store_mem hs
        have hsome := entryTableSteps_store_lastStore_isSome hsteps hstore
        have hreadyEq := hinv.2.1
        rw [hreadyEq]
        simp [hsome]
  refine ⟨hready, hnd, hnon, ?_⟩
  rcases hinv with ⟨htr, hreadyEq, hlastStore, hactive, hloadSrc, hfalseSome⟩
  cases hfillids : EntryTableFillerIds m with
  | nil => exact absurd hfillids hnon
  | cons s rest =>
      cases rest with
      | nil =>
          have hsingle : EntryTableFillerIds m = [s] := by rw [hfillids]
          have hnoRace : ¬ EntryTableRace m.events := by
            intro hr
            obtain ⟨a, b, hne, ha, hb⟩ := entryTable_race_implies_two_fills hr
            have hamem := entryTableComplete_fill_mem_fillerIds hinvFull hcomplete ha
            have hbmem := entryTableComplete_fill_mem_fillerIds hinvFull hcomplete hb
            rw [hsingle] at hamem hbmem
            simp only [List.mem_singleton] at hamem hbmem
            exact hne (hamem.trans hbmem.symm)
          have hfrom : ∀ t fromStore,
              EntryTableEvent.load t true fromStore ∈ m.events →
                fromStore = some s := by
            intro t fromStore hload
            have hsome := hfalseSome rfl t fromStore hload
            cases fromStore with
            | none => simp at hsome
            | some u =>
                obtain ⟨hstore, hfill⟩ :=
                  hloadSrc t (some u) u hload rfl
                have hu := entryTableComplete_fill_mem_fillerIds hinvFull hcomplete hfill
                rw [hsingle] at hu
                simp only [List.mem_singleton] at hu
                rw [hu]
          have hsMem : s ∈ EntryTableFillerIds m := by
            rw [hsingle]; simp
          have hfillS := entryTableFillerIds_fill_mem hsMem
          have hstoreS := entryTableFillerIds_store_mem hsMem
          have htraceS := (entryTableFillerIds_mem.mp hsMem).2
          have honly : ∀ e ∈ m.events, ∀ id : Nat,
              e = EntryTableEvent.externFill id → id = s := by
            intro e he id hid
            subst hid
            have hmem :=
              entryTableComplete_fill_mem_fillerIds hinvFull hcomplete he
            rw [hsingle] at hmem
            simpa using hmem
          have hfillList : entryTableFillEvents m.events =
              [EntryTableEvent.externFill s] := by
            rw [entryTableFillEvents_eq_threadEvents m.events s honly, htraceS]
            rfl
          have hfillFinal : m.fill = F.fill initialFill := by
            rw [entryTableSteps_fill_invariant hsteps]
            rw [entryTableApplyFills_eq_fillEvents]
            rw [hfillList]
            rfl
          have hvis : ∀ t,
              EntryTableEvent.load t true (some s) ∈ m.events →
                EntryTableHB m.events (EntryTableEvent.externFill s)
                    (EntryTableEvent.load t true (some s)) ∧
                  ∀ e : EntryTableEvent,
                    EntryTableHB m.events
                        (EntryTableEvent.load t true (some s)) e →
                      EntryTableHB m.events
                        (EntryTableEvent.externFill s) e := by
            intro t hload
            exact entryTable_true_load_visibility
              (events := m.events) (id := t) (s := s) hload hfillS hstoreS
          left
          exact ⟨s, rfl, hfillFinal, hnoRace, hfrom, hvis⟩
      | cons t rest' =>
          have hnd' := hnd
          rw [hfillids] at hnd'
          rw [List.nodup_cons] at hnd'
          have hst : s ≠ t := by
            intro h
            subst h
            exact hnd'.1 (by simp)
          have hsMem : s ∈ EntryTableFillerIds m := by
            rw [hfillids]; simp
          have htMem : t ∈ EntryTableFillerIds m := by
            rw [hfillids]; simp
          have hrace := entryTable_race_of_two_fills hst
            (entryTableFillerIds_fill_mem hsMem)
            (entryTableFillerIds_fill_mem htMem)
          right
          exact ⟨s, t, by simp, by simp, hst, hrace⟩

/-- Non-vacuity witnesses for the sequential model. -/
def sampleFillOp : EntryTableFillOp where
  fill := fun xs => List.replicate xs.length 0xA5A5A5A5
  length_fill := by intro xs; simp

theorem sampleFillOp_fill_eq (xs : List UInt32) :
    sampleFillOp.fill xs = List.replicate xs.length 0xA5A5A5A5 := rfl

theorem sampleFillOp_length (xs : List UInt32) :
    (sampleFillOp.fill xs).length = xs.length := by
  rw [sampleFillOp_fill_eq, List.length_replicate]

def entryTableReadyState : EntryTableState :=
  { entryTableInitZeros with ready := true }

theorem witness_ensureEntryTable_ready_false :
    entryTableInitZeros.ready = false ∧
      entryTableInitZeros.fill.length = 2048 ∧
      ensureEntryTableStep sampleFillOp entryTableInitZeros =
        (⟨true, sampleFillOp.fill entryTableInitZeros.fill⟩, 1) ∧
      (ensureEntryTableStep sampleFillOp entryTableInitZeros).1.ready = true ∧
      (ensureEntryTableStep sampleFillOp entryTableInitZeros).1.fill =
        List.replicate 2048 0xA5A5A5A5 ∧
      (ensureEntryTableStep sampleFillOp entryTableInitZeros).1.fill.length = 2048 ∧
      (ensureEntryTableStep sampleFillOp entryTableInitZeros).2 = 1 := by
  have hstep :=
    ensureEntryTable_ready_false_fill_store sampleFillOp entryTableInitZeros rfl
  have hlen := ensureEntryTable_initZeros_fill_length
  refine ⟨rfl, hlen, hstep, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
  · rw [hstep, sampleFillOp_fill_eq, hlen]
  · rw [hstep, sampleFillOp_fill_eq, List.length_replicate, hlen]
  · rw [hstep]

theorem witness_ensureEntryTable_ready_true :
    entryTableReadyState.ready = true ∧
      ensureEntryTableStep sampleFillOp entryTableReadyState =
        (entryTableReadyState, 0) ∧
      (ensureEntryTableStep sampleFillOp entryTableReadyState).2 = 0 ∧
      (ensureEntryTableStep sampleFillOp entryTableReadyState).1 =
        entryTableReadyState := by
  have hno :=
    ensureEntryTable_ready_true_noop sampleFillOp entryTableReadyState rfl
  refine ⟨rfl, hno, ?_, ?_⟩
  · rw [hno]
  · rw [hno]

theorem witness_ensureEntryTable_idempotent :
    (ensureEntryTableStep sampleFillOp
        (ensureEntryTableStep sampleFillOp entryTableInitZeros).1).1 =
      (ensureEntryTableStep sampleFillOp entryTableInitZeros).1 ∧
    (ensureEntryTableStep sampleFillOp
        (ensureEntryTableStep sampleFillOp entryTableInitZeros).1).2 = 0 ∧
    (ensureEntryTableStep sampleFillOp entryTableInitZeros).2 = 1 ∧
    (ensureEntryTableStep sampleFillOp entryTableInitZeros).1.ready = true ∧
    (ensureEntryTableStep sampleFillOp entryTableInitZeros).1.fill.length = 2048 := by
  have hidem := ensureEntryTable_idempotent sampleFillOp entryTableInitZeros
  have hstep :=
    ensureEntryTable_ready_false_fill_store sampleFillOp entryTableInitZeros rfl
  refine ⟨hidem.1, hidem.2, ?_, ?_, ?_⟩
  · rw [hstep]
  · rw [hstep]
  · rw [hstep, sampleFillOp_length, ensureEntryTable_initZeros_fill_length]

theorem witness_ensureEntryTable_fill_length :
    (∀ xs : List UInt32, (sampleFillOp.fill xs).length = xs.length) ∧
      (ensureEntryTableStep sampleFillOp entryTableInitZeros).1.fill.length = 2048 ∧
      (ensureEntryTableStep sampleFillOp entryTableReadyState).1.fill.length =
        2048 := by
  refine ⟨sampleFillOp_length, ?_, ?_⟩
  · exact ensureEntryTable_fill_length sampleFillOp entryTableInitZeros
      ensureEntryTable_initZeros_fill_length
  · exact ensureEntryTable_fill_length sampleFillOp entryTableReadyState
      (by
        show entryTableInitZeros.fill.length = 2048
        exact ensureEntryTable_initZeros_fill_length)

/-! ## Concurrent witnesses -/

/-- Source-initial fill buffer used by the concurrent witnesses. -/
def witnessEntryFill : EntryTableFill := List.replicate entryTableFillLen 0

theorem witnessEntryFill_length : witnessEntryFill.length = 2048 := by
  change (List.replicate (256 * 8) (0 : UInt32)).length = 2048
  rw [List.length_replicate]

def witnessSingleM0 : EntryTableMachine :=
  entryTableMachineInit [0] false witnessEntryFill

def witnessSingleM1 : EntryTableMachine :=
  { witnessSingleM0 with
    pcs := entryTableSetPC witnessSingleM0.pcs 0 .fillPending
    events := [EntryTableEvent.load 0 false none] }

def witnessSingleM2 : EntryTableMachine :=
  { witnessSingleM1 with
    fill := sampleFillOp.fill witnessSingleM1.fill
    pcs := entryTableSetPC witnessSingleM1.pcs 0 .storePending
    events := witnessSingleM1.events ++ [EntryTableEvent.externFill 0] }

def witnessSingleM3 : EntryTableMachine :=
  { witnessSingleM2 with
    ready := true
    lastStore := some 0
    pcs := entryTableSetPC witnessSingleM2.pcs 0 .done
    events := witnessSingleM2.events ++ [EntryTableEvent.storeTrue 0] }

/-- Witness 1: a single thread from the source initial state loads false,
fills once, publishes true, and completes with no race. -/
theorem witness_entryTable_single_thread :
    EntryTableSteps sampleFillOp witnessSingleM0 witnessSingleM3 ∧
      witnessSingleM3.ready = true ∧
      witnessSingleM3.fill = sampleFillOp.fill witnessEntryFill ∧
      EntryTableComplete witnessSingleM3 ∧
      ¬ EntryTableRace witnessSingleM3.events ∧
      witnessSingleM3.events = [EntryTableEvent.load 0 false none,
        EntryTableEvent.externFill 0, EntryTableEvent.storeTrue 0] := by
  have s1 : EntryTableStep sampleFillOp witnessSingleM0 witnessSingleM1 := by
    apply EntryTableStep.loadFalse (m := witnessSingleM0) (id := 0)
      (hmem := by simp [witnessSingleM0, entryTableMachineInit])
      (hpc := by simp [witnessSingleM0, entryTableMachineInit])
      (hready := by simp [witnessSingleM0, entryTableMachineInit])
  have s2 : EntryTableStep sampleFillOp witnessSingleM1 witnessSingleM2 := by
    apply EntryTableStep.fillCall (m := witnessSingleM1) (id := 0)
      (hmem := by simp [witnessSingleM1, witnessSingleM0, entryTableMachineInit])
      (hpc := by simp [witnessSingleM1, witnessSingleM0, entryTableSetPC])
  have s3 : EntryTableStep sampleFillOp witnessSingleM2 witnessSingleM3 := by
    apply EntryTableStep.storeTrue (m := witnessSingleM2) (id := 0)
      (hmem := by simp [witnessSingleM2, witnessSingleM1, witnessSingleM0,
        entryTableMachineInit])
      (hpc := by simp [witnessSingleM2, witnessSingleM1, entryTableSetPC])
  have hsteps : EntryTableSteps sampleFillOp witnessSingleM0 witnessSingleM3 :=
    EntryTableSteps.tail (EntryTableSteps.tail
      (EntryTableSteps.tail (EntryTableSteps.refl witnessSingleM0) s1) s2) s3
  have hcomp : EntryTableComplete witnessSingleM3 := by
    intro id hid
    have hid' : id ∈ [0] := by
      simpa [witnessSingleM3, witnessSingleM2, witnessSingleM1,
        witnessSingleM0, entryTableMachineInit] using hid
    simp only [List.mem_singleton] at hid'
    subst hid'
    simp [witnessSingleM3, witnessSingleM2, witnessSingleM1, entryTableSetPC]
  have hrace : ¬ EntryTableRace witnessSingleM3.events := by
    intro hr
    obtain ⟨a, b, hne, ha, hb⟩ := entryTable_race_implies_two_fills hr
    simp [witnessSingleM3, witnessSingleM2, witnessSingleM1] at ha hb
    exact hne (ha.trans hb.symm)
  refine ⟨hsteps, ?_, ?_, hcomp, hrace, ?_⟩
  · simp [witnessSingleM3, witnessSingleM2]
  · simp [witnessSingleM3, witnessSingleM2, witnessSingleM1, witnessSingleM0,
      witnessEntryFill, entryTableMachineInit, sampleFillOp]
  · simp [witnessSingleM3, witnessSingleM2, witnessSingleM1]

def witnessRaceM0 : EntryTableMachine :=
  entryTableMachineInit [0, 1] false witnessEntryFill

def witnessRaceM1 : EntryTableMachine :=
  { witnessRaceM0 with
    pcs := entryTableSetPC witnessRaceM0.pcs 0 .fillPending
    events := [EntryTableEvent.load 0 false none] }

def witnessRaceM2 : EntryTableMachine :=
  { witnessRaceM1 with
    pcs := entryTableSetPC witnessRaceM1.pcs 1 .fillPending
    events := witnessRaceM1.events ++ [EntryTableEvent.load 1 false none] }

def witnessRaceM3 : EntryTableMachine :=
  { witnessRaceM2 with
    fill := sampleFillOp.fill witnessRaceM2.fill
    pcs := entryTableSetPC witnessRaceM2.pcs 0 .storePending
    events := witnessRaceM2.events ++ [EntryTableEvent.externFill 0] }

def witnessRaceM4 : EntryTableMachine :=
  { witnessRaceM3 with
    fill := sampleFillOp.fill witnessRaceM3.fill
    pcs := entryTableSetPC witnessRaceM3.pcs 1 .storePending
    events := witnessRaceM3.events ++ [EntryTableEvent.externFill 1] }

/-- Witness 2: two threads both load false before either stores and both call
the non-atomic extern fill; the two fills race on the shared
`entry_table_fill` buffer. -/
theorem witness_entryTable_two_thread_race :
    EntryTableSteps sampleFillOp witnessRaceM0 witnessRaceM4 ∧
      witnessRaceM4.events = [EntryTableEvent.load 0 false none,
        EntryTableEvent.load 1 false none,
        EntryTableEvent.externFill 0,
        EntryTableEvent.externFill 1] ∧
      EntryTableEvent.externFill 0 ∈ witnessRaceM4.events ∧
      EntryTableEvent.externFill 1 ∈ witnessRaceM4.events ∧
      EntryTableRace witnessRaceM4.events := by
  have s1 : EntryTableStep sampleFillOp witnessRaceM0 witnessRaceM1 := by
    apply EntryTableStep.loadFalse (m := witnessRaceM0) (id := 0)
      (hmem := by simp [witnessRaceM0, entryTableMachineInit])
      (hpc := by simp [witnessRaceM0, entryTableMachineInit])
      (hready := by simp [witnessRaceM0, entryTableMachineInit])
  have s2 : EntryTableStep sampleFillOp witnessRaceM1 witnessRaceM2 := by
    apply EntryTableStep.loadFalse (m := witnessRaceM1) (id := 1)
      (hmem := by simp [witnessRaceM1, witnessRaceM0, entryTableMachineInit])
      (hpc := by simp [witnessRaceM1, witnessRaceM0, entryTableMachineInit,
        entryTableSetPC])
      (hready := by simp [witnessRaceM1, witnessRaceM0, entryTableMachineInit])
  have s3 : EntryTableStep sampleFillOp witnessRaceM2 witnessRaceM3 := by
    apply EntryTableStep.fillCall (m := witnessRaceM2) (id := 0)
      (hmem := by simp [witnessRaceM2, witnessRaceM1, witnessRaceM0,
        entryTableMachineInit])
      (hpc := by simp [witnessRaceM2, witnessRaceM1, witnessRaceM0,
        entryTableSetPC])
  have s4 : EntryTableStep sampleFillOp witnessRaceM3 witnessRaceM4 := by
    apply EntryTableStep.fillCall (m := witnessRaceM3) (id := 1)
      (hmem := by simp [witnessRaceM3, witnessRaceM2, witnessRaceM1,
        witnessRaceM0, entryTableMachineInit])
      (hpc := by simp [witnessRaceM3, witnessRaceM2, witnessRaceM1,
        witnessRaceM0, entryTableSetPC])
  have hsteps : EntryTableSteps sampleFillOp witnessRaceM0 witnessRaceM4 :=
    EntryTableSteps.tail (EntryTableSteps.tail
      (EntryTableSteps.tail (EntryTableSteps.tail
        (EntryTableSteps.refl witnessRaceM0) s1) s2) s3) s4
  have hev : witnessRaceM4.events = [EntryTableEvent.load 0 false none,
      EntryTableEvent.load 1 false none,
      EntryTableEvent.externFill 0,
      EntryTableEvent.externFill 1] := by
    simp [witnessRaceM4, witnessRaceM3, witnessRaceM2, witnessRaceM1]
  refine ⟨hsteps, hev, ?_, ?_, ?_⟩
  · simp [hev]
  · simp [hev]
  · apply entryTable_race_of_two_fills (a := 0) (b := 1) (by decide)
    · simp [hev]
    · simp [hev]

def witnessVisM0 : EntryTableMachine :=
  entryTableMachineInit [0, 1] false witnessEntryFill

def witnessVisM1 : EntryTableMachine :=
  { witnessVisM0 with
    pcs := entryTableSetPC witnessVisM0.pcs 0 .fillPending
    events := [EntryTableEvent.load 0 false none] }

def witnessVisM2 : EntryTableMachine :=
  { witnessVisM1 with
    fill := sampleFillOp.fill witnessVisM1.fill
    pcs := entryTableSetPC witnessVisM1.pcs 0 .storePending
    events := witnessVisM1.events ++ [EntryTableEvent.externFill 0] }

def witnessVisM3 : EntryTableMachine :=
  { witnessVisM2 with
    ready := true
    lastStore := some 0
    pcs := entryTableSetPC witnessVisM2.pcs 0 .done
    events := witnessVisM2.events ++ [EntryTableEvent.storeTrue 0] }

def witnessVisM4 : EntryTableMachine :=
  { witnessVisM3 with
    pcs := entryTableSetPC witnessVisM3.pcs 1 .done
    events := witnessVisM3.events ++ [EntryTableEvent.load 1 true (some 0)] }

/-- Witness 3: a single-thread fill followed by a second call that observes
`true`; the observer's acquire load synchronizes with the release store, so
the producer's extern fill is happens-before the observer's load. -/
theorem witness_entryTable_visibility :
    EntryTableSteps sampleFillOp witnessVisM0 witnessVisM4 ∧
      witnessVisM4.events = [EntryTableEvent.load 0 false none,
        EntryTableEvent.externFill 0,
        EntryTableEvent.storeTrue 0,
        EntryTableEvent.load 1 true (some 0)] ∧
      ¬ EntryTableRace witnessVisM4.events ∧
      EntryTableHB witnessVisM4.events (EntryTableEvent.externFill 0)
        (EntryTableEvent.load 1 true (some 0)) ∧
      ∀ e : EntryTableEvent,
        EntryTableHB witnessVisM4.events
            (EntryTableEvent.load 1 true (some 0)) e →
        EntryTableHB witnessVisM4.events
            (EntryTableEvent.externFill 0) e := by
  have s1 : EntryTableStep sampleFillOp witnessVisM0 witnessVisM1 := by
    apply EntryTableStep.loadFalse (m := witnessVisM0) (id := 0)
      (hmem := by simp [witnessVisM0, entryTableMachineInit])
      (hpc := by simp [witnessVisM0, entryTableMachineInit])
      (hready := by simp [witnessVisM0, entryTableMachineInit])
  have s2 : EntryTableStep sampleFillOp witnessVisM1 witnessVisM2 := by
    apply EntryTableStep.fillCall (m := witnessVisM1) (id := 0)
      (hmem := by simp [witnessVisM1, witnessVisM0, entryTableMachineInit])
      (hpc := by simp [witnessVisM1, witnessVisM0, entryTableSetPC])
  have s3 : EntryTableStep sampleFillOp witnessVisM2 witnessVisM3 := by
    apply EntryTableStep.storeTrue (m := witnessVisM2) (id := 0)
      (hmem := by simp [witnessVisM2, witnessVisM1, witnessVisM0,
        entryTableMachineInit])
      (hpc := by simp [witnessVisM2, witnessVisM1, entryTableSetPC])
  have s4 : EntryTableStep sampleFillOp witnessVisM3 witnessVisM4 := by
    apply EntryTableStep.loadTrue (m := witnessVisM3) (id := 1)
      (hmem := by simp [witnessVisM3, witnessVisM2, witnessVisM1, witnessVisM0,
        entryTableMachineInit])
      (hpc := by simp [witnessVisM3, witnessVisM2, witnessVisM1, witnessVisM0,
        entryTableMachineInit, entryTableSetPC])
      (hready := by simp [witnessVisM3, witnessVisM2])
  have hsteps : EntryTableSteps sampleFillOp witnessVisM0 witnessVisM4 :=
    EntryTableSteps.tail (EntryTableSteps.tail
      (EntryTableSteps.tail (EntryTableSteps.tail
        (EntryTableSteps.refl witnessVisM0) s1) s2) s3) s4
  have hev : witnessVisM4.events = [EntryTableEvent.load 0 false none,
      EntryTableEvent.externFill 0,
      EntryTableEvent.storeTrue 0,
      EntryTableEvent.load 1 true (some 0)] := by
    simp [witnessVisM4, witnessVisM3, witnessVisM2, witnessVisM1]
  have hne : ¬ EntryTableRace witnessVisM4.events := by
    intro hr
    obtain ⟨a, b, hne, ha, hb⟩ := entryTable_race_implies_two_fills hr
    simp [hev] at ha hb
    rcases ha with rfl
    rcases hb with hb
    exact hne hb.symm
  have hfill : EntryTableEvent.externFill 0 ∈ witnessVisM4.events := by
    simp [hev]
  have hstore : EntryTableEvent.storeTrue 0 ∈ witnessVisM4.events := by
    simp [hev]
  have hload : EntryTableEvent.load 1 true (some 0) ∈ witnessVisM4.events := by
    simp [hev]
  have hvis := entryTable_true_load_visibility hload hfill hstore
  exact ⟨hsteps, hev, hne, hvis.1, hvis.2⟩

def witnessStaleM0 : EntryTableMachine :=
  entryTableMachineInit [0, 1] false witnessEntryFill

def witnessStaleM1 : EntryTableMachine :=
  { witnessStaleM0 with
    pcs := entryTableSetPC witnessStaleM0.pcs 0 .fillPending
    events := [EntryTableEvent.load 0 false none] }

def witnessStaleM2 : EntryTableMachine :=
  { witnessStaleM1 with
    fill := sampleFillOp.fill witnessStaleM1.fill
    pcs := entryTableSetPC witnessStaleM1.pcs 0 .storePending
    events := witnessStaleM1.events ++ [EntryTableEvent.externFill 0] }

def witnessStaleM3 : EntryTableMachine :=
  { witnessStaleM2 with
    ready := true
    lastStore := some 0
    pcs := entryTableSetPC witnessStaleM2.pcs 0 .done
    events := witnessStaleM2.events ++ [EntryTableEvent.storeTrue 0] }

def witnessStaleM4 : EntryTableMachine :=
  { witnessStaleM3 with
    pcs := entryTableSetPC witnessStaleM3.pcs 1 .fillPending
    events := witnessStaleM3.events ++ [EntryTableEvent.load 1 false none] }

def witnessStaleM5 : EntryTableMachine :=
  { witnessStaleM4 with
    fill := sampleFillOp.fill witnessStaleM4.fill
    pcs := entryTableSetPC witnessStaleM4.pcs 1 .storePending
    events := witnessStaleM4.events ++ [EntryTableEvent.externFill 1] }

/-- Witness 4: after thread 0 has published `true` with its release store,
thread 1's acquire load still reads the initial `false` (a stale load without a
happens-before edge); thread 1 then calls the non-atomic extern fill, racing
with thread 0's fill on the shared `entry_table_fill` buffer. -/
theorem witness_entryTable_stale_load_race :
    EntryTableSteps sampleFillOp witnessStaleM0 witnessStaleM5 ∧
      witnessStaleM3.ready = true ∧
      witnessStaleM4.events =
        [EntryTableEvent.load 0 false none,
          EntryTableEvent.externFill 0,
          EntryTableEvent.storeTrue 0,
          EntryTableEvent.load 1 false none] ∧
      witnessStaleM5.events =
        [EntryTableEvent.load 0 false none,
          EntryTableEvent.externFill 0,
          EntryTableEvent.storeTrue 0,
          EntryTableEvent.load 1 false none,
          EntryTableEvent.externFill 1] ∧
      EntryTableRace witnessStaleM5.events := by
  have s1 : EntryTableStep sampleFillOp witnessStaleM0 witnessStaleM1 := by
    apply EntryTableStep.loadFalse (m := witnessStaleM0) (id := 0)
      (hmem := by simp [witnessStaleM0, entryTableMachineInit])
      (hpc := by simp [witnessStaleM0, entryTableMachineInit])
      (hready := by simp [witnessStaleM0, entryTableMachineInit])
  have s2 : EntryTableStep sampleFillOp witnessStaleM1 witnessStaleM2 := by
    apply EntryTableStep.fillCall (m := witnessStaleM1) (id := 0)
      (hmem := by simp [witnessStaleM1, witnessStaleM0, entryTableMachineInit])
      (hpc := by simp [witnessStaleM1, witnessStaleM0, entryTableSetPC])
  have s3 : EntryTableStep sampleFillOp witnessStaleM2 witnessStaleM3 := by
    apply EntryTableStep.storeTrue (m := witnessStaleM2) (id := 0)
      (hmem := by simp [witnessStaleM2, witnessStaleM1, witnessStaleM0,
        entryTableMachineInit])
      (hpc := by simp [witnessStaleM2, witnessStaleM1, entryTableSetPC])
  have s4 : EntryTableStep sampleFillOp witnessStaleM3 witnessStaleM4 := by
    apply EntryTableStep.loadFalse (m := witnessStaleM3) (id := 1)
      (hmem := by simp [witnessStaleM3, witnessStaleM2, witnessStaleM1,
        witnessStaleM0, entryTableMachineInit])
      (hpc := by simp [witnessStaleM3, witnessStaleM2, witnessStaleM1,
        witnessStaleM0, entryTableMachineInit, entryTableSetPC])
      (hready := by simp [witnessStaleM3, witnessStaleM2, witnessStaleM1,
        witnessStaleM0, entryTableMachineInit])
  have s5 : EntryTableStep sampleFillOp witnessStaleM4 witnessStaleM5 := by
    apply EntryTableStep.fillCall (m := witnessStaleM4) (id := 1)
      (hmem := by simp [witnessStaleM4, witnessStaleM3, witnessStaleM2,
        witnessStaleM1, witnessStaleM0, entryTableMachineInit])
      (hpc := by simp [witnessStaleM4, witnessStaleM3, witnessStaleM2,
        witnessStaleM1, witnessStaleM0, entryTableSetPC])
  have hsteps : EntryTableSteps sampleFillOp witnessStaleM0 witnessStaleM5 :=
    EntryTableSteps.tail (EntryTableSteps.tail (EntryTableSteps.tail
      (EntryTableSteps.tail (EntryTableSteps.tail
        (EntryTableSteps.refl witnessStaleM0) s1) s2) s3) s4) s5
  have hev4 : witnessStaleM4.events =
      [EntryTableEvent.load 0 false none,
        EntryTableEvent.externFill 0,
        EntryTableEvent.storeTrue 0,
        EntryTableEvent.load 1 false none] := by
    simp [witnessStaleM4, witnessStaleM3, witnessStaleM2, witnessStaleM1]
  have hev5 : witnessStaleM5.events =
      [EntryTableEvent.load 0 false none,
        EntryTableEvent.externFill 0,
        EntryTableEvent.storeTrue 0,
        EntryTableEvent.load 1 false none,
        EntryTableEvent.externFill 1] := by
    simp [witnessStaleM5, witnessStaleM4, witnessStaleM3, witnessStaleM2,
      witnessStaleM1]
  refine ⟨hsteps, ?_, hev4, hev5, ?_⟩
  · simp [witnessStaleM3, witnessStaleM2]
  · apply entryTable_race_of_two_fills (a := 0) (b := 1) (by decide)
    · simp [hev5]
    · simp [hev5]

/-! ## Remaining sink entry and adapter source walls -/

/-- The remaining sink entry and adapter slice outside Z0/certified
denotation, with its exact source anchor and the source or semantic blocker.
`sink.valueAtToken` is closed by `SinkValueAtTokenClosure` over the shared
`SinkWalkRecursiveClosure` model, so only `sink.materializeWith` remains walled
here.  The `sink.Ctx`, `sink.sinkFail`, and `sink.materialize` rows are closed
by `SourceClosure.SinkEntryClosures`; `sink.ensureEntryTable` is closed
by the source pins, sequential denotation, concurrent interleaving/race model
and witnesses in this module. -/
def parserSourceWallsSinkEntry : List ParserSourceWall :=
  [ ⟨"sink.materializeWith", "python/src/zigolean_sink.zig",
      "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {", 756, 934, "comptimeType",
      "comptime type parameters, anytype sink methods, catch/optional forms, extern calls and allocator operations are not modeled"⟩ ]

/-- The residual feature census for the sink staged-entry wall row. -/
def parserSourceWallZ0FeaturesSinkEntry : List (String × List String) :=
  [ ("sink.materializeWith",
      ["comptimeType", "comptime-S-type-parameter", "anytype-sink-methods",
       "error-union-catch-optional-forms",
       "extern-calls-leanllvm_json_s1_masks-leanllvm_json_escape_list-leanllvm_json_entry_auto-leanllvm_json_utf8",
       "allocator-malloc-free-and-pointer-int-casts",
       "staged-region-layout-and-vector-block-loop",
       "Sink-init-deinit-walk-finishValue-source-composition",
       "refusal-status-mapping-and-ownership-lifetime"]) ]

#print axioms ensureEntryTablePins_count
#print axioms ensureEntryTablePins_digests
#print axioms ensureEntryTable_source_pin
#print axioms ensureEntryTable_ready_true_noop
#print axioms ensureEntryTable_ready_false_fill_store
#print axioms ensureEntryTable_ready_after
#print axioms ensureEntryTable_idempotent
#print axioms ensureEntryTable_fill_length
#print axioms ensureEntryTable_init_ready_false
#print axioms ensureEntryTable_initZeros_fill_length
#print axioms ensureEntryTableSeq_ready_true
#print axioms ensureEntryTableSeq_succ_ready
#print axioms ensureEntryTableSeq_positive
#print axioms entryTable_serialized_safe
#print axioms ensureEntryTable_atomic_forms
#print axioms entryTableFillWriteSet_length
#print axioms entryTableFillWriteSet_zero_mem
#print axioms entryTableThreadEvents_append
#print axioms entryTableThreadEvents_append_same
#print axioms entryTableThreadEvents_append_other
#print axioms entryTableThreadEvents_subset
#print axioms entryTableThreadEvents_mem_of_mem
#print axioms entryTableThreadTrace_congr
#print axioms entryTableStep_preserves_invariant
#print axioms entryTableSteps_invariant
#print axioms entryTableSteps_active_eq
#print axioms entryTableSteps_store_lastStore_isSome
#print axioms entryTable_fromFillAhead_po
#print axioms entryTable_fromFillAhead_sw
#print axioms entryTable_fromFillAhead_hb
#print axioms entryTable_fill_hb_fill_eq
#print axioms entryTable_race_of_two_fills
#print axioms entryTable_race_implies_two_fills
#print axioms entryTable_true_load_visibility
#print axioms entryTable_initialReady_true_reachable
#print axioms entryTableApplyFills_append
#print axioms entryTableFillEvents
#print axioms entryTableApplyFills_eq_fillEvents
#print axioms entryTableFillEvents_eq_threadEvents
#print axioms entryTableSteps_fill_invariant
#print axioms nodup_filter_bool
#print axioms entryTableFillerIds_mem
#print axioms entryTableFillerIds_active
#print axioms entryTableFillerIds_fill_mem
#print axioms entryTableFillerIds_store_mem
#print axioms entryTableComplete_done_cases
#print axioms entryTableComplete_fill_mem_fillerIds
#print axioms entryTableComplete_initialReady_false_fillers_nonempty
#print axioms entryTable_concurrent_complete_classification
#print axioms sampleFillOp_fill_eq
#print axioms sampleFillOp_length
#print axioms witness_ensureEntryTable_ready_false
#print axioms witness_ensureEntryTable_ready_true
#print axioms witness_ensureEntryTable_idempotent
#print axioms witness_ensureEntryTable_fill_length
#print axioms witness_entryTable_single_thread
#print axioms witness_entryTable_two_thread_race
#print axioms witness_entryTable_visibility
#print axioms witness_entryTable_stale_load_race

end Zjson.ParserProof.FusedRefinement
