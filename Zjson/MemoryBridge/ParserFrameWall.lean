/-
The parser-frame wall for the input-buffer boundary.

`InputOps.Admissible` constrains only the CPython calls made by `docView`; it
does not constrain the parser call that runs between `docView` and the deferred
`view.deinit()`.  A parser that erases an existing cell satisfies the boundary
hypotheses but violates `ParserAdmissible`.  The parser frame is therefore a
separate obligation, stated below as `MaterializeTransitionAdmissible`.

`MemorySafety` is a run-level property over the input buffer and the trace, not
a frame property over all other cells: removing the generation-matching
unborrowed refcount-one cell through `cpyDecRef` preserves every `MemorySafety`
field while destroying an existing non-input cell.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.ParserProof.FusedRefinement.MemorySafety

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement
open LeanLLVM.JSON

/-- The input-buffer contract does not entail the parser frame contract: the
concrete Unicode boundary is admissible, while a parser that erases cell 0
violates `ParserAdmissible` on a zero-length readable span. -/
theorem inputOps_admissible_not_entail_parserAdmissible :
    ∃ (ops : InputOps) (run : Mem → Span → ParseResult × Mem),
      ops.Admissible ∧ ¬ ParserAdmissible run := by
  refine ⟨sampleOps .unicode, fun m _ => (.accepted, m.eraseCell 0),
    sampleOps_admissible .unicode, ?_⟩
  intro hbad
  have hres := hbad witnessMem ⟨witnessInputPtr, 0⟩ .accepted
    (witnessMem.eraseCell 0) witnessMem_WF
    (by intro i hi; exact absurd hi (Nat.not_lt_zero i)) rfl
  obtain ⟨-, hpres⟩ := hres
  have hc : witnessMem.cells 0 = some witnessInputCell := by rfl
  have hkeep := hpres 0 witnessInputCell hc
  simp [Mem.eraseCell] at hkeep

/-- The shipped `materialize` frame obligation: every materialize transition
from a well-formed memory over a readable span yields a well-formed memory that
retains every pre-existing cell. -/
def MaterializeTransitionAdmissible
    (Step : Mem → Span → ParseResult → Mem → Prop) : Prop :=
  ∀ (m : Mem) (span : Span) (res : ParseResult) (m' : Mem),
    Step m span res m' → m.WF →
      (∀ i, i < span.len → span.ptr.Readable m i) →
        m'.WF ∧ ∀ (id : AllocId) (c : Cell),
          m.cells id = some c → m'.cells id = some c

/-- A parser whose transitions satisfy the materialize frame obligation is
`ParserAdmissible`. -/
theorem parserAdmissible_of_materializeTransition
    {run : Mem → Span → ParseResult × Mem}
    (h : MaterializeTransitionAdmissible
      (fun m span res m' => run m span = (res, m'))) :
    ParserAdmissible run := by
  intro m span res m' hwf hread hrun
  exact h m span res m' hrun hwf hread

/-! ## Concrete non-input cell loss under `MemorySafety` -/

def lossCell0 : Cell :=
  { gen := 0, extent := 1,
    bytes := fun j => if j = 0 then (0x61 : UInt8) else 0,
    init := fun j => decide (j < 1),
    refs := 0, borrows := 1, owner := .cpython }

def lossCell1 : Cell :=
  { gen := 0, extent := 1, bytes := fun _ => 0, init := fun _ => true,
    refs := 1, borrows := 0, owner := .cpython }

def lossMem : Mem :=
  { cells := fun id =>
      if id = 0 then some lossCell0
      else if id = 1 then some lossCell1
      else none
    gens := fun _ => 0
    nextId := 2
    freeList := [] }

def lossTok : Ptr :=
  { prov := { id := 1, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

def lossEvents : List BoundaryEvent := [.cpyDecRef lossTok]

/-- `cpyDecRef` erases a generation-matched unborrowed cell with refcount one
and refuses every other pointer. -/
def lossDecRef (m : Mem) (p : Ptr) : Option Mem :=
  match m.cells p.prov.id with
  | some c =>
      if c.gen = p.prov.gen ∧ c.refs = 1 ∧ c.borrows = 0 then
        some (m.eraseCell p.prov.id)
      else none
  | none => none

def lossFFI : FFIBoundary :=
  { cpyAlloc := fun _ _ => none,
    cpyIncRef := fun _ _ => none,
    cpyDecRef := lossDecRef,
    exposeBuffer := fun _ _ _ => none,
    releaseBuffer := fun _ _ => none }

theorem lossFFI_admissible : lossFFI.Admissible := by
  obtain ⟨hforeign, hborrowed⟩ := FFIBoundary.admissible_foreign lossFFI
  refine ⟨?_, ?_, ?_, ?_, ?_, hforeign, hborrowed⟩
  · intro m ext p m' hwf h
    simp [lossFFI] at h
  · intro m p m' hwf h
    simp [lossFFI] at h
  · intro m p m' hwf h
    dsimp [lossFFI, lossDecRef] at h
    cases hc : m.cells p.prov.id with
    | none =>
        simp [hc] at h
    | some c =>
        simp only [hc] at h
        split at h
        · rename_i hcond
          have hm' : m' = m.eraseCell p.prov.id := by
            simpa using h.symm
          right
          exact ⟨c, rfl, hcond.1, hcond.2.1, hcond.2.2, hm'⟩
        · simp at h
  · intro m p len q m' hwf h
    simp [lossFFI] at h
  · intro m p m' hwf hbor h
    simp [lossFFI] at h

def lossAssumptions : BoundaryAssumptions :=
  { ffi := lossFFI,
    ffi_admissible := lossFFI_admissible,
    allocator := absentAllocator,
    allocator_admissible := absentAllocator_admissible,
    abi := pinnedCPythonABI }

theorem lossMem_WF : lossMem.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lossMem]
  · intro id hid
    simp [lossMem] at hid
  · intro id c hc
    by_cases h0 : id = 0
    · subst h0
      simp [lossMem] at hc
      subst hc
      rfl
    · by_cases h1 : id = 1
      · subst h1
        simp [lossMem, h0] at hc
        subst hc
        rfl
      · simp [lossMem, h0, h1] at hc
  · intro id hid
    simp [lossMem] at hid
  · intro id hne
    by_cases hlt : id < 2
    · show id < lossMem.nextId
      simpa [lossMem] using hlt
    · exfalso
      have hge : 2 ≤ id := Nat.le_of_not_lt hlt
      have h0 : id ≠ 0 := by
        intro h; rw [h] at hge; simp at hge
      have h1 : id ≠ 1 := by
        intro h; rw [h] at hge; simp at hge
      have hnone : lossMem.cells id = none := by simp [lossMem, h0, h1]
      exact hne hnone
  · intro id hid
    have hid2 : 2 ≤ id := by simpa [lossMem] using hid
    have h0 : id ≠ 0 := by
      intro h; rw [h] at hid2; simp at hid2
    have h1 : id ≠ 1 := by
      intro h; rw [h] at hid2; simp at hid2
    simp [lossMem, h0, h1]

theorem loss_input_buffer : (docOfBytes [0x61]).InputBuffer lossMem := by
  refine ⟨rfl, rfl, rfl, by decide, ?_⟩
  refine ⟨lossCell0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show lossMem.cells 0 = some lossCell0
    simp [lossMem]
  · show lossCell0.gen = (docOfBytes [0x61]).ptr.prov.gen
    simp [docOfBytes, lossCell0]
  · show (docOfBytes [0x61]).ptr.offset + (docOfBytes [0x61]).len ≤
        lossCell0.extent
    simp [docOfBytes, lossCell0]
  · show lossCell0.borrows > 0
    simp [lossCell0]
  · show lossCell0.owner ≠ .zig
    intro h; cases h
  · intro i hi
    have hi1 : i < 1 := by simpa [docOfBytes] using hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨lossCell0, ?_, ?_, ?_, ?_⟩
    · show lossMem.cells 0 = some lossCell0
      simp [lossMem]
    · show lossCell0.gen = (docOfBytes [0x61]).ptr.prov.gen
      simp [docOfBytes, lossCell0]
    · show (docOfBytes [0x61]).ptr.offset +
          0 * (docOfBytes [0x61]).ptr.width +
          (docOfBytes [0x61]).ptr.width ≤ lossCell0.extent
      simp [docOfBytes, lossCell0]
    · intro k hk
      have hk1 : k < 1 := by simpa [docOfBytes] using hk
      have hk0 : k = 0 := by omega
      subst hk0
      show lossCell0.init ((docOfBytes [0x61]).ptr.offset +
          0 * (docOfBytes [0x61]).ptr.width + 0) = true
      simp [docOfBytes, lossCell0]

theorem lossMem_loadByte?_eq (i : Nat) (hi : i < (docOfBytes [0x61]).len) :
    (docOfBytes [0x61]).loadByte? lossMem i = some (0x61 : UInt8) := by
  have hi1 : i < 1 := by simpa [docOfBytes] using hi
  have hi0 : i = 0 := by omega
  subst hi0
  unfold DocPtr.loadByte?
  have hi' : 0 < (docOfBytes [0x61]).len := by simp [docOfBytes]
  rw [if_pos hi']
  have hload : (docOfBytes [0x61]).ptr.load? lossMem 0 =
      .ok (0x61 : UInt8).toNat := by
    unfold Ptr.load?
    simp [docOfBytes, lossMem, lossCell0, Cell.bytesNat_one]
  rw [hload]
  have hlt : (0x61 : UInt8).toNat < 256 := (0x61 : UInt8).toNat_lt
  simp [hlt, UInt8.ofNat_toNat]

theorem lossMem_loadByte?_erase (i : Nat) (hi : i < (docOfBytes [0x61]).len) :
    (docOfBytes [0x61]).loadByte? (lossMem.eraseCell 1) i =
      some (0x61 : UInt8) := by
  have hi1 : i < 1 := by simpa [docOfBytes] using hi
  have hi0 : i = 0 := by omega
  subst hi0
  unfold DocPtr.loadByte?
  have hi' : 0 < (docOfBytes [0x61]).len := by simp [docOfBytes]
  rw [if_pos hi']
  have hload : (docOfBytes [0x61]).ptr.load? (lossMem.eraseCell 1) 0 =
      .ok (0x61 : UInt8).toNat := by
    unfold Ptr.load?
    simp [docOfBytes, lossMem, lossCell0, Mem.eraseCell, Cell.bytesNat_one]
  rw [hload]
  have hlt : (0x61 : UInt8).toNat < 256 := (0x61 : UInt8).toNat_lt
  simp [hlt, UInt8.ofNat_toNat]

theorem loss_input_agrees :
    (docOfBytes [0x61]).Agrees lossMem (ByteString.literal [0x61]) := by
  constructor
  · simp [docOfBytes, ByteString.length_eq_size]
  · intro i hi
    have hi1 : i < 1 := by simpa [docOfBytes] using hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [lossMem_loadByte?_eq 0 hi, ByteString.getElem?_literal]
    rfl

theorem loss_input_preserved :
    ∀ i, i < (docOfBytes [0x61]).len →
      (docOfBytes [0x61]).loadByte? (lossMem.eraseCell 1) i =
        (docOfBytes [0x61]).loadByte? lossMem i := by
  intro i hi
  rw [lossMem_loadByte?_erase i hi, lossMem_loadByte?_eq i hi]

theorem loss_input_live :
    (docOfBytes [0x61]).ptr.Live (lossMem.eraseCell 1) := by
  refine ⟨lossCell0, ?_, ?_⟩
  · show (lossMem.eraseCell 1).cells 0 = some lossCell0
    simp [Mem.eraseCell, lossMem]
  · show lossCell0.gen = (docOfBytes [0x61]).ptr.prov.gen
    simp [docOfBytes, lossCell0]

theorem loss_mem_wf : lossMem.WF ∧ (lossMem.eraseCell 1).WF := by
  refine ⟨lossMem_WF, ?_⟩
  exact Mem.eraseCell_wf (m := lossMem) (id := 1) (c := lossCell1)
    lossMem_WF (by simp [lossMem])

theorem loss_trace_wf :
    TraceWellFormed lossAssumptions.ffi lossMem lossEvents
      (lossMem.eraseCell 1) := by
  have hstep : TraceStep lossFFI lossMem (.cpyDecRef lossTok)
      (lossMem.eraseCell 1) := by
    unfold TraceStep
    simp [lossFFI, lossDecRef, lossTok, lossMem, lossCell1]
  have hnil : TraceWellFormed lossFFI (lossMem.eraseCell 1) []
      (lossMem.eraseCell 1) :=
    TraceWellFormed.nil (lossMem.eraseCell 1)
  have hcons : TraceWellFormed lossFFI lossMem [.cpyDecRef lossTok]
      (lossMem.eraseCell 1) :=
    TraceWellFormed.cons hstep hnil
  simpa [lossAssumptions, lossEvents] using hcons

theorem loss_no_double_free : TraceNoDoubleFree lossEvents := by
  intro p
  simp [TraceNoDoubleFree, lossEvents]

theorem loss_no_zig_leaks : NoZigLeaks (lossMem.eraseCell 1) := by
  intro id c hc
  by_cases h0 : id = 0
  · subst h0
    have hcEq : lossCell0 = c := by
      simpa [Mem.eraseCell, lossMem] using hc
    rw [← hcEq]
    intro h
    cases h
  · by_cases h1 : id = 1
    · subst h1
      simp [Mem.eraseCell, lossMem] at hc
    · simp [Mem.eraseCell, lossMem, h0, h1] at hc

theorem loss_eventAlloc_none :
    ∀ e ∈ lossEvents, eventAllocId? e = none := by
  intro e he
  have he' : e = .cpyDecRef lossTok := by
    simpa [lossEvents] using he
  rw [he']
  rfl

theorem loss_eventFree_none :
    ∀ e ∈ lossEvents, eventFreeId? e = none := by
  intro e he
  have he' : e = .cpyDecRef lossTok := by
    simpa [lossEvents] using he
  rw [he']
  rfl

theorem loss_scratch_discharged :
    ScratchKeyCacheDischarged lossEvents := by
  refine ⟨?_, ?_, ?_⟩
  · intro id h
    rcases h with ⟨e, he, ha⟩
    rw [loss_eventAlloc_none e he] at ha
    simp at ha
  · intro id h
    rcases h with ⟨e, he, hf⟩
    rw [loss_eventFree_none e he] at hf
    simp at hf
  · intro i j eA eF id hi hj ha hf
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
    have hmemA : eA ∈ lossEvents := by
      have hm : lossEvents[i] ∈ lossEvents := List.getElem_mem hlt
      rw [hget] at hm
      exact hm
    rw [loss_eventAlloc_none eA hmemA] at ha
    simp at ha

theorem loss_cpython_errors :
    CPythonErrorDiscipline false false .accepted lossEvents := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [errorFlagFrom, errorFlagStep, lossEvents]
  · intro hk
    cases hk
  · intro _
    rfl
  · intro i p h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp h
    have hmem : (.pyErrorCheck p : BoundaryEvent) ∈ lossEvents := by
      have hm : lossEvents[i] ∈ lossEvents := List.getElem_mem hlt
      rw [hget] at hm
      exact hm
    have hEq : (.pyErrorCheck p : BoundaryEvent) = .cpyDecRef lossTok := by
      simpa [lossEvents] using hmem
    cases hEq

/-- The run-level `MemorySafety` record permits loss of an existing cell
outside the input buffer: `cpyDecRef` erases a generation-matching unborrowed
cell with refcount one while every `MemorySafety` field remains satisfied. -/
theorem memorySafety_allows_nonInputCell_loss :
    ∃ (B : BoundaryAssumptions) (d : DocPtr) (m0 m1 : Mem) (bs : Bytes)
      (events : List BoundaryEvent) (kind : RunOutcomeKind)
      (initialError finalError : Bool) (id : AllocId) (c : Cell),
      MemorySafety B d m0 m1 bs events kind initialError finalError ∧
      m0.cells id = some c ∧ m1.cells id = none ∧ id ≠ d.ptr.prov.id := by
  refine ⟨lossAssumptions, docOfBytes [0x61], lossMem, lossMem.eraseCell 1,
    ByteString.literal [0x61], lossEvents, .accepted, false, false, 1,
    lossCell1, ?_, ?_, ?_, ?_⟩
  · refine
      { input_buffer := loss_input_buffer
        input_agrees := loss_input_agrees
        input_preserved := loss_input_preserved
        input_live := loss_input_live
        mem_wf := loss_mem_wf
        trace_wf := loss_trace_wf
        no_double_free := loss_no_double_free
        no_zig_leaks := loss_no_zig_leaks
        scratch_key_cache_discharged := loss_scratch_discharged
        cpython_errors := loss_cpython_errors }
  · show lossMem.cells 1 = some lossCell1
    simp [lossMem]
  · show (lossMem.eraseCell 1).cells 1 = none
    simp [Mem.eraseCell, lossMem]
  · show (1 : AllocId) ≠ (docOfBytes [0x61]).ptr.prov.id
    decide

end Zjson.MemoryBridge
