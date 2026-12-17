/-
# Input-buffer and run-level memory safety

The input-buffer contract over M1 pointers, the trace vocabulary for scratch,
key-cache, CPython, and extern boundary events, and the run-level
`MemorySafety` record.
-/
import Zjson.ParserProof.FusedRefinement.Assumptions
import Zjson.Theory.ZigSubset.MemoryModel
import LeanLLVM.JSON.Spec

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel
open LeanLLVM.JSON

structure DocPtr where
  ptr : Ptr
  len : Nat
deriving Repr, DecidableEq

namespace DocPtr

def loadByte? (d : DocPtr) (m : Mem) (i : Nat) : Option UInt8 :=
  if i < d.len then
    match d.ptr.load? m i with
    | .ok n => if n < 256 then some (UInt8.ofNat n) else none
    | .error _ => none
  else none

def Agrees (d : DocPtr) (m : Mem) (bs : Bytes) : Prop :=
  d.len = bs.length ∧ ∀ i, i < d.len → d.loadByte? m i = bs[i]?

/-- Input-buffer contract: width-one, read-only, borrowed, live, bounded by
the CPython `isize` input length bound, and fully readable in `[0,len)`. -/
def InputBuffer (d : DocPtr) (m : Mem) : Prop :=
  d.ptr.width = 1 ∧ d.ptr.isConst = true ∧ d.ptr.borrowed = true ∧
  d.len < 2 ^ 63 ∧
  (∃ c, m.cells d.ptr.prov.id = some c ∧ c.gen = d.ptr.prov.gen ∧
    d.ptr.offset + d.len ≤ c.extent ∧ c.borrows > 0 ∧ c.owner ≠ .zig ∧
    ∀ i, i < d.len → d.ptr.Readable m i)

end DocPtr

def InputBufferSafety (d : DocPtr) (m : Mem) : Prop :=
  d.InputBuffer m ∧
  (∀ i v, d.ptr.store? m i v = .error .readOnlyWrite) ∧
  (∃ f, m.free? d.ptr = .error f) ∧
  (∃ f, m.retain? d.ptr = .error f) ∧
  (∃ f, m.release? d.ptr = .error f)

theorem inputBufferSafety_holds {d : DocPtr} {m : Mem}
    (h : d.InputBuffer m) : InputBufferSafety d m := by
  have hbuf : d.InputBuffer m := h
  obtain ⟨hw, hconst, hbor, hlen, c, hc, hgen, hext, hborrows, hown, hread⟩ := h
  refine ⟨hbuf, ?_, ?_, ?_, ?_⟩
  · intro i v
    exact Ptr.store_const hconst i v
  · by_cases hoff : d.ptr.offset = 0
    · exact ⟨Fault.foreignFree, Mem.free?_borrowedPtr hoff hbor⟩
    · exact ⟨Fault.invalidFree, Mem.free?_offset hoff⟩
  · exact ⟨Fault.foreignFree, Mem.retain?_borrowedPtr hbor⟩
  · exact ⟨Fault.foreignFree, Mem.release?_borrowedPtr hbor⟩

inductive BoundaryEvent where
  | allocScratch (bytes : Nat) (id : AllocId)
  | freeScratch (p : Ptr)
  | allocKeyCache (bytes : Nat) (id : AllocId)
  | freeKeyCache (p : Ptr)
  | cpyAlloc (extent : Nat) (p : Ptr)
  | cpyIncRef (p : Ptr)
  | cpyDecRef (p : Ptr)
  | exposeBuffer (p q : Ptr) (len : Nat)
  | releaseBuffer (p : Ptr)
  | pyErrorSet
  | pyErrorClear
  | pyErrorCheck (present : Bool)
  | externCall (name : Nat) (args : List Nat)
deriving Repr, DecidableEq

inductive RunOutcomeKind where
  | accepted | refused | depthExceeded
  | noMemory | pythonError | badTape
deriving Repr, DecidableEq

def TraceStep (F : FFIBoundary) (m : Mem) (e : BoundaryEvent) (m' : Mem) : Prop :=
  match e with
  | .allocScratch bytes id =>
      ∃ p, m.alloc bytes .zig = (p, m') ∧ p.prov.id = id
  | .freeScratch p => m.free? p = .ok m'
  | .allocKeyCache bytes id =>
      ∃ p, m.alloc bytes .zig = (p, m') ∧ p.prov.id = id
  | .freeKeyCache p => m.free? p = .ok m'
  | .cpyAlloc extent p => F.cpyAlloc m extent = some (p, m')
  | .cpyIncRef p => F.cpyIncRef m p = some m'
  | .cpyDecRef p => F.cpyDecRef m p = some m'
  | .exposeBuffer p q len => F.exposeBuffer m p len = some (q, m')
  | .releaseBuffer p => F.releaseBuffer m p = some m'
  | .pyErrorSet | .pyErrorClear | .pyErrorCheck _ | .externCall _ _ => m' = m

inductive TraceWellFormed (F : FFIBoundary) : Mem → List BoundaryEvent → Mem → Prop
  | nil (m : Mem) : TraceWellFormed F m [] m
  | cons {m m1 m2 e es} :
      TraceStep F m e m1 → TraceWellFormed F m1 es m2 →
      TraceWellFormed F m (e :: es) m2

def TraceNoDoubleFree (events : List BoundaryEvent) : Prop :=
  ∀ p, (events.filter (fun e =>
    match e with
    | .freeScratch q | .freeKeyCache q => decide (q = p)
    | _ => false)).length ≤ 1

def NoZigLeaks (m : Mem) : Prop :=
  ∀ id c, m.cells id = some c → c.owner ≠ .zig

def eventAllocId? : BoundaryEvent → Option AllocId
  | .allocScratch _ id => some id
  | .allocKeyCache _ id => some id
  | _ => none

def eventFreeId? : BoundaryEvent → Option AllocId
  | .freeScratch p => some p.prov.id
  | .freeKeyCache p => some p.prov.id
  | _ => none

def ScratchKeyCacheDischarged (events : List BoundaryEvent) : Prop :=
  (∀ id, (∃ e ∈ events, eventAllocId? e = some id) →
    ∃ e ∈ events, eventFreeId? e = some id) ∧
  (∀ id, (∃ e ∈ events, eventFreeId? e = some id) →
    ∃ e ∈ events, eventAllocId? e = some id) ∧
  (∀ (i j : Nat) (eA eF : BoundaryEvent) (id : AllocId),
    events[i]? = some eA → events[j]? = some eF →
    eventAllocId? eA = some id → eventFreeId? eF = some id → i < j)

def errorFlagStep (b : Bool) : BoundaryEvent → Bool
  | .pyErrorSet => true
  | .pyErrorClear => false
  | _ => b

def errorFlagFrom (initial : Bool) : List BoundaryEvent → Bool
  | [] => initial
  | e :: es => errorFlagFrom (errorFlagStep initial e) es

def CPythonErrorDiscipline (initial final : Bool) (kind : RunOutcomeKind)
    (events : List BoundaryEvent) : Prop :=
  errorFlagFrom initial events = final ∧
  (kind = .pythonError → final = true) ∧
  (kind ≠ .pythonError → final = false) ∧
  (∀ i p, events[i]? = some (.pyErrorCheck p) →
    errorFlagFrom initial (events.take i) = p)

structure MemorySafety (B : BoundaryAssumptions) (d : DocPtr)
    (m0 m1 : Mem) (bs : Bytes) (events : List BoundaryEvent)
    (kind : RunOutcomeKind) (initialError finalError : Bool) : Prop where
  input_buffer : d.InputBuffer m0
  input_agrees : d.Agrees m0 bs
  input_preserved : ∀ i, i < d.len → d.loadByte? m1 i = d.loadByte? m0 i
  input_live : d.ptr.Live m1
  mem_wf : m0.WF ∧ m1.WF
  trace_wf : TraceWellFormed B.ffi m0 events m1
  no_double_free : TraceNoDoubleFree events
  no_zig_leaks : NoZigLeaks m1
  scratch_key_cache_discharged : ScratchKeyCacheDischarged events
  cpython_errors :
    CPythonErrorDiscipline initialError finalError kind events

/-! ## Concrete byte-buffer fixtures -/

def docOfBytes (l : List UInt8) : DocPtr :=
  { ptr :=
      { prov := { id := 0, gen := 0 }, offset := 0, width := 1,
        isConst := true, borrowed := true },
    len := l.length }

def memOfBytes (l : List UInt8) : Mem :=
  { cells := fun id =>
      if id = 0 then
        some
          { gen := 0, extent := l.length,
            bytes := fun j => (l[j]?).getD 0,
            init := fun j => decide (j < l.length),
            refs := 0, borrows := 1, owner := .cpython }
      else none,
    gens := fun _ => 0,
    nextId := 1,
    freeList := [] }

theorem docOfBytes_loadByte?_eq (l : List UInt8) {i : Nat} (hi : i < l.length) :
    (docOfBytes l).loadByte? (memOfBytes l) i = some l[i] := by
  have hil : i < (docOfBytes l).len := by simpa [docOfBytes] using hi
  unfold DocPtr.loadByte?
  rw [if_pos hil]
  have hle : i + 1 ≤ l.length := by omega
  have hload : (docOfBytes l).ptr.load? (memOfBytes l) i = .ok (l[i]).toNat := by
    unfold Ptr.load?
    simp [docOfBytes, memOfBytes, hi, hle, Cell.bytesNat_one]
  rw [hload]
  have hlt : (l[i]).toNat < 256 := l[i].toNat_lt
  simp [hlt, UInt8.ofNat_toNat]

theorem docOfBytes_agrees (l : List UInt8) :
    (docOfBytes l).Agrees (memOfBytes l) (ByteString.literal l) := by
  constructor
  · simp [docOfBytes, ByteString.length_eq_size]
  · intro i hi
    have hil : i < l.length := by simpa [docOfBytes] using hi
    rw [docOfBytes_loadByte?_eq l hil]
    simp [ByteString.getElem?_literal, List.getElem?_eq_getElem hil]

theorem docOfBytes_readable (l : List UInt8) {i : Nat} (hi : i < l.length) :
    (docOfBytes l).ptr.Readable (memOfBytes l) i := by
  refine ⟨{ gen := 0, extent := l.length,
            bytes := fun j => (l[j]?).getD 0,
            init := fun j => decide (j < l.length),
            refs := 0, borrows := 1, owner := .cpython }, ?_, ?_, ?_, ?_⟩
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]
    omega
  · intro k hk
    have hk' : k < 1 := by simpa [docOfBytes] using hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [docOfBytes, memOfBytes, hi]

theorem docOfBytes_input (l : List UInt8) (hlen : l.length < 2 ^ 63) :
    (docOfBytes l).InputBuffer (memOfBytes l) := by
  refine ⟨rfl, rfl, rfl, hlen, ?_⟩
  refine ⟨{ gen := 0, extent := l.length,
            bytes := fun j => (l[j]?).getD 0,
            init := fun j => decide (j < l.length),
            refs := 0, borrows := 1, owner := .cpython }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]
  · intro i hi
    have hil : i < l.length := by simpa [docOfBytes] using hi
    exact docOfBytes_readable l hil

theorem memOfBytes_wf (l : List UInt8) : (memOfBytes l).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [memOfBytes]
  · intro id hid
    simp [memOfBytes] at hid
  · intro id c hc
    by_cases hid : id = 0
    · subst hid
      simp [memOfBytes] at hc
      subst c
      simp [memOfBytes]
    · simp [memOfBytes, hid] at hc
  · intro id hid
    simp [memOfBytes] at hid
  · intro id hne
    by_cases hid : id = 0
    · subst hid; simp [memOfBytes]
    · simp [memOfBytes, hid] at hne
  · intro id hid
    have hid' : 1 ≤ id := by simpa [memOfBytes] using hid
    have hne : id ≠ 0 := by omega
    simp [memOfBytes, hne]

theorem docOfBytes_live (l : List UInt8) :
    (docOfBytes l).ptr.Live (memOfBytes l) := by
  refine ⟨{ gen := 0, extent := l.length,
            bytes := fun j => (l[j]?).getD 0,
            init := fun j => decide (j < l.length),
            refs := 0, borrows := 1, owner := .cpython }, ?_, ?_⟩
  · simp [docOfBytes, memOfBytes]
  · simp [docOfBytes, memOfBytes]

theorem memOfBytes_noZigLeaks (l : List UInt8) : NoZigLeaks (memOfBytes l) := by
  intro id c hc
  by_cases hid : id = 0
  · subst hid
    simp [memOfBytes] at hc
    subst c
    intro h
    cases h
  · simp [memOfBytes, hid] at hc

theorem w_docPtr_input :
    (docOfBytes [0x61]).InputBuffer (memOfBytes [0x61]) :=
  docOfBytes_input [0x61] (by decide)

theorem w_inputBufferSafety :
    InputBufferSafety (docOfBytes [0x61]) (memOfBytes [0x61]) :=
  inputBufferSafety_holds w_docPtr_input

theorem w_memorySafety_empty :
    MemorySafety emptyBoundaryAssumptions (docOfBytes []) (memOfBytes [])
      (memOfBytes []) (ByteString.literal []) [] .accepted false false := by
  refine
    { input_buffer := docOfBytes_input [] (by decide)
      input_agrees := docOfBytes_agrees []
      input_preserved := ?_
      input_live := docOfBytes_live []
      mem_wf := ⟨memOfBytes_wf [], memOfBytes_wf []⟩
      trace_wf := TraceWellFormed.nil (memOfBytes [])
      no_double_free := ?_
      no_zig_leaks := memOfBytes_noZigLeaks []
      scratch_key_cache_discharged := ?_
      cpython_errors := ?_ }
  · intro i hi
    simp [docOfBytes] at hi
  · intro p
    simp [TraceNoDoubleFree]
  · refine ⟨?_, ?_, ?_⟩
    · intro id h
      rcases h with ⟨e, he, -⟩
      simp at he
    · intro id h
      rcases h with ⟨e, he, -⟩
      simp at he
    · intro i j eA eF id hi hj _ _
      simp at hi
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro hk
      cases hk
    · intro _
      rfl
    · intro i p h
      simp at h

/-! ## Negative controls -/

def samplePtr : Ptr :=
  { prov := { id := 0, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

def memOfZigCell : Mem :=
  { cells := fun id =>
      if id = 0 then
        some
          { gen := 0, extent := 1, bytes := fun _ => 0,
            init := fun _ => true, refs := 0, borrows := 0, owner := .zig }
      else none,
    gens := fun _ => 0,
    nextId := 1,
    freeList := [] }

theorem w_noZigLeaks_fails : ¬ NoZigLeaks memOfZigCell := by
  intro h
  have hc : memOfZigCell.cells 0 =
      some { gen := 0, extent := 1, bytes := fun _ => 0,
             init := fun _ => true, refs := 0, borrows := 0, owner := .zig } := by
    simp [memOfZigCell]
  have hne := h 0 _ hc
  simp at hne

theorem w_traceNoDoubleFree_fails :
    ¬ TraceNoDoubleFree [.freeScratch samplePtr, .freeScratch samplePtr] := by
  intro h
  have hp := h samplePtr
  simp [TraceNoDoubleFree, samplePtr] at hp

theorem w_cpythonErrorDiscipline_fails :
    ¬ CPythonErrorDiscipline false false .pythonError [] := by
  intro h
  have hk : false = true := h.2.1 rfl
  cases hk

end Zjson.ParserProof.FusedRefinement
