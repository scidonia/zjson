/-
Source closure of the two pinned scalar pointer-field compound-assignment
statements:

* `python/src/zigolean_dumps.zig:93` — `self.len += len;`
* `python/src/zigolean_fused_ext.zig:272` — `self.i += 1;`

Each statement is parsed by the repository's measured Zig parser inside a
synthetic `fn __fragment() void { ... }` harness, encoded into a Z0 statement
under a normalized span context, checked against the recorded Z0 form, and
recorded as a Z0 program with a proved denotation: field read at its layout
offset, unsigned add, checked field store, and a `.fault .overflow` path when
the unsigned addition leaves the 64-bit range. Concrete witnesses exercise
both success and overflow with sentinel bytes preserved.

The encoder sequences an assignment with the remaining block statements, so
the single-statement fragment encodes as `.seq storeField (.skip)`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.BufferBaseClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Semantics.Model.StoreFacts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.JsonSurface.Syntax
open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc AllocId)
open Zjson.Semantics.Model

private abbrev s100 : Span := scSpan

private def caSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Pinned source statements -/

def bufferLenAddSourceText : String :=
  "        self.len += len;\n"

def bufferLenAddSha256 : String :=
  "2809bc91783846902f48be26bc0527b691cd4aedc1e16e858fe8a0be568c0f3a"

def parserIncSourceText : String :=
  "        self.i += 1;\n"

def parserIncSha256 : String :=
  "4966535505f3be66ec28ae11e0519959bba76b3e44a654e441d08fbe3c41ecdd"

def compoundAssignPins : List SourcePin :=
  [ ⟨"Buffer.appendShortFloat self.len += len",
       "python/src/zigolean_dumps.zig", 93, 93,
       bufferLenAddSourceText, bufferLenAddSha256⟩,
    ⟨"Parser.parseArray self.i += 1",
       "python/src/zigolean_fused_ext.zig", 272, 272,
       parserIncSourceText, parserIncSha256⟩ ]

theorem compoundAssignPins_count : compoundAssignPins.length = 2 := by
  decide

private def compoundAssignDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem compoundAssignPins_digests :
    compoundAssignPins.all (fun p => compoundAssignDigestShape p.sha256) = true := by
  decide

/-! ## Statement-fragment parsing and encoding guards -/

private def parseCompoundAssignFragment?
    (src : String) : Option Zjson.JsonSurface.Syntax.Stmt :=
  match Zjson.JsonSurface.Syntax.parseExt
      ("fn __fragment() void {\n" ++ src ++ "}\n") with
  | .error _ => none
  | .ok m =>
      match m.items.toList with
      | [.fnItem (.mk _ _ _ (some (.mk stmts _)) _ _ _ _ _)] =>
          match stmts.toList with
          | [s] => some s
          | _ => none
      | _ => none

/-- Parse and encode one source statement fragment with the normalized span
context. -/
def encodeCompoundAssignFragment? (ctx : EncCtx) (src : String) : Option Stmt :=
  match parseCompoundAssignFragment? src with
  | none => none
  | some s =>
      match encodeEncBlockStmts ctx [s] with
      | .error _ => none
      | .ok stmt => some stmt

/-! ## Encoded contexts, statements, and programs -/

private def bufferLenAddCtx : EncCtx :=
  { locals := [("self", 0, .ptr false bufferTy, .const),
               ("len", 1, Ty.usize, .const)],
    types := [("Buffer", bufferTy)],
    layout := bufferLayout,
    spans := caSpans }

private def parserIncCtx : EncCtx :=
  { locals := [("self", 0, parserPtrTy, .const)],
    types := [("Parser", parserTy)],
    layout := parserErrorLayout,
    spans := caSpans }

def bufferLenAddStoreStmt : Stmt :=
  .storeField s100 (.local s100 0 (.ptr false bufferTy)) "len"
    (.binop s100 Ty.usize .add
      (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")
      (.local s100 1 Ty.usize))

def bufferLenAddStmt : Stmt :=
  .seq s100 bufferLenAddStoreStmt (.skip s100)

def parserIncStoreStmt : Stmt :=
  .storeField s100 (.local s100 0 parserPtrTy) "i"
    (.binop s100 Ty.u64 .add
      (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")
      (.intLit s100 Ty.u64 1))

def parserIncStmt : Stmt :=
  .seq s100 parserIncStoreStmt (.skip s100)

#guard encodeCompoundAssignFragment? bufferLenAddCtx bufferLenAddSourceText ==
  some bufferLenAddStmt

#guard encodeCompoundAssignFragment? parserIncCtx parserIncSourceText ==
  some parserIncStmt

def bufferLenAddFunc : Func :=
  { span := s100, id := 0,
    params := [⟨s100, 0, .ptr false bufferTy⟩, ⟨s100, 1, Ty.usize⟩],
    ret := Ty.unit,
    body := .seq s100 bufferLenAddStmt (.ret s100 (.unitLit s100)) }

def bufferLenAddProgram : Program :=
  { funcs := [bufferLenAddFunc], externs := [], asserts := [], entry := 0,
    layout := bufferLayout, globals := [], tables := [] }

def parserIncFunc : Func :=
  { span := s100, id := 0,
    params := [⟨s100, 0, parserPtrTy⟩],
    ret := Ty.unit,
    body := .seq s100 parserIncStmt (.ret s100 (.unitLit s100)) }

def parserIncProgram : Program :=
  { funcs := [parserIncFunc], externs := [], asserts := [], entry := 0,
    layout := parserErrorLayout, globals := [], tables := [] }

theorem bufferLenAdd_program_wf : bufferLenAddProgram.wf = true := by
  decide

theorem parserInc_program_wf : parserIncProgram.wf = true := by
  decide

/-! ## Layout-table wrappers -/

private def bufferLayoutEntry : LayoutEntry :=
  ⟨568, [("storage", 0), ("heap", 512), ("owner", 520),
         ("len", 552), ("cap", 560)]⟩

private theorem bufferLen_field_read
    (p : Program) (self : PtrDesc) (h : Heap) (a : Alloc) (cur : Nat)
    (hlayout : p.layout = bufferLayout)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 552 + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (self.offset + 552) 8 = none)
    (hbytes : Ptr.bytesNat a (self.offset + 552) 8 = cur)
    (hcur : cur < 2 ^ 64) :
    readPtrField? p self bufferTy "len" h =
      .ok (.scalar (.int false 64 cur)) := by
  have h := readPtrField_u64_at p self "Buffer" bufferFields bufferLayoutEntry
    "len" h a 552 cur
    (by rw [hlayout]
        simp [bufferLayout, bufferLayoutEntry, LayoutTable.lookup, lookupPair?])
    (by simp [bufferFields, lookupPair?])
    (by simp [bufferLayoutEntry, lookupPair?])
    (by simp [bufferLayoutEntry])
    hlook hbound huninit hbytes hcur
  simpa [bufferTy] using h

private theorem bufferLen_field_store
    (p : Program) (self : PtrDesc) (h : Heap) (a : Alloc) (val : Nat)
    (hlayout : p.layout = bufferLayout)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 552 + 8 ≤ a.extent)
    (hval : val < 2 ^ 64) :
    storePtrField? p self bufferTy "len"
        (.scalar (.int false 64 val)) h =
      .ok (parserHeapWrite h self.alloc (self.offset + 552) val 8) := by
  have h := storePtrField_u64_at p self "Buffer" bufferFields bufferLayoutEntry
    "len" h a 552 val
    (by rw [hlayout]
        simp [bufferLayout, bufferLayoutEntry, LayoutTable.lookup, lookupPair?])
    (by simp [bufferFields, lookupPair?])
    (by simp [bufferLayoutEntry, lookupPair?])
    (by simp [bufferLayoutEntry])
    hconst hlook hbound hval
  simpa [bufferTy] using h

private theorem parserInc_field_read
    (p : Program) (self : PtrDesc) (h : Heap) (a : Alloc) (cur : Nat)
    (hlayout : p.layout = parserErrorLayout)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 16 + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (self.offset + 16) 8 = none)
    (hbytes : Ptr.bytesNat a (self.offset + 16) 8 = cur)
    (hcur : cur < 2 ^ 64) :
    readPtrField? p self parserTy "i" h =
      .ok (.scalar (.int false 64 cur)) := by
  have h := readPtrField_u64_at p self "Parser" parserFieldTypes parserLayoutEntry
    "i" h a 16 cur
    (parserLayout_lookup p hlayout)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    hlook hbound huninit hbytes hcur
  simpa [parserTy, parserFieldTypes] using h

private theorem parserInc_field_store
    (p : Program) (self : PtrDesc) (h : Heap) (a : Alloc) (val : Nat)
    (hlayout : p.layout = parserErrorLayout)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 16 + 8 ≤ a.extent)
    (hval : val < 2 ^ 64) :
    storePtrField? p self parserTy "i"
        (.scalar (.int false 64 val)) h =
      .ok (parserHeapWrite h self.alloc (self.offset + 16) val 8) := by
  have h := storePtrField_u64_at p self "Parser" parserFieldTypes parserLayoutEntry
    "i" h a 16 val
    (parserLayout_lookup p hlayout)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    hconst hlook hbound hval
  simpa [parserTy, parserFieldTypes] using h

/-! ## Heap write and stepping helpers -/

private theorem parserHeapWrite_frame (h : Heap) (id base v n : Nat) :
    HeapFrame h (parserHeapWrite h id base v n)
      (fun id' off => id' = id ∧ base ≤ off ∧ off < base + n) := by
  constructor
  · intro id' off hnot
    cases hlook : h.lookup id with
    | none => simp [parserHeapWrite, hlook]
    | some a =>
        have hpw : parserHeapWrite h id base v n =
            Ptr.storeLoop h id base v n 0 := by
          rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h id a hlook
            base v n 0 (by omega)]
          simp [parserHeapWrite, hlook]
        rw [hpw]
        exact Ptr.storeLoop_byte?_outside h id base v n 0 id' off hnot
  · intro id' off hnot
    cases hlook : h.lookup id with
    | none => simp [parserHeapWrite, hlook]
    | some a =>
        have hpw : parserHeapWrite h id base v n =
            Ptr.storeLoop h id base v n 0 := by
          rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h id a hlook
            base v n 0 (by omega)]
          simp [parserHeapWrite, hlook]
        rw [hpw]
        exact Ptr.storeLoop_initialized_outside h id base v n 0 id' off hnot

private theorem parserHeapWrite_byte_inside
    (h : Heap) (id base v n j : Nat) (a : Alloc)
    (hlook : h.lookup id = some a)
    (hbound : base + n ≤ a.extent) (hl : base ≤ j) (hr : j < base + n) :
    (parserHeapWrite h id base v n).byte? id j =
      some (UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))) := by
  have hlook' : h.allocs id = some a := by simpa [Heap.lookup] using hlook
  have hlt : j < a.extent := Nat.lt_of_lt_of_le hr hbound
  unfold parserHeapWrite Heap.byte? Heap.lookup Heap.setAlloc
  simp [hlook', hl, hr, hlt, Alloc.inBounds]

private theorem parserHeapWrite_initialized_inside'
    (h : Heap) (id base v n j : Nat) (a : Alloc)
    (hlook : h.lookup id = some a)
    (hbound : base + n ≤ a.extent) (hl : base ≤ j) (hr : j < base + n) :
    (parserHeapWrite h id base v n).initialized id j = true := by
  have hlook' : h.allocs id = some a := by simpa [Heap.lookup] using hlook
  have hlt : j < a.extent := Nat.lt_of_lt_of_le hr hbound
  unfold parserHeapWrite Heap.initialized Heap.lookup Heap.setAlloc
    Alloc.readable Alloc.inBounds
  simp [hlook', hl, hr, hlt]

private theorem parserHeapWrite_byte_outside'
    (h : Heap) (id base v n j : Nat)
    (hout : ¬ (base ≤ j ∧ j < base + n)) :
    (parserHeapWrite h id base v n).byte? id j = h.byte? id j := by
  unfold parserHeapWrite Heap.byte? Heap.lookup Heap.setAlloc
  cases hlook : h.allocs id with
  | none => simp [hlook]
  | some a =>
      have hout' : ¬ (j < base + n ∧ base ≤ j) := by omega
      simp [hlook, hout', Alloc.inBounds]

private theorem sc_expr_unitLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.expr st (.unitLit scSpan)) =
      .ev (.ok (.scalar .unit) st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

private theorem sc_expr_add_fault (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (a b : Expr)
    (va vb : Val) (f : SemFault)
    (ha : runTask p o (F - 1) (.expr st a) = .ev (.ok va st))
    (hb : runTask p o (F - 1) (.expr st b) = .ev (.ok vb st))
    (hr : evalBin .add va vb = .error f) :
    runTask p o F (.expr st (.binop scSpan ty .add a b)) =
      .ev (.fault f) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hb, hr]

private theorem sc_stmt_storeField_ptr_fault
    (p : Program) (o : ExternOracle) (F : Nat) (hF : 1 ≤ F)
    (st : State) (x : LocalId) (bty : Ty) (field : String) (rhs : Expr)
    (d : PtrDesc) (elemTy : Ty) (st1 : State) (f : SemFault)
    (hbase : runTask p o (F - 1)
        (.expr st (.local scSpan x bty)) =
        .ev (.ok (.singlePtr d elemTy) st1))
    (hrhs : runTask p o (F - 1) (.expr st1 rhs) = .ev (.fault f)) :
    runTask p o F
        (.stmt st (.storeField scSpan (.local scSpan x bty) field rhs)) =
      .ex (.faulted f) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hrhs]

private theorem sc_stmt_seq_faulted
    (p : Program) (o : ExternOracle) (F : Nat) (hF : 1 ≤ F)
    (st : State) (a b : Stmt) (f : SemFault)
    (ha : runTask p o (F - 1) (.stmt st a) = .ex (.faulted f)) :
    runTask p o F (.stmt st (.seq scSpan a b)) = .ex (.faulted f) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem sc_stmt_block_faulted
    (p : Program) (o : ExternOracle) (F : Nat) (hF : 2 ≤ F)
    (st : State) (sp : Span) (body : Stmt) (f : SemFault)
    (hbody : runTask p o (F - 1)
        (.stmt { st with defers := [] } body) = .ex (.faulted f)) :
    runTask p o F (.stmt st (.block sp body)) = .ex (.faulted f) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K
      (.stmt { st with defers := [] } body) = .ex (.faulted f) := by
    simpa using hbody
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbodyK]

private theorem sc_call_faulted
    (p : Program) (o : ExternOracle) (F : Nat) (hF : 1 ≤ F)
    (fid : Nat) (args : List Val) (st : State) (fn : Func) (f : SemFault)
    (hfunc : p.func? fid = some fn)
    (hlen : args.length = fn.params.length)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams fn.params args, defers := [] }
          (Stmt.block fn.span fn.body)) = .ex (.faulted f)) :
    runTask p o F (.call fid args st) = .run (.fault f) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody]

private theorem sc_evalBin_add_u64_overflow (a b : Nat) (h : 2 ^ 64 ≤ a + b) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .error .overflow := by
  have hnot : ¬ (a + b < 2 ^ 64) := by omega
  simp [evalBin, Val.ty?, Val.asNat?, hnot]

/-! ## Program denotations -/

theorem bufferLenAdd_program_denotation
    (self : PtrDesc) (len cur : Nat) (h : Heap) (a : Alloc)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 552 + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (self.offset + 552) 8 = none)
    (hbytes : Ptr.bytesNat a (self.offset + 552) 8 = cur)
    (hcur : cur < 2 ^ 64) (hlen : len < 2 ^ 64)
    (hsum : cur + len < 2 ^ 64) :
    ∃ st' : State,
      call bufferLenAddProgram ExternOracle.never 32 0
        [.singlePtr self bufferTy, .scalar (.int false 64 len)]
        { initialState with heap := h } =
        .ok (.scalar .unit) st' ∧
      st' = { initialState with
        heap := parserHeapWrite h self.alloc (self.offset + 552)
          (cur + len) 8 } ∧
      HeapFrame h st'.heap
        (fun id off => id = self.alloc ∧
          self.offset + 552 ≤ off ∧ off < self.offset + 552 + 8) ∧
      (∀ k, k < 8 →
        st'.heap.byte? self.alloc (self.offset + 552 + k) =
            some (wordByte (cur + len) k) ∧
        Heap.initialized st'.heap self.alloc
            (self.offset + 552 + k) = true) := by
  let p : Program := bufferLenAddProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := bufferLenAddFunc
  let selfVal : Val := .singlePtr self bufferTy
  let lenVal : Val := .scalar (.int false 64 len)
  let args : List Val := [selfVal, lenVal]
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params args, defers := [] }
  let h' : Heap := parserHeapWrite h self.alloc (self.offset + 552)
    (cur + len) 8
  let stStore : State := { stEntry with heap := h' }
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, f, bufferLenAddFunc, args, selfVal, lenVal,
      Env.ofParams, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, lenVal, .const⟩ := by
    simp [stEntry, st0, f, bufferLenAddFunc, args, selfVal, lenVal,
      Env.ofParams, Env.lookup]
  have hbase25 : runTask p o 25
      (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ hlook0
  have hbase27 : runTask p o 27
      (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 27 (by omega) stEntry 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ hlook0
  have hread : readPtrField? p self bufferTy "len" stEntry.heap =
      .ok (.scalar (.int false 64 cur)) := by
    have hp : p.layout = bufferLayout := by
      simp [p, bufferLenAddProgram]
    simpa [stEntry, st0] using
      bufferLen_field_read p self h a cur hp hlook hbound huninit hbytes hcur
  have hfield26 : runTask p o 26
      (.expr stEntry
        (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")) =
      .ev (.ok (.scalar (.int false 64 cur)) stEntry) :=
    sc_expr_field_ptr p o 26 (by omega) stEntry Ty.usize 0 (.ptr false bufferTy)
      "len" self bufferTy (.scalar (.int false 64 cur))
      (by simpa [selfVal] using hbase25) hread
  have hlen26 : runTask p o 26
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok lenVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 1 Ty.usize
      ⟨1, lenVal, .const⟩ hlook1
  have hadd : evalBin .add (.scalar (.int false 64 cur))
      (.scalar (.int false 64 len)) =
      .ok (.scalar (.int false 64 (cur + len))) :=
    sc_evalBin_add_u64 cur len hsum
  have hrhs27 : runTask p o 27
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")
          (.local s100 1 Ty.usize))) =
      .ev (.ok (.scalar (.int false 64 (cur + len))) stEntry) :=
    sc_expr_binop p o 27 (by omega) stEntry Ty.usize .add _ _
      (.scalar (.int false 64 cur)) lenVal
      (.scalar (.int false 64 (cur + len))) hfield26 hlen26 hadd
  have hstore : storePtrField? p self bufferTy "len"
      (.scalar (.int false 64 (cur + len))) stEntry.heap = .ok h' := by
    have hp : p.layout = bufferLayout := by
      simp [p, bufferLenAddProgram]
    simpa [stEntry, st0, h'] using
      bufferLen_field_store p self h a (cur + len) hp hconst hlook hbound hsum
  have hstore28 : runTask p o 28
      (.stmt stEntry bufferLenAddStoreStmt) =
      .ex (.normal stStore) := by
    have h := sc_stmt_storeField_ptr p o 28 (by omega) stEntry 0
      (.ptr false bufferTy) "len"
      (.binop s100 Ty.usize .add
        (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")
        (.local s100 1 Ty.usize))
      self bufferTy (.scalar (.int false 64 (cur + len)))
      stEntry stEntry ⟨0, selfVal, .const⟩ h'
      (by simpa [selfVal] using hbase27)
      hrhs27 hlook0 hstore
    simpa [bufferLenAddStoreStmt, stStore] using h
  have hskip28 : runTask p o 28 (.stmt stStore (.skip s100)) =
      .ex (.normal stStore) :=
    sc_stmt_skip p o 28 (by omega) stStore
  have hstmt29 : runTask p o 29
      (.stmt stEntry bufferLenAddStmt) =
      .ex (.normal stStore) := by
    have h := sc_stmt_seq p o 29 (by omega) stEntry
      bufferLenAddStoreStmt (.skip s100) stStore
      (.ex (.normal stStore)) hstore28 hskip28
    simpa [bufferLenAddStmt] using h
  have hunit28 : runTask p o 28
      (.expr stStore (.unitLit s100)) =
      .ev (.ok (.scalar .unit) stStore) :=
    sc_expr_unitLit p o 28 (by omega) stStore
  have hret29 : runTask p o 29
      (.stmt stStore (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stStore) :=
    sc_stmt_ret p o 29 (by omega) stStore (.unitLit s100)
      (.scalar .unit) stStore hunit28
  have hbody30 : runTask p o 30
      (.stmt stEntry
        (.seq s100 bufferLenAddStmt (.ret s100 (.unitLit s100)))) =
      .ex (.returned (.scalar .unit) stStore) := by
    have h := sc_stmt_seq p o 30 (by omega) stEntry bufferLenAddStmt
      (.ret s100 (.unitLit s100)) stStore
      (.ex (.returned (.scalar .unit) stStore)) hstmt29 hret29
    simpa using h
  have hdefers : stStore.defers = [] := by simp [stStore, stEntry]
  have hblock31 : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar .unit) stStore) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.scalar .unit) stStore) := by
      have hdef : { stEntry with defers := [] } = stEntry := by
        simp [stEntry]
      rw [hdef]
      simpa [f, bufferLenAddFunc] using hbody30
    have h := sc_stmt_block_returned p o 31 (by omega) stEntry f.span f.body
      (.scalar .unit) stStore hb hdefers
    simpa [stStore, stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, bufferLenAddProgram, f, bufferLenAddFunc, Program.func?]
  have hlenArgs : args.length = f.params.length := by
    simp [args, f, bufferLenAddFunc]
  have hty : (.scalar .unit : Val).hasTy f.ret = true := by
    simp [f, bufferLenAddFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall32 : runTask p o 32 (.call 0 args st0) =
      .run (.ok (.scalar .unit)
        { stStore with env := st0.env, defers := st0.defers }) :=
    sc_call_returned p o 32 (by omega) 0 args st0 f
      (.scalar .unit) stStore hfunc hlenArgs
      (by simpa [stEntry] using hblock31) hty
  have hcall : call p o 32 0 args st0 =
      .ok (.scalar .unit) { initialState with heap := h' } := by
    have hfinal : { stStore with env := st0.env, defers := st0.defers } =
        { initialState with heap := h' } := by
      simp [stStore, stEntry, st0, initialState]
    simp only [call]
    rw [hcall32]
    simp [hfinal, TaskRes.asRun]
  have hframe : HeapFrame h h'
      (fun id off => id = self.alloc ∧
        self.offset + 552 ≤ off ∧ off < self.offset + 552 + 8) := by
    have hfr := parserHeapWrite_frame h self.alloc (self.offset + 552)
      (cur + len) 8
    simpa using hfr
  refine ⟨{ initialState with heap := h' }, ?_, rfl, ?_, ?_⟩
  · simpa [p, o, args, selfVal, lenVal, st0] using hcall
  · simpa [h'] using hframe
  · intro k hk
    have hl : self.offset + 552 ≤ self.offset + 552 + k := by omega
    have hr : self.offset + 552 + k < self.offset + 552 + 8 := by omega
    have hbyteEq : h'.byte? self.alloc (self.offset + 552 + k) =
        some (UInt8.ofNat
          (Nat.shiftRight (cur + len)
            (8 * (self.offset + 552 + k - (self.offset + 552))))) :=
      parserHeapWrite_byte_inside h self.alloc (self.offset + 552)
        (cur + len) 8 (self.offset + 552 + k) a hlook hbound hl hr
    have hsub : self.offset + 552 + k - (self.offset + 552) = k := by omega
    have hbyteEq' : h'.byte? self.alloc (self.offset + 552 + k) =
        some (UInt8.ofNat (Nat.shiftRight (cur + len) (8 * k))) := by
      simpa [h', hsub] using hbyteEq
    have hinit := parserHeapWrite_initialized_inside' h self.alloc
      (self.offset + 552) (cur + len) 8 (self.offset + 552 + k) a
      hlook hbound hl hr
    constructor
    · have hwb : UInt8.ofNat (Nat.shiftRight (cur + len) (8 * k)) =
          wordByte (cur + len) k := by
        simp [wordByte]
      rw [hwb] at hbyteEq'
      simpa [h'] using hbyteEq'
    · simpa [h'] using hinit

theorem bufferLenAdd_program_overflow
    (self : PtrDesc) (len cur : Nat) (h : Heap) (a : Alloc)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 552 + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (self.offset + 552) 8 = none)
    (hbytes : Ptr.bytesNat a (self.offset + 552) 8 = cur)
    (hcur : cur < 2 ^ 64) (hlen : len < 2 ^ 64)
    (hover : 2 ^ 64 ≤ cur + len) :
    call bufferLenAddProgram ExternOracle.never 32 0
      [.singlePtr self bufferTy, .scalar (.int false 64 len)]
      { initialState with heap := h } =
      .fault .overflow := by
  let p : Program := bufferLenAddProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := bufferLenAddFunc
  let selfVal : Val := .singlePtr self bufferTy
  let lenVal : Val := .scalar (.int false 64 len)
  let args : List Val := [selfVal, lenVal]
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params args, defers := [] }
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, f, bufferLenAddFunc, args, selfVal, lenVal,
      Env.ofParams, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, lenVal, .const⟩ := by
    simp [stEntry, st0, f, bufferLenAddFunc, args, selfVal, lenVal,
      Env.ofParams, Env.lookup]
  have hbase27 : runTask p o 27
      (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 27 (by omega) stEntry 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ hlook0
  have hbase25 : runTask p o 25
      (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ hlook0
  have hread : readPtrField? p self bufferTy "len" stEntry.heap =
      .ok (.scalar (.int false 64 cur)) := by
    have hp : p.layout = bufferLayout := by
      simp [p, bufferLenAddProgram]
    simpa [stEntry, st0] using
      bufferLen_field_read p self h a cur hp hlook hbound huninit hbytes hcur
  have hfield26 : runTask p o 26
      (.expr stEntry
        (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")) =
      .ev (.ok (.scalar (.int false 64 cur)) stEntry) :=
    sc_expr_field_ptr p o 26 (by omega) stEntry Ty.usize 0 (.ptr false bufferTy)
      "len" self bufferTy (.scalar (.int false 64 cur))
      (by simpa [selfVal] using hbase25) hread
  have hlen26 : runTask p o 26
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok lenVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 1 Ty.usize
      ⟨1, lenVal, .const⟩ hlook1
  have hoverEval : evalBin .add (.scalar (.int false 64 cur))
      (.scalar (.int false 64 len)) = .error .overflow :=
    sc_evalBin_add_u64_overflow cur len hover
  have hrhs27 : runTask p o 27
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")
          (.local s100 1 Ty.usize))) =
      .ev (.fault .overflow) :=
    sc_expr_add_fault p o 27 (by omega) stEntry Ty.usize _ _
      (.scalar (.int false 64 cur)) lenVal .overflow hfield26 hlen26 hoverEval
  have hstore28 : runTask p o 28
      (.stmt stEntry bufferLenAddStoreStmt) =
      .ex (.faulted .overflow) := by
    have h := sc_stmt_storeField_ptr_fault p o 28 (by omega) stEntry 0
      (.ptr false bufferTy) "len"
      (.binop s100 Ty.usize .add
        (.field s100 Ty.usize (.local s100 0 (.ptr false bufferTy)) "len")
        (.local s100 1 Ty.usize))
      self bufferTy stEntry .overflow
      (by simpa [selfVal] using hbase27) hrhs27
    simpa [bufferLenAddStoreStmt] using h
  have hstmt29 : runTask p o 29
      (.stmt stEntry bufferLenAddStmt) =
      .ex (.faulted .overflow) := by
    have h := sc_stmt_seq_faulted p o 29 (by omega) stEntry
      bufferLenAddStoreStmt (.skip s100) .overflow hstore28
    simpa [bufferLenAddStmt] using h
  have hbody30 : runTask p o 30
      (.stmt stEntry
        (.seq s100 bufferLenAddStmt (.ret s100 (.unitLit s100)))) =
      .ex (.faulted .overflow) := by
    have h := sc_stmt_seq_faulted p o 30 (by omega) stEntry bufferLenAddStmt
      (.ret s100 (.unitLit s100)) .overflow hstmt29
    simpa using h
  have hblock31 : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.faulted .overflow) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.faulted .overflow) := by
      have hdef : { stEntry with defers := [] } = stEntry := by
        simp [stEntry]
      rw [hdef]
      simpa [f, bufferLenAddFunc] using hbody30
    have h := sc_stmt_block_faulted p o 31 (by omega) stEntry f.span f.body
      .overflow hb
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, bufferLenAddProgram, f, bufferLenAddFunc, Program.func?]
  have hlenArgs : args.length = f.params.length := by
    simp [args, f, bufferLenAddFunc]
  have hcall32 : runTask p o 32 (.call 0 args st0) =
      .run (.fault .overflow) :=
    sc_call_faulted p o 32 (by omega) 0 args st0 f .overflow hfunc hlenArgs
      (by simpa [stEntry] using hblock31)
  have hcall : call p o 32 0 args st0 = .fault .overflow := by
    simp only [call]
    rw [hcall32]
    simp [TaskRes.asRun]
  simpa [p, o, args, selfVal, lenVal, st0] using hcall

theorem parserInc_program_denotation
    (self : PtrDesc) (cur : Nat) (h : Heap) (a : Alloc)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 16 + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (self.offset + 16) 8 = none)
    (hbytes : Ptr.bytesNat a (self.offset + 16) 8 = cur)
    (hcur : cur < 2 ^ 64) (hinc : cur + 1 < 2 ^ 64) :
    ∃ st' : State,
      call parserIncProgram ExternOracle.never 32 0
        [.singlePtr self parserTy]
        { initialState with heap := h } =
        .ok (.scalar .unit) st' ∧
      st' = { initialState with
        heap := parserHeapWrite h self.alloc (self.offset + 16)
          (cur + 1) 8 } ∧
      HeapFrame h st'.heap
        (fun id off => id = self.alloc ∧
          self.offset + 16 ≤ off ∧ off < self.offset + 16 + 8) ∧
      (∀ k, k < 8 →
        st'.heap.byte? self.alloc (self.offset + 16 + k) =
            some (wordByte (cur + 1) k) ∧
        Heap.initialized st'.heap self.alloc
            (self.offset + 16 + k) = true) := by
  let p : Program := parserIncProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := parserIncFunc
  let selfVal : Val := .singlePtr self parserTy
  let args : List Val := [selfVal]
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params args, defers := [] }
  let h' : Heap := parserHeapWrite h self.alloc (self.offset + 16) (cur + 1) 8
  let stStore : State := { stEntry with heap := h' }
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, f, parserIncFunc, args, selfVal, Env.ofParams,
      Env.lookup]
  have hbase25 : runTask p o 25
      (.expr stEntry (.local s100 0 parserPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 0 parserPtrTy
      ⟨0, selfVal, .const⟩ hlook0
  have hbase27 : runTask p o 27
      (.expr stEntry (.local s100 0 parserPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 27 (by omega) stEntry 0 parserPtrTy
      ⟨0, selfVal, .const⟩ hlook0
  have hread : readPtrField? p self parserTy "i" stEntry.heap =
      .ok (.scalar (.int false 64 cur)) := by
    have hp : p.layout = parserErrorLayout := by
      simp [p, parserIncProgram]
    simpa [stEntry, st0] using
      parserInc_field_read p self h a cur hp hlook hbound huninit hbytes hcur
  have hfield26 : runTask p o 26
      (.expr stEntry
        (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")) =
      .ev (.ok (.scalar (.int false 64 cur)) stEntry) :=
    sc_expr_field_ptr p o 26 (by omega) stEntry Ty.u64 0 parserPtrTy
      "i" self parserTy (.scalar (.int false 64 cur))
      (by simpa [selfVal] using hbase25) hread
  have hone26 : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.u64 1
      (.scalar (.int false 64 1))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64])
  have hadd : evalBin .add (.scalar (.int false 64 cur))
      (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 64 (cur + 1))) :=
    sc_evalBin_add_u64 cur 1 hinc
  have hrhs27 : runTask p o 27
      (.expr stEntry
        (.binop s100 Ty.u64 .add
          (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")
          (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (cur + 1))) stEntry) :=
    sc_expr_binop p o 27 (by omega) stEntry Ty.u64 .add _ _
      (.scalar (.int false 64 cur)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (cur + 1))) hfield26 hone26 hadd
  have hstore : storePtrField? p self parserTy "i"
      (.scalar (.int false 64 (cur + 1))) stEntry.heap = .ok h' := by
    have hp : p.layout = parserErrorLayout := by
      simp [p, parserIncProgram]
    simpa [stEntry, st0, h'] using
      parserInc_field_store p self h a (cur + 1) hp hconst hlook hbound hinc
  have hstore28 : runTask p o 28
      (.stmt stEntry parserIncStoreStmt) =
      .ex (.normal stStore) := by
    have h := sc_stmt_storeField_ptr p o 28 (by omega) stEntry 0
      parserPtrTy "i"
      (.binop s100 Ty.u64 .add
        (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")
        (.intLit s100 Ty.u64 1))
      self parserTy (.scalar (.int false 64 (cur + 1)))
      stEntry stEntry ⟨0, selfVal, .const⟩ h'
      (by simpa [selfVal] using hbase27)
      hrhs27 hlook0 hstore
    simpa [parserIncStoreStmt, stStore] using h
  have hskip28 : runTask p o 28 (.stmt stStore (.skip s100)) =
      .ex (.normal stStore) :=
    sc_stmt_skip p o 28 (by omega) stStore
  have hstmt29 : runTask p o 29
      (.stmt stEntry parserIncStmt) =
      .ex (.normal stStore) := by
    have h := sc_stmt_seq p o 29 (by omega) stEntry
      parserIncStoreStmt (.skip s100) stStore
      (.ex (.normal stStore)) hstore28 hskip28
    simpa [parserIncStmt] using h
  have hunit28 : runTask p o 28
      (.expr stStore (.unitLit s100)) =
      .ev (.ok (.scalar .unit) stStore) :=
    sc_expr_unitLit p o 28 (by omega) stStore
  have hret29 : runTask p o 29
      (.stmt stStore (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stStore) :=
    sc_stmt_ret p o 29 (by omega) stStore (.unitLit s100)
      (.scalar .unit) stStore hunit28
  have hbody30 : runTask p o 30
      (.stmt stEntry
        (.seq s100 parserIncStmt (.ret s100 (.unitLit s100)))) =
      .ex (.returned (.scalar .unit) stStore) := by
    have h := sc_stmt_seq p o 30 (by omega) stEntry parserIncStmt
      (.ret s100 (.unitLit s100)) stStore
      (.ex (.returned (.scalar .unit) stStore)) hstmt29 hret29
    simpa using h
  have hdefers : stStore.defers = [] := by simp [stStore, stEntry]
  have hblock31 : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar .unit) stStore) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.scalar .unit) stStore) := by
      have hdef : { stEntry with defers := [] } = stEntry := by
        simp [stEntry]
      rw [hdef]
      simpa [f, parserIncFunc] using hbody30
    have h := sc_stmt_block_returned p o 31 (by omega) stEntry f.span f.body
      (.scalar .unit) stStore hb hdefers
    simpa [stStore, stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, parserIncProgram, f, parserIncFunc, Program.func?]
  have hlenArgs : args.length = f.params.length := by
    simp [args, f, parserIncFunc]
  have hty : (.scalar .unit : Val).hasTy f.ret = true := by
    simp [f, parserIncFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall32 : runTask p o 32 (.call 0 args st0) =
      .run (.ok (.scalar .unit)
        { stStore with env := st0.env, defers := st0.defers }) :=
    sc_call_returned p o 32 (by omega) 0 args st0 f
      (.scalar .unit) stStore hfunc hlenArgs
      (by simpa [stEntry] using hblock31) hty
  have hcall : call p o 32 0 args st0 =
      .ok (.scalar .unit) { initialState with heap := h' } := by
    have hfinal : { stStore with env := st0.env, defers := st0.defers } =
        { initialState with heap := h' } := by
      simp [stStore, stEntry, st0, initialState]
    simp only [call]
    rw [hcall32]
    simp [hfinal, TaskRes.asRun]
  have hframe : HeapFrame h h'
      (fun id off => id = self.alloc ∧
        self.offset + 16 ≤ off ∧ off < self.offset + 16 + 8) := by
    have hfr := parserHeapWrite_frame h self.alloc (self.offset + 16)
      (cur + 1) 8
    simpa using hfr
  refine ⟨{ initialState with heap := h' }, ?_, rfl, ?_, ?_⟩
  · simpa [p, o, args, selfVal, st0] using hcall
  · simpa [h'] using hframe
  · intro k hk
    have hl : self.offset + 16 ≤ self.offset + 16 + k := by omega
    have hr : self.offset + 16 + k < self.offset + 16 + 8 := by omega
    have hbyteEq : h'.byte? self.alloc (self.offset + 16 + k) =
        some (UInt8.ofNat
          (Nat.shiftRight (cur + 1)
            (8 * (self.offset + 16 + k - (self.offset + 16))))) :=
      parserHeapWrite_byte_inside h self.alloc (self.offset + 16)
        (cur + 1) 8 (self.offset + 16 + k) a hlook hbound hl hr
    have hsub : self.offset + 16 + k - (self.offset + 16) = k := by omega
    have hbyteEq' : h'.byte? self.alloc (self.offset + 16 + k) =
        some (UInt8.ofNat (Nat.shiftRight (cur + 1) (8 * k))) := by
      simpa [h', hsub] using hbyteEq
    have hinit := parserHeapWrite_initialized_inside' h self.alloc
      (self.offset + 16) (cur + 1) 8 (self.offset + 16 + k) a
      hlook hbound hl hr
    constructor
    · have hwb : UInt8.ofNat (Nat.shiftRight (cur + 1) (8 * k)) =
          wordByte (cur + 1) k := by
        simp [wordByte]
      rw [hwb] at hbyteEq'
      simpa [h'] using hbyteEq'
    · simpa [h'] using hinit

theorem parserInc_program_overflow
    (self : PtrDesc) (cur : Nat) (h : Heap) (a : Alloc)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 16 + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (self.offset + 16) 8 = none)
    (hbytes : Ptr.bytesNat a (self.offset + 16) 8 = cur)
    (hcur : cur < 2 ^ 64)
    (hover : 2 ^ 64 ≤ cur + 1) :
    call parserIncProgram ExternOracle.never 32 0
      [.singlePtr self parserTy]
      { initialState with heap := h } =
      .fault .overflow := by
  let p : Program := parserIncProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := parserIncFunc
  let selfVal : Val := .singlePtr self parserTy
  let args : List Val := [selfVal]
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params args, defers := [] }
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, f, parserIncFunc, args, selfVal, Env.ofParams,
      Env.lookup]
  have hbase27 : runTask p o 27
      (.expr stEntry (.local s100 0 parserPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 27 (by omega) stEntry 0 parserPtrTy
      ⟨0, selfVal, .const⟩ hlook0
  have hbase25 : runTask p o 25
      (.expr stEntry (.local s100 0 parserPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 0 parserPtrTy
      ⟨0, selfVal, .const⟩ hlook0
  have hread : readPtrField? p self parserTy "i" stEntry.heap =
      .ok (.scalar (.int false 64 cur)) := by
    have hp : p.layout = parserErrorLayout := by
      simp [p, parserIncProgram]
    simpa [stEntry, st0] using
      parserInc_field_read p self h a cur hp hlook hbound huninit hbytes hcur
  have hfield26 : runTask p o 26
      (.expr stEntry
        (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")) =
      .ev (.ok (.scalar (.int false 64 cur)) stEntry) :=
    sc_expr_field_ptr p o 26 (by omega) stEntry Ty.u64 0 parserPtrTy
      "i" self parserTy (.scalar (.int false 64 cur))
      (by simpa [selfVal] using hbase25) hread
  have hone26 : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.u64 1
      (.scalar (.int false 64 1))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64])
  have hoverEval : evalBin .add (.scalar (.int false 64 cur))
      (.scalar (.int false 64 1)) = .error .overflow :=
    sc_evalBin_add_u64_overflow cur 1 hover
  have hrhs27 : runTask p o 27
      (.expr stEntry
        (.binop s100 Ty.u64 .add
          (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")
          (.intLit s100 Ty.u64 1))) =
      .ev (.fault .overflow) :=
    sc_expr_add_fault p o 27 (by omega) stEntry Ty.u64 _ _
      (.scalar (.int false 64 cur)) (.scalar (.int false 64 1)) .overflow
      hfield26 hone26 hoverEval
  have hstore28 : runTask p o 28
      (.stmt stEntry parserIncStoreStmt) =
      .ex (.faulted .overflow) := by
    have h := sc_stmt_storeField_ptr_fault p o 28 (by omega) stEntry 0
      parserPtrTy "i"
      (.binop s100 Ty.u64 .add
        (.field s100 Ty.u64 (.local s100 0 parserPtrTy) "i")
        (.intLit s100 Ty.u64 1))
      self parserTy stEntry .overflow
      (by simpa [selfVal] using hbase27) hrhs27
    simpa [parserIncStoreStmt] using h
  have hstmt29 : runTask p o 29
      (.stmt stEntry parserIncStmt) =
      .ex (.faulted .overflow) := by
    have h := sc_stmt_seq_faulted p o 29 (by omega) stEntry
      parserIncStoreStmt (.skip s100) .overflow hstore28
    simpa [parserIncStmt] using h
  have hbody30 : runTask p o 30
      (.stmt stEntry
        (.seq s100 parserIncStmt (.ret s100 (.unitLit s100)))) =
      .ex (.faulted .overflow) := by
    have h := sc_stmt_seq_faulted p o 30 (by omega) stEntry parserIncStmt
      (.ret s100 (.unitLit s100)) .overflow hstmt29
    simpa using h
  have hblock31 : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.faulted .overflow) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.faulted .overflow) := by
      have hdef : { stEntry with defers := [] } = stEntry := by
        simp [stEntry]
      rw [hdef]
      simpa [f, parserIncFunc] using hbody30
    have h := sc_stmt_block_faulted p o 31 (by omega) stEntry f.span f.body
      .overflow hb
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, parserIncProgram, f, parserIncFunc, Program.func?]
  have hlenArgs : args.length = f.params.length := by
    simp [args, f, parserIncFunc]
  have hcall32 : runTask p o 32 (.call 0 args st0) =
      .run (.fault .overflow) :=
    sc_call_faulted p o 32 (by omega) 0 args st0 f .overflow hfunc hlenArgs
      (by simpa [stEntry] using hblock31)
  have hcall : call p o 32 0 args st0 = .fault .overflow := by
    simp only [call]
    rw [hcall32]
    simp [TaskRes.asRun]
  simpa [p, o, args, selfVal, st0] using hcall

/-! ## Concrete start heaps and witnesses -/

def bufferLenSelf : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

def bufferLenStartAlloc (cur : Nat) : Alloc :=
  { extent := 568,
    bytes := fun j =>
      if 552 ≤ j ∧ j < 560 then wordByte cur (j - 552)
      else if j = 0 then 0xAA
      else if j = 567 then 0x55
      else 0x5A,
    init := fun j => decide (j < 568) }

def bufferLenStartHeap (cur : Nat) : Heap :=
  Heap.empty.setAlloc 0 (bufferLenStartAlloc cur)

def parserIncSelf : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

def parserIncStartAlloc (cur : Nat) : Alloc :=
  { extent := 72,
    bytes := fun j =>
      if 16 ≤ j ∧ j < 24 then wordByte cur (j - 16)
      else if j = 0 then 0xAA
      else if j = 71 then 0x55
      else 0x5A,
    init := fun j => decide (j < 72) }

def parserIncStartHeap (cur : Nat) : Heap :=
  Heap.empty.setAlloc 0 (parserIncStartAlloc cur)

private theorem bufferLenStartHeap_lookup (cur : Nat) :
    (bufferLenStartHeap cur).lookup 0 = some (bufferLenStartAlloc cur) := by
  simp [bufferLenStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem parserIncStartHeap_lookup (cur : Nat) :
    (parserIncStartHeap cur).lookup 0 = some (parserIncStartAlloc cur) := by
  simp [parserIncStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem bufferLenStartAlloc_uninit (cur : Nat) :
    Ptr.uninit? (bufferLenStartAlloc cur) 552 8 = none := by
  apply uninit?_none_of_readable
  · intro j hj
    have hj' : j < 568 := by simpa [bufferLenStartAlloc] using hj
    simp [bufferLenStartAlloc, Alloc.readable, Alloc.inBounds, hj']
  · simp [bufferLenStartAlloc]

private theorem parserIncStartAlloc_uninit (cur : Nat) :
    Ptr.uninit? (parserIncStartAlloc cur) 16 8 = none := by
  apply uninit?_none_of_readable
  · intro j hj
    have hj' : j < 72 := by simpa [parserIncStartAlloc] using hj
    simp [parserIncStartAlloc, Alloc.readable, Alloc.inBounds, hj']
  · simp [parserIncStartAlloc]

private theorem bufferLenStartAlloc_bytesNat (cur : Nat) (hcur : cur < 2 ^ 64) :
    Ptr.bytesNat (bufferLenStartAlloc cur) 552 8 = cur := by
  have hb : ∀ j, j < 8 →
      (bufferLenStartAlloc cur).bytes (552 + j) = wordByte cur j := by
    intro j hj
    have h1 : 552 ≤ 552 + j := by omega
    have h2 : 552 + j < 560 := by omega
    have hsub : 552 + j - 552 = j := by omega
    simp [bufferLenStartAlloc, h1, h2, hsub]
  have h := Ptr.bytesNat_of_wordByte (bufferLenStartAlloc cur) 552 cur 8 hb
  rwa [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hcur] at h

private theorem parserIncStartAlloc_bytesNat (cur : Nat) (hcur : cur < 2 ^ 64) :
    Ptr.bytesNat (parserIncStartAlloc cur) 16 8 = cur := by
  have hb : ∀ j, j < 8 →
      (parserIncStartAlloc cur).bytes (16 + j) = wordByte cur j := by
    intro j hj
    have h1 : 16 ≤ 16 + j := by omega
    have h2 : 16 + j < 24 := by omega
    have hsub : 16 + j - 16 = j := by omega
    simp [parserIncStartAlloc, h1, h2, hsub]
  have h := Ptr.bytesNat_of_wordByte (parserIncStartAlloc cur) 16 cur 8 hb
  rwa [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hcur] at h

theorem witness_bufferLenAdd_success :
    ∃ st' : State,
      call bufferLenAddProgram ExternOracle.never 32 0
        [.singlePtr bufferLenSelf bufferTy,
         .scalar (.int false 64 7)]
        { initialState with heap := bufferLenStartHeap 41 } =
        .ok (.scalar .unit) st' ∧
      (∀ k, k < 8 →
        st'.heap.byte? 0 (552 + k) = some (wordByte 48 k) ∧
        Heap.initialized st'.heap 0 (552 + k) = true) ∧
      st'.heap.byte? 0 0 = some 0xAA ∧
      st'.heap.byte? 0 567 = some 0x55 := by
  obtain ⟨st', hcall, hst, _hframe, hbytes⟩ :=
    bufferLenAdd_program_denotation bufferLenSelf 7 41
      (bufferLenStartHeap 41) (bufferLenStartAlloc 41)
      rfl (bufferLenStartHeap_lookup 41) (by decide)
      (bufferLenStartAlloc_uninit 41)
      (bufferLenStartAlloc_bytesNat 41 (by decide))
      (by decide) (by decide) (by decide)
  refine ⟨st', hcall, ?_, ?_, ?_⟩
  · intro k hk
    have hb := hbytes k hk
    simpa [bufferLenSelf] using hb
  · have hout0 : ¬ (552 ≤ 0 ∧ 0 < 552 + 8) := by omega
    have hb0 : st'.heap.byte? 0 0 = (bufferLenStartHeap 41).byte? 0 0 := by
      rw [hst]
      exact parserHeapWrite_byte_outside' (bufferLenStartHeap 41) 0 552
        (41 + 7) 8 0 hout0
    rw [hb0]
    simp [bufferLenStartHeap, bufferLenStartAlloc, Heap.setAlloc,
      Heap.lookup, Heap.byte?, Heap.empty, Alloc.inBounds]
  · have hout567 : ¬ (552 ≤ 567 ∧ 567 < 552 + 8) := by omega
    have hb567 : st'.heap.byte? 0 567 =
        (bufferLenStartHeap 41).byte? 0 567 := by
      rw [hst]
      exact parserHeapWrite_byte_outside' (bufferLenStartHeap 41) 0 552
        (41 + 7) 8 567 hout567
    rw [hb567]
    simp [bufferLenStartHeap, bufferLenStartAlloc, Heap.setAlloc,
      Heap.lookup, Heap.byte?, Heap.empty, Alloc.inBounds]

theorem witness_bufferLenAdd_overflow :
    call bufferLenAddProgram ExternOracle.never 32 0
      [.singlePtr bufferLenSelf bufferTy,
       .scalar (.int false 64 1)]
      { initialState with heap := bufferLenStartHeap (2 ^ 64 - 1) } =
      .fault .overflow :=
  bufferLenAdd_program_overflow bufferLenSelf 1 (2 ^ 64 - 1)
    (bufferLenStartHeap (2 ^ 64 - 1)) (bufferLenStartAlloc (2 ^ 64 - 1))
    rfl (bufferLenStartHeap_lookup (2 ^ 64 - 1)) (by decide)
    (bufferLenStartAlloc_uninit (2 ^ 64 - 1))
    (bufferLenStartAlloc_bytesNat (2 ^ 64 - 1) (by decide))
    (by decide) (by decide) (by omega)

theorem witness_parserInc_success :
    ∃ st' : State,
      call parserIncProgram ExternOracle.never 32 0
        [.singlePtr parserIncSelf parserTy]
        { initialState with heap := parserIncStartHeap 41 } =
        .ok (.scalar .unit) st' ∧
      (∀ k, k < 8 →
        st'.heap.byte? 0 (16 + k) = some (wordByte 42 k) ∧
        Heap.initialized st'.heap 0 (16 + k) = true) ∧
      st'.heap.byte? 0 0 = some 0xAA ∧
      st'.heap.byte? 0 71 = some 0x55 := by
  obtain ⟨st', hcall, hst, _hframe, hbytes⟩ :=
    parserInc_program_denotation parserIncSelf 41
      (parserIncStartHeap 41) (parserIncStartAlloc 41)
      rfl (parserIncStartHeap_lookup 41) (by decide)
      (parserIncStartAlloc_uninit 41)
      (parserIncStartAlloc_bytesNat 41 (by decide))
      (by decide) (by decide)
  refine ⟨st', hcall, ?_, ?_, ?_⟩
  · intro k hk
    have hb := hbytes k hk
    simpa [parserIncSelf] using hb
  · have hout0 : ¬ (16 ≤ 0 ∧ 0 < 16 + 8) := by omega
    have hb0 : st'.heap.byte? 0 0 = (parserIncStartHeap 41).byte? 0 0 := by
      rw [hst]
      exact parserHeapWrite_byte_outside' (parserIncStartHeap 41) 0 16
        (41 + 1) 8 0 hout0
    rw [hb0]
    simp [parserIncStartHeap, parserIncStartAlloc, Heap.setAlloc,
      Heap.lookup, Heap.byte?, Heap.empty, Alloc.inBounds]
  · have hout71 : ¬ (16 ≤ 71 ∧ 71 < 16 + 8) := by omega
    have hb71 : st'.heap.byte? 0 71 =
        (parserIncStartHeap 41).byte? 0 71 := by
      rw [hst]
      exact parserHeapWrite_byte_outside' (parserIncStartHeap 41) 0 16
        (41 + 1) 8 71 hout71
    rw [hb71]
    simp [parserIncStartHeap, parserIncStartAlloc, Heap.setAlloc,
      Heap.lookup, Heap.byte?, Heap.empty, Alloc.inBounds]

theorem witness_parserInc_overflow :
    call parserIncProgram ExternOracle.never 32 0
      [.singlePtr parserIncSelf parserTy]
      { initialState with heap := parserIncStartHeap (2 ^ 64 - 1) } =
      .fault .overflow :=
  parserInc_program_overflow parserIncSelf (2 ^ 64 - 1)
    (parserIncStartHeap (2 ^ 64 - 1)) (parserIncStartAlloc (2 ^ 64 - 1))
    rfl (parserIncStartHeap_lookup (2 ^ 64 - 1)) (by decide)
    (parserIncStartAlloc_uninit (2 ^ 64 - 1))
    (parserIncStartAlloc_bytesNat (2 ^ 64 - 1) (by decide))
    (by decide) (by omega)

end Zjson.Theory.ZigSubset.SourceClosure
