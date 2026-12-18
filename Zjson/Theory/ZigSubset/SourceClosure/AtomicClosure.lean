/-
Source closure of the shipped atomic entry-table guard
(`python/src/zigolean_sink.zig:178,180`): the `@atomicLoad(bool, …,
.acquire)` and `@atomicStore(bool, …, true, .release)` forms of
`ensureEntryTable`.

Z0 gains `AtomicOrder`, `@atomicLoad` and `@atomicStore` with a validated
memory-order tag and a checked single-pointer scalar heap access.  The source
expressions are pinned verbatim and embedded in synthetic harness functions
whose mutable local `entry_table_ready` uses the existing address-taken-local
lowering.  This models the atomic access forms; the containing function's
cross-unit extern fill and process-level global declaration remain in the
parser wall manifest, and the machine itself is sequential: acquire/release
are validated ordering tags on the ordered load or store, while cross-thread
visibility is the external runtime/compiler boundary.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def atomicSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pins -/

def atomicLoadSinkSourceText : String :=
  "    if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {\n"

def atomicLoadSinkSha256 : String :=
  "f665612b27d3ae758fa5c09c75ba2e23a111c06bedd75e4422de0b2c45607bed"

def atomicStoreSinkSourceText : String :=
  "        @atomicStore(bool, &entry_table_ready, true, .release);\n"

def atomicStoreSinkSha256 : String :=
  "2656045edc4cc899f1ced6505d2efcb3aa7af390a81517213ab024c714fcc662"

def atomicLoadExprText : String :=
  "@atomicLoad(bool, &entry_table_ready, .acquire)"

def atomicStoreExprText : String :=
  "@atomicStore(bool, &entry_table_ready, true, .release)"

def atomicSourcePins : List SourcePin :=
  [ ⟨"sink.ensureEntryTable atomicLoad", "python/src/zigolean_sink.zig",
      178, 178, atomicLoadSinkSourceText, atomicLoadSinkSha256⟩,
    ⟨"sink.ensureEntryTable atomicStore", "python/src/zigolean_sink.zig",
      180, 180, atomicStoreSinkSourceText, atomicStoreSinkSha256⟩ ]

private def atomicDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem atomicSourcePins_count : atomicSourcePins.length = 2 := by
  decide

theorem atomicSourcePins_digests :
    atomicSourcePins.all (fun p => atomicDigestShape p.sha256) = true := by
  decide

#eval do
  for p in atomicSourcePins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError
        s!"Atomic source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError
        s!"Atomic source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"Atomic source pins: {atomicSourcePins.length} expressions occur verbatim at their recorded lines"

/-! ## Synthetic harnesses and recorded Z0 programs -/

def atomicLoadHarnessText : String :=
  "fn __fragment_load(init: bool) bool {\n" ++
  "    var entry_table_ready: bool = init;\n" ++
  "    return " ++ atomicLoadExprText ++ ";\n" ++
  "}\n"

def atomicStoreHarnessText : String :=
  "fn __fragment_store(init: bool) bool {\n" ++
  "    var entry_table_ready: bool = init;\n" ++
  "    " ++ atomicStoreExprText ++ ";\n" ++
  "    return entry_table_ready;\n" ++
  "}\n"

private def ptrBoolTy : Ty := .ptr false Ty.bool

def atomicLoadFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.bool⟩]
    ret := Ty.bool
    body :=
      .decl s100 .var 1 ptrBoolTy
        (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
        (.ret s100
          (.builtin s100 Ty.bool (.atomicLoad .acquire)
            [.local s100 1 ptrBoolTy])) }

def atomicLoadProgram : Program :=
  { funcs := [atomicLoadFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def atomicStoreFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.bool⟩]
    ret := Ty.bool
    body :=
      .decl s100 .var 1 ptrBoolTy
        (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
        (.seq s100
          (.exprStmt s100
            (.builtin s100 Ty.unit (.atomicStore .release)
              [.local s100 1 ptrBoolTy, .boolLit s100 true]))
          (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy)))) }

def atomicStoreProgram : Program :=
  { funcs := [atomicStoreFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

private def atomicLoadCtx : EncCtx := { spans := atomicSpans }

private def atomicStoreCtx : EncCtx := { spans := atomicSpans }

#guard (match encodeSourceExt? atomicLoadCtx atomicLoadHarnessText with
  | some p =>
      p.funcs == atomicLoadProgram.funcs &&
        p.entry == atomicLoadProgram.entry &&
        p.layout == atomicLoadProgram.layout &&
        p.globals == atomicLoadProgram.globals &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.tables == atomicLoadProgram.tables
  | none => false)

#guard (match encodeSourceExt? atomicStoreCtx atomicStoreHarnessText with
  | some p =>
      p.funcs == atomicStoreProgram.funcs &&
        p.entry == atomicStoreProgram.entry &&
        p.layout == atomicStoreProgram.layout &&
        p.globals == atomicStoreProgram.globals &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.tables == atomicStoreProgram.tables
  | none => false)

theorem atomicLoad_program_wf : atomicLoadProgram.wf = true := by
  decide

theorem atomicStore_program_wf : atomicStoreProgram.wf = true := by
  decide

/-! ## Builtin execution -/

private theorem runTask_expr_atomicLoad (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (order : AtomicOrder)
    (ptr : Expr) (d : PtrDesc) (v : Val)
    (horder : AtomicOrder.loadOK order = true)
    (hok : atomicElemOK ty = true)
    (hptr : runTask p o fuel (.expr st ptr) =
      .ev (.ok (.singlePtr d ty) st))
    (hread : PtrOps.readVal? d ty st.heap 0 = .ok v) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty (.atomicLoad order) [ptr])) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hptr, horder, hok, ty_beq_self ty,
    liftAccessExcept, hread]

private theorem runTask_expr_atomicStore (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (order : AtomicOrder)
    (ptr valE : Expr) (d : PtrDesc) (vv : Val) (h' : Heap)
    (horder : AtomicOrder.storeOK order = true)
    (hconst : d.isConst = false)
    (hok : atomicElemOK ty = true)
    (hptr : runTask p o fuel (.expr st ptr) =
      .ev (.ok (.singlePtr d ty) st))
    (hval : runTask p o fuel (.expr st valE) = .ev (.ok vv st))
    (hty : vv.hasTy ty = true)
    (hwrite : PtrOps.writeVal? d ty st.heap 0 vv = .ok h') :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.unit (.atomicStore order) [ptr, valE])) =
      .ev (.ok (.scalar .unit) { st with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hptr, hval, horder, hconst, hok, hty,
    liftAccessExcept, hwrite, ty_beq_self Ty.unit]

/-! ## Harness execution -/

private theorem runTask_stmt_decl_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability) (x : LocalId)
    (ty : Ty) (init : Expr) (body : Stmt) (vi : Val) (st1 : State) (v : Val)
    (st') (hinit : runTask p o fuel (.expr st init) = .ev (.ok vi st1))
    (hbody : runTask p o fuel
        (.stmt { st1 with env := ⟨x, vi, m⟩ :: st1.env } body) =
      .ex (.returned v st')) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (st1 : State)
    (v : Val) (st')
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_expr_boolLit_local (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (b : Bool) :
    runTask p o (fuel + 1) (.expr st (.boolLit s b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  rw [runTask.eq_def]

private theorem runTask_expr_addrOf_local_bool (p : Program)
    (o : ExternOracle) (fuel : Nat) (st : State) (init : Bool)
    (arg : Val) (hlook : Env.lookup st.env 0 = some ⟨0, arg, .const⟩)
    (harg : arg = .scalar (.bool init)) :
    runTask p o (fuel + 2)
        (.expr st
          (.addrOf s100 (.ptr false .bool) (.local s100 0 .bool))) =
      .ev (.ok
        (.singlePtr
          { alloc := st.nextAlloc, offset := 0, elem := .bool,
            isConst := false, many := false } .bool)
        { st with
          heap := st.heap.setAlloc st.nextAlloc
            (writeAllocNat (Alloc.empty 1)
              (if init then 1 else 0) 1),
          nextAlloc := st.nextAlloc + 1 }) := by
  have hloc : runTask p o (fuel + 1) (.expr st (.local s100 0 .bool)) =
      .ev (.ok (.scalar (.bool init)) st) := by
    rw [harg] at hlook
    exact runTask_expr_local p o fuel st s100 0 .bool
      ⟨0, .scalar (.bool init), .const⟩ hlook
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hloc, Expr.ty,
    Val.asNat?, writeAllocNat, Alloc.empty, Alloc.setByte, Ty.byteSize?,
    Ty.toCoreTy?]

private theorem ptr_readBool_after_addrOf (init : Bool) :
    PtrOps.readVal?
      { alloc := 0, offset := 0, elem := .bool, isConst := false,
        many := false } .bool
      (Heap.empty.setAlloc 0
        (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1)) 0 =
      .ok (.scalar (.bool init)) := by
  cases init <;>
    simp [PtrOps.readVal?, Ptr.read?, Ptr.readFault?, Ptr.uninit?,
      Alloc.readable, Alloc.inBounds, Heap.lookup, Heap.setAlloc,
      Heap.empty, Alloc.empty, writeAllocNat, Alloc.setByte, Ptr.bytesNat,
      Val.ofIntAt?, SVal.ofIntAt?, Ty.byteSize?]

private theorem ptr_writeBool_true (init : Bool) :
    PtrOps.writeVal?
      { alloc := 0, offset := 0, elem := .bool, isConst := false,
        many := false } .bool
      (Heap.empty.setAlloc 0
        (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1)) 0
      (.scalar (.bool true)) =
      .ok (Heap.setByte
        (Heap.empty.setAlloc 0
          (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1))
        0 0 (UInt8.ofNat 1)) := by
  cases init <;>
    simp [PtrOps.writeVal?, Ptr.write?, Ptr.writeFault?, Ptr.storeLoop,
      Heap.lookup, Heap.setAlloc, Heap.setByte, Heap.empty, Alloc.empty,
      writeAllocNat, Alloc.setByte, Ty.byteSize?, Ty.maxValue?, Val.asNat?]

private theorem ptr_readBool_true_after_store (init : Bool) :
    PtrOps.readVal?
      { alloc := 0, offset := 0, elem := .bool, isConst := false,
        many := false } .bool
      (Heap.setByte
        (Heap.empty.setAlloc 0
          (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1))
        0 0 (UInt8.ofNat 1)) 0 =
      .ok (.scalar (.bool true)) := by
  cases init <;>
    simp [PtrOps.readVal?, Ptr.read?, Ptr.readFault?, Ptr.uninit?,
      Alloc.readable, Alloc.inBounds, Heap.lookup, Heap.setAlloc,
      Heap.setByte, Heap.empty, Alloc.empty, writeAllocNat, Alloc.setByte,
      Ptr.bytesNat, Val.ofIntAt?, SVal.ofIntAt?, Ty.byteSize?]

/-- Final heap of the atomic-store harness, holding the stored `true` byte. -/
def atomicStoreFinalHeap (init : Bool) : Heap :=
  Heap.setByte
    (initialState.heap.setAlloc 0
      (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1))
    0 0 (UInt8.ofNat 1)

/-- Final state of the atomic-store harness. -/
def atomicStoreFinalState (init : Bool) : State :=
  { initialState with
    heap := atomicStoreFinalHeap init,
    nextAlloc := initialState.nextAlloc + 1 }

/-- Final heap of the atomic-load harness. -/
def atomicLoadFinalHeap (init : Bool) : Heap :=
  initialState.heap.setAlloc 0
    (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1)

/-- Final state of the atomic-load harness. -/
def atomicLoadFinalState (init : Bool) : State :=
  { initialState with
    heap := atomicLoadFinalHeap init,
    nextAlloc := initialState.nextAlloc + 1 }

/-- The atomic-load harness returns the addressed boolean unchanged. -/
theorem atomicLoad_program_denotation (init : Bool) :
    runRaw atomicLoadProgram ExternOracle.never 32
      [.scalar (.bool init)] =
      (.ok (.scalar (.bool init)) (atomicLoadFinalState init) :
        Zjson.Theory.ZigSubset.RunRes) := by
  let p := atomicLoadProgram
  let o := ExternOracle.never
  let f := atomicLoadFunc
  let arg : Val := .scalar (.bool init)
  let ptr : PtrDesc :=
    { alloc := 0, offset := 0, elem := .bool, isConst := false,
      many := false }
  let h1 : Heap :=
    initialState.heap.setAlloc 0
      (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1)
  let stP : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let stHeap : State :=
    { stP with heap := h1, nextAlloc := initialState.nextAlloc + 1 }
  let stBody : State :=
    { stHeap with env := ⟨1, .singlePtr ptr .bool, .var⟩ :: stHeap.env }
  have hlook0 : Env.lookup stP.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stP, f, atomicLoadFunc, Env.ofParams, Env.lookup, arg]
  have haddr : runTask p o 29
      (.expr stP
        (.addrOf s100 (.ptr false .bool) (.local s100 0 .bool))) =
      .ev (.ok (.singlePtr ptr .bool) stHeap) := by
    have h := runTask_expr_addrOf_local_bool p o 27 stP init arg hlook0 rfl
    simpa [ptr, stHeap, stP, h1, initialState, p] using h
  have hlook1 : Env.lookup stBody.env 1 = some ⟨1, .singlePtr ptr .bool, .var⟩ := by
    simp [stBody, Env.lookup]
  have hptrEval : runTask p o 27
      (.expr stBody (.local s100 1 ptrBoolTy)) =
      .ev (.ok (.singlePtr ptr .bool) stBody) := by
    exact runTask_expr_local p o 26 stBody s100 1 ptrBoolTy
      ⟨1, .singlePtr ptr .bool, .var⟩ hlook1
  have hread : PtrOps.readVal? ptr .bool stBody.heap 0 =
      .ok (.scalar (.bool init)) := by
    simpa [ptr, stBody, stHeap, stP, h1, initialState, p] using
      ptr_readBool_after_addrOf init
  have hatomic : runTask p o 28
      (.expr stBody
        (.builtin s100 Ty.bool (.atomicLoad .acquire)
          [.local s100 1 ptrBoolTy])) =
      .ev (.ok (.scalar (.bool init)) stBody) := by
    exact runTask_expr_atomicLoad p o 27 stBody s100 Ty.bool .acquire
      (.local s100 1 ptrBoolTy) ptr (.scalar (.bool init)) rfl rfl hptrEval hread
  have hret : runTask p o 29
      (.stmt stBody
        (.ret s100
          (.builtin s100 Ty.bool (.atomicLoad .acquire)
            [.local s100 1 ptrBoolTy]))) =
      .ex (.returned (.scalar (.bool init)) stBody) :=
    runTask_stmt_ret p o 28 stBody s100
      (.builtin s100 Ty.bool (.atomicLoad .acquire)
        [.local s100 1 ptrBoolTy]) (.scalar (.bool init)) stBody hatomic
  have hdecl : runTask p o 30
      (.stmt stP
        (.decl s100 .var 1 ptrBoolTy
          (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
          (.ret s100
            (.builtin s100 Ty.bool (.atomicLoad .acquire)
              [.local s100 1 ptrBoolTy])))) =
      .ex (.returned (.scalar (.bool init)) stBody) :=
    runTask_stmt_decl_returned p o 29 stP s100 .var 1 ptrBoolTy
      (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
      (.ret s100
        (.builtin s100 Ty.bool (.atomicLoad .acquire)
          [.local s100 1 ptrBoolTy]))
      (.singlePtr ptr .bool) stHeap (.scalar (.bool init)) stBody
      haddr (by simpa [stHeap] using hret)
  have hbodyEq : f.body =
      .decl s100 .var 1 ptrBoolTy
        (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
        (.ret s100
          (.builtin s100 Ty.bool (.atomicLoad .acquire)
            [.local s100 1 ptrBoolTy])) := rfl
  have hbody : runTask p o 30
      (.stmt { stP with defers := [] } f.body) =
      .ex (.returned (.scalar (.bool init)) stBody) := by
    simpa [hbodyEq, stP] using hdecl
  have hblock : runTask p o 31
      (.stmt stP (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar (.bool init)) stBody) :=
    runTask_stmt_block_returned p o 29 stP f.span f.body
      (.scalar (.bool init)) stBody hbody rfl
  have hfunc : p.func? 0 = some f := by
    simp [p, atomicLoadProgram, f, atomicLoadFunc, Program.func?]
  have hty : (.scalar (.bool init) : Val).hasTy f.ret = true := by
    simp [f, atomicLoadFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned p o 31 0 [arg] initialState f
    (.scalar (.bool init)) stBody hfunc (by simp [f, atomicLoadFunc])
    (by simpa [stP] using hblock) hty
  have htarget : runRaw p o 32 [arg] =
      (runTask p o (31 + 1) (.call 0 [arg] initialState)).asRun := by
    simp [p, atomicLoadProgram, runRaw, call]
  have hres : runRaw p o 32 [arg] =
      .ok (.scalar (.bool init)) (atomicLoadFinalState init) := by
    rw [htarget, hcall]
    simp [TaskRes.asRun, stBody, stHeap, initialState, h1,
      atomicLoadFinalState, atomicLoadFinalHeap]
  simpa [p, o, arg, initialState, atomicLoadFinalState, atomicLoadFinalHeap] using hres

/-- The atomic-store harness writes `true` and returns the stored boolean. -/
theorem atomicStore_program_denotation (init : Bool) :
    runRaw atomicStoreProgram ExternOracle.never 32
        [.scalar (.bool init)] =
        .ok (.scalar (.bool true)) (atomicStoreFinalState init) ∧
      (atomicStoreFinalHeap init).byte? 0 0 = some (UInt8.ofNat 1) ∧
      Heap.initialized (atomicStoreFinalHeap init) 0 0 = true := by
  let p := atomicStoreProgram
  let o := ExternOracle.never
  let f := atomicStoreFunc
  let arg : Val := .scalar (.bool init)
  let ptr : PtrDesc :=
    { alloc := 0, offset := 0, elem := .bool, isConst := false,
      many := false }
  let h1 : Heap :=
    initialState.heap.setAlloc 0
      (writeAllocNat (Alloc.empty 1) (if init then 1 else 0) 1)
  let h2 : Heap := Heap.setByte h1 0 0 (UInt8.ofNat 1)
  let stP : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let stHeap : State :=
    { stP with heap := h1, nextAlloc := initialState.nextAlloc + 1 }
  let stBody : State :=
    { stHeap with env := ⟨1, .singlePtr ptr .bool, .var⟩ :: stHeap.env }
  let stAfter : State := { stBody with heap := h2 }
  have hlook0 : Env.lookup stP.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stP, f, atomicStoreFunc, Env.ofParams, Env.lookup, arg]
  have haddr : runTask p o 29
      (.expr stP
        (.addrOf s100 (.ptr false .bool) (.local s100 0 .bool))) =
      .ev (.ok (.singlePtr ptr .bool) stHeap) := by
    have h := runTask_expr_addrOf_local_bool p o 27 stP init arg hlook0 rfl
    simpa [ptr, stHeap, stP, h1, initialState, p] using h
  have hlook1 : Env.lookup stBody.env 1 = some ⟨1, .singlePtr ptr .bool, .var⟩ := by
    simp [stBody, Env.lookup]
  have hptrEval : runTask p o 26
      (.expr stBody (.local s100 1 ptrBoolTy)) =
      .ev (.ok (.singlePtr ptr .bool) stBody) := by
    exact runTask_expr_local p o 25 stBody s100 1 ptrBoolTy
      ⟨1, .singlePtr ptr .bool, .var⟩ hlook1
  have hvalEval : runTask p o 26
      (.expr stBody (.boolLit s100 true)) =
      .ev (.ok (.scalar (.bool true)) stBody) :=
    runTask_expr_boolLit_local p o 25 stBody s100 true
  have hwrite : PtrOps.writeVal? ptr .bool stBody.heap 0
      (.scalar (.bool true)) = .ok h2 := by
    simpa [ptr, stBody, stHeap, stP, h1, h2, initialState, p] using
      ptr_writeBool_true init
  have hatomic : runTask p o 27
      (.expr stBody
        (.builtin s100 Ty.unit (.atomicStore .release)
          [.local s100 1 ptrBoolTy, .boolLit s100 true])) =
      .ev (.ok (.scalar .unit) stAfter) := by
    exact runTask_expr_atomicStore p o 26 stBody s100 Ty.bool .release
      (.local s100 1 ptrBoolTy) (.boolLit s100 true) ptr
      (.scalar (.bool true)) h2 rfl rfl rfl hptrEval hvalEval rfl hwrite
  have hstoreStmt : runTask p o 28
      (.stmt stBody
        (.exprStmt s100
          (.builtin s100 Ty.unit (.atomicStore .release)
            [.local s100 1 ptrBoolTy, .boolLit s100 true]))) =
      .ex (.normal stAfter) := by
    rw [runTask.eq_def]
    simp [evalThenExit, TaskRes.asEval, hatomic]
  have hderef : runTask p o 27
      (.expr stAfter (.deref s100 Ty.bool (.local s100 1 ptrBoolTy))) =
      .ev (.ok (.scalar (.bool true)) stAfter) := by
    have hloc : runTask p o 26
        (.expr stAfter (.local s100 1 ptrBoolTy)) =
        .ev (.ok (.singlePtr ptr .bool) stAfter) := by
      apply runTask_expr_local p o 25 stAfter s100 1 ptrBoolTy
        ⟨1, .singlePtr ptr .bool, .var⟩
      simp [stAfter, stBody, Env.lookup]
    have hread : PtrOps.readElem? ptr Ty.bool stAfter.heap =
        .ok (.scalar (.bool true)) := by
      simpa [ptr, stAfter, stBody, stHeap, stP, h1, h2, initialState, p,
        PtrOps.readElem?] using ptr_readBool_true_after_store init
    rw [runTask.eq_def]
    simp [evalThen, TaskRes.asEval, hloc, liftAccessExcept, hread]
  have hret : runTask p o 28
      (.stmt stAfter
        (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy)))) =
      .ex (.returned (.scalar (.bool true)) stAfter) :=
    runTask_stmt_ret p o 27 stAfter s100
      (.deref s100 Ty.bool (.local s100 1 ptrBoolTy))
      (.scalar (.bool true)) stAfter hderef
  have hseq : runTask p o 29
      (.stmt stBody
        (.seq s100
          (.exprStmt s100
            (.builtin s100 Ty.unit (.atomicStore .release)
              [.local s100 1 ptrBoolTy, .boolLit s100 true]))
          (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy))))) =
      .ex (.returned (.scalar (.bool true)) stAfter) :=
    runTask_stmt_seq_returned p o 28 stBody s100
      (.exprStmt s100
        (.builtin s100 Ty.unit (.atomicStore .release)
          [.local s100 1 ptrBoolTy, .boolLit s100 true]))
      (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy)))
      stAfter (.scalar (.bool true)) stAfter hstoreStmt hret
  have hdecl : runTask p o 30
      (.stmt stP
        (.decl s100 .var 1 ptrBoolTy
          (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
          (.seq s100
            (.exprStmt s100
              (.builtin s100 Ty.unit (.atomicStore .release)
                [.local s100 1 ptrBoolTy, .boolLit s100 true]))
            (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy)))))) =
      .ex (.returned (.scalar (.bool true)) stAfter) :=
    runTask_stmt_decl_returned p o 29 stP s100 .var 1 ptrBoolTy
      (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
      (.seq s100
        (.exprStmt s100
          (.builtin s100 Ty.unit (.atomicStore .release)
            [.local s100 1 ptrBoolTy, .boolLit s100 true]))
        (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy))))
      (.singlePtr ptr .bool) stHeap (.scalar (.bool true)) stAfter
      haddr (by simpa [stHeap] using hseq)
  have hbodyEq : f.body =
      .decl s100 .var 1 ptrBoolTy
        (.addrOf s100 ptrBoolTy (.local s100 0 Ty.bool))
        (.seq s100
          (.exprStmt s100
            (.builtin s100 Ty.unit (.atomicStore .release)
              [.local s100 1 ptrBoolTy, .boolLit s100 true]))
          (.ret s100 (.deref s100 Ty.bool (.local s100 1 ptrBoolTy)))) := rfl
  have hbody : runTask p o 30
      (.stmt { stP with defers := [] } f.body) =
      .ex (.returned (.scalar (.bool true)) stAfter) := by
    simpa [hbodyEq, stP] using hdecl
  have hblock : runTask p o 31
      (.stmt stP (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar (.bool true)) stAfter) :=
    runTask_stmt_block_returned p o 29 stP f.span f.body
      (.scalar (.bool true)) stAfter hbody rfl
  have hfunc : p.func? 0 = some f := by
    simp [p, atomicStoreProgram, f, atomicStoreFunc, Program.func?]
  have hty : (.scalar (.bool true) : Val).hasTy f.ret = true := by
    simp [f, atomicStoreFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned p o 31 0 [arg] initialState f
    (.scalar (.bool true)) stAfter hfunc (by simp [f, atomicStoreFunc])
    (by simpa [stP] using hblock) hty
  have htarget : runRaw p o 32 [arg] =
      (runTask p o (31 + 1) (.call 0 [arg] initialState)).asRun := by
    simp [p, atomicStoreProgram, runRaw, call]
  have hres : runRaw p o 32 [arg] =
      .ok (.scalar (.bool true)) (atomicStoreFinalState init) := by
    rw [htarget, hcall]
    simp [TaskRes.asRun, stAfter, stBody, stHeap, initialState, h1, h2,
      atomicStoreFinalState, atomicStoreFinalHeap]
  have hres' := hres
  simp only [p, o, arg, initialState, atomicStoreFinalState,
    atomicStoreFinalHeap] at hres' ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact hres'
  · simp [writeAllocNat, Alloc.empty, Alloc.setByte, Heap.setByte,
      Heap.byte?, Heap.lookup, Heap.setAlloc, Heap.empty, Alloc.inBounds]
  · simp [writeAllocNat, Alloc.empty, Alloc.setByte, Heap.setByte,
      Heap.initialized, Heap.lookup, Heap.setAlloc, Heap.empty,
      Alloc.readable, Alloc.inBounds]

/-! ## Negative source-encoding controls and non-vacuity witnesses -/

#guard (encodeSourceExt? atomicLoadCtx
  ("fn f(init: bool) bool {\n" ++
   "    var entry_table_ready: bool = init;\n" ++
   "    return @atomicLoad(bool, &entry_table_ready, .release);\n" ++
   "}\n")).isNone

#guard (encodeSourceExt? atomicStoreCtx
  ("fn f(init: bool) bool {\n" ++
   "    var entry_table_ready: bool = init;\n" ++
   "    @atomicStore(bool, &entry_table_ready, true, .acquire);\n" ++
   "    return entry_table_ready;\n" ++
   "}\n")).isNone

#guard (encodeSourceExt? atomicLoadCtx
  ("fn f(init: bool) bool {\n" ++
   "    var entry_table_ready: bool = init;\n" ++
   "    return @atomicLoad(bool, entry_table_ready, .acquire);\n" ++
   "}\n")).isNone

#guard (match Zjson.JsonSurface.Syntax.parse
    "fn f(ready: bool) bool { return @atomicLoad(bool, &ready, .acquire); }" with
  | .error _ => true
  | .ok _ => false)

theorem witness_atomicLoad_false :
    runRaw atomicLoadProgram ExternOracle.never 32
        [.scalar (.bool false)] =
      (.ok (.scalar (.bool false)) (atomicLoadFinalState false) :
        Zjson.Theory.ZigSubset.RunRes) :=
  atomicLoad_program_denotation false

theorem witness_atomicLoad_true :
    runRaw atomicLoadProgram ExternOracle.never 32
        [.scalar (.bool true)] =
      (.ok (.scalar (.bool true)) (atomicLoadFinalState true) :
        Zjson.Theory.ZigSubset.RunRes) :=
  atomicLoad_program_denotation true

theorem witness_atomicStore_false :
    runRaw atomicStoreProgram ExternOracle.never 32
        [.scalar (.bool false)] =
        .ok (.scalar (.bool true)) (atomicStoreFinalState false) ∧
      (atomicStoreFinalHeap false).byte? 0 0 = some (UInt8.ofNat 1) ∧
      Heap.initialized (atomicStoreFinalHeap false) 0 0 = true :=
  atomicStore_program_denotation false

theorem witness_atomicStore_true :
    runRaw atomicStoreProgram ExternOracle.never 32
        [.scalar (.bool true)] =
        .ok (.scalar (.bool true)) (atomicStoreFinalState true) ∧
      (atomicStoreFinalHeap true).byte? 0 0 = some (UInt8.ofNat 1) ∧
      Heap.initialized (atomicStoreFinalHeap true) 0 0 = true :=
  atomicStore_program_denotation true

#print axioms atomicSourcePins_count
#print axioms atomicSourcePins_digests
#print axioms atomicLoad_program_wf
#print axioms atomicStore_program_wf
#print axioms atomicLoad_program_denotation
#print axioms atomicStore_program_denotation
#print axioms witness_atomicLoad_false
#print axioms witness_atomicLoad_true
#print axioms witness_atomicStore_false
#print axioms witness_atomicStore_true

end Zjson.Theory.ZigSubset.SourceClosure
