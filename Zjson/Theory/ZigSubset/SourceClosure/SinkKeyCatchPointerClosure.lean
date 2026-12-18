/-
Source closure of the shipped sink key catch-return statement
(`python/src/zigolean_sink.zig:427`):

    c.sink.key(quote, close) catch |e| return sinkFail(c, e);

The source receiver `c` is a pointer to the generic `Ctx(S)` record: the
`sink` field is a packed pointer to the generic `S` pointee.  The pointer-field
model decodes pointer fields whose pointee is a core type or the empty generic
struct, so this module pins the exact line, encodes it with the real `*Ctx`
receiver, and proves
the success and error denotations for concrete witnesses.  `key` and `sinkFail`
remain explicit `ExternOracle` boundaries.
-/
import Zjson.Theory.ZigSubset.SourceClosure.JsonSurfaceErrorFlowClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def skSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Source pin -/

def sinkKeyPointerPinnedLine : String :=
  "        c.sink.key(quote, close) catch |e| return sinkFail(c, e);\n"

def sinkKeyPointerSha256 : String :=
  "95ed419d8f6e9a2092c8ca2d7af4ef6de0683bf3b7b5534e65792d31d55e2926"

def sinkKeyPointerPins : List SourcePin :=
  [⟨"sink key catch-return pointer receiver", "python/src/zigolean_sink.zig",
      427, 427, sinkKeyPointerPinnedLine, sinkKeyPointerSha256⟩]

private def skDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem sinkKeyPointerPins_count : sinkKeyPointerPins.length = 1 := by
  decide

theorem sinkKeyPointerPins_digests :
    sinkKeyPointerPins.all (fun p => skDigestShape p.sha256) = true := by
  decide

#eval do
  for p in sinkKeyPointerPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"SinkKeyPointer source pin missing: {p.symbol}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"SinkKeyPointer source pin line mismatch: {p.symbol}")
  IO.println s!"SinkKeyPointer source pins: {sinkKeyPointerPins.length} slices, all occur verbatim"

/-! ## Harness and recorded Z0 program -/

def sinkKeyPointerHarnessText : String :=
  "fn __fragment(c: *Ctx, quote: u32, close: u32) c_int {\n" ++
  sinkKeyPointerPinnedLine ++
  "    return 4;\n" ++
  "}\n"

def sinkKeyPointerCtxTy : Ty := sinkCtxTy sinkParamTy

def sinkKeyPointerCtxPtrTy : Ty := .ptr false sinkKeyPointerCtxTy

def sinkKeyPointerSinkTy : Ty := sinkParamTy

def sinkKeyPointerKeyDecl : ExternDecl :=
  { id := 1000,
    params := [.ptr false sinkKeyPointerSinkTy, Ty.u32, Ty.u32],
    ret := jsFailVoidTy, variadic := false, cCall := false }

def sinkKeyPointerFailDecl : ExternDecl :=
  { id := 1001,
    params := [sinkKeyPointerCtxPtrTy, jsFailVoidTy],
    ret := Ty.cInt, variadic := false, cCall := false }

def sinkKeyPointerInnerCall : Expr :=
  .callExtern s100 1000 jsFailVoidTy
    [ .field s100 (.ptr false sinkKeyPointerSinkTy)
        (.local s100 0 sinkKeyPointerCtxPtrTy) "sink",
      .local s100 1 Ty.u32,
      .local s100 2 Ty.u32 ]

def sinkKeyPointerFailCall (eId : LocalId) : Expr :=
  .callExtern s100 1001 Ty.cInt
    [.local s100 0 sinkKeyPointerCtxPtrTy,
     .local s100 eId jsFailVoidTy]

def sinkKeyPointerArm (code : Nat) : Pat × Stmt :=
  (Pat.errorName code,
   .decl s100 .const 4 jsFailVoidTy
     (.errLit s100 jsFailVoidTy code)
     (.ret s100 (sinkKeyPointerFailCall 4)))

def sinkKeyPointerSwitch : Stmt :=
  .switchStmt s100 (.local s100 3 jsFailVoidTy)
    [sinkKeyPointerArm 0, sinkKeyPointerArm 1, sinkKeyPointerArm 2]
    (some (.skip s100))

def sinkKeyPointerCatchStmt : Stmt :=
  .decl s100 .const 3 jsFailVoidTy
    sinkKeyPointerInnerCall sinkKeyPointerSwitch

def sinkKeyPointerFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, sinkKeyPointerCtxPtrTy⟩,
       ⟨s100, 1, Ty.u32⟩,
       ⟨s100, 2, Ty.u32⟩]
    ret := Ty.cInt
    body :=
      .seq s100 sinkKeyPointerCatchStmt
        (.ret s100 (.intLit s100 Ty.cInt 4)) }

def sinkKeyPointerProgram : Program :=
  { funcs := [sinkKeyPointerFunc],
    externs := [sinkKeyPointerKeyDecl, sinkKeyPointerFailDecl],
    asserts := [], entry := 0, layout := sinkCtxLayout,
    globals := [], tables := [] }

private def skCtx : EncCtx :=
  { types := [("Ctx", sinkKeyPointerCtxTy), ("Sink", sinkKeyPointerSinkTy),
      ("Fail", jsFailVoidTy)],
    errorNames := failDomMembers,
    externs := [sinkKeyPointerKeyDecl, sinkKeyPointerFailDecl],
    externSigs :=
      [("key", 1000,
         [.ptr false sinkKeyPointerSinkTy, Ty.u32, Ty.u32], jsFailVoidTy),
       ("sinkFail", 1001, [sinkKeyPointerCtxPtrTy, jsFailVoidTy], Ty.cInt)],
    layout := sinkCtxLayout,
    spans := skSpans }

#guard (match encodeSourceExt? skCtx sinkKeyPointerHarnessText with
  | some p =>
      p.funcs == [sinkKeyPointerFunc] &&
        p.externs == [sinkKeyPointerKeyDecl, sinkKeyPointerFailDecl] &&
        p.asserts.isEmpty &&
        p.entry == sinkKeyPointerProgram.entry &&
        p.layout == sinkKeyPointerProgram.layout &&
        p.globals == sinkKeyPointerProgram.globals &&
        p.tables == sinkKeyPointerProgram.tables
  | none => false)

/-! ## Ctx allocation and packed sink-pointer read -/

def skCtxDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

def skCtxAlloc (packed : Nat) : Alloc :=
  { extent := 120
    bytes := fun j =>
      if j < 8 then UInt8.ofNat (Nat.shiftRight packed (8 * j)) else 0
    init := fun j => decide (j < 8) }

def skHeap (packed : Nat) : Heap :=
  Heap.empty.setAlloc 0 (skCtxAlloc packed)

private theorem sk_uninit_none (a : Alloc) (base n : Nat)
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      simp [Ptr.uninit?, hk, ih base (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem sk_bytesNat_of_shift (a : Alloc) (base v : Nat) :
    ∀ n, (∀ j, j < n → a.bytes (base + j) =
        UInt8.ofNat (Nat.shiftRight v (8 * j))) →
      Ptr.bytesNat a base n = v % 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [Ptr.bytesNat, Nat.mod_one]
  | succ n ih =>
      intro hb
      simp only [Ptr.bytesNat]
      rw [hb n (Nat.lt_succ_self n)]
      rw [ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))]
      simp only [UInt8.toNat_ofNat']
      rw [show Nat.shiftRight v (8 * n) = v / 2 ^ (8 * n) from
        Nat.shiftRight_eq_div_pow v (8 * n)]
      simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rw [Nat.pow_mul, Nat.pow_mul]
      have hstep := Nat.mod_pow_succ (x := v) (b := 2 ^ 8) (k := n)
      rw [hstep]
      ac_rfl

private theorem skCtx_readable_heap (packed j : Nat) (hj : j < 8) :
    (skCtxAlloc packed).readable j = true := by
  have hbound : j < (skCtxAlloc packed).extent := by
    simp [skCtxAlloc]; omega
  have hinit : (skCtxAlloc packed).init j = true := by
    simp [skCtxAlloc, hj]
  simp [Alloc.readable, Alloc.inBounds, hbound, hinit]

private theorem sk_uninit_heap (packed : Nat) :
    Ptr.uninit? (skCtxAlloc packed) 0 8 = none := by
  apply sk_uninit_none
  intro k hk
  simpa using skCtx_readable_heap packed k hk

private theorem sk_byte_heap (packed k : Nat) (hk : k < 8) :
    (skCtxAlloc packed).bytes k =
      UInt8.ofNat (Nat.shiftRight packed (8 * k)) := by
  simp [skCtxAlloc, hk]

private theorem sk_bytesNat_heap (packed : Nat) (hpacked : packed < 2 ^ 64) :
    Ptr.bytesNat (skCtxAlloc packed) 0 8 = packed := by
  have h := sk_bytesNat_of_shift (skCtxAlloc packed) 0 packed 8
    (fun j hj => by simpa using sk_byte_heap packed j hj)
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hpacked] at h
  exact h

private theorem sk_read_sink (packed : Nat) (hpacked : packed < 2 ^ 64) :
    readPtrField? sinkKeyPointerProgram skCtxDesc
      (sinkCtxTy sinkParamTy) "sink" (skHeap packed) =
    .ok (.singlePtr
      { alloc := packed / 2 ^ 32, offset := packed % 2 ^ 32,
        elem := .u8, isConst := false, many := false } sinkParamTy) := by
  let fty : Ty := .ptr false sinkParamTy
  let fd : PtrDesc :=
    { alloc := 0, offset := 0, elem := Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8,
      isConst := false, many := false }
  have hlook : (skHeap packed).lookup 0 = some (skCtxAlloc packed) := by
    simp [skHeap, Heap.setAlloc, Heap.lookup, Heap.empty]
  have hbound : 0 + 8 ≤ (skCtxAlloc packed).extent := by
    simp [skCtxAlloc]
  have hle : decide (0 + 8 ≤ (skCtxAlloc packed).extent) = true :=
    decide_eq_true hbound
  have huninit : Ptr.uninit? (skCtxAlloc packed) 0 8 = none := sk_uninit_heap packed
  have hbytes : Ptr.bytesNat (skCtxAlloc packed) 0 8 = packed :=
    sk_bytesNat_heap packed hpacked
  have hcore : (Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hfault : Ptr.readFault? fd (skHeap packed) 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hread : Ptr.read? fd (skHeap packed) 0 = .ok packed := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? fty packed =
      some (.singlePtr
        { alloc := packed / 2 ^ 32, offset := packed % 2 ^ 32,
          elem := .u8, isConst := false, many := false } sinkParamTy) := by
    simp [Val.ofIntAt?, Val.decodePackedPtr?, fty, Ty.toCoreTy?, sinkParamTy,
      hpacked]
  have hval : PtrOps.readVal? fd fty (skHeap packed) 0 =
      .ok (.singlePtr
        { alloc := packed / 2 ^ 32, offset := packed % 2 ^ 32,
          elem := .u8, isConst := false, many := false } sinkParamTy) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, fty, Ty.toCoreTy?, hread, hof]
  unfold readPtrField?
  simp [sinkKeyPointerProgram, sinkCtxTy, sinkCtxFields, sinkCtxLayout,
    LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?, ptrFieldOK,
    liftAccessExcept, skCtxDesc, fty, fd, sinkParamTy]
  have hval' : PtrOps.readVal?
      { alloc := 0, offset := 0, elem := Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8,
        isConst := false, many := false }
      (Ty.ptr false (Ty.strct "Sink" false [])) (skHeap packed) 0 =
      .ok (.singlePtr
        { alloc := packed / 2 ^ 32, offset := packed % 2 ^ 32,
          elem := .u8, isConst := false, many := false }
        (Ty.strct "Sink" false [])) := by
    simpa [fd, fty, sinkParamTy] using hval
  rw [hval']

/-! ## Run helpers -/

private theorem sk_expr_local (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (x : LocalId) (ty : Ty) (b : Binding)
    (h : Env.lookup st.env x = some b) :
    runTask p o (fuel + 1) (.expr st (.local s x ty)) =
      .ev (.ok b.val st) := by
  rw [runTask.eq_def]; simp [h]

private theorem sk_expr_field_ptr (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (base : Expr) (name : String)
    (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st'))
    (hread : readPtrField? p d elemTy name st'.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]; simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem sk_expr_errLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (t : Ty) (n : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s t n)) =
      .ev (.ok (.err t n) st) := by
  rw [runTask.eq_def]

private theorem sk_expr_intLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (n : Nat) (v : Val)
    (h : Val.ofIntAt? ty n = some v) :
    runTask p o (fuel + 1) (.expr st (.intLit s ty n)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]; simp [h]

private theorem sk_args_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) :
    runTask p o (fuel + 1) (.args st []) = .evArgs (.ok [] st) := by
  rw [runTask.eq_def]

private theorem sk_args_cons (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (rest : List Expr) (v : Val)
    (st1 : State) (vs : List Val) (st2 : State)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st1))
    (hr : runTask p o fuel (.args st1 rest) = .evArgs (.ok vs st2)) :
    runTask p o (fuel + 1) (.args st (e :: rest)) =
      .evArgs (.ok (v :: vs) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs, he, hr]

private theorem sk_expr_callExtern (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st' with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem sk_stmt_skip (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem sk_stmt_decl (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (m : Mutability) (x : LocalId) (ty : Ty)
    (init : Expr) (body : Stmt) (v : Val) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem sk_stmt_ret (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

private theorem sk_stmt_seq_normal (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (a b : Stmt) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem sk_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (v : Val)
    (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem sk_firstArm_code (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    firstArm [sinkKeyPointerArm 0, sinkKeyPointerArm 1, sinkKeyPointerArm 2]
      (.err jsFailVoidTy code) = some (sinkKeyPointerArm code).2 := by
  rcases hcode with rfl | rfl | rfl <;>
    simp [firstArm, Pat.matches, sinkKeyPointerArm, Val.asErr?]

private theorem sk_firstArm_ok :
    firstArm [sinkKeyPointerArm 0, sinkKeyPointerArm 1, sinkKeyPointerArm 2]
      (.ok jsFailVoidTy (.scalar .unit)) = none := by
  simp [firstArm, Pat.matches, sinkKeyPointerArm, Val.asErr?]

private theorem sk_stmt_switch_default (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (scrut : Expr)
    (arms : List (Pat × Stmt)) (dflt : Stmt) (v : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st'))
    (hnone : firstArm arms v = none)
    (hdflt : runTask p o fuel (.stmt st' dflt) = r) :
    runTask p o (fuel + 1) (.stmt st (.switchStmt s scrut arms (some dflt))) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hnone, hdflt]

private theorem sk_stmt_switch_hit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (scrut : Expr)
    (arms : List (Pat × Stmt)) (dflt : Stmt) (v : Val) (body : Stmt)
    (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st'))
    (hhit : firstArm arms v = some body)
    (hbody : runTask p o fuel (.stmt st' body) = r) :
    runTask p o (fuel + 1) (.stmt st (.switchStmt s scrut arms (some dflt))) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hhit, hbody]

private theorem sk_stmt_block_returned (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (v : Val) (st' : State)
    (hbody : runTask p o (F + 1)
      (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.returned v { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers,
    runTask_defers_nil_succ]

private theorem sk_call_returned (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func) (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel
      (.stmt { st with env := Env.ofParams f.params args, defers := [] }
        (Stmt.block f.span f.body)) = .ex (.returned v st'))
    (hty : v.hasTy f.ret = true) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok v { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hty]

/-! ## Denotation witnesses -/

def skPackedSink : Nat := 2 ^ 32

def skSinkDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u8, isConst := false, many := false }

def skSelfVal : Val := .singlePtr skCtxDesc (sinkCtxTy sinkParamTy)

def skSinkVal : Val := .singlePtr skSinkDesc sinkParamTy

private theorem sk_packed_lt : skPackedSink < 2 ^ 64 := by decide

private theorem sk_packed_decode :
    skPackedSink / 2 ^ 32 = 1 ∧ skPackedSink % 2 ^ 32 = 0 := by decide

private theorem sk_read_sink_concrete :
    readPtrField? sinkKeyPointerProgram skCtxDesc
      (sinkCtxTy sinkParamTy) "sink" (skHeap skPackedSink) =
    .ok skSinkVal := by
  have h := sk_read_sink skPackedSink sk_packed_lt
  rcases sk_packed_decode with ⟨hd, hm⟩
  simp [skSinkVal, skSinkDesc, hd, hm] at h
  exact h

def skSuccessOracle (hOut : Heap) : ExternOracle :=
  ⟨fun fid _args _h =>
    if fid = 1000 then
      some (.ok (.ok jsFailVoidTy (.scalar .unit), hOut))
    else none⟩

def skErrorOracle (code result : Nat) (hKey hFail : Heap) : ExternOracle :=
  ⟨fun fid _args _h =>
    if fid = 1000 then
      some (.ok (.err jsFailVoidTy code, hKey))
    else if fid = 1001 then
      some (.ok (.scalar (.int true 32 result), hFail))
    else none⟩

private theorem sk_success_denotation :
    let h0 := skHeap skPackedSink
    let st0 : State := { initialState with heap := h0 }
    call sinkKeyPointerProgram (skSuccessOracle h0) 100 0
      [skSelfVal, .scalar (.int false 32 3), .scalar (.int false 32 5)]
      st0 =
    .ok (.scalar (.int true 32 4)) st0 := by
  let h0 := skHeap skPackedSink
  let p := sinkKeyPointerProgram
  let o := skSuccessOracle h0
  let st0 : State := { initialState with heap := h0 }
  let selfVal := skSelfVal
  let quoteVal : Val := .scalar (.int false 32 3)
  let closeVal : Val := .scalar (.int false 32 5)
  let args := [selfVal, quoteVal, closeVal]
  let penv := Env.ofParams sinkKeyPointerFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hlookSelf : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, penv, args, sinkKeyPointerFunc, Env.ofParams, Env.lookup,
      selfVal, quoteVal, closeVal]
  have hlookQuote : Env.lookup stEntry.env 1 = some ⟨1, quoteVal, .const⟩ := by
    simp [stEntry, penv, args, sinkKeyPointerFunc, Env.ofParams, Env.lookup,
      selfVal, quoteVal, closeVal]
  have hlookClose : Env.lookup stEntry.env 2 = some ⟨2, closeVal, .const⟩ := by
    simp [stEntry, penv, args, sinkKeyPointerFunc, Env.ofParams, Env.lookup,
      selfVal, quoteVal, closeVal]
  have hbase93 : runTask p o 93
      (.expr stEntry (.local s100 0 sinkKeyPointerCtxPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    sk_expr_local p o 92 stEntry s100 0 sinkKeyPointerCtxPtrTy
      ⟨0, selfVal, .const⟩ hlookSelf
  have hfield94 : runTask p o 94
      (.expr stEntry
        (.field s100 (.ptr false sinkKeyPointerSinkTy)
          (.local s100 0 sinkKeyPointerCtxPtrTy) "sink")) =
      .ev (.ok skSinkVal stEntry) := by
    have hread : readPtrField? p skCtxDesc (sinkCtxTy sinkParamTy) "sink"
        stEntry.heap = .ok skSinkVal := by
      simpa [p, stEntry, st0, h0] using sk_read_sink_concrete
    exact sk_expr_field_ptr p o 93 stEntry stEntry s100
      (.ptr false sinkKeyPointerSinkTy)
      (.local s100 0 sinkKeyPointerCtxPtrTy) "sink" skCtxDesc
      (sinkCtxTy sinkParamTy) skSinkVal hbase93 hread
  have hquote93 : runTask p o 93
      (.expr stEntry (.local s100 1 Ty.u32)) =
      .ev (.ok quoteVal stEntry) :=
    sk_expr_local p o 92 stEntry s100 1 Ty.u32
      ⟨1, quoteVal, .const⟩ hlookQuote
  have hclose92 : runTask p o 92
      (.expr stEntry (.local s100 2 Ty.u32)) =
      .ev (.ok closeVal stEntry) :=
    sk_expr_local p o 91 stEntry s100 2 Ty.u32
      ⟨2, closeVal, .const⟩ hlookClose
  have hnil92 : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) := sk_args_nil p o 91 stEntry
  have hargsClose93 : runTask p o 93
      (.args stEntry [.local s100 2 Ty.u32]) =
      .evArgs (.ok [closeVal] stEntry) := by
    have h := sk_args_cons p o 92 stEntry (.local s100 2 Ty.u32) []
      closeVal stEntry [] stEntry hclose92 hnil92
    simpa using h
  have hargsQC94 : runTask p o 94
      (.args stEntry
        [.local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [quoteVal, closeVal] stEntry) := by
    have h := sk_args_cons p o 93 stEntry (.local s100 1 Ty.u32)
      [.local s100 2 Ty.u32] quoteVal stEntry [closeVal] stEntry
      hquote93 hargsClose93
    simpa using h
  have hargs95 : runTask p o 95
      (.args stEntry
        [.field s100 (.ptr false sinkKeyPointerSinkTy)
           (.local s100 0 sinkKeyPointerCtxPtrTy) "sink",
         .local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [skSinkVal, quoteVal, closeVal] stEntry) := by
    have h := sk_args_cons p o 94 stEntry
      (.field s100 (.ptr false sinkKeyPointerSinkTy)
        (.local s100 0 sinkKeyPointerCtxPtrTy) "sink")
      [.local s100 1 Ty.u32, .local s100 2 Ty.u32]
      skSinkVal stEntry [quoteVal, closeVal] stEntry hfield94 hargsQC94
    simpa using h
  have horacle : o.call 1000 [skSinkVal, quoteVal, closeVal] stEntry.heap =
      some (.ok (.ok jsFailVoidTy (.scalar .unit), h0)) := by
    simp [o, skSuccessOracle, h0, stEntry, st0]
  have hcall96 : runTask p o 96 (.expr stEntry sinkKeyPointerInnerCall) =
      .ev (.ok (.ok jsFailVoidTy (.scalar .unit)) stEntry) := by
    unfold sinkKeyPointerInnerCall
    have h := sk_expr_callExtern p o 95 stEntry stEntry s100 1000
      jsFailVoidTy _ _ (.ok jsFailVoidTy (.scalar .unit)) h0 hargs95 horacle
    simpa [stEntry, h0] using h
  let stSw : State :=
    { stEntry with env := ⟨3, .ok jsFailVoidTy (.scalar .unit), .const⟩ :: stEntry.env }
  have hlookTmp : Env.lookup stSw.env 3 =
      some ⟨3, .ok jsFailVoidTy (.scalar .unit), .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut95 : runTask p o 95
      (.expr stSw (.local s100 3 jsFailVoidTy)) =
      .ev (.ok (.ok jsFailVoidTy (.scalar .unit)) stSw) :=
    sk_expr_local p o 94 stSw s100 3 jsFailVoidTy
      ⟨3, .ok jsFailVoidTy (.scalar .unit), .const⟩ hlookTmp
  have hskip95 : runTask p o 95 (.stmt stSw (.skip s100)) =
      .ex (.normal stSw) := sk_stmt_skip p o 94 stSw s100
  have hswitch96 : runTask p o 96
      (.stmt stSw sinkKeyPointerSwitch) =
      .ex (.normal stSw) := by
    have h := sk_stmt_switch_default p o 95 stSw stSw s100
      (.local s100 3 jsFailVoidTy)
      [sinkKeyPointerArm 0, sinkKeyPointerArm 1, sinkKeyPointerArm 2]
      (.skip s100) (.ok jsFailVoidTy (.scalar .unit)) (.ex (.normal stSw))
      hscrut95 sk_firstArm_ok hskip95
    simpa [sinkKeyPointerSwitch] using h
  have hdecl97 : runTask p o 97
      (.stmt stEntry sinkKeyPointerCatchStmt) =
      .ex (.normal stSw) := by
    have h := sk_stmt_decl p o 96 stEntry stEntry s100 .const 3 jsFailVoidTy
      sinkKeyPointerInnerCall sinkKeyPointerSwitch
      (.ok jsFailVoidTy (.scalar .unit)) (.ex (.normal stSw))
      hcall96 (by simpa [stSw, stEntry] using hswitch96)
    simpa [sinkKeyPointerCatchStmt] using h
  have hret97 : runTask p o 97
      (.stmt stSw (.ret s100 (.intLit s100 Ty.cInt 4))) =
      .ex (.returned (.scalar (.int true 32 4)) stSw) := by
    have hlit : runTask p o 96
        (.expr stSw (.intLit s100 Ty.cInt 4)) =
        .ev (.ok (.scalar (.int true 32 4)) stSw) := by
      apply sk_expr_intLit p o 95 stSw s100 Ty.cInt 4
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt]
    exact sk_stmt_ret p o 96 stSw s100 _ (.scalar (.int true 32 4)) stSw hlit
  have hbody98 : runTask p o 98
      (.stmt stEntry sinkKeyPointerFunc.body) =
      .ex (.returned (.scalar (.int true 32 4)) stSw) := by
    unfold sinkKeyPointerFunc
    dsimp only
    have h := sk_stmt_seq_normal p o 97 stEntry stSw s100
      sinkKeyPointerCatchStmt (.ret s100 (.intLit s100 Ty.cInt 4))
      (.ex (.returned (.scalar (.int true 32 4)) stSw)) hdecl97 hret97
    simpa using h
  have hblock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block sinkKeyPointerFunc.span sinkKeyPointerFunc.body)) =
      .ex (.returned (.scalar (.int true 32 4)) stSw) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } sinkKeyPointerFunc.body) =
        .ex (.returned (.scalar (.int true 32 4)) stSw) := by
      simpa [stEntry] using hbody98
    have hdef : stSw.defers = [] := rfl
    simpa [stEntry, stSw] using sk_stmt_block_returned p o 97 stEntry
      sinkKeyPointerFunc.span sinkKeyPointerFunc.body
      (.scalar (.int true 32 4)) stSw hb hdef
  have hfunc : p.func? 0 = some sinkKeyPointerFunc := by
    simp [p, sinkKeyPointerProgram, Program.func?, sinkKeyPointerFunc]
  have hlen : args.length = sinkKeyPointerFunc.params.length := rfl
  have hty : (.scalar (.int true 32 4) : Val).hasTy sinkKeyPointerFunc.ret = true := by
    simp [sinkKeyPointerFunc, Ty.cInt, Val.hasTy, Val.ty?, ty_beq_self]
  have hrun : runTask p o 100 (.call 0 args st0) =
      .run (.ok (.scalar (.int true 32 4)) st0) := by
    have h := sk_call_returned p o 99 0 args st0 sinkKeyPointerFunc
      (.scalar (.int true 32 4)) stSw hfunc hlen
      (by simpa [stEntry] using hblock99) hty
    have hrest : ({ stSw with env := st0.env, defers := st0.defers } : State)
        = st0 := by
      simp [stSw, stEntry, st0]
    simpa [hrest] using h
  have hcall : call p o 100 0 args st0 =
      .ok (.scalar (.int true 32 4)) st0 := by
    simp only [call]; rw [hrun]; simp [TaskRes.asRun]
  simpa [p, o, st0, args, h0, selfVal, quoteVal, closeVal,
    skSelfVal] using hcall

private theorem sk_error_denotation (code result : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    let h0 := skHeap skPackedSink
    let hKey := h0
    let hFail := Heap.empty.setAlloc 8 (Alloc.empty 8)
    let st0 : State := { initialState with heap := h0 }
    call sinkKeyPointerProgram (skErrorOracle code result hKey hFail) 100 0
      [skSelfVal, .scalar (.int false 32 3), .scalar (.int false 32 5)]
      st0 =
    .ok (.scalar (.int true 32 result))
      { initialState with heap := hFail } := by
  let h0 := skHeap skPackedSink
  let hKey := h0
  let hFail := Heap.empty.setAlloc 8 (Alloc.empty 8)
  let p := sinkKeyPointerProgram
  let o := skErrorOracle code result hKey hFail
  let st0 : State := { initialState with heap := h0 }
  let selfVal := skSelfVal
  let quoteVal : Val := .scalar (.int false 32 3)
  let closeVal : Val := .scalar (.int false 32 5)
  let args := [selfVal, quoteVal, closeVal]
  let penv := Env.ofParams sinkKeyPointerFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hlookSelf : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, penv, args, sinkKeyPointerFunc, Env.ofParams, Env.lookup,
      selfVal, quoteVal, closeVal]
  have hlookQuote : Env.lookup stEntry.env 1 = some ⟨1, quoteVal, .const⟩ := by
    simp [stEntry, penv, args, sinkKeyPointerFunc, Env.ofParams, Env.lookup,
      selfVal, quoteVal, closeVal]
  have hlookClose : Env.lookup stEntry.env 2 = some ⟨2, closeVal, .const⟩ := by
    simp [stEntry, penv, args, sinkKeyPointerFunc, Env.ofParams, Env.lookup,
      selfVal, quoteVal, closeVal]
  have hbase93 : runTask p o 93
      (.expr stEntry (.local s100 0 sinkKeyPointerCtxPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    sk_expr_local p o 92 stEntry s100 0 sinkKeyPointerCtxPtrTy
      ⟨0, selfVal, .const⟩ hlookSelf
  have hfield94 : runTask p o 94
      (.expr stEntry
        (.field s100 (.ptr false sinkKeyPointerSinkTy)
          (.local s100 0 sinkKeyPointerCtxPtrTy) "sink")) =
      .ev (.ok skSinkVal stEntry) := by
    have hread : readPtrField? p skCtxDesc (sinkCtxTy sinkParamTy) "sink"
        stEntry.heap = .ok skSinkVal := by
      simpa [p, stEntry, st0, h0] using sk_read_sink_concrete
    exact sk_expr_field_ptr p o 93 stEntry stEntry s100
      (.ptr false sinkKeyPointerSinkTy)
      (.local s100 0 sinkKeyPointerCtxPtrTy) "sink" skCtxDesc
      (sinkCtxTy sinkParamTy) skSinkVal hbase93 hread
  have hquote93 : runTask p o 93
      (.expr stEntry (.local s100 1 Ty.u32)) =
      .ev (.ok quoteVal stEntry) :=
    sk_expr_local p o 92 stEntry s100 1 Ty.u32
      ⟨1, quoteVal, .const⟩ hlookQuote
  have hclose92 : runTask p o 92
      (.expr stEntry (.local s100 2 Ty.u32)) =
      .ev (.ok closeVal stEntry) :=
    sk_expr_local p o 91 stEntry s100 2 Ty.u32
      ⟨2, closeVal, .const⟩ hlookClose
  have hnil92 : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) := sk_args_nil p o 91 stEntry
  have hargsClose93 : runTask p o 93
      (.args stEntry [.local s100 2 Ty.u32]) =
      .evArgs (.ok [closeVal] stEntry) := by
    have h := sk_args_cons p o 92 stEntry (.local s100 2 Ty.u32) []
      closeVal stEntry [] stEntry hclose92 hnil92
    simpa using h
  have hargsQC94 : runTask p o 94
      (.args stEntry
        [.local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [quoteVal, closeVal] stEntry) := by
    have h := sk_args_cons p o 93 stEntry (.local s100 1 Ty.u32)
      [.local s100 2 Ty.u32] quoteVal stEntry [closeVal] stEntry
      hquote93 hargsClose93
    simpa using h
  have hargs95 : runTask p o 95
      (.args stEntry
        [.field s100 (.ptr false sinkKeyPointerSinkTy)
           (.local s100 0 sinkKeyPointerCtxPtrTy) "sink",
         .local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [skSinkVal, quoteVal, closeVal] stEntry) := by
    have h := sk_args_cons p o 94 stEntry
      (.field s100 (.ptr false sinkKeyPointerSinkTy)
        (.local s100 0 sinkKeyPointerCtxPtrTy) "sink")
      [.local s100 1 Ty.u32, .local s100 2 Ty.u32]
      skSinkVal stEntry [quoteVal, closeVal] stEntry hfield94 hargsQC94
    simpa using h
  have horacleKey : o.call 1000 [skSinkVal, quoteVal, closeVal] stEntry.heap =
      some (.ok (.err jsFailVoidTy code, hKey)) := by
    simp [o, skErrorOracle, hKey, stEntry, st0]
  have hcall96 : runTask p o 96 (.expr stEntry sinkKeyPointerInnerCall) =
      .ev (.ok (.err jsFailVoidTy code) stEntry) := by
    unfold sinkKeyPointerInnerCall
    have h := sk_expr_callExtern p o 95 stEntry stEntry s100 1000
      jsFailVoidTy _ _ (.err jsFailVoidTy code) hKey hargs95 horacleKey
    simpa [stEntry, hKey, st0, h0] using h
  let stSw : State :=
    { stEntry with env := ⟨3, .err jsFailVoidTy code, .const⟩ :: stEntry.env }
  have hlookTmp : Env.lookup stSw.env 3 =
      some ⟨3, .err jsFailVoidTy code, .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut95 : runTask p o 95
      (.expr stSw (.local s100 3 jsFailVoidTy)) =
      .ev (.ok (.err jsFailVoidTy code) stSw) :=
    sk_expr_local p o 94 stSw s100 3 jsFailVoidTy
      ⟨3, .err jsFailVoidTy code, .const⟩ hlookTmp
  let stArm : State :=
    { stSw with env :=
      ⟨4, .err jsFailVoidTy code, .const⟩ :: stSw.env }
  have hlookC : Env.lookup stArm.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stArm, stSw, stEntry, Env.lookup, hlookSelf]
  have hlookE : Env.lookup stArm.env 4 =
      some ⟨4, .err jsFailVoidTy code, .const⟩ := by
    simp [stArm, Env.lookup]
  have hlocalC91 : runTask p o 91
      (.expr stArm (.local s100 0 sinkKeyPointerCtxPtrTy)) =
      .ev (.ok selfVal stArm) :=
    sk_expr_local p o 90 stArm s100 0 sinkKeyPointerCtxPtrTy
      ⟨0, selfVal, .const⟩ hlookC
  have hlocalE90 : runTask p o 90
      (.expr stArm (.local s100 4 jsFailVoidTy)) =
      .ev (.ok (.err jsFailVoidTy code) stArm) :=
    sk_expr_local p o 89 stArm s100 4 jsFailVoidTy
      ⟨4, .err jsFailVoidTy code, .const⟩ hlookE
  have hnil90 : runTask p o 90 (.args stArm []) =
      .evArgs (.ok [] stArm) := sk_args_nil p o 89 stArm
  have hargsE91 : runTask p o 91
      (.args stArm [.local s100 4 jsFailVoidTy]) =
      .evArgs (.ok [.err jsFailVoidTy code] stArm) := by
    have h := sk_args_cons p o 90 stArm (.local s100 4 jsFailVoidTy) []
      (.err jsFailVoidTy code) stArm [] stArm hlocalE90 hnil90
    simpa using h
  have hargs92 : runTask p o 92
      (.args stArm
        [.local s100 0 sinkKeyPointerCtxPtrTy,
         .local s100 4 jsFailVoidTy]) =
      .evArgs (.ok [selfVal, .err jsFailVoidTy code] stArm) := by
    have h := sk_args_cons p o 91 stArm
      (.local s100 0 sinkKeyPointerCtxPtrTy)
      [.local s100 4 jsFailVoidTy] selfVal stArm
      [.err jsFailVoidTy code] stArm hlocalC91 hargsE91
    simpa using h
  have horacleFail : o.call 1001 [selfVal, .err jsFailVoidTy code] stArm.heap =
      some (.ok (.scalar (.int true 32 result), hFail)) := by
    simp [o, skErrorOracle, hFail, stArm, stSw, stEntry, st0]
  have hfailCall93 : runTask p o 93
      (.expr stArm (sinkKeyPointerFailCall 4)) =
      .ev (.ok (.scalar (.int true 32 result)) { stArm with heap := hFail }) := by
    unfold sinkKeyPointerFailCall
    have h := sk_expr_callExtern p o 92 stArm stArm s100 1001 Ty.cInt
      _ _ (.scalar (.int true 32 result)) hFail hargs92 horacleFail
    simpa using h
  have hret94 : runTask p o 94
      (.stmt stArm (.ret s100 (sinkKeyPointerFailCall 4))) =
      .ex (.returned (.scalar (.int true 32 result))
        { stArm with heap := hFail }) :=
    sk_stmt_ret p o 93 stArm s100 _ (.scalar (.int true 32 result))
      { stArm with heap := hFail } hfailCall93
  let stRet : State := { stArm with heap := hFail }
  let vRet : Val := .scalar (.int true 32 result)
  have herrLit94 : runTask p o 94
      (.expr stSw (.errLit s100 jsFailVoidTy code)) =
      .ev (.ok (.err jsFailVoidTy code) stSw) :=
    sk_expr_errLit p o 93 stSw s100 jsFailVoidTy code
  have harmBody95 : runTask p o 95
      (.stmt stSw ((sinkKeyPointerArm code).2)) =
      .ex (.returned vRet stRet) := by
    have hdecl : runTask p o 95
        (.stmt stSw
          (.decl s100 .const 4 jsFailVoidTy
            (.errLit s100 jsFailVoidTy code)
            (.ret s100 (sinkKeyPointerFailCall 4)))) =
        .ex (.returned vRet stRet) := by
      exact sk_stmt_decl p o 94 stSw stSw s100 .const 4 jsFailVoidTy
        (.errLit s100 jsFailVoidTy code)
        (.ret s100 (sinkKeyPointerFailCall 4))
        (.err jsFailVoidTy code)
        (.ex (.returned vRet stRet)) herrLit94
        (by simpa [stArm] using hret94)
    simpa [sinkKeyPointerArm] using hdecl
  have hswitch96 : runTask p o 96
      (.stmt stSw sinkKeyPointerSwitch) =
      .ex (.returned vRet stRet) := by
    have h := sk_stmt_switch_hit p o 95 stSw stSw s100
      (.local s100 3 jsFailVoidTy)
      [sinkKeyPointerArm 0, sinkKeyPointerArm 1, sinkKeyPointerArm 2]
      (.skip s100) (.err jsFailVoidTy code) ((sinkKeyPointerArm code).2)
      (.ex (.returned vRet stRet)) hscrut95
      (sk_firstArm_code code hcode)
      harmBody95
    simpa [sinkKeyPointerSwitch] using h
  have hdecl97 : runTask p o 97
      (.stmt stEntry sinkKeyPointerCatchStmt) =
      .ex (.returned vRet stRet) := by
    have h := sk_stmt_decl p o 96 stEntry stEntry s100 .const 3 jsFailVoidTy
      sinkKeyPointerInnerCall sinkKeyPointerSwitch
      (.err jsFailVoidTy code) (.ex (.returned vRet stRet))
      hcall96 (by simpa [stSw, stEntry] using hswitch96)
    simpa [sinkKeyPointerCatchStmt] using h
  have hbody98 : runTask p o 98
      (.stmt stEntry sinkKeyPointerFunc.body) =
      .ex (.returned vRet stRet) := by
    unfold sinkKeyPointerFunc
    dsimp only
    have h := sk_stmt_seq_returned p o 97 stEntry s100
      sinkKeyPointerCatchStmt (.ret s100 (.intLit s100 Ty.cInt 4))
      vRet stRet hdecl97
    simpa using h
  have hblock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block sinkKeyPointerFunc.span sinkKeyPointerFunc.body)) =
      .ex (.returned vRet stRet) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } sinkKeyPointerFunc.body) =
        .ex (.returned vRet stRet) := by
      simpa [stEntry] using hbody98
    have hdef : stRet.defers = [] := rfl
    simpa [stEntry] using sk_stmt_block_returned p o 97 stEntry
      sinkKeyPointerFunc.span sinkKeyPointerFunc.body vRet stRet hb hdef
  have hfunc : p.func? 0 = some sinkKeyPointerFunc := by
    simp [p, sinkKeyPointerProgram, Program.func?, sinkKeyPointerFunc]
  have hlen : args.length = sinkKeyPointerFunc.params.length := rfl
  have hty : vRet.hasTy sinkKeyPointerFunc.ret = true := by
    simp [vRet, sinkKeyPointerFunc, Ty.cInt, Val.hasTy, Val.ty?, ty_beq_self]
  have hrun : runTask p o 100 (.call 0 args st0) =
      .run (.ok vRet { initialState with heap := hFail }) := by
    have h := sk_call_returned p o 99 0 args st0 sinkKeyPointerFunc
      vRet stRet hfunc hlen (by simpa [stEntry] using hblock99) hty
    have hrest : ({ stRet with env := st0.env, defers := st0.defers } : State)
        = { initialState with heap := hFail } := by
      simp [stRet, stArm, stSw, stEntry, st0, initialState]
    simpa [hrest] using h
  have hcall : call p o 100 0 args st0 =
      .ok vRet { initialState with heap := hFail } := by
    simp only [call]; rw [hrun]; simp [TaskRes.asRun]
  simpa [p, o, st0, args, h0, hKey, hFail, vRet, selfVal, quoteVal,
    closeVal, skSelfVal] using hcall

theorem witness_sinkKeyPointer_success :
    call sinkKeyPointerProgram (skSuccessOracle (skHeap skPackedSink)) 100 0
      [skSelfVal, .scalar (.int false 32 3), .scalar (.int false 32 5)]
      { initialState with heap := skHeap skPackedSink } =
    .ok (.scalar (.int true 32 4))
      { initialState with heap := skHeap skPackedSink } :=
  sk_success_denotation

theorem witness_sinkKeyPointer_error :
    call sinkKeyPointerProgram
      (skErrorOracle 1 4
        (skHeap skPackedSink)
        (Heap.empty.setAlloc 8 (Alloc.empty 8)))
      100 0
      [skSelfVal, .scalar (.int false 32 3), .scalar (.int false 32 5)]
      { initialState with heap := skHeap skPackedSink } =
    .ok (.scalar (.int true 32 4))
      { initialState with heap := Heap.empty.setAlloc 8 (Alloc.empty 8) } :=
  sk_error_denotation 1 4 (by decide)

theorem sinkKeyPointer_program_wf :
    sinkKeyPointerProgram.wf = true := by
  decide

#print axioms sinkKeyPointerPins_count
#print axioms sinkKeyPointerPins_digests
#print axioms sinkKeyPointer_program_wf
#print axioms sk_success_denotation
#print axioms sk_error_denotation
#print axioms witness_sinkKeyPointer_success
#print axioms witness_sinkKeyPointer_error

end Zjson.Theory.ZigSubset.SourceClosure
