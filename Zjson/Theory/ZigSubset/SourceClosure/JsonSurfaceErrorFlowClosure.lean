/-
Source closure of the pinned JsonSurface error-flow forms:

* `errdefer snk.stack_len = count;` in the fused `Parser.parseLiteralRun`
  (`python/src/zigolean_fused_ext.zig:1057`);
* `const obj: ?*PyObject = built catch null;` in the fused `parseString`
  (`python/src/zigolean_fused_ext.zig:754`).

Each closed pinned line is embedded in a synthetic harness, parsed by the
extended Zig grammar, encoded into Z0, and proved to have the corresponding Z0
denotation and concrete witnesses.  The module also records the catch-return
control-flow lowering for `c.sink.key(quote, close) catch |e| return
sinkFail(c, e);` (`python/src/zigolean_sink.zig:427`); that wall row stays
open because the source receiver is `*Ctx(S)` and the generic `*S` receiver
field read and containing sink loop are outside the present pointer-field
model.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def jsSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pins -/

def errdeferPinnedLine : String :=
  "        errdefer snk.stack_len = count;\n"

def errdeferSha256 : String :=
  "c4cebd27a98cb235b910ca0c267be9fafb5fc054608f953e03162b4a5d128e73"

def sinkKeyCatchPinnedLine : String :=
  "        c.sink.key(quote, close) catch |e| return sinkFail(c, e);\n"

def sinkKeyCatchSha256 : String :=
  "95ed419d8f6e9a2092c8ca2d7af4ef6de0683bf3b7b5534e65792d31d55e2926"

def builtCatchNullPinnedLine : String :=
  "                    const obj: ?*PyObject = built catch null;\n"

def builtCatchNullSha256 : String :=
  "2219ed3cf1e86c2b33e2f9d52d372406e0c341c7dc2cfa76c1757603c0c278e8"

def jsonSurfaceErrorFlowPins : List SourcePin :=
  [ ⟨"parseLiteralRun errdefer", "python/src/zigolean_fused_ext.zig", 1057, 1057,
      errdeferPinnedLine, errdeferSha256⟩,
    ⟨"sink key catch-return", "python/src/zigolean_sink.zig", 427, 427,
      sinkKeyCatchPinnedLine, sinkKeyCatchSha256⟩,
    ⟨"parseString catch null", "python/src/zigolean_fused_ext.zig", 754, 754,
      builtCatchNullPinnedLine, builtCatchNullSha256⟩ ]

private def jsDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem jsonSurfaceErrorFlowPins_count :
    jsonSurfaceErrorFlowPins.length = 3 := by
  decide

theorem jsonSurfaceErrorFlowPins_digests :
    jsonSurfaceErrorFlowPins.all (fun p => jsDigestShape p.sha256) = true := by
  decide

#eval do
  for p in jsonSurfaceErrorFlowPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError
        s!"JsonSurface error-flow source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError
        s!"JsonSurface error-flow source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println
    s!"JsonSurface error-flow source pins: {jsonSurfaceErrorFlowPins.length} lines occur verbatim"

def jsPyObjectTy : Ty := .strct "PyObject" false []

/-! ## Form 1: `errdefer` in `Parser.parseLiteralRun` -/

def errdeferFailTy : Ty := .errorUnion [0, 1, 2] .unit

def errdeferFusedFrameTy : Ty :=
  .strct "FusedFrame" false
    [("is_object", Ty.bool), ("start", Ty.usize), ("failed", Ty.bool)]

def errdeferScratchTy : Ty :=
  .strct "Scratch" false
    [("frame_buf", .array 256 Ty.u8),
     ("ptr", .optional (.manyPtr false Ty.u8)),
     ("cap", Ty.usize)]

/-- The shipped `Fused` record, in declaration order.  The fused inline stack
is 64 optional pointers (512 bytes), the slice is 16 bytes, so `stack_len`
occupies offset 528; the full natural layout is supplied as a table fact for
the memcpy/deinit-free slice. -/
def errdeferFusedTy : Ty :=
  .strct "Fused" false
    [("inline_stack", .array 64 (.optional (.ptr false jsPyObjectTy))),
     ("stack", .slice false (.optional (.ptr false jsPyObjectTy))),
     ("stack_len", Ty.usize),
     ("on_heap", Ty.bool),
     ("frames", .array 1024 errdeferFusedFrameTy),
     ("depth", Ty.usize),
     ("root", .optional (.ptr false jsPyObjectTy)),
     ("pending", .optional errdeferFailTy),
     ("scratch", errdeferScratchTy),
     ("key_cache", .optional (.ptr false .opaque)),
     ("cache_enabled", Ty.bool)]

def errdeferLayout : LayoutTable :=
  [("Fused", ⟨25432,
     [("inline_stack", 0), ("stack", 512), ("stack_len", 528),
      ("on_heap", 536), ("frames", 544), ("depth", 25120),
      ("root", 25128), ("pending", 25136), ("scratch", 25144),
      ("key_cache", 25416), ("cache_enabled", 25424)]⟩)]

def errdeferBombDecl : ExternDecl :=
  { id := 1000, params := [], ret := errdeferFailTy,
    variadic := false, cCall := false }

def errdeferHarnessText : String :=
  "fn __fragment(snk: *Fused, count: u64) Fail!void {\n" ++
  errdeferPinnedLine ++
  "    try bomb();\n" ++
  "}\n"

private def errdeferCtx : EncCtx :=
  { types := [("Fused", errdeferFusedTy), ("Fail", errdeferFailTy)],
    errorNames := failDomMembers,
    externs := [errdeferBombDecl],
    externSigs := [("bomb", 1000, [], errdeferFailTy)],
    layout := errdeferLayout,
    spans := jsSpans }

def errdeferStoreStmt : Stmt :=
  .storeField s100
    (.local s100 0 (.ptr false errdeferFusedTy))
    "stack_len" (.local s100 1 Ty.u64)

def errdeferDeferBody : Stmt :=
  .seq s100 errdeferStoreStmt (.skip s100)

def errdeferDeferStmt : Stmt :=
  .errdeferStmt s100 errdeferDeferBody

def errdeferBombCall : Expr :=
  .callExtern s100 1000 errdeferFailTy []

def errdeferTryStmt : Stmt :=
  .exprStmt s100 (.tryE s100 .unit [0, 1, 2] errdeferBombCall)

def errdeferFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, .ptr false errdeferFusedTy⟩,
       ⟨s100, 1, Ty.u64⟩]
    ret := errdeferFailTy
    body := .seq s100 errdeferDeferStmt errdeferTryStmt }

def errdeferProgram : Program :=
  { funcs := [errdeferFunc], externs := [errdeferBombDecl],
    asserts := [], entry := 0, layout := errdeferLayout,
    globals := [], tables := [] }

#guard (match encodeSourceExt? errdeferCtx errdeferHarnessText with
  | some p =>
      p.funcs == [errdeferFunc] &&
        p.externs == [errdeferBombDecl] &&
        p.asserts.isEmpty &&
        p.entry == errdeferProgram.entry &&
        p.layout == errdeferProgram.layout &&
        p.globals == errdeferProgram.globals &&
        p.tables == errdeferProgram.tables
  | none => false)

/-! ## Form 2: `c.sink.key(...) catch |e| return ...` -/

def jsSinkTy : Ty := sinkParamTy

def jsSinkPtrTy : Ty := .ptr false jsSinkTy

def jsCtxTy : Ty := sinkCtxTy sinkParamTy

def jsFailVoidTy : Ty := .errorUnion [0, 1, 2] .unit

def jsKeyDecl : ExternDecl :=
  { id := 1000, params := [jsSinkPtrTy, Ty.u32, Ty.u32],
    ret := jsFailVoidTy, variadic := false, cCall := false }

def jsSinkFailDecl : ExternDecl :=
  { id := 1001, params := [jsCtxTy, jsFailVoidTy],
    ret := Ty.cInt, variadic := false, cCall := false }

def sinkKeyCatchHarnessText : String :=
  "fn __fragment(c: Ctx, quote: u32, close: u32) c_int {\n" ++
  sinkKeyCatchPinnedLine ++
  "    return 4;\n" ++
  "}\n"

private def sinkKeyCatchCtx : EncCtx :=
  { types := [("Ctx", jsCtxTy), ("Sink", jsSinkTy),
      ("Fail", jsFailVoidTy)],
    externs := [jsKeyDecl, jsSinkFailDecl],
    externSigs := [("key", 1000,
        [jsSinkPtrTy, Ty.u32, Ty.u32], jsFailVoidTy),
      ("sinkFail", 1001, [jsCtxTy, jsFailVoidTy], Ty.cInt)],
    layout := sinkCtxLayout,
    spans := jsSpans }

def sinkKeyCatchRecvExpr : Expr :=
  .field s100 jsSinkPtrTy (.local s100 0 jsCtxTy) "sink"

def sinkKeyCatchCall : Expr :=
  .callExtern s100 1000 jsFailVoidTy
    [sinkKeyCatchRecvExpr,
     .local s100 1 Ty.u32,
     .local s100 2 Ty.u32]

def sinkFailCallExpr : Expr :=
  .callExtern s100 1001 Ty.cInt
    [.local s100 0 jsCtxTy,
     .local s100 4 jsFailVoidTy]

def sinkKeyCatchArm (code : Nat) : Pat × Stmt :=
  (Pat.errorName code,
   .decl s100 .const 4 jsFailVoidTy
     (.errLit s100 jsFailVoidTy code)
     (.ret s100 sinkFailCallExpr))

def sinkKeyCatchSwitch : Stmt :=
  .switchStmt s100 (.local s100 3 jsFailVoidTy)
    [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
    (some (.skip s100))

def sinkKeyCatchStmt : Stmt :=
  .decl s100 .const 3 jsFailVoidTy sinkKeyCatchCall sinkKeyCatchSwitch

def sinkKeyCatchFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, jsCtxTy⟩,
       ⟨s100, 1, Ty.u32⟩,
       ⟨s100, 2, Ty.u32⟩]
    ret := Ty.cInt
    body :=
      .seq s100 sinkKeyCatchStmt
        (.ret s100 (.intLit s100 Ty.cInt 4)) }

def sinkKeyCatchProgram : Program :=
  { funcs := [sinkKeyCatchFunc],
    externs := [jsKeyDecl, jsSinkFailDecl],
    asserts := [], entry := 0, layout := sinkCtxLayout,
    globals := [], tables := [] }

#guard (match encodeSourceExt? sinkKeyCatchCtx sinkKeyCatchHarnessText with
  | some p =>
      p.funcs == [sinkKeyCatchFunc] &&
        p.externs == [jsKeyDecl, jsSinkFailDecl] &&
        p.asserts.isEmpty &&
        p.entry == sinkKeyCatchProgram.entry &&
        p.layout == sinkKeyCatchProgram.layout &&
        p.globals == sinkKeyCatchProgram.globals &&
        p.tables == sinkKeyCatchProgram.tables
  | none => false)

/-! ## Form 3: `built catch null` with optional result -/

def jsBuiltTy : Ty :=
  .errorUnion [0, 1, 2] (.ptr false jsPyObjectTy)

def jsObjPtrTy : Ty := .ptr false jsPyObjectTy

def jsOptObjTy : Ty := .optional jsObjPtrTy

def builtCatchNullHarnessText : String :=
  "fn __fragment(built: Fail!*PyObject) ?*PyObject {\n" ++
  builtCatchNullPinnedLine ++
  "    return obj;\n" ++
  "}\n"

private def builtCatchNullCtx : EncCtx :=
  { types := [("Fail", .errorUnion [0, 1, 2] .unit),
      ("PyObject", jsPyObjectTy)],
    spans := jsSpans }

def builtCatchNullInitExpr : Expr :=
  .cast s100 .ascribe jsOptObjTy
    (.catchE s100 jsObjPtrTy [0, 1, 2]
      (.local s100 0 jsBuiltTy)
      1
      (.nullLit s100 jsOptObjTy))

def builtCatchNullFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, jsBuiltTy⟩]
    ret := jsOptObjTy
    body :=
      .decl s100 .const 1 jsOptObjTy builtCatchNullInitExpr
        (.ret s100 (.local s100 1 jsOptObjTy)) }

def builtCatchNullProgram : Program :=
  { funcs := [builtCatchNullFunc], externs := [],
    asserts := [], entry := 0, layout := [],
    globals := [], tables := [] }

#guard (match encodeSourceExt? builtCatchNullCtx builtCatchNullHarnessText with
  | some p =>
      p.funcs == [builtCatchNullFunc] &&
        p.externs.isEmpty &&
        p.asserts.isEmpty &&
        p.entry == builtCatchNullProgram.entry &&
        p.layout == builtCatchNullProgram.layout &&
        p.globals == builtCatchNullProgram.globals &&
        p.tables == builtCatchNullProgram.tables
  | none => false)

theorem errdefer_program_wf : errdeferProgram.wf = true := by
  decide

theorem sinkKeyCatch_program_wf : sinkKeyCatchProgram.wf = true := by
  decide

theorem builtCatchNull_program_wf : builtCatchNullProgram.wf = true := by
  decide

/-! ## Operational proof helpers -/

private theorem js_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem js_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem js_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem js_stmt_exprStmt_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (e : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.normal st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem js_stmt_exprStmt_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (e : Expr) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.err code st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.errored code st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem js_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s ty name)) =
      .ev (.ok (.err ty name) st) := by
  rw [runTask.eq_def]

private theorem js_expr_nullLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (elem : Ty) :
    runTask p o (fuel + 1) (.expr st (.nullLit s (.optional elem))) =
      .ev (.ok (.opt elem none) st) := by
  rw [runTask.eq_def]

private theorem js_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem js_expr_catchE_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (e : Expr) (x : LocalId) (d : Expr) (t : Ty) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.ok t v) st')) :
    runTask p o (fuel + 1) (.expr st (.catchE s ty errs e x d)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem js_expr_catchE_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (e : Expr) (x : LocalId) (d : Expr) (t : Ty) (code : Nat) (r : TaskRes)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.err t code) st'))
    (hd : runTask p o fuel
        (.expr { st' with env := ⟨x, .err t code, .const⟩ :: st'.env } d) = r) :
    runTask p o (fuel + 1) (.expr st (.catchE s ty errs e x d)) = r := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h, hd]

private theorem js_expr_tryE_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (e : Expr) (t : Ty) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.ok t v) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem js_expr_tryE_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (e : Expr) (t : Ty) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.err t code) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem js_expr_callExtern_result (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (fid : Nat) (ty : Ty)
    (args : List Expr) (vs : List Val) (r : Except Nat (Val × Heap))
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : o.call fid vs st1.heap = some r) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      match r with
      | .ok (v, h') => .ev (.ok v { st1 with heap := h' })
      | .error e => .ev (.err e st1) := by
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      rw [runTask.eq_def]
      simp [argsThen, TaskRes.asArgs, hargs, hcall]
  | error e =>
      rw [runTask.eq_def]
      simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem js_stmt_block_normal (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.normal { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp only [TaskRes.asExit, hbody]
  rw [hdefers, List.reverse_nil]
  rw [runTask_defers_nil_succ p o F { st' with defers := [] } false]
  simp [TaskRes.asDefs]

private theorem js_stmt_block_errored (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (code : Nat) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.errored code st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.errored code { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp only [TaskRes.asExit, hbody]
  rw [hdefers, List.reverse_nil]
  rw [runTask_defers_nil_succ p o F { st' with defers := [] } true]
  simp [TaskRes.asDefs]

private theorem js_call_returned_errorUnion_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hvok : v.hasTy ok = true)
    (hnotret : v.hasTy (.errorUnion errs ok) = false)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.ok f.ret v)
        { st' with env := st.env, defers := st.defers }) := by
  have hnret : v.hasTy (.errorUnion errs ok) = false := by
    simpa [hret] using hnotret
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hnotret, hvok, TaskRes.asExit]

private theorem js_call_returned_errorUnion_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok vty : Ty) (n : Nat) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hnotret : (.err vty n : Val).hasTy f.ret = false)
    (hnotok : (.err vty n : Val).hasTy ok = false)
    (hcontains : errs.contains n = true)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned (.err vty n) st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.err f.ret n)
        { st' with env := st.env, defers := st.defers }) := by
  have hnret : (.err vty n : Val).hasTy (.errorUnion errs ok) = false := by
    simpa [hret] using hnotret
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hret, hnret, hnotok, hcontains]

/-! ## Form 3 denotation: `built catch null` -/

private theorem js_evalCast_ascribe_optPtr_singlePtr (d : PtrDesc)
    (hd : d.isConst = false) :
    evalCast .ascribe jsOptObjTy (.singlePtr d jsPyObjectTy) =
      .ok (.opt jsObjPtrTy (some (.singlePtr d jsPyObjectTy))) := by
  have hopt : ((.singlePtr d jsPyObjectTy : Val).hasTy (.optional jsObjPtrTy)) = false := by
    unfold Val.hasTy Val.ty?
    change tyEqD (.ptr d.isConst jsPyObjectTy)
      (.optional (.ptr false jsPyObjectTy)) = false
    rfl
  have hpy : tyEqD jsPyObjectTy jsPyObjectTy = true := by
    change tyEqD (.strct "PyObject" false [])
      (.strct "PyObject" false []) = true
    decide
  have hptr : ((.singlePtr d jsPyObjectTy : Val).hasTy jsObjPtrTy) = true := by
    unfold Val.hasTy Val.ty?
    change tyEqD (.ptr d.isConst jsPyObjectTy)
      (.ptr false jsPyObjectTy) = true
    simp [tyEqD, hd, hpy]
  simp [evalCast, jsOptObjTy, hopt, hptr]

private theorem js_evalCast_ascribe_optPtr_optNone :
    evalCast .ascribe jsOptObjTy (.opt jsObjPtrTy none) =
      .ok (.opt jsObjPtrTy none) := by
  have hopt : ((.opt jsObjPtrTy none : Val).hasTy (.optional jsObjPtrTy)) = true := by
    unfold Val.hasTy Val.ty?
    change tyEqD (.optional (.ptr false jsPyObjectTy))
      (.optional (.ptr false jsPyObjectTy)) = true
    decide
  simp [evalCast, jsOptObjTy, hopt]

theorem builtCatchNull_success_denotation (d : PtrDesc)
    (hd : d.isConst = false) :
    call builtCatchNullProgram ExternOracle.never 100 0
      [.ok jsBuiltTy (.singlePtr d jsPyObjectTy)] initialState =
      .ok (.opt jsObjPtrTy (some (.singlePtr d jsPyObjectTy))) initialState := by
  let p := builtCatchNullProgram
  let o := ExternOracle.never
  let arg : Val := .ok jsBuiltTy (.singlePtr d jsPyObjectTy)
  let res : Val := .opt jsObjPtrTy (some (.singlePtr d jsPyObjectTy))
  let st0 : State := initialState
  let penv := Env.ofParams builtCatchNullFunc.params [arg]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, builtCatchNullFunc, Env.ofParams, arg]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlocal95 : runTask p o 95
      (.expr stEntry (.local s100 0 jsBuiltTy)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 94 stEntry s100 0 jsBuiltTy
      ⟨0, arg, .const⟩ hlook0
  have hcatch96 : runTask p o 96
      (.expr stEntry
        (.catchE s100 jsObjPtrTy [0, 1, 2]
          (.local s100 0 jsBuiltTy) 1 (.nullLit s100 jsOptObjTy))) =
      .ev (.ok (.singlePtr d jsPyObjectTy) stEntry) :=
    js_expr_catchE_ok p o 95 stEntry stEntry s100 jsObjPtrTy [0, 1, 2]
      (.local s100 0 jsBuiltTy) 1 (.nullLit s100 jsOptObjTy)
      jsBuiltTy (.singlePtr d jsPyObjectTy) hlocal95
  have hcastVal : evalCast .ascribe jsOptObjTy
      (.singlePtr d jsPyObjectTy) = .ok res := by
    simpa [res] using js_evalCast_ascribe_optPtr_singlePtr d hd
  have hcast97 : runTask p o 97
      (.expr stEntry builtCatchNullInitExpr) =
      .ev (.ok res stEntry) := by
    have h := js_expr_cast p o 96 stEntry s100 .ascribe jsOptObjTy
      (.catchE s100 jsObjPtrTy [0, 1, 2]
        (.local s100 0 jsBuiltTy) 1 (.nullLit s100 jsOptObjTy))
      (.singlePtr d jsPyObjectTy) stEntry res hcatch96 hcastVal
    simpa [builtCatchNullInitExpr] using h
  let stObj : State :=
    { stEntry with env := ⟨1, res, .const⟩ :: stEntry.env }
  have hlook1 : Env.lookup stObj.env 1 = some ⟨1, res, .const⟩ := by
    simp [stObj, Env.lookup]
  have hlocalObj96 : runTask p o 96
      (.expr stObj (.local s100 1 jsOptObjTy)) =
      .ev (.ok res stObj) :=
    runTask_expr_local p o 95 stObj s100 1 jsOptObjTy
      ⟨1, res, .const⟩ hlook1
  have hret97 : runTask p o 97
      (.stmt stObj (.ret s100 (.local s100 1 jsOptObjTy))) =
      .ex (.returned res stObj) :=
    runTask_stmt_ret p o 96 stObj s100 _ res stObj hlocalObj96
  have hdecl98 : runTask p o 98
      (.stmt stEntry builtCatchNullFunc.body) =
      .ex (.returned res stObj) := by
    have h := js_stmt_decl p o 97 stEntry s100 .const 1 jsOptObjTy
      builtCatchNullInitExpr (.ret s100 (.local s100 1 jsOptObjTy))
      res stEntry (.ex (.returned res stObj)) hcast97
      (by simpa [stObj] using hret97)
    simpa [builtCatchNullFunc] using h
  have hdefersObj : stObj.defers = [] := rfl
  have hblock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block builtCatchNullFunc.span builtCatchNullFunc.body)) =
      .ex (.returned res { stObj with defers := stEntry.defers }) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } builtCatchNullFunc.body) =
        .ex (.returned res stObj) := by
      have hst : ({ stEntry with defers := [] } : State) = stEntry := by
        simp [stEntry, st0]
      rw [hst]
      exact hdecl98
    exact runTask_stmt_block_returned p o 97 stEntry
      builtCatchNullFunc.span builtCatchNullFunc.body res stObj hb hdefersObj
  have hfunc : p.func? 0 = some builtCatchNullFunc := by
    simp [p, builtCatchNullProgram, Program.func?, builtCatchNullFunc]
  have hlen : ([arg] : List Val).length =
      builtCatchNullFunc.params.length := by
    simp [arg, builtCatchNullFunc]
  have hty : res.hasTy builtCatchNullFunc.ret = true := by
    simp [res, builtCatchNullFunc, jsOptObjTy, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun : runTask p o 100 (.call 0 [arg] st0) =
      .run (.ok res
        { { stObj with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers }) := by
    exact runTask_call_returned p o 99 0 [arg] st0
      builtCatchNullFunc res { stObj with defers := stEntry.defers }
      hfunc hlen (by simpa [stEntry, penv] using hblock99) hty
  have hcall : call p o 100 0 [arg] st0 = .ok res st0 := by
    unfold call
    rw [hcallRun]
    simp [TaskRes.asRun, stObj, stEntry, st0, initialState]
  simpa [p, o, arg, res, st0] using hcall

theorem builtCatchNull_error_denotation (code : Nat) :
    call builtCatchNullProgram ExternOracle.never 100 0
      [.err jsBuiltTy code] initialState =
      .ok (.opt jsObjPtrTy none) initialState := by
  let p := builtCatchNullProgram
  let o := ExternOracle.never
  let arg : Val := .err jsBuiltTy code
  let res : Val := .opt jsObjPtrTy none
  let st0 : State := initialState
  let penv := Env.ofParams builtCatchNullFunc.params [arg]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, builtCatchNullFunc, Env.ofParams, arg]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlocal95 : runTask p o 95
      (.expr stEntry (.local s100 0 jsBuiltTy)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 94 stEntry s100 0 jsBuiltTy
      ⟨0, arg, .const⟩ hlook0
  let stErr : State :=
    { stEntry with env := ⟨1, .err jsBuiltTy code, .const⟩ :: stEntry.env }
  have hnull95 : runTask p o 95
      (.expr stErr (.nullLit s100 jsOptObjTy)) =
      .ev (.ok res stErr) := by
    simpa [res, jsOptObjTy, jsObjPtrTy] using
      js_expr_nullLit p o 94 stErr s100 jsObjPtrTy
  have hcatch96 : runTask p o 96
      (.expr stEntry
        (.catchE s100 jsObjPtrTy [0, 1, 2]
          (.local s100 0 jsBuiltTy) 1 (.nullLit s100 jsOptObjTy))) =
      .ev (.ok res stErr) :=
    js_expr_catchE_err p o 95 stEntry stEntry s100 jsObjPtrTy [0, 1, 2]
      (.local s100 0 jsBuiltTy) 1 (.nullLit s100 jsOptObjTy)
      jsBuiltTy code (.ev (.ok res stErr)) hlocal95 hnull95
  have hcastVal : evalCast .ascribe jsOptObjTy res = .ok res := by
    simpa [res] using js_evalCast_ascribe_optPtr_optNone
  have hcast97 : runTask p o 97
      (.expr stEntry builtCatchNullInitExpr) =
      .ev (.ok res stErr) := by
    have h := js_expr_cast p o 96 stEntry s100 .ascribe jsOptObjTy
      (.catchE s100 jsObjPtrTy [0, 1, 2]
        (.local s100 0 jsBuiltTy) 1 (.nullLit s100 jsOptObjTy))
      res stErr res hcatch96 hcastVal
    simpa [builtCatchNullInitExpr] using h
  let stObj : State :=
    { stErr with env := ⟨1, res, .const⟩ :: stErr.env }
  have hlook1 : Env.lookup stObj.env 1 = some ⟨1, res, .const⟩ := by
    simp [stObj, Env.lookup]
  have hlocalObj96 : runTask p o 96
      (.expr stObj (.local s100 1 jsOptObjTy)) =
      .ev (.ok res stObj) :=
    runTask_expr_local p o 95 stObj s100 1 jsOptObjTy
      ⟨1, res, .const⟩ hlook1
  have hret97 : runTask p o 97
      (.stmt stObj (.ret s100 (.local s100 1 jsOptObjTy))) =
      .ex (.returned res stObj) :=
    runTask_stmt_ret p o 96 stObj s100 _ res stObj hlocalObj96
  have hdecl98 : runTask p o 98
      (.stmt stEntry builtCatchNullFunc.body) =
      .ex (.returned res stObj) := by
    have h := js_stmt_decl p o 97 stEntry s100 .const 1 jsOptObjTy
      builtCatchNullInitExpr (.ret s100 (.local s100 1 jsOptObjTy))
      res stErr (.ex (.returned res stObj)) hcast97
      (by simpa [stObj] using hret97)
    simpa [builtCatchNullFunc] using h
  have hdefersObj : stObj.defers = [] := rfl
  have hblock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block builtCatchNullFunc.span builtCatchNullFunc.body)) =
      .ex (.returned res { stObj with defers := stEntry.defers }) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } builtCatchNullFunc.body) =
        .ex (.returned res stObj) := by
      have hst : ({ stEntry with defers := [] } : State) = stEntry := by
        simp [stEntry, st0]
      rw [hst]
      exact hdecl98
    exact runTask_stmt_block_returned p o 97 stEntry
      builtCatchNullFunc.span builtCatchNullFunc.body res stObj hb hdefersObj
  have hfunc : p.func? 0 = some builtCatchNullFunc := by
    simp [p, builtCatchNullProgram, Program.func?, builtCatchNullFunc]
  have hlen : ([arg] : List Val).length =
      builtCatchNullFunc.params.length := by
    simp [arg, builtCatchNullFunc]
  have hty : res.hasTy builtCatchNullFunc.ret = true := by
    simp [res, builtCatchNullFunc, jsOptObjTy, jsObjPtrTy,
      Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun : runTask p o 100 (.call 0 [arg] st0) =
      .run (.ok res
        { { stObj with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers }) := by
    exact runTask_call_returned p o 99 0 [arg] st0
      builtCatchNullFunc res { stObj with defers := stEntry.defers }
      hfunc hlen (by simpa [stEntry, penv] using hblock99) hty
  have hcall : call p o 100 0 [arg] st0 = .ok res st0 := by
    unfold call
    rw [hcallRun]
    simp [TaskRes.asRun, stObj, stErr, stEntry, st0, initialState]
  simpa [p, o, arg, res, st0] using hcall

private theorem js_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem js_expr_field_struct (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (base : Expr)
    (name : String) (sty : Ty) (fields : List (String × Val)) (v : Val)
    (hb : runTask p o fuel (.expr st base) =
      .ev (.ok (.strct sty fields) st))
    (hf : lookupPair? fields name = some v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, Val.field?, hf]

private theorem js_stmt_switchStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (scrut : Expr)
    (arms : List (Pat × Stmt)) (dflt : Option Stmt)
    (v : Val) (st1 : State)
    (hs : runTask p o fuel (.expr st scrut) = .ev (.ok v st1)) :
    runTask p o (fuel + 1) (.stmt st (.switchStmt s scrut arms dflt)) =
      match firstArm arms v with
      | some body => runTask p o fuel (.stmt st1 body)
      | none =>
          match dflt with
          | some body => runTask p o fuel (.stmt st1 body)
          | none => .ex (.faulted .noMatch) := by
  rw [runTask.eq_def]
  simp only [evalThenExitVal, TaskRes.asEval, hs]
  cases hfa : firstArm arms v with
  | some body => simp
  | none =>
      cases dflt with
      | none => simp
      | some body => simp

private theorem js_firstArm_sinkArms_err (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    firstArm
        [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
        (.err jsFailVoidTy code) =
      some (sinkKeyCatchArm code).2 := by
  rcases hcode with rfl | rfl | rfl <;>
    simp [firstArm, Pat.matches, sinkKeyCatchArm, Val.asErr?]

private theorem js_firstArm_sinkArms_ok (v : Val) :
    firstArm
        [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
        (.ok jsFailVoidTy v) = none := by
  simp [firstArm, Pat.matches, sinkKeyCatchArm, Val.asErr?]

theorem sinkKeyCatch_success_denotation
    (o : ExternOracle) (cVal sinkVal : Val) (quote close : Nat)
    (h0 hKey : Heap)
    (hfield : cVal = .strct jsCtxTy [("sink", sinkVal)])
    (hkey : o.call 1000
        [sinkVal, .scalar (.int false 32 quote), .scalar (.int false 32 close)] h0 =
      some (.ok (.ok jsFailVoidTy (.scalar .unit), hKey))) :
    call sinkKeyCatchProgram o 100 0
      [cVal, .scalar (.int false 32 quote), .scalar (.int false 32 close)]
      { initialState with heap := h0 } =
    .ok (.scalar (.int true 32 4)) { initialState with heap := hKey } := by
  let p := sinkKeyCatchProgram
  let qVal : Val := .scalar (.int false 32 quote)
  let cVal64 : Val := .scalar (.int false 32 close)
  let st0 : State := { initialState with heap := h0 }
  let penv := Env.ofParams sinkKeyCatchFunc.params [cVal, qVal, cVal64]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, cVal, .const⟩, ⟨1, qVal, .const⟩, ⟨2, cVal64, .const⟩] := by
    simp [penv, sinkKeyCatchFunc, Env.ofParams, qVal, cVal64]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, cVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 = some ⟨1, qVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook2 : Env.lookup stEntry.env 2 = some ⟨2, cVal64, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hc93 : runTask p o 93
      (.expr stEntry (.local s100 0 jsCtxTy)) =
      .ev (.ok cVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 0 jsCtxTy
      ⟨0, cVal, .const⟩ hlook0
  have hfield94 : runTask p o 94
      (.expr stEntry sinkKeyCatchRecvExpr) =
      .ev (.ok sinkVal stEntry) := by
    have h := js_expr_field_struct p o 93 stEntry s100 jsSinkPtrTy
      (.local s100 0 jsCtxTy) "sink" jsCtxTy [("sink", sinkVal)] sinkVal
      (by simpa [hfield] using hc93)
      (by simp [lookupPair?])
    simpa [sinkKeyCatchRecvExpr] using h
  have hq93 : runTask p o 93
      (.expr stEntry (.local s100 1 Ty.u32)) =
      .ev (.ok qVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 1 Ty.u32
      ⟨1, qVal, .const⟩ hlook1
  have hc92 : runTask p o 92
      (.expr stEntry (.local s100 2 Ty.u32)) =
      .ev (.ok cVal64 stEntry) :=
    runTask_expr_local p o 91 stEntry s100 2 Ty.u32
      ⟨2, cVal64, .const⟩ hlook2
  have hArgsNil : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 91 stEntry
  have hArgsClose : runTask p o 93
      (.args stEntry [.local s100 2 Ty.u32]) =
      .evArgs (.ok [cVal64] stEntry) :=
    runTask_args_cons p o 92 stEntry (.local s100 2 Ty.u32) []
      cVal64 stEntry [] stEntry hc92 hArgsNil
  have hArgsQuoteClose : runTask p o 94
      (.args stEntry
        [.local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [qVal, cVal64] stEntry) :=
    runTask_args_cons p o 93 stEntry (.local s100 1 Ty.u32)
      [.local s100 2 Ty.u32] qVal stEntry [cVal64] stEntry
      hq93 hArgsClose
  have hArgsAll : runTask p o 95
      (.args stEntry
        [sinkKeyCatchRecvExpr,
         .local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [sinkVal, qVal, cVal64] stEntry) :=
    runTask_args_cons p o 94 stEntry sinkKeyCatchRecvExpr
      [.local s100 1 Ty.u32, .local s100 2 Ty.u32]
      sinkVal stEntry [qVal, cVal64] stEntry
      hfield94 hArgsQuoteClose
  have hkeyCall96 : runTask p o 96
      (.expr stEntry sinkKeyCatchCall) =
      .ev (.ok (.ok jsFailVoidTy (.scalar .unit))
        { stEntry with heap := hKey }) := by
    have h := js_expr_callExtern_result p o 95 stEntry stEntry
      s100 1000 jsFailVoidTy
      [sinkKeyCatchRecvExpr,
       .local s100 1 Ty.u32, .local s100 2 Ty.u32]
      [sinkVal, qVal, cVal64]
      (.ok (.ok jsFailVoidTy (.scalar .unit), hKey))
      hArgsAll
      (by
        have hk : o.call 1000
            [sinkVal, .scalar (.int false 32 quote),
              .scalar (.int false 32 close)] h0 =
            some (.ok (.ok jsFailVoidTy (.scalar .unit), hKey)) := hkey
        simpa [stEntry, st0, qVal, cVal64] using hk)
    simpa [sinkKeyCatchCall] using h
  let tmpVal : Val := .ok jsFailVoidTy (.scalar .unit)
  let stTmp : State :=
    { stEntry with heap := hKey, env := ⟨3, tmpVal, .const⟩ :: stEntry.env }
  have hlookTmp : Env.lookup stTmp.env 3 = some ⟨3, tmpVal, .const⟩ := by
    simp [stTmp, Env.lookup]
  have hScrut95 : runTask p o 95
      (.expr stTmp (.local s100 3 jsFailVoidTy)) =
      .ev (.ok tmpVal stTmp) :=
    runTask_expr_local p o 94 stTmp s100 3 jsFailVoidTy
      ⟨3, tmpVal, .const⟩ hlookTmp
  have hFirstNone :
      firstArm
        [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
        tmpVal = none := by
    simpa [tmpVal] using js_firstArm_sinkArms_ok (.scalar .unit)
  have hSwitchBody96 : runTask p o 96
      (.stmt stTmp sinkKeyCatchSwitch) =
      .ex (.normal stTmp) := by
    have hsw := js_stmt_switchStmt p o 95 stTmp s100
      (.local s100 3 jsFailVoidTy)
      [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
      (some (.skip s100)) tmpVal stTmp hScrut95
    rw [hFirstNone] at hsw
    have hskip := js_stmt_skip p o 94 stTmp s100
    simpa [sinkKeyCatchSwitch] using (hsw.trans hskip)
  have hCatchStmt97 : runTask p o 97
      (.stmt stEntry sinkKeyCatchStmt) =
      .ex (.normal stTmp) := by
    have h := js_stmt_decl p o 96 stEntry s100 .const 3 jsFailVoidTy
      sinkKeyCatchCall sinkKeyCatchSwitch tmpVal
      { stEntry with heap := hKey }
      (.ex (.normal stTmp)) hkeyCall96 (by simpa [stTmp] using hSwitchBody96)
    simpa [sinkKeyCatchStmt] using h
  have hRetExpr96 : runTask p o 96
      (.expr stTmp (.intLit s100 Ty.cInt 4)) =
      .ev (.ok (.scalar (.int true 32 4)) stTmp) := by
    apply runTask_expr_intLit p o 95 stTmp s100 Ty.cInt 4
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt]
  have hRetStmt97 : runTask p o 97
      (.stmt stTmp (.ret s100 (.intLit s100 Ty.cInt 4))) =
      .ex (.returned (.scalar (.int true 32 4)) stTmp) :=
    runTask_stmt_ret p o 96 stTmp s100 _ _ stTmp hRetExpr96
  have hBody98 : runTask p o 98
      (.stmt stEntry sinkKeyCatchFunc.body) =
      .ex (.returned (.scalar (.int true 32 4)) stTmp) := by
    have h := js_stmt_seq p o 97 stEntry s100
      sinkKeyCatchStmt (.ret s100 (.intLit s100 Ty.cInt 4))
      stTmp (.ex (.returned (.scalar (.int true 32 4)) stTmp))
      hCatchStmt97 hRetStmt97
    simpa [sinkKeyCatchFunc] using h
  have hdefersTmp : stTmp.defers = [] := rfl
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block sinkKeyCatchFunc.span sinkKeyCatchFunc.body)) =
      .ex (.returned (.scalar (.int true 32 4))
        { stTmp with defers := stEntry.defers }) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } sinkKeyCatchFunc.body) =
        .ex (.returned (.scalar (.int true 32 4)) stTmp) := by
      have hst : ({ stEntry with defers := [] } : State) = stEntry := by
        simp [stEntry, st0]
      rw [hst]
      exact hBody98
    exact runTask_stmt_block_returned p o 97 stEntry
      sinkKeyCatchFunc.span sinkKeyCatchFunc.body
      (.scalar (.int true 32 4)) stTmp hb hdefersTmp
  have hfunc : p.func? 0 = some sinkKeyCatchFunc := by
    simp [p, sinkKeyCatchProgram, Program.func?, sinkKeyCatchFunc]
  have hlen : ([cVal, qVal, cVal64] : List Val).length =
      sinkKeyCatchFunc.params.length := by
    simp [sinkKeyCatchFunc]
  have hty : (.scalar (.int true 32 4) : Val).hasTy
      sinkKeyCatchFunc.ret = true := by
    simp [sinkKeyCatchFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun : runTask p o 100
      (.call 0 [cVal, qVal, cVal64] st0) =
      .run (.ok (.scalar (.int true 32 4))
        { { stTmp with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers }) := by
    exact runTask_call_returned p o 99 0 [cVal, qVal, cVal64] st0
      sinkKeyCatchFunc (.scalar (.int true 32 4))
      { stTmp with defers := stEntry.defers }
      hfunc hlen (by simpa [stEntry, penv] using hBlock99) hty
  have hcall : call p o 100 0 [cVal, qVal, cVal64] st0 =
      .ok (.scalar (.int true 32 4))
        { initialState with heap := hKey } := by
    unfold call
    rw [hcallRun]
    simp [TaskRes.asRun, stTmp, stEntry, st0, initialState]
  simpa [p, qVal, cVal64, st0] using hcall

theorem sinkKeyCatch_error_denotation
    (o : ExternOracle) (cVal sinkVal : Val) (quote close result : Nat)
    (code : Nat) (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (h0 hKey hSink : Heap)
    (hfield : cVal = .strct jsCtxTy [("sink", sinkVal)])
    (hkey : o.call 1000
        [sinkVal, .scalar (.int false 32 quote), .scalar (.int false 32 close)] h0 =
      some (.ok (.err jsFailVoidTy code, hKey)))
    (hsinkFail : o.call 1001
        [cVal, .err jsFailVoidTy code] hKey =
      some (.ok (.scalar (.int true 32 result), hSink))) :
    call sinkKeyCatchProgram o 100 0
      [cVal, .scalar (.int false 32 quote), .scalar (.int false 32 close)]
      { initialState with heap := h0 } =
    .ok (.scalar (.int true 32 result)) { initialState with heap := hSink } := by
  let p := sinkKeyCatchProgram
  let qVal : Val := .scalar (.int false 32 quote)
  let cVal64 : Val := .scalar (.int false 32 close)
  let st0 : State := { initialState with heap := h0 }
  let penv := Env.ofParams sinkKeyCatchFunc.params [cVal, qVal, cVal64]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, cVal, .const⟩, ⟨1, qVal, .const⟩, ⟨2, cVal64, .const⟩] := by
    simp [penv, sinkKeyCatchFunc, Env.ofParams, qVal, cVal64]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, cVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 = some ⟨1, qVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook2 : Env.lookup stEntry.env 2 = some ⟨2, cVal64, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hc93 : runTask p o 93
      (.expr stEntry (.local s100 0 jsCtxTy)) =
      .ev (.ok cVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 0 jsCtxTy
      ⟨0, cVal, .const⟩ hlook0
  have hfield94 : runTask p o 94
      (.expr stEntry sinkKeyCatchRecvExpr) =
      .ev (.ok sinkVal stEntry) := by
    have h := js_expr_field_struct p o 93 stEntry s100 jsSinkPtrTy
      (.local s100 0 jsCtxTy) "sink" jsCtxTy [("sink", sinkVal)] sinkVal
      (by simpa [hfield] using hc93)
      (by simp [lookupPair?])
    simpa [sinkKeyCatchRecvExpr] using h
  have hq93 : runTask p o 93
      (.expr stEntry (.local s100 1 Ty.u32)) =
      .ev (.ok qVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 1 Ty.u32
      ⟨1, qVal, .const⟩ hlook1
  have hc92 : runTask p o 92
      (.expr stEntry (.local s100 2 Ty.u32)) =
      .ev (.ok cVal64 stEntry) :=
    runTask_expr_local p o 91 stEntry s100 2 Ty.u32
      ⟨2, cVal64, .const⟩ hlook2
  have hArgsNil : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 91 stEntry
  have hArgsClose : runTask p o 93
      (.args stEntry [.local s100 2 Ty.u32]) =
      .evArgs (.ok [cVal64] stEntry) :=
    runTask_args_cons p o 92 stEntry (.local s100 2 Ty.u32) []
      cVal64 stEntry [] stEntry hc92 hArgsNil
  have hArgsQuoteClose : runTask p o 94
      (.args stEntry
        [.local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [qVal, cVal64] stEntry) :=
    runTask_args_cons p o 93 stEntry (.local s100 1 Ty.u32)
      [.local s100 2 Ty.u32] qVal stEntry [cVal64] stEntry
      hq93 hArgsClose
  have hArgsAll : runTask p o 95
      (.args stEntry
        [sinkKeyCatchRecvExpr,
         .local s100 1 Ty.u32, .local s100 2 Ty.u32]) =
      .evArgs (.ok [sinkVal, qVal, cVal64] stEntry) :=
    runTask_args_cons p o 94 stEntry sinkKeyCatchRecvExpr
      [.local s100 1 Ty.u32, .local s100 2 Ty.u32]
      sinkVal stEntry [qVal, cVal64] stEntry
      hfield94 hArgsQuoteClose
  have hkeyCall96 : runTask p o 96
      (.expr stEntry sinkKeyCatchCall) =
      .ev (.ok (.err jsFailVoidTy code)
        { stEntry with heap := hKey }) := by
    have h := js_expr_callExtern_result p o 95 stEntry stEntry
      s100 1000 jsFailVoidTy
      [sinkKeyCatchRecvExpr,
       .local s100 1 Ty.u32, .local s100 2 Ty.u32]
      [sinkVal, qVal, cVal64]
      (.ok (.err jsFailVoidTy code, hKey))
      hArgsAll
      (by
        have hk : o.call 1000
            [sinkVal, .scalar (.int false 32 quote),
              .scalar (.int false 32 close)] h0 =
            some (.ok (.err jsFailVoidTy code, hKey)) := hkey
        simpa [stEntry, st0, qVal, cVal64] using hk)
    simpa [sinkKeyCatchCall] using h
  let tmpVal : Val := .err jsFailVoidTy code
  let stTmp : State :=
    { stEntry with heap := hKey, env := ⟨3, tmpVal, .const⟩ :: stEntry.env }
  have hlookTmp : Env.lookup stTmp.env 3 = some ⟨3, tmpVal, .const⟩ := by
    simp [stTmp, Env.lookup]
  have hScrut95 : runTask p o 95
      (.expr stTmp (.local s100 3 jsFailVoidTy)) =
      .ev (.ok tmpVal stTmp) :=
    runTask_expr_local p o 94 stTmp s100 3 jsFailVoidTy
      ⟨3, tmpVal, .const⟩ hlookTmp
  have hFirst : firstArm
        [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
        tmpVal = some (sinkKeyCatchArm code).2 := by
    simpa [tmpVal] using js_firstArm_sinkArms_err code hcode
  let stErr : State :=
    { stTmp with env := ⟨4, tmpVal, .const⟩ :: stTmp.env }
  have hlookErr : Env.lookup stErr.env 4 = some ⟨4, tmpVal, .const⟩ := by
    simp [stErr, Env.lookup]
  have hlookC : Env.lookup stErr.env 0 = some ⟨0, cVal, .const⟩ := by
    simp [stErr, stTmp, stEntry, hpenv, Env.lookup]
  have hErrLit94 : runTask p o 94
      (.expr stTmp (.errLit s100 jsFailVoidTy code)) =
      .ev (.ok tmpVal stTmp) := by
    simpa [tmpVal] using js_expr_errLit p o 93 stTmp s100 jsFailVoidTy code
  have hC91 : runTask p o 91
      (.expr stErr (.local s100 0 jsCtxTy)) =
      .ev (.ok cVal stErr) :=
    runTask_expr_local p o 90 stErr s100 0 jsCtxTy
      ⟨0, cVal, .const⟩ hlookC
  have hE90 : runTask p o 90
      (.expr stErr (.local s100 4 jsFailVoidTy)) =
      .ev (.ok tmpVal stErr) :=
    runTask_expr_local p o 89 stErr s100 4 jsFailVoidTy
      ⟨4, tmpVal, .const⟩ hlookErr
  have hSinkArgsNil : runTask p o 90 (.args stErr []) =
      .evArgs (.ok [] stErr) :=
    runTask_args_nil p o 89 stErr
  have hSinkArgsE : runTask p o 91
      (.args stErr [.local s100 4 jsFailVoidTy]) =
      .evArgs (.ok [tmpVal] stErr) :=
    runTask_args_cons p o 90 stErr (.local s100 4 jsFailVoidTy) []
      tmpVal stErr [] stErr hE90 hSinkArgsNil
  have hSinkArgs : runTask p o 92
      (.args stErr
        [.local s100 0 jsCtxTy, .local s100 4 jsFailVoidTy]) =
      .evArgs (.ok [cVal, tmpVal] stErr) :=
    runTask_args_cons p o 91 stErr (.local s100 0 jsCtxTy)
      [.local s100 4 jsFailVoidTy] cVal stErr [tmpVal] stErr
      hC91 hSinkArgsE
  have hSinkFailCall93 : runTask p o 93
      (.expr stErr sinkFailCallExpr) =
      .ev (.ok (.scalar (.int true 32 result))
        { stErr with heap := hSink }) := by
    have h := js_expr_callExtern_result p o 92 stErr stErr
      s100 1001 Ty.cInt
      [.local s100 0 jsCtxTy, .local s100 4 jsFailVoidTy]
      [cVal, tmpVal]
      (.ok (.scalar (.int true 32 result), hSink))
      hSinkArgs
      (by
        have hs : o.call 1001
            [cVal, .err jsFailVoidTy code] hKey =
            some (.ok (.scalar (.int true 32 result), hSink)) := hsinkFail
        simpa [stErr, stTmp, stEntry, tmpVal] using hs)
    simpa [sinkFailCallExpr] using h
  have hRet94 : runTask p o 94
      (.stmt stErr (.ret s100 sinkFailCallExpr)) =
      .ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }) :=
    runTask_stmt_ret p o 93 stErr s100 sinkFailCallExpr
      (.scalar (.int true 32 result)) { stErr with heap := hSink }
      hSinkFailCall93
  have hArm95 : runTask p o 95 (.stmt stTmp (sinkKeyCatchArm code).2) =
      .ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }) := by
    have h := js_stmt_decl p o 94 stTmp s100 .const 4 jsFailVoidTy
      (.errLit s100 jsFailVoidTy code)
      (.ret s100 sinkFailCallExpr)
      tmpVal stTmp
      (.ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }))
      hErrLit94 hRet94
    cases hcode with
    | inl h0c => subst h0c; simpa [sinkKeyCatchArm] using h
    | inr hrest =>
        cases hrest with
        | inl h1c => subst h1c; simpa [sinkKeyCatchArm] using h
        | inr h2c => subst h2c; simpa [sinkKeyCatchArm] using h
  have hSwitchBody96 : runTask p o 96
      (.stmt stTmp sinkKeyCatchSwitch) =
      .ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }) := by
    have hsw := js_stmt_switchStmt p o 95 stTmp s100
      (.local s100 3 jsFailVoidTy)
      [sinkKeyCatchArm 0, sinkKeyCatchArm 1, sinkKeyCatchArm 2]
      (some (.skip s100)) tmpVal stTmp hScrut95
    rw [hFirst] at hsw
    simpa [sinkKeyCatchSwitch] using (hsw.trans hArm95)
  have hCatchStmt97 : runTask p o 97
      (.stmt stEntry sinkKeyCatchStmt) =
      .ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }) := by
    have h := js_stmt_decl p o 96 stEntry s100 .const 3 jsFailVoidTy
      sinkKeyCatchCall sinkKeyCatchSwitch tmpVal
      { stEntry with heap := hKey }
      (.ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }))
      hkeyCall96 (by simpa [stTmp] using hSwitchBody96)
    simpa [sinkKeyCatchStmt] using h
  have hBody98 : runTask p o 98
      (.stmt stEntry sinkKeyCatchFunc.body) =
      .ex (.returned (.scalar (.int true 32 result))
        { stErr with heap := hSink }) := by
    have h := js_stmt_seq_returned p o 97 stEntry s100
      sinkKeyCatchStmt (.ret s100 (.intLit s100 Ty.cInt 4))
      (.scalar (.int true 32 result))
      { stErr with heap := hSink } hCatchStmt97
    simpa [sinkKeyCatchFunc] using h
  have hdefersErr : ({ stErr with heap := hSink } : State).defers = [] := rfl
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block sinkKeyCatchFunc.span sinkKeyCatchFunc.body)) =
      .ex (.returned (.scalar (.int true 32 result))
        { { stErr with heap := hSink } with defers := stEntry.defers }) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } sinkKeyCatchFunc.body) =
        .ex (.returned (.scalar (.int true 32 result))
          { stErr with heap := hSink }) := by
      have hst : ({ stEntry with defers := [] } : State) = stEntry := by
        simp [stEntry, st0]
      rw [hst]
      exact hBody98
    exact runTask_stmt_block_returned p o 97 stEntry
      sinkKeyCatchFunc.span sinkKeyCatchFunc.body
      (.scalar (.int true 32 result))
      { stErr with heap := hSink } hb hdefersErr
  have hfunc : p.func? 0 = some sinkKeyCatchFunc := by
    simp [p, sinkKeyCatchProgram, Program.func?, sinkKeyCatchFunc]
  have hlen : ([cVal, qVal, cVal64] : List Val).length =
      sinkKeyCatchFunc.params.length := by
    simp [sinkKeyCatchFunc]
  have hty : (.scalar (.int true 32 result) : Val).hasTy
      sinkKeyCatchFunc.ret = true := by
    simp [sinkKeyCatchFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun : runTask p o 100
      (.call 0 [cVal, qVal, cVal64] st0) =
      .run (.ok (.scalar (.int true 32 result))
        { { { stErr with heap := hSink } with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers }) := by
    exact runTask_call_returned p o 99 0 [cVal, qVal, cVal64] st0
      sinkKeyCatchFunc (.scalar (.int true 32 result))
      { { stErr with heap := hSink } with defers := stEntry.defers }
      hfunc hlen (by simpa [stEntry, penv] using hBlock99) hty
  have hcall : call p o 100 0 [cVal, qVal, cVal64] st0 =
      .ok (.scalar (.int true 32 result))
        { initialState with heap := hSink } := by
    unfold call
    rw [hcallRun]
    simp [TaskRes.asRun, stErr, stTmp, stEntry, st0, initialState]
  simpa [p, qVal, cVal64, st0] using hcall

private theorem js_call_normal_errorUnion_unit
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs .unit)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.normal st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.ok f.ret (.scalar .unit))
        { st' with env := st.env, defers := st.defers }) := by
  have hbeq : (Ty.errorUnion errs .unit == .unit) = false := by
    change tyEqD (.errorUnion errs .unit) .unit = false
    rfl
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hbeq, TaskRes.asExit]

private theorem js_call_errored_errorUnion
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (code : Nat) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hcontains : errs.contains code = true)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.errored code st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.err f.ret code)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hcontains, TaskRes.asExit]

private theorem js_stmt_block_normal_defers
    (p : Program) (o : ExternOracle) (F : Nat) (st : State) (s : Span)
    (body : Stmt) (st' : State) (st'' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdefers : runTask p o (F + 1)
        (.defers { st' with defers := [] } false st'.defers.reverse) =
          .defs (.ok st'')) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.normal { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers]

private theorem js_stmt_block_errored_defers
    (p : Program) (o : ExternOracle) (F : Nat) (st : State) (s : Span)
    (body : Stmt) (code : Nat) (st' : State) (st'' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.errored code st'))
    (hdefers : runTask p o (F + 1)
        (.defers { st' with defers := [] } true st'.defers.reverse) =
          .defs (.ok st'')) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.errored code { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers]

private theorem js_defers_err_skipped
    (p : Program) (o : ExternOracle) (K : Nat) (st : State)
    (body : Stmt) (rest : List Defer) (r : TaskRes)
    (hrest : runTask p o K (.defers st false rest) = r) :
    runTask p o (K + 1) (.defers st false (⟨true, body⟩ :: rest)) = r := by
  rw [runTask.eq_def]
  simp [hrest]

private theorem js_defers_err_runs
    (p : Program) (o : ExternOracle) (K : Nat) (st : State)
    (body : Stmt) (stBody stInner stFinal : State)
    (hbody : runTask p o K
        (.stmt { st with defers := [] } body) = .ex (.normal stBody))
    (hinner : runTask p o K
        (.defers { stBody with defers := [] } true stBody.defers) =
          .defs (.ok stInner))
    (hrest : runTask p o K (.defers stInner true []) = .defs (.ok stFinal)) :
    runTask p o (K + 1) (.defers st true (⟨true, body⟩ :: [])) =
      .defs (.ok stFinal) := by
  rw [runTask.eq_def]
  simp [hbody, hinner, hrest, TaskRes.asExit, TaskRes.asDefs]

private theorem js_stmt_storeField_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (bty : Ty)
    (field : String) (rhs : Expr) (d : PtrDesc) (elemTy : Ty) (vv : Val)
    (st1 st2 : State) (b : Binding) (h' : Heap)
    (hbase : runTask p o fuel (.expr st (.local s x bty)) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hrhs : runTask p o fuel (.expr st1 rhs) = .ev (.ok vv st2))
    (hlook : Env.lookup st2.env x = some b)
    (hstore : storePtrField? p d elemTy field vv st2.heap = .ok h') :
    runTask p o (fuel + 1)
        (.stmt st (.storeField s (.local s x bty) field rhs)) =
      .ex (.normal { st2 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hrhs, hlook, hstore]

private theorem js_writeVal_u64 (h : Heap) (id base val : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (Ptr.storeLoop h id base val 8 0) := by
  have hmax : val ≤ 2 ^ 64 - 1 := by omega
  have hbytes : Ty.u64.byteSize? = some 8 := rfl
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hmax]
  simp only [hcore, if_true]
  have hwrite :
      Ptr.write?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h id base val 8 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]

private theorem js_storePtrField_stack_len (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false)
    (hbound : d.offset + 528 + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? errdeferProgram d errdeferFusedTy "stack_len"
        (.scalar (.int false 64 val)) h =
      .ok (Ptr.storeLoop h d.alloc (d.offset + 528) val 8 0) := by
  have hw := js_writeVal_u64 h d.alloc (d.offset + 528) val a hlook hval
    (by omega)
  simp [storePtrField?, errdeferProgram, errdeferFunc, errdeferLayout,
    errdeferFusedTy, LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, hconst]
  rw [hw]

def errdeferSuccessOracle : ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1000 then
      if args = [] then
        some (.ok (.ok errdeferFailTy (.scalar .unit), h))
      else none
    else none⟩

def errdeferErrorOracle (code : Nat) : ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1000 then
      if args = [] then
        some (.ok (.err errdeferFailTy code, h))
      else none
    else none⟩

theorem errdefer_success_denotation
    (o : ExternOracle) (desc : PtrDesc) (count : Nat) (h0 hOut : Heap)
    (hconst : desc.isConst = false)
    (hcallO : o.call 1000 [] h0 =
      some (.ok (.ok errdeferFailTy (.scalar .unit), hOut))) :
    call errdeferProgram o 100 0
      [.singlePtr desc errdeferFusedTy,
       .scalar (.int false 64 count)]
      { initialState with heap := h0 } =
    .ok (.ok errdeferFailTy (.scalar .unit))
      { initialState with heap := hOut } := by
  let p := errdeferProgram
  let cnt : Val := .scalar (.int false 64 count)
  let ptrVal : Val := .singlePtr desc errdeferFusedTy
  let st0 : State := { initialState with heap := h0 }
  let penv := Env.ofParams errdeferFunc.params [ptrVal, cnt]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, ptrVal, .const⟩, ⟨1, cnt, .const⟩] := by
    simp [penv, errdeferFunc, Env.ofParams, ptrVal, cnt]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, ptrVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 = some ⟨1, cnt, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  let d : Defer := ⟨true, errdeferDeferBody⟩
  let stDef : State :=
    { stEntry with defers := stEntry.defers ++ [d] }
  have hStDefDef : stDef.defers = [d] := by simp [stDef, stEntry]
  have hDefer97 : runTask p o 97
      (.stmt stEntry errdeferDeferStmt) = .ex (.normal stDef) := by
    rw [show (97 : Nat) = 96 + 1 from rfl, runTask.eq_def]
    simp [errdeferDeferStmt, stDef, d]
  have hArgs94 : runTask p o 94 (.args stDef []) =
      .evArgs (.ok [] stDef) :=
    runTask_args_nil p o 93 stDef
  have hBomb95 : runTask p o 95
      (.expr stDef errdeferBombCall) =
      .ev (.ok (.ok errdeferFailTy (.scalar .unit))
        { stDef with heap := hOut }) := by
    have h := js_expr_callExtern_result p o 94 stDef stDef s100 1000
      errdeferFailTy [] [] (.ok (.ok errdeferFailTy (.scalar .unit), hOut))
      hArgs94
      (by simpa [stDef, stEntry, st0] using hcallO)
    simpa [errdeferBombCall] using h
  have hTry96 : runTask p o 96
      (.expr stDef (.tryE s100 .unit [0, 1, 2] errdeferBombCall)) =
      .ev (.ok (.scalar .unit) { stDef with heap := hOut }) :=
    js_expr_tryE_ok p o 95 stDef { stDef with heap := hOut }
      s100 .unit [0, 1, 2] errdeferBombCall errdeferFailTy (.scalar .unit) hBomb95
  have hTryStmt97 : runTask p o 97
      (.stmt stDef (.exprStmt s100
        (.tryE s100 .unit [0, 1, 2] errdeferBombCall))) =
      .ex (.normal { stDef with heap := hOut }) :=
    js_stmt_exprStmt_ok p o 96 stDef { stDef with heap := hOut } s100
      (.tryE s100 .unit [0, 1, 2] errdeferBombCall) (.scalar .unit) hTry96
  let stAfter : State := { stDef with heap := hOut }
  have hBody98 : runTask p o 98
      (.stmt stEntry errdeferFunc.body) = .ex (.normal stAfter) := by
    have h := js_stmt_seq p o 97 stEntry s100
      errdeferDeferStmt
      (.exprStmt s100 (.tryE s100 .unit [0, 1, 2] errdeferBombCall))
      stDef (.ex (.normal stAfter)) hDefer97 hTryStmt97
    simpa [errdeferFunc, errdeferTryStmt, stAfter] using h
  have hAfterDefers : stAfter.defers = [d] := by
    rfl
  let stD0 : State := { stAfter with defers := [] }
  have hNil97 : runTask p o 97 (.defers stD0 false []) =
      .defs (.ok stD0) :=
    runTask_defers_nil_succ p o 96 stD0 false
  have hDefs98 : runTask p o 98
      (.defers stD0 false stAfter.defers.reverse) =
      .defs (.ok stD0) := by
    rw [hAfterDefers]
    exact js_defers_err_skipped p o 97 stD0 errdeferDeferBody []
      (.defs (.ok stD0)) hNil97
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block errdeferFunc.span errdeferFunc.body)) =
      .ex (.normal { stD0 with defers := stEntry.defers }) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } errdeferFunc.body) =
        .ex (.normal stAfter) := by
      have hst : ({ stEntry with defers := [] } : State) = stEntry := by
        simp [stEntry, st0]
      rw [hst]
      exact hBody98
    exact js_stmt_block_normal_defers p o 97 stEntry
      errdeferFunc.span errdeferFunc.body stAfter stD0 hb hDefs98
  have hfunc : p.func? 0 = some errdeferFunc := by
    simp [p, errdeferProgram, Program.func?, errdeferFunc]
  have hlen : ([ptrVal, cnt] : List Val).length =
      errdeferFunc.params.length := by
    simp [ptrVal, cnt, errdeferFunc]
  have hcallRun : runTask p o 100
      (.call 0 [ptrVal, cnt] st0) =
      .run (.ok (.ok errdeferFunc.ret (.scalar .unit))
        { { stD0 with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers }) := by
    have h := js_call_normal_errorUnion_unit p o 99 0 [ptrVal, cnt] st0
      errdeferFunc [0, 1, 2]
      { stD0 with defers := stEntry.defers }
      hfunc hlen rfl
      (by simpa [stEntry, penv] using hBlock99)
    simpa [errdeferFunc] using h
  have hcall : call p o 100 0 [ptrVal, cnt] st0 =
      .ok (.ok errdeferFailTy (.scalar .unit))
        { initialState with heap := hOut } := by
    unfold call
    rw [hcallRun]
    simp [TaskRes.asRun, stD0, stAfter, stDef, stEntry, st0, initialState,
      errdeferFunc]
  simpa [p, ptrVal, cnt, st0] using hcall

theorem errdefer_error_denotation
    (o : ExternOracle) (desc : PtrDesc) (count : Nat) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (h0 hOut : Heap) (a : Alloc)
    (hconst : desc.isConst = false)
    (hlook : hOut.lookup desc.alloc = some a)
    (hbound : desc.offset + 528 + 8 ≤ a.extent)
    (hcount : count < 2 ^ 64)
    (hcallO : o.call 1000 [] h0 =
      some (.ok (.err errdeferFailTy code, hOut))) :
    call errdeferProgram o 100 0
      [.singlePtr desc errdeferFusedTy,
       .scalar (.int false 64 count)]
      { initialState with heap := h0 } =
    .ok (.err errdeferFailTy code)
      { initialState with heap := Ptr.storeLoop hOut desc.alloc (desc.offset + 528) count 8 0 } := by
  let p := errdeferProgram
  let cnt : Val := .scalar (.int false 64 count)
  let ptrVal : Val := .singlePtr desc errdeferFusedTy
  let st0 : State := { initialState with heap := h0 }
  let penv := Env.ofParams errdeferFunc.params [ptrVal, cnt]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, ptrVal, .const⟩, ⟨1, cnt, .const⟩] := by
    simp [penv, errdeferFunc, Env.ofParams, ptrVal, cnt]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, ptrVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 = some ⟨1, cnt, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  let d : Defer := ⟨true, errdeferDeferBody⟩
  let stDef : State :=
    { stEntry with defers := stEntry.defers ++ [d] }
  have hStDefDef : stDef.defers = [d] := by simp [stDef, stEntry]
  have hDefer97 : runTask p o 97
      (.stmt stEntry errdeferDeferStmt) = .ex (.normal stDef) := by
    rw [show (97 : Nat) = 96 + 1 from rfl, runTask.eq_def]
    simp [errdeferDeferStmt, stDef, d]
  have hArgs94 : runTask p o 94 (.args stDef []) =
      .evArgs (.ok [] stDef) :=
    runTask_args_nil p o 93 stDef
  have hBomb95 : runTask p o 95
      (.expr stDef errdeferBombCall) =
      .ev (.ok (.err errdeferFailTy code)
        { stDef with heap := hOut }) := by
    have h := js_expr_callExtern_result p o 94 stDef stDef s100 1000
      errdeferFailTy [] [] (.ok (.err errdeferFailTy code, hOut))
      hArgs94
      (by simpa [stDef, stEntry, st0] using hcallO)
    simpa [errdeferBombCall] using h
  have hTry96 : runTask p o 96
      (.expr stDef (.tryE s100 .unit [0, 1, 2] errdeferBombCall)) =
      .ev (.err code { stDef with heap := hOut }) :=
    js_expr_tryE_err p o 95 stDef { stDef with heap := hOut }
      s100 .unit [0, 1, 2] errdeferBombCall errdeferFailTy code hBomb95
  have hTryStmt97 : runTask p o 97
      (.stmt stDef (.exprStmt s100
        (.tryE s100 .unit [0, 1, 2] errdeferBombCall))) =
      .ex (.errored code { stDef with heap := hOut }) :=
    js_stmt_exprStmt_err p o 96 stDef { stDef with heap := hOut } s100
      (.tryE s100 .unit [0, 1, 2] errdeferBombCall) code hTry96
  let stBefore : State := { stDef with heap := hOut }
  have hBody98 : runTask p o 98
      (.stmt stEntry errdeferFunc.body) =
      .ex (.errored code stBefore) := by
    have h := js_stmt_seq p o 97 stEntry s100
      errdeferDeferStmt
      (.exprStmt s100 (.tryE s100 .unit [0, 1, 2] errdeferBombCall))
      stDef (.ex (.errored code stBefore)) hDefer97 hTryStmt97
    simpa [errdeferFunc, errdeferTryStmt, stBefore] using h
  have hBeforeDefers : stBefore.defers = [d] := by
    rfl
  let stD0 : State := { stBefore with defers := [] }
  have hOutLook : stD0.heap.lookup desc.alloc = some a := by
    simpa [stD0, stBefore, stDef, stEntry, st0] using hlook
  have hBase95 : runTask p o 95
      (.expr stD0 (.local s100 0 (.ptr false errdeferFusedTy))) =
      .ev (.ok ptrVal stD0) :=
    runTask_expr_local p o 94 stD0 s100 0 (.ptr false errdeferFusedTy)
      ⟨0, ptrVal, .const⟩ (by simp [stD0, stBefore, stDef, stEntry, hpenv, Env.lookup])
  have hRhs95 : runTask p o 95
      (.expr stD0 (.local s100 1 Ty.u64)) =
      .ev (.ok cnt stD0) :=
    runTask_expr_local p o 94 stD0 s100 1 Ty.u64
      ⟨1, cnt, .const⟩ (by simp [stD0, stBefore, stDef, stEntry, hpenv, Env.lookup])
  have hStoreVal :
      storePtrField? errdeferProgram desc errdeferFusedTy "stack_len" cnt
        stD0.heap =
      .ok (Ptr.storeLoop stD0.heap desc.alloc (desc.offset + 528) count 8 0) := by
    have h := js_storePtrField_stack_len stD0.heap desc a hOutLook hconst hbound
      count hcount
    simpa [cnt] using h
  let stStore : State :=
    { stD0 with heap := Ptr.storeLoop stD0.heap desc.alloc (desc.offset + 528) count 8 0 }
  have hStore96 : runTask p o 96
      (.stmt stD0 errdeferStoreStmt) = .ex (.normal stStore) := by
    have h := js_stmt_storeField_ptr p o 95 stD0 s100 0
      (.ptr false errdeferFusedTy) "stack_len" (.local s100 1 Ty.u64)
      desc errdeferFusedTy cnt stD0 stD0
      ⟨0, ptrVal, .const⟩ (Ptr.storeLoop stD0.heap desc.alloc (desc.offset + 528) count 8 0)
      hBase95 hRhs95
      (by simp [stD0, stBefore, stDef, stEntry, hpenv, Env.lookup])
      hStoreVal
    simpa [errdeferStoreStmt, stStore] using h
  have hSkip96 : runTask p o 96 (.stmt stStore (.skip s100)) =
      .ex (.normal stStore) :=
    js_stmt_skip p o 95 stStore s100
  have hDeferBody97 : runTask p o 97
      (.stmt stD0 errdeferDeferBody) = .ex (.normal stStore) := by
    have h := js_stmt_seq p o 96 stD0 s100 errdeferStoreStmt (.skip s100)
      stStore (.ex (.normal stStore)) hStore96 hSkip96
    simpa [errdeferDeferBody] using h
  have hNil97 : runTask p o 97
      (.defers { stStore with defers := [] } true stStore.defers) =
      .defs (.ok stStore) := by
    simpa using runTask_defers_nil_succ p o 96 stStore true
  have hDefs98 : runTask p o 98
      (.defers stD0 true stBefore.defers.reverse) =
      .defs (.ok stStore) := by
    rw [hBeforeDefers]
    exact js_defers_err_runs p o 97 stD0 errdeferDeferBody
      stStore stStore stStore hDeferBody97 hNil97
      (by simpa using runTask_defers_nil_succ p o 96 stStore true)
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (Stmt.block errdeferFunc.span errdeferFunc.body)) =
      .ex (.errored code { stStore with defers := stEntry.defers }) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } errdeferFunc.body) =
        .ex (.errored code stBefore) := by
      have hst : ({ stEntry with defers := [] } : State) = stEntry := by
        simp [stEntry, st0]
      rw [hst]
      exact hBody98
    exact js_stmt_block_errored_defers p o 97 stEntry
      errdeferFunc.span errdeferFunc.body code stBefore stStore hb hDefs98
  have hfunc : p.func? 0 = some errdeferFunc := by
    simp [p, errdeferProgram, Program.func?, errdeferFunc]
  have hlen : ([ptrVal, cnt] : List Val).length =
      errdeferFunc.params.length := by
    simp [ptrVal, cnt, errdeferFunc]
  have hcontains : ([0, 1, 2] : List Nat).contains code = true := by
    rcases hcode with rfl | rfl | rfl <;> decide
  have hcallRun : runTask p o 100
      (.call 0 [ptrVal, cnt] st0) =
      .run (.ok (.err errdeferFunc.ret code)
        { { stStore with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers }) := by
    exact js_call_errored_errorUnion p o 99 0 [ptrVal, cnt] st0
      errdeferFunc [0, 1, 2] .unit code
      { stStore with defers := stEntry.defers }
      hfunc hlen rfl hcontains
      (by simpa [stEntry, penv] using hBlock99)
  have hcall : call p o 100 0 [ptrVal, cnt] st0 =
      .ok (.err errdeferFailTy code)
        { initialState with heap := Ptr.storeLoop stD0.heap desc.alloc (desc.offset + 528) count 8 0 } := by
    unfold call
    rw [hcallRun]
    simp [TaskRes.asRun, stStore, stD0, stBefore, stDef, stEntry, st0,
      initialState, errdeferFunc]
  simpa [p, ptrVal, cnt, st0, stD0, stBefore, stDef, stEntry] using hcall

/-! ## Concrete witnesses -/

def jsPyDesc : PtrDesc :=
  { alloc := 7, offset := 0, elem := .u8, isConst := false, many := false }

theorem witness_builtCatchNull_success :
    call builtCatchNullProgram ExternOracle.never 100 0
      [.ok jsBuiltTy (.singlePtr jsPyDesc jsPyObjectTy)] initialState =
      .ok (.opt jsObjPtrTy (some (.singlePtr jsPyDesc jsPyObjectTy)))
        initialState :=
  builtCatchNull_success_denotation jsPyDesc rfl

theorem witness_builtCatchNull_error :
    call builtCatchNullProgram ExternOracle.never 100 0
      [.err jsBuiltTy 1] initialState =
      .ok (.opt jsObjPtrTy none) initialState :=
  builtCatchNull_error_denotation 1

def jsSinkVal : Val :=
  .singlePtr jsPyDesc jsSinkTy

def sinkKeySuccessOracle (hOut : Heap) : ExternOracle :=
  ⟨fun fid _args _h =>
    if fid = 1000 then
      some (.ok (.ok jsFailVoidTy (.scalar .unit), hOut))
    else none⟩

def sinkKeyErrorOracle (code result : Nat) (hKey hSink : Heap) : ExternOracle :=
  ⟨fun fid _args _h =>
    if fid = 1000 then
      some (.ok (.err jsFailVoidTy code, hKey))
    else if fid = 1001 then
      some (.ok (.scalar (.int true 32 result), hSink))
    else none⟩

theorem witness_sinkKeyCatch_success :
    call sinkKeyCatchProgram (sinkKeySuccessOracle Heap.empty) 100 0
      [.strct jsCtxTy [("sink", jsSinkVal)],
       .scalar (.int false 32 3), .scalar (.int false 32 5)]
      { initialState with heap := Heap.empty } =
    .ok (.scalar (.int true 32 4))
      { initialState with heap := Heap.empty } := by
  apply sinkKeyCatch_success_denotation (o := sinkKeySuccessOracle Heap.empty)
    (cVal := .strct jsCtxTy [("sink", jsSinkVal)]) (sinkVal := jsSinkVal)
    (quote := 3) (close := 5) (h0 := Heap.empty) (hKey := Heap.empty)
  · rfl
  · simp [sinkKeySuccessOracle, jsSinkVal]

/-- The catch-return path composing the pinned method call with the already
source-closed `sinkFail` (`SinkEntryClosures.sinkFail_program_denotation`,
whose `walk_failed` return value is `4`); the oracle boundary supplies the
closed callee's post-state. -/
theorem witness_sinkKeyCatch_error :
    call sinkKeyCatchProgram
        (sinkKeyErrorOracle 1 4
          (Heap.empty.setAlloc 8 (Alloc.empty 8))
          (Heap.empty.setAlloc 9 (Alloc.empty 8)))
        100 0
      [.strct jsCtxTy [("sink", jsSinkVal)],
       .scalar (.int false 32 3), .scalar (.int false 32 5)]
      { initialState with heap := Heap.empty } =
    .ok (.scalar (.int true 32 4))
      { initialState with heap := Heap.empty.setAlloc 9 (Alloc.empty 8) } := by
  apply sinkKeyCatch_error_denotation
    (o := sinkKeyErrorOracle 1 4
      (Heap.empty.setAlloc 8 (Alloc.empty 8))
      (Heap.empty.setAlloc 9 (Alloc.empty 8)))
    (cVal := .strct jsCtxTy [("sink", jsSinkVal)]) (sinkVal := jsSinkVal)
    (quote := 3) (close := 5) (result := 4) (code := 1)
    (h0 := Heap.empty)
    (hKey := Heap.empty.setAlloc 8 (Alloc.empty 8))
    (hSink := Heap.empty.setAlloc 9 (Alloc.empty 8))
  · decide
  · rfl
  · simp [sinkKeyErrorOracle, jsSinkVal]
  · simp [sinkKeyErrorOracle, jsSinkVal]

def errdeferWitnessDesc : PtrDesc :=
  { alloc := 7, offset := 0, elem := .u8, isConst := false, many := false }

def errdeferWitnessHeap0 : Heap :=
  Heap.empty.setAlloc 7 (Alloc.empty 536)

private theorem errdeferWitnessHeap0_lookup :
    errdeferWitnessHeap0.lookup 7 = some (Alloc.empty 536) := by
  simp [errdeferWitnessHeap0, Heap.setAlloc, Heap.lookup, Heap.empty]

theorem witness_errdefer_success :
    call errdeferProgram (errdeferSuccessOracle) 100 0
      [.singlePtr errdeferWitnessDesc errdeferFusedTy,
       .scalar (.int false 64 42)]
      { initialState with heap := errdeferWitnessHeap0 } =
    .ok (.ok errdeferFailTy (.scalar .unit))
      { initialState with heap := errdeferWitnessHeap0 } := by
  apply errdefer_success_denotation (o := errdeferSuccessOracle)
    (desc := errdeferWitnessDesc) (count := 42)
    (h0 := errdeferWitnessHeap0) (hOut := errdeferWitnessHeap0)
  · rfl
  · simp [errdeferSuccessOracle]

theorem witness_errdefer_error_stores :
    call errdeferProgram (errdeferErrorOracle 1) 100 0
      [.singlePtr errdeferWitnessDesc errdeferFusedTy,
       .scalar (.int false 64 42)]
      { initialState with heap := errdeferWitnessHeap0 } =
    .ok (.err errdeferFailTy 1)
      { initialState with heap := Ptr.storeLoop errdeferWitnessHeap0 7 528 42 8 0 } := by
  apply errdefer_error_denotation (o := errdeferErrorOracle 1)
    (desc := errdeferWitnessDesc) (count := 42) (code := 1)
    (h0 := errdeferWitnessHeap0) (hOut := errdeferWitnessHeap0)
    (a := Alloc.empty 536)
  · decide
  · rfl
  · exact errdeferWitnessHeap0_lookup
  · simpa [errdeferWitnessDesc, Alloc.empty] using
      (show (0 : Nat) + 528 + 8 ≤ 536 from by decide)
  · decide
  · simp [errdeferErrorOracle]

theorem witness_errdefer_error_byte :
    (Ptr.storeLoop errdeferWitnessHeap0 7 528 42 8 0).byte? 7 528 =
      some (UInt8.ofNat 42) := by
  have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    errdeferWitnessHeap0 7 (Alloc.empty 536) errdeferWitnessHeap0_lookup
    528 42 8 0 (by decide)
  rw [hloop]
  simp [Heap.byte?, Heap.setAlloc, Heap.lookup, Heap.empty, Alloc.empty,
    Alloc.inBounds]

theorem witness_errdefer_success_byte :
    errdeferWitnessHeap0.byte? 7 528 = some (UInt8.ofNat 0) := by
  simp [errdeferWitnessHeap0, Heap.byte?, Heap.setAlloc, Heap.lookup,
    Heap.empty, Alloc.empty, Alloc.inBounds]

#print axioms jsonSurfaceErrorFlowPins_count
#print axioms jsonSurfaceErrorFlowPins_digests
#print axioms errdefer_program_wf
#print axioms sinkKeyCatch_program_wf
#print axioms builtCatchNull_program_wf
#print axioms errdefer_success_denotation
#print axioms errdefer_error_denotation
#print axioms sinkKeyCatch_success_denotation
#print axioms sinkKeyCatch_error_denotation
#print axioms builtCatchNull_success_denotation
#print axioms builtCatchNull_error_denotation
#print axioms witness_errdefer_success
#print axioms witness_errdefer_error_stores
#print axioms witness_errdefer_error_byte
#print axioms witness_errdefer_success_byte
#print axioms witness_sinkKeyCatch_success
#print axioms witness_sinkKeyCatch_error
#print axioms witness_builtCatchNull_success
#print axioms witness_builtCatchNull_error

end Zjson.Theory.ZigSubset.SourceClosure
