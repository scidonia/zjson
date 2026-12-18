/-
Source closure of the fused `materializeInner` deferred cleanup
(`python/src/zigolean_fused_ext.zig:1478`).

The pinned line `defer if (heap) |p| free(p);` registers a non-error defer
whose body captures the optional-pointer payload and calls the `free` extern
with an optional-pointer coercion. The harness below wraps the exact pinned
line with a `try` call to a second extern so both the normal and `.errored`
block exits are exercised: the defer runs on both exits, calls `free` only when
the captured optional is present, and skips the call when it is `null`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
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

private def validUtf8CleanupSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pin and harness -/

def validUtf8CleanupPinnedLine : String :=
  "    defer if (heap) |p| free(p);\n"

def validUtf8CleanupSha256 : String :=
  "78b3b8ff4df3515ea73ff739b8b7a2b851a8b27b7964d5884c6c28881776ffef"

def validUtf8CleanupSourceText : String :=
  "extern fn free(p: ?*anyopaque) void;\n" ++
  "extern fn check(p: ?*anyopaque) Fail!void;\n" ++
  "fn __fragment(heap: ?*anyopaque) Fail!void {\n" ++
  validUtf8CleanupPinnedLine ++
  "    try check(heap);\n" ++
  "}\n"

def validUtf8CleanupPins : List SourcePin :=
  [⟨"defer_cleanup_line", "python/src/zigolean_fused_ext.zig", 1478, 1478,
     validUtf8CleanupPinnedLine, validUtf8CleanupSha256⟩]

private def validUtf8CleanupDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem validUtf8CleanupPins_count : validUtf8CleanupPins.length = 1 := by
  decide

theorem validUtf8CleanupPins_digests :
    validUtf8CleanupPins.all (fun p => validUtf8CleanupDigestShape p.sha256) = true := by
  decide

/-! ## Extern boundary, recorded Z0 program, and encoding guard -/

def validUtf8CleanupHeapTy : Ty := .optional (.ptr false .opaque)

def validUtf8CleanupFreeDecl : ExternDecl :=
  { id := 1000, params := [validUtf8CleanupHeapTy], ret := .unit,
    variadic := false, cCall := true }

def validUtf8CleanupCheckDecl : ExternDecl :=
  { id := 1001, params := [validUtf8CleanupHeapTy], ret := sinkFailTy,
    variadic := false, cCall := true }

def validUtf8CleanupFreeArg : Expr :=
  .cast s100 .ascribe validUtf8CleanupHeapTy
    (.local s100 1 (.ptr false .opaque))

def validUtf8CleanupDeferBody : Stmt :=
  .ifOpt s100 (.local s100 0 validUtf8CleanupHeapTy) 1
    (.exprStmt s100
      (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))
    (.skip s100)

def validUtf8CleanupDeferStmt : Stmt :=
  .deferStmt s100 validUtf8CleanupDeferBody

def validUtf8CleanupCheckCall : Expr :=
  .callExtern s100 1001 sinkFailTy
    [.local s100 0 validUtf8CleanupHeapTy]

def validUtf8CleanupCheckStmt : Stmt :=
  .exprStmt s100
    (.tryE s100 .unit [0, 1, 2] validUtf8CleanupCheckCall)

def validUtf8CleanupFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, validUtf8CleanupHeapTy⟩]
    ret := sinkFailTy
    body := .seq s100 validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt }

def validUtf8CleanupProgram : Program :=
  { funcs := [validUtf8CleanupFunc],
    externs := [validUtf8CleanupFreeDecl, validUtf8CleanupCheckDecl],
    asserts := [], entry := 0, layout := [], globals := [], tables := [] }

private def validUtf8CleanupCtx : EncCtx :=
  { types := [("Fail", sinkFailTy)],
    errorNames := failDomMembers,
    spans := validUtf8CleanupSpans }

#guard (match encodeSourceExt? validUtf8CleanupCtx validUtf8CleanupSourceText with
  | some p =>
      p.funcs == [validUtf8CleanupFunc] &&
        p.externs == [validUtf8CleanupFreeDecl, validUtf8CleanupCheckDecl] &&
        p.asserts.isEmpty &&
        p.entry == validUtf8CleanupProgram.entry &&
        p.layout == validUtf8CleanupProgram.layout &&
        p.globals == validUtf8CleanupProgram.globals &&
        p.tables == validUtf8CleanupProgram.tables
  | none => false)

/-! ## Proof helpers -/

private instance vuDecidableEqVal : DecidableEq Val := fun a b =>
  if h : Val.eq a b = true then isTrue ((Val.eq_iff a b).mp h)
  else isFalse (fun hab => h ((Val.eq_iff a b).mpr hab))

private theorem vu_runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem vu_runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem vu_runTask_stmt_defer (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.deferStmt s body)) =
      .ex (.normal { st with defers := st.defers ++ [⟨false, body⟩] }) := by
  rw [runTask.eq_def]

private theorem vu_runTask_stmt_exprStmt_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (e : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.normal st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem vu_runTask_stmt_exprStmt_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (e : Expr) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.err code st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.errored code st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem vu_runTask_stmt_exprStmt_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (e : Expr) (f : SemFault)
    (h : runTask p o fuel (.expr st e) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem vu_runTask_expr_tryE_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (e : Expr) (t : Ty) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.ok t v) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem vu_runTask_expr_tryE_err_value
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (e : Expr)
    (t : Ty) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.err t code) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem vu_runTask_expr_tryE_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (e : Expr) (f : SemFault)
    (h : runTask p o fuel (.expr st e) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem vu_runTask_expr_callExtern_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st' with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem vu_runTask_expr_callExtern_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = none) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.fault (.unmodeledExtern fid)) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem vu_runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem vu_runTask_stmt_ifOpt_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (scrut : Expr) (x : LocalId)
    (t e : Stmt) (ty : Ty) (payload : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt ty (some payload)) st'))
    (hbranch : runTask p o fuel
      (.stmt { st' with env := ⟨x, payload, .const⟩ :: st'.env } t) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbranch]

private theorem vu_runTask_stmt_ifOpt_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (scrut : Expr) (x : LocalId)
    (t e : Stmt) (ty : Ty) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt ty none) st'))
    (hbranch : runTask p o fuel (.stmt st' e) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbranch]

private theorem vu_state_defers_nil (st : State) (h : st.defers = []) :
    { st with defers := [] } = st := by
  cases st with
  | mk env heap defers nextAlloc =>
    simp_all

private theorem vu_runTask_defers_run_normal
    (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (onError : Bool) (d : Defer) (rest : List Defer)
    (st' st'' : State) (r : TaskRes)
    (hrun : (d.isErr && !onError) = false)
    (hbody : runTask p o fuel (.stmt { st with defers := [] } d.body) =
      .ex (.normal st'))
    (hinner : runTask p o fuel
        (.defers { st' with defers := [] } onError st'.defers) =
      .defs (.ok st''))
    (hrest : runTask p o fuel (.defers st'' onError rest) = r) :
    runTask p o (fuel + 1) (.defers st onError (d :: rest)) = r := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hrun, hbody, hinner, hrest]

private theorem vu_runTask_block_normal (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (st' st'' : State)
    (hbody : runTask p o F
        (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hd : runTask p o F
        (.defers { st' with defers := [] } false st'.defers.reverse) =
      .defs (.ok st'')) :
    runTask p o (F + 1) (.stmt st (.block s body)) =
      .ex (.normal { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hd]

private theorem vu_runTask_block_errored (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (code : Nat)
    (st' st'' : State)
    (hbody : runTask p o F
        (.stmt { st with defers := [] } body) = .ex (.errored code st'))
    (hd : runTask p o F
        (.defers { st' with defers := [] } true st'.defers.reverse) =
      .defs (.ok st'')) :
    runTask p o (F + 1) (.stmt st (.block s body)) =
      .ex (.errored code { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hd]

private theorem vu_runTask_block_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (f : SemFault)
    (hbody : runTask p o F
        (.stmt { st with defers := [] } body) = .ex (.faulted f)) :
    runTask p o (F + 1) (.stmt st (.block s body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]

private theorem vu_runTask_call_normal_errorUnion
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

private theorem vu_runTask_call_errored_errorUnion
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (e : Nat) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hcontains : errs.contains e = true)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.errored e st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.err f.ret e)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hcontains, TaskRes.asExit]

private theorem vu_runTask_call_arityMismatch
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (hfunc : p.func? fid = some f)
    (hlen : args.length ≠ f.params.length) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.fault .arityMismatch) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen]

private theorem vu_runTask_call_faulted
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (fault : SemFault) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.faulted fault)) :
    runTask p o (fuel + 1) (.call fid args st) = .run (.fault fault) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, TaskRes.asExit]

private theorem vu_contains_fail_code (code : Nat)
    (h : code = 0 ∨ code = 1 ∨ code = 2) :
    ([0, 1, 2] : List Nat).contains code = true := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem vu_evalCast_ascribe_singlePtr (d : PtrDesc)
    (hd : d.isConst = false) :
    evalCast .ascribe validUtf8CleanupHeapTy (.singlePtr d .opaque) =
      .ok (.opt (.ptr false .opaque) (some (.singlePtr d .opaque))) := by
  have hopt : ((.singlePtr d .opaque : Val).hasTy
      (.optional (.ptr false .opaque))) = false := by
    unfold Val.hasTy Val.ty?
    change tyEqD (.ptr d.isConst .opaque) (.optional (.ptr false .opaque)) = false
    rfl
  have hptr : ((.singlePtr d .opaque : Val).hasTy
      (.ptr false .opaque)) = true := by
    unfold Val.hasTy Val.ty?
    change tyEqD (.ptr d.isConst .opaque) (.ptr false .opaque) = true
    simp [tyEqD, hd]
  simp [evalCast, validUtf8CleanupHeapTy, hopt, hptr]

private theorem vu_check_stmt_ok (p : Program) (o : ExternOracle)
    (st : State) (argVal : Val) (hOut : Heap)
    (hlook0 : Env.lookup st.env 0 = some ⟨0, argVal, .const⟩)
    (hcheck : o.call 1001 [argVal] st.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), hOut))) :
    runTask p o 97 (.stmt st validUtf8CleanupCheckStmt) =
      .ex (.normal { st with heap := hOut }) := by
  have hLocal93 : runTask p o 93
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok argVal st) :=
    runTask_expr_local p o 92 st s100 0 validUtf8CleanupHeapTy
      ⟨0, argVal, .const⟩ hlook0
  have hNil93 : runTask p o 93 (.args st []) = .evArgs (.ok [] st) := by
    simpa using runTask_args_nil p o 92 st
  have hArgs94 : runTask p o 94
      (.args st [.local s100 0 validUtf8CleanupHeapTy]) =
      .evArgs (.ok [argVal] st) :=
    runTask_args_cons p o 93 st (.local s100 0 validUtf8CleanupHeapTy) []
      argVal st [] st hLocal93 hNil93
  have hCall95 : runTask p o 95
      (.expr st (.callExtern s100 1001 sinkFailTy
        [.local s100 0 validUtf8CleanupHeapTy])) =
      .ev (.ok (.ok sinkFailTy (.scalar .unit)) { st with heap := hOut }) :=
    vu_runTask_expr_callExtern_ok p o 94 st st s100 1001 sinkFailTy
      [.local s100 0 validUtf8CleanupHeapTy] [argVal]
      (.ok sinkFailTy (.scalar .unit)) hOut hArgs94 hcheck
  have hTry96 : runTask p o 96
      (.expr st (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy]))) =
      .ev (.ok (.scalar .unit) { st with heap := hOut }) :=
    vu_runTask_expr_tryE_ok p o 95 st { st with heap := hOut } s100 .unit
      [0, 1, 2] (.callExtern s100 1001 sinkFailTy
        [.local s100 0 validUtf8CleanupHeapTy])
      sinkFailTy (.scalar .unit) hCall95
  have hStmt97 : runTask p o 97
      (.stmt st (.exprStmt s100 (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy])))) =
      .ex (.normal { st with heap := hOut }) :=
    vu_runTask_stmt_exprStmt_ok p o 96 st { st with heap := hOut } s100
      (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy]))
      (.scalar .unit) hTry96
  simpa [validUtf8CleanupCheckStmt, validUtf8CleanupCheckCall] using hStmt97

private theorem vu_check_stmt_err (p : Program) (o : ExternOracle)
    (st : State) (argVal : Val) (hOut : Heap) (code : Nat)
    (hlook0 : Env.lookup st.env 0 = some ⟨0, argVal, .const⟩)
    (hcheck : o.call 1001 [argVal] st.heap =
      some (.ok (.err sinkFailTy code, hOut))) :
    runTask p o 97 (.stmt st validUtf8CleanupCheckStmt) =
      .ex (.errored code { st with heap := hOut }) := by
  have hLocal93 : runTask p o 93
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok argVal st) :=
    runTask_expr_local p o 92 st s100 0 validUtf8CleanupHeapTy
      ⟨0, argVal, .const⟩ hlook0
  have hNil93 : runTask p o 93 (.args st []) = .evArgs (.ok [] st) := by
    simpa using runTask_args_nil p o 92 st
  have hArgs94 : runTask p o 94
      (.args st [.local s100 0 validUtf8CleanupHeapTy]) =
      .evArgs (.ok [argVal] st) :=
    runTask_args_cons p o 93 st (.local s100 0 validUtf8CleanupHeapTy) []
      argVal st [] st hLocal93 hNil93
  have hCall95 : runTask p o 95
      (.expr st (.callExtern s100 1001 sinkFailTy
        [.local s100 0 validUtf8CleanupHeapTy])) =
      .ev (.ok (.err sinkFailTy code) { st with heap := hOut }) :=
    vu_runTask_expr_callExtern_ok p o 94 st st s100 1001 sinkFailTy
      [.local s100 0 validUtf8CleanupHeapTy] [argVal]
      (.err sinkFailTy code) hOut hArgs94 hcheck
  have hTry96 : runTask p o 96
      (.expr st (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy]))) =
      .ev (.err code { st with heap := hOut }) :=
    vu_runTask_expr_tryE_err_value p o 95 st { st with heap := hOut } s100
      .unit [0, 1, 2] (.callExtern s100 1001 sinkFailTy
        [.local s100 0 validUtf8CleanupHeapTy]) sinkFailTy code hCall95
  have hStmt97 : runTask p o 97
      (.stmt st (.exprStmt s100 (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy])))) =
      .ex (.errored code { st with heap := hOut }) :=
    vu_runTask_stmt_exprStmt_err p o 96 st { st with heap := hOut } s100
      (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy]))
      code hTry96
  simpa [validUtf8CleanupCheckStmt, validUtf8CleanupCheckCall] using hStmt97

private theorem vu_check_stmt_fault (p : Program) (o : ExternOracle)
    (st : State) (argVal : Val)
    (hlook0 : Env.lookup st.env 0 = some ⟨0, argVal, .const⟩)
    (hcall : o.call 1001 [argVal] st.heap = none) :
    runTask p o 97 (.stmt st validUtf8CleanupCheckStmt) =
      .ex (.faulted (.unmodeledExtern 1001)) := by
  have hLocal93 : runTask p o 93
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok argVal st) :=
    runTask_expr_local p o 92 st s100 0 validUtf8CleanupHeapTy
      ⟨0, argVal, .const⟩ hlook0
  have hNil93 : runTask p o 93 (.args st []) = .evArgs (.ok [] st) := by
    simpa using runTask_args_nil p o 92 st
  have hArgs94 : runTask p o 94
      (.args st [.local s100 0 validUtf8CleanupHeapTy]) =
      .evArgs (.ok [argVal] st) :=
    runTask_args_cons p o 93 st (.local s100 0 validUtf8CleanupHeapTy) []
      argVal st [] st hLocal93 hNil93
  have hCall95 : runTask p o 95
      (.expr st (.callExtern s100 1001 sinkFailTy
        [.local s100 0 validUtf8CleanupHeapTy])) =
      .ev (.fault (.unmodeledExtern 1001)) :=
    vu_runTask_expr_callExtern_fault p o 94 st st s100 1001 sinkFailTy
      [.local s100 0 validUtf8CleanupHeapTy] [argVal] hArgs94 hcall
  have hTry96 : runTask p o 96
      (.expr st (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy]))) =
      .ev (.fault (.unmodeledExtern 1001)) :=
    vu_runTask_expr_tryE_fault p o 95 st s100 .unit [0, 1, 2]
      (.callExtern s100 1001 sinkFailTy
        [.local s100 0 validUtf8CleanupHeapTy])
      (.unmodeledExtern 1001) hCall95
  have hStmt97 : runTask p o 97
      (.stmt st (.exprStmt s100 (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy])))) =
      .ex (.faulted (.unmodeledExtern 1001)) :=
    vu_runTask_stmt_exprStmt_fault p o 96 st s100
      (.tryE s100 .unit [0, 1, 2]
        (.callExtern s100 1001 sinkFailTy
          [.local s100 0 validUtf8CleanupHeapTy]))
      (.unmodeledExtern 1001) hTry96
  simpa [validUtf8CleanupCheckStmt, validUtf8CleanupCheckCall] using hStmt97

private theorem vu_deferbody_none (p : Program) (o : ExternOracle)
    (N : Nat) (st : State)
    (hheap : Env.lookup st.env 0 =
      some ⟨0, .opt (.ptr false .opaque) none, .const⟩) :
    runTask p o (N + 2) (.stmt st validUtf8CleanupDeferBody) =
      .ex (.normal st) := by
  have hscrut : runTask p o (N + 1)
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok (.opt (.ptr false .opaque) none) st) :=
    runTask_expr_local p o N st s100 0 validUtf8CleanupHeapTy
      ⟨0, .opt (.ptr false .opaque) none, .const⟩ hheap
  have hskip : runTask p o (N + 1) (.stmt st (.skip s100)) =
      .ex (.normal st) := by
    simpa using vu_runTask_stmt_skip p o N st s100
  have h := vu_runTask_stmt_ifOpt_none p o (N + 1) st st s100
    (.local s100 0 validUtf8CleanupHeapTy) 1
    (.exprStmt s100 (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))
    (.skip s100) (.ptr false .opaque) (.ex (.normal st)) hscrut hskip
  simpa [validUtf8CleanupDeferBody] using h

private theorem vu_deferbody_some (p : Program) (o : ExternOracle)
    (N : Nat) (st : State) (d : PtrDesc) (hd : d.isConst = false)
    (hheap : Env.lookup st.env 0 =
      some ⟨0, .opt (.ptr false .opaque) (some (.singlePtr d .opaque)), .const⟩)
    (fOut : Heap → Heap)
    (hfree : ∀ args h, o.call 1000 args h =
      if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
      then some (.ok (.scalar .unit, fOut h)) else none) :
    runTask p o (N + 6) (.stmt st validUtf8CleanupDeferBody) =
      .ex (.normal { st with
        env := ⟨1, .singlePtr d .opaque, .const⟩ :: st.env,
        heap := fOut st.heap }) := by
  let payload : Val := .singlePtr d .opaque
  let castVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let stBr : State := { st with env := ⟨1, payload, .const⟩ :: st.env }
  have hscrut : runTask p o (N + 5)
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok (.opt (.ptr false .opaque) (some payload)) st) :=
    runTask_expr_local p o (N + 4) st s100 0 validUtf8CleanupHeapTy
      ⟨0, .opt (.ptr false .opaque) (some (.singlePtr d .opaque)), .const⟩
      hheap
  have hlook1 : Env.lookup stBr.env 1 =
      some ⟨1, payload, .const⟩ := by
    simp [stBr, Env.lookup]
  have hLocalN1 : runTask p o (N + 1)
      (.expr stBr (.local s100 1 (.ptr false .opaque))) =
      .ev (.ok payload stBr) :=
    runTask_expr_local p o N stBr s100 1 (.ptr false .opaque)
      ⟨1, payload, .const⟩ hlook1
  have hCastVal : evalCast .ascribe validUtf8CleanupHeapTy payload =
      .ok castVal := by
    simpa [payload, castVal] using vu_evalCast_ascribe_singlePtr d hd
  have hCastN2 : runTask p o (N + 2)
      (.expr stBr validUtf8CleanupFreeArg) =
      .ev (.ok castVal stBr) := by
    have h := vu_runTask_expr_cast p o (N + 1) stBr s100 .ascribe
      validUtf8CleanupHeapTy (.local s100 1 (.ptr false .opaque))
      payload stBr castVal hLocalN1 hCastVal
    simpa [validUtf8CleanupFreeArg] using h
  have hNilN2 : runTask p o (N + 2) (.args stBr []) =
      .evArgs (.ok [] stBr) := by
    simpa using runTask_args_nil p o (N + 1) stBr
  have hArgsN3 : runTask p o (N + 3) (.args stBr [validUtf8CleanupFreeArg]) =
      .evArgs (.ok [castVal] stBr) := by
    have h := runTask_args_cons p o (N + 2) stBr
      validUtf8CleanupFreeArg [] castVal stBr [] stBr hCastN2 hNilN2
    simpa using h
  have hcall : o.call 1000 [castVal] stBr.heap =
      some (.ok (.scalar .unit, fOut stBr.heap)) := by
    have h := hfree [castVal] stBr.heap
    have hargs : ([castVal] : List Val) =
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] := by
      simp [castVal]
    rw [hargs] at h
    simpa using h
  have hCallN4 : runTask p o (N + 4)
      (.expr stBr (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg])) =
      .ev (.ok (.scalar .unit) { stBr with heap := fOut stBr.heap }) := by
    have h := vu_runTask_expr_callExtern_ok p o (N + 3) stBr stBr s100 1000
      .unit [validUtf8CleanupFreeArg] [castVal] (.scalar .unit)
      (fOut stBr.heap) hArgsN3 hcall
    simpa using h
  have hExprStmtN5 : runTask p o (N + 5)
      (.stmt stBr (.exprStmt s100
        (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))) =
      .ex (.normal { stBr with heap := fOut stBr.heap }) :=
    vu_runTask_stmt_exprStmt_ok p o (N + 4) stBr
      { stBr with heap := fOut stBr.heap } s100
      (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg])
      (.scalar .unit) hCallN4
  have hBranch : runTask p o (N + 5)
      (.stmt { st with env := ⟨1, payload, .const⟩ :: st.env }
        (.exprStmt s100
          (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))) =
      .ex (.normal { stBr with heap := fOut stBr.heap }) := by
    simpa [stBr] using hExprStmtN5
  have hIfOpt := vu_runTask_stmt_ifOpt_some p o (N + 5) st st s100
    (.local s100 0 validUtf8CleanupHeapTy) 1
    (.exprStmt s100 (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))
    (.skip s100) (.ptr false .opaque) payload
    (.ex (.normal { stBr with heap := fOut stBr.heap })) hscrut hBranch
  have hstate : ({ stBr with heap := fOut stBr.heap } : State) =
      { st with env := ⟨1, .singlePtr d .opaque, .const⟩ :: st.env, heap := fOut st.heap } := by
    simp [stBr, payload]
  simpa [validUtf8CleanupDeferBody, hstate] using hIfOpt

/-! ## Defer and optional-capture denotation -/

theorem validUtf8Cleanup_program_wf :
    validUtf8CleanupProgram.wf = true := by
  decide

/-- Executing the encoded defer statement registers one non-error defer whose
body is the optional-capture if-opt statement. -/
theorem validUtf8Cleanup_defer_denotation (st : State) :
    exec validUtf8CleanupProgram ExternOracle.never 1 st
        validUtf8CleanupDeferStmt =
      .normal
        { st with
          defers := st.defers ++ [⟨false, validUtf8CleanupDeferBody⟩] } := by
  rw [exec]
  rw [show (1 : Nat) = 0 + 1 from rfl]
  rw [runTask.eq_def]
  rfl

private theorem vu_call_normal_generic
    (o : ExternOracle) (argVal : Val) (stDefer : State)
    (hcheck : o.call 1001 [argVal] initialState.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), initialState.heap)))
    (hDefer : runTask validUtf8CleanupProgram o 97
      (.stmt { initialState with
        env := Env.ofParams validUtf8CleanupFunc.params [argVal],
        defers := [] } validUtf8CleanupDeferBody) = .ex (.normal stDefer))
    (hDeferDefers : stDefer.defers = [])
    (hDeferNext : stDefer.nextAlloc = initialState.nextAlloc) :
    call validUtf8CleanupProgram o 100 0 [argVal] initialState =
      .ok (.ok sinkFailTy (.scalar .unit))
        { initialState with heap := stDefer.heap } := by
  let p := validUtf8CleanupProgram
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  let stDef : State :=
    { stEntry with defers := [⟨false, validUtf8CleanupDeferBody⟩] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hlook0Def : Env.lookup stDef.env 0 = some ⟨0, argVal, .const⟩ := by
    simpa [stDef] using hlook0
  have hDeferStmt97 : runTask p o 97
      (.stmt stEntry validUtf8CleanupDeferStmt) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_defer p o 96 stEntry s100
      validUtf8CleanupDeferBody
    simpa [validUtf8CleanupDeferStmt, stDef, stEntry] using h
  have hCheck97 : runTask p o 97
      (.stmt stDef validUtf8CleanupCheckStmt) =
      .ex (.normal stDef) := by
    have h := vu_check_stmt_ok p o stDef argVal initialState.heap
      hlook0Def (by simpa [p] using hcheck)
    simpa [stDef, stEntry, initialState] using h
  have hBody98 : runTask p o 98 (.stmt stEntry validUtf8CleanupFunc.body) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_seq p o 97 stEntry s100
      validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt stDef
      (.ex (.normal stDef)) hDeferStmt97 hCheck97
    simpa [validUtf8CleanupFunc] using h
  have hrev : stDef.defers.reverse =
      [⟨false, validUtf8CleanupDeferBody⟩] := by
    simp [stDef]
  have hs0 : { stDef with defers := [] } = stEntry := by
    simp [stDef, stEntry]
  have hrunCond : (((⟨false, validUtf8CleanupDeferBody⟩ : Defer).isErr &&
      !false) = false) := by decide
  have hNil97 : runTask p o 97 (.defers stDefer false []) =
      .defs (.ok stDefer) := by
    have h := runTask_defers_nil_succ p o 96 stDefer false
    simpa using h
  have hinner : runTask p o 97
      (.defers { stDefer with defers := [] } false stDefer.defers) =
      .defs (.ok stDefer) := by
    rw [hDeferDefers]
    have hsD : ({ stDefer with defers := [] } : State) = stDefer :=
      vu_state_defers_nil stDefer hDeferDefers
    rw [hsD]
    exact hNil97
  have hbodyDef : runTask p o 97
      (.stmt { stEntry with defers := [] } validUtf8CleanupDeferBody) =
      .ex (.normal stDefer) := by
    have hsE : { stEntry with defers := [] } = stEntry := by simp [stEntry]
    rw [hsE]
    simpa [stEntry, pEnv] using hDefer
  have hDefers98 : runTask p o 98
      (.defers { stDef with defers := [] } false stDef.defers.reverse) =
      .defs (.ok stDefer) := by
    rw [hrev, hs0]
    have h := vu_runTask_defers_run_normal p o 97 stEntry false
      ⟨false, validUtf8CleanupDeferBody⟩ [] stDefer stDefer
      (.defs (.ok stDefer)) hrunCond hbodyDef hinner hNil97
    simpa using h
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (.block validUtf8CleanupFunc.span validUtf8CleanupFunc.body)) =
      .ex (.normal stDefer) := by
    have h := vu_runTask_block_normal p o 98 stEntry
      validUtf8CleanupFunc.span validUtf8CleanupFunc.body stDef stDefer
      (by simpa [stEntry, pEnv] using hBody98) hDefers98
    have hsd : stEntry.defers = [] := by simp [stEntry]
    have hsD : ({ stDefer with defers := stEntry.defers } : State) = stDefer := by
      rw [hsd]
      exact vu_state_defers_nil stDefer hDeferDefers
    simpa [hsD] using h
  have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
    simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
  have hLen : ([argVal] : List Val).length =
      validUtf8CleanupFunc.params.length := by
    simp [validUtf8CleanupFunc]
  have hCallRun := vu_runTask_call_normal_errorUnion p o 99 0 [argVal]
    initialState validUtf8CleanupFunc [0, 1, 2] stDefer hFunc hLen rfl
    (by simpa [stEntry, pEnv] using hBlock99)
  have hrestore : ({ stDefer with env := initialState.env, defers := initialState.defers } : State) =
      { initialState with heap := stDefer.heap } := by
    simp [initialState, hDeferNext]
  have hCallRun' : runTask validUtf8CleanupProgram o 100
      (.call 0 [argVal] initialState) =
      .run (.ok (.ok sinkFailTy (.scalar .unit))
        { initialState with heap := stDefer.heap }) := by
    simpa [p, hrestore, validUtf8CleanupFunc] using hCallRun
  unfold call
  rw [hCallRun']
  rfl

private theorem vu_call_error_generic
    (o : ExternOracle) (argVal : Val) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) (stDefer : State)
    (hcheck : o.call 1001 [argVal] initialState.heap =
      some (.ok (.err sinkFailTy code, initialState.heap)))
    (hDefer : runTask validUtf8CleanupProgram o 97
      (.stmt { initialState with
        env := Env.ofParams validUtf8CleanupFunc.params [argVal],
        defers := [] } validUtf8CleanupDeferBody) = .ex (.normal stDefer))
    (hDeferDefers : stDefer.defers = [])
    (hDeferNext : stDefer.nextAlloc = initialState.nextAlloc) :
    call validUtf8CleanupProgram o 100 0 [argVal] initialState =
      .ok (.err sinkFailTy code)
        { initialState with heap := stDefer.heap } := by
  let p := validUtf8CleanupProgram
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  let stDef : State :=
    { stEntry with defers := [⟨false, validUtf8CleanupDeferBody⟩] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hlook0Def : Env.lookup stDef.env 0 = some ⟨0, argVal, .const⟩ := by
    simpa [stDef] using hlook0
  have hDeferStmt97 : runTask p o 97
      (.stmt stEntry validUtf8CleanupDeferStmt) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_defer p o 96 stEntry s100
      validUtf8CleanupDeferBody
    simpa [validUtf8CleanupDeferStmt, stDef, stEntry] using h
  have hCheck97 : runTask p o 97
      (.stmt stDef validUtf8CleanupCheckStmt) =
      .ex (.errored code stDef) := by
    have h := vu_check_stmt_err p o stDef argVal initialState.heap code
      hlook0Def (by simpa [p] using hcheck)
    simpa [stDef, stEntry, initialState] using h
  have hBody98 : runTask p o 98 (.stmt stEntry validUtf8CleanupFunc.body) =
      .ex (.errored code stDef) := by
    have h := vu_runTask_stmt_seq p o 97 stEntry s100
      validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt stDef
      (.ex (.errored code stDef)) hDeferStmt97 hCheck97
    simpa [validUtf8CleanupFunc] using h
  have hrev : stDef.defers.reverse =
      [⟨false, validUtf8CleanupDeferBody⟩] := by
    simp [stDef]
  have hs0 : { stDef with defers := [] } = stEntry := by
    simp [stDef, stEntry]
  have hrunCond : (((⟨false, validUtf8CleanupDeferBody⟩ : Defer).isErr &&
      !true) = false) := by decide
  have hNil97 : runTask p o 97 (.defers stDefer true []) =
      .defs (.ok stDefer) := by
    have h := runTask_defers_nil_succ p o 96 stDefer true
    simpa using h
  have hinner : runTask p o 97
      (.defers { stDefer with defers := [] } true stDefer.defers) =
      .defs (.ok stDefer) := by
    rw [hDeferDefers]
    have hsD : ({ stDefer with defers := [] } : State) = stDefer :=
      vu_state_defers_nil stDefer hDeferDefers
    rw [hsD]
    exact hNil97
  have hbodyDef : runTask p o 97
      (.stmt { stEntry with defers := [] } validUtf8CleanupDeferBody) =
      .ex (.normal stDefer) := by
    have hsE : { stEntry with defers := [] } = stEntry := by simp [stEntry]
    rw [hsE]
    simpa [stEntry, pEnv] using hDefer
  have hDefers98 : runTask p o 98
      (.defers { stDef with defers := [] } true stDef.defers.reverse) =
      .defs (.ok stDefer) := by
    rw [hrev, hs0]
    have h := vu_runTask_defers_run_normal p o 97 stEntry true
      ⟨false, validUtf8CleanupDeferBody⟩ [] stDefer stDefer
      (.defs (.ok stDefer)) hrunCond hbodyDef hinner hNil97
    simpa using h
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (.block validUtf8CleanupFunc.span validUtf8CleanupFunc.body)) =
      .ex (.errored code stDefer) := by
    have h := vu_runTask_block_errored p o 98 stEntry
      validUtf8CleanupFunc.span validUtf8CleanupFunc.body code stDef stDefer
      (by simpa [stEntry, pEnv] using hBody98) hDefers98
    have hsd : stEntry.defers = [] := by simp [stEntry]
    have hsD : ({ stDefer with defers := stEntry.defers } : State) = stDefer := by
      rw [hsd]
      exact vu_state_defers_nil stDefer hDeferDefers
    simpa [hsD] using h
  have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
    simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
  have hLen : ([argVal] : List Val).length =
      validUtf8CleanupFunc.params.length := by
    simp [validUtf8CleanupFunc]
  have hCallRun := vu_runTask_call_errored_errorUnion p o 99 0 [argVal]
    initialState validUtf8CleanupFunc [0, 1, 2] .unit code stDefer hFunc
    hLen rfl (vu_contains_fail_code code hcode)
    (by simpa [stEntry, pEnv] using hBlock99)
  have hrestore : ({ stDefer with env := initialState.env, defers := initialState.defers } : State) =
      { initialState with heap := stDefer.heap } := by
    simp [initialState, hDeferNext]
  have hCallRun' : runTask validUtf8CleanupProgram o 100
      (.call 0 [argVal] initialState) =
      .run (.ok (.err sinkFailTy code)
        { initialState with heap := stDefer.heap }) := by
    simpa [p, hrestore, validUtf8CleanupFunc] using hCallRun
  unfold call
  rw [hCallRun']
  rfl

/-- With an absent optional, both the normal and the error check exit skip the
`free` call and leave the caller heap unchanged. -/
theorem validUtf8Cleanup_normal_none_denotation
    (o : ExternOracle)
    (hfree : ∀ args h, o.call 1000 args h = none)
    (hcheck : o.call 1001 [.opt (.ptr false .opaque) none] initialState.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), initialState.heap))) :
    call validUtf8CleanupProgram o 100 0
      [.opt (.ptr false .opaque) none] initialState =
      .ok (.ok sinkFailTy (.scalar .unit)) initialState := by
  let argVal : Val := .opt (.ptr false .opaque) none
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hD : runTask validUtf8CleanupProgram o 97
      (.stmt stEntry validUtf8CleanupDeferBody) = .ex (.normal stEntry) := by
    have h := vu_deferbody_none validUtf8CleanupProgram o 95 stEntry
      (by simpa [argVal] using hlook0)
    simpa [stEntry, pEnv] using h
  have hDefers : stEntry.defers = [] := by simp [stEntry]
  have hNext : stEntry.nextAlloc = initialState.nextAlloc := by
    simp [stEntry, initialState]
  have hc := vu_call_normal_generic o argVal stEntry
    (by simpa [argVal] using hcheck)
    (by simpa [stEntry, pEnv] using hD) hDefers hNext
  simpa [argVal, stEntry, initialState] using hc

theorem validUtf8Cleanup_error_none_denotation
    (o : ExternOracle) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (hfree : ∀ args h, o.call 1000 args h = none)
    (hcheck : o.call 1001 [.opt (.ptr false .opaque) none] initialState.heap =
      some (.ok (.err sinkFailTy code, initialState.heap))) :
    call validUtf8CleanupProgram o 100 0
      [.opt (.ptr false .opaque) none] initialState =
      .ok (.err sinkFailTy code) initialState := by
  let argVal : Val := .opt (.ptr false .opaque) none
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hD : runTask validUtf8CleanupProgram o 97
      (.stmt stEntry validUtf8CleanupDeferBody) = .ex (.normal stEntry) := by
    have h := vu_deferbody_none validUtf8CleanupProgram o 95 stEntry
      (by simpa [argVal] using hlook0)
    simpa [stEntry, pEnv] using h
  have hDefers : stEntry.defers = [] := by simp [stEntry]
  have hNext : stEntry.nextAlloc = initialState.nextAlloc := by
    simp [stEntry, initialState]
  have hc := vu_call_error_generic o argVal code hcode stEntry
    (by simpa [argVal] using hcheck)
    (by simpa [stEntry, pEnv] using hD) hDefers hNext
  simpa [argVal, stEntry, initialState] using hc

theorem validUtf8Cleanup_normal_some_denotation
    (d : PtrDesc) (hd : d.isConst = false) (hF : Heap)
    (hFne : hF ≠ initialState.heap)
    (o : ExternOracle)
    (hfree : ∀ args h, o.call 1000 args h =
      if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
      then some (.ok (.scalar .unit, hF)) else none)
    (hcheck : o.call 1001
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
        initialState.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), initialState.heap))) :
    call validUtf8CleanupProgram o 100 0
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] initialState =
      .ok (.ok sinkFailTy (.scalar .unit)) { initialState with heap := hF } := by
  let argVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  let stDefer : State :=
    { stEntry with
      env := ⟨1, .singlePtr d .opaque, .const⟩ :: stEntry.env,
      heap := hF }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hD : runTask validUtf8CleanupProgram o 97
      (.stmt stEntry validUtf8CleanupDeferBody) = .ex (.normal stDefer) := by
    have h := vu_deferbody_some validUtf8CleanupProgram o 91 stEntry d hd
      (by simpa [argVal] using hlook0) (fun _ => hF) hfree
    simpa [argVal, stDefer] using h
  have hDefers : stDefer.defers = [] := by simp [stDefer, stEntry]
  have hNext : stDefer.nextAlloc = initialState.nextAlloc := by
    simp [stDefer, stEntry, initialState]
  have hc := vu_call_normal_generic o argVal stDefer
    (by simpa [argVal] using hcheck)
    (by simpa [stEntry, pEnv] using hD) hDefers hNext
  simpa [argVal, stDefer] using hc

theorem validUtf8Cleanup_error_some_denotation
    (d : PtrDesc) (hd : d.isConst = false) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (hF : Heap) (hFne : hF ≠ initialState.heap) (o : ExternOracle)
    (hfree : ∀ args h, o.call 1000 args h =
      if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
      then some (.ok (.scalar .unit, hF)) else none)
    (hcheck : o.call 1001
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
        initialState.heap =
      some (.ok (.err sinkFailTy code, initialState.heap))) :
    call validUtf8CleanupProgram o 100 0
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] initialState =
      .ok (.err sinkFailTy code) { initialState with heap := hF } := by
  let argVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  let stDefer : State :=
    { stEntry with
      env := ⟨1, .singlePtr d .opaque, .const⟩ :: stEntry.env,
      heap := hF }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hD : runTask validUtf8CleanupProgram o 97
      (.stmt stEntry validUtf8CleanupDeferBody) = .ex (.normal stDefer) := by
    have h := vu_deferbody_some validUtf8CleanupProgram o 91 stEntry d hd
      (by simpa [argVal] using hlook0) (fun _ => hF) hfree
    simpa [argVal, stDefer] using h
  have hDefers : stDefer.defers = [] := by simp [stDefer, stEntry]
  have hNext : stDefer.nextAlloc = initialState.nextAlloc := by
    simp [stDefer, stEntry, initialState]
  have hc := vu_call_error_generic o argVal code hcode stDefer
    (by simpa [argVal] using hcheck)
    (by simpa [stEntry, pEnv] using hD) hDefers hNext
  simpa [argVal, stDefer] using hc

/-- When the optional scrutinee is present, the capture binds the payload as
local 1 and runs the `free` call branch. -/
theorem validUtf8Cleanup_ifOpt_capture_semantics
    (d : PtrDesc) (hd : d.isConst = false) (o : ExternOracle) (st : State)
    (hheap : Env.lookup st.env 0 = some ⟨0, .opt (.ptr false .opaque)
        (some (.singlePtr d .opaque)), .const⟩)
    (hfree : ∀ args h, o.call 1000 args h =
      if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
      then some (.ok (.scalar .unit, h)) else none) :
    runTask validUtf8CleanupProgram o 100
      (.stmt st validUtf8CleanupDeferBody) =
      .ex (.normal { st with env := ⟨1, .singlePtr d .opaque, .const⟩ :: st.env }) := by
  have h := vu_deferbody_some validUtf8CleanupProgram o 94 st d hd hheap
    (fun h => h) hfree
  simpa using h

theorem validUtf8Cleanup_ifOpt_capture_none
    (o : ExternOracle) (st : State)
    (hheap : Env.lookup st.env 0 = some ⟨0, .opt (.ptr false .opaque) none, .const⟩)
    (hfree : ∀ args h, o.call 1000 args h = none) :
    runTask validUtf8CleanupProgram o 100
      (.stmt st validUtf8CleanupDeferBody) = .ex (.normal st) := by
  have h := vu_deferbody_none validUtf8CleanupProgram o 98 st hheap
  simpa using h

/-! ## Exits and witnesses -/

def validUtf8CleanupSuccessOracle : ExternOracle :=
  ⟨fun fid _ h =>
    if fid = 1001 then some (.ok (.ok sinkFailTy (.scalar .unit), h))
    else none⟩

def validUtf8CleanupErrorOracle (code : Nat) : ExternOracle :=
  ⟨fun fid _ h =>
    if fid = 1001 then some (.ok (.err sinkFailTy code, h))
    else none⟩

private def validUtf8CleanupSentinelOracle (d : PtrDesc) (hF : Heap) :
    ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1000 then
      (if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
       then some (.ok (.scalar .unit, hF)) else none)
    else if fid = 1001 then
      (if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
       then some (.ok (.ok sinkFailTy (.scalar .unit), h)) else none)
    else none⟩

private def validUtf8CleanupSentinelErrorOracle (d : PtrDesc) (hF : Heap)
    (code : Nat) : ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1000 then
      (if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
       then some (.ok (.scalar .unit, hF)) else none)
    else if fid = 1001 then
      (if args = [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))]
       then some (.ok (.err sinkFailTy code, h)) else none)
    else none⟩

private def validUtf8CleanupStrictArgOracle : ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1001 then
      (if args = [.opt (.ptr false .opaque) none]
       then some (.ok (.ok sinkFailTy (.scalar .unit), h)) else none)
    else none⟩

theorem validUtf8Cleanup_witness_normal_exit_none_heap :
    ∃ st : State,
      call validUtf8CleanupProgram validUtf8CleanupSuccessOracle 100 0
        [.opt (.ptr false .opaque) none] initialState =
        .ok (.ok sinkFailTy (.scalar .unit)) st ∧
      st.heap = initialState.heap := by
  have hfree : ∀ args h,
      validUtf8CleanupSuccessOracle.call 1000 args h = none := by
    intro args h
    simp [validUtf8CleanupSuccessOracle]
  have hcheck : validUtf8CleanupSuccessOracle.call 1001
      [.opt (.ptr false .opaque) none] initialState.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), initialState.heap)) := by
    simp [validUtf8CleanupSuccessOracle]
  refine ⟨initialState, ?_, rfl⟩
  exact validUtf8Cleanup_normal_none_denotation
    validUtf8CleanupSuccessOracle hfree hcheck

theorem validUtf8Cleanup_witness_error_exit (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    ∃ st : State,
      call validUtf8CleanupProgram (validUtf8CleanupErrorOracle code) 100 0
        [.opt (.ptr false .opaque) none] initialState =
        .ok (.err sinkFailTy code) st ∧
      st.heap = initialState.heap := by
  have hfree : ∀ args h,
      (validUtf8CleanupErrorOracle code).call 1000 args h = none := by
    intro args h
    simp [validUtf8CleanupErrorOracle]
  have hcheck : (validUtf8CleanupErrorOracle code).call 1001
      [.opt (.ptr false .opaque) none] initialState.heap =
      some (.ok (.err sinkFailTy code, initialState.heap)) := by
    simp [validUtf8CleanupErrorOracle]
  refine ⟨initialState, ?_, rfl⟩
  exact validUtf8Cleanup_error_none_denotation
    (validUtf8CleanupErrorOracle code) code hcode hfree hcheck

theorem validUtf8Cleanup_witness_normal_some_heap
    (d : PtrDesc) (hd : d.isConst = false) (hF : Heap)
    (hFne : hF ≠ initialState.heap) :
    ∃ st : State,
      call validUtf8CleanupProgram (validUtf8CleanupSentinelOracle d hF) 100 0
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] initialState =
        .ok (.ok sinkFailTy (.scalar .unit)) st ∧
      st.heap = hF ∧ st.heap ≠ initialState.heap := by
  refine ⟨{ initialState with heap := hF }, ?_, rfl, hFne⟩
  exact validUtf8Cleanup_normal_some_denotation d hd hF hFne
    (validUtf8CleanupSentinelOracle d hF)
    (by
      intro args h
      simp [validUtf8CleanupSentinelOracle])
    (by simp [validUtf8CleanupSentinelOracle])

theorem validUtf8Cleanup_witness_error_some_heap
    (d : PtrDesc) (hd : d.isConst = false) (hF : Heap)
    (hFne : hF ≠ initialState.heap) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    call validUtf8CleanupProgram
        (validUtf8CleanupSentinelErrorOracle d hF code) 100 0
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] initialState =
      .ok (.err sinkFailTy code) { initialState with heap := hF } ∧
    { initialState with heap := hF }.heap = hF ∧
    hF ≠ initialState.heap := by
  refine ⟨?_, rfl, hFne⟩
  exact validUtf8Cleanup_error_some_denotation d hd code hcode hF hFne
    (validUtf8CleanupSentinelErrorOracle d hF code)
    (by
      intro args h
      simp [validUtf8CleanupSentinelErrorOracle])
    (by simp [validUtf8CleanupSentinelErrorOracle])

theorem validUtf8Cleanup_witness_wrong_arg_fault (d : PtrDesc) :
    call validUtf8CleanupProgram validUtf8CleanupStrictArgOracle 100 0
      [.singlePtr d .opaque] initialState =
      .fault (.unmodeledExtern 1001) ∧
    call validUtf8CleanupProgram validUtf8CleanupStrictArgOracle 100 0
      [] initialState = .fault .arityMismatch := by
  constructor
  · let p := validUtf8CleanupProgram
    let o := validUtf8CleanupStrictArgOracle
    let argVal : Val := .singlePtr d .opaque
    let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
    let stEntry : State := { initialState with env := pEnv, defers := [] }
    let stDef : State :=
      { stEntry with defers := [⟨false, validUtf8CleanupDeferBody⟩] }
    have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
      simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
    have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
      simp [stEntry, hpEnv, Env.lookup]
    have hlook0Def : Env.lookup stDef.env 0 = some ⟨0, argVal, .const⟩ := by
      simpa [stDef] using hlook0
    have hDeferStmt97 : runTask p o 97
        (.stmt stEntry validUtf8CleanupDeferStmt) =
        .ex (.normal stDef) := by
      have h := vu_runTask_stmt_defer p o 96 stEntry s100
        validUtf8CleanupDeferBody
      simpa [validUtf8CleanupDeferStmt, stDef, stEntry] using h
    have hne : ([argVal] : List Val) ≠
        [.opt (.ptr false .opaque) none] := by
      intro h
      simp [argVal] at h
    have hcallNone : o.call 1001 [argVal] stDef.heap = none := by
      simp only [o, validUtf8CleanupStrictArgOracle]
      simp [hne]
    have hCheck97 : runTask p o 97
        (.stmt stDef validUtf8CleanupCheckStmt) =
        .ex (.faulted (.unmodeledExtern 1001)) :=
      vu_check_stmt_fault p o stDef argVal hlook0Def hcallNone
    have hBody98 : runTask p o 98
        (.stmt stEntry validUtf8CleanupFunc.body) =
        .ex (.faulted (.unmodeledExtern 1001)) := by
      have h := vu_runTask_stmt_seq p o 97 stEntry s100
        validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt stDef
        (.ex (.faulted (.unmodeledExtern 1001))) hDeferStmt97 hCheck97
      simpa [validUtf8CleanupFunc] using h
    have hBlock99 : runTask p o 99
        (.stmt stEntry
          (.block validUtf8CleanupFunc.span validUtf8CleanupFunc.body)) =
        .ex (.faulted (.unmodeledExtern 1001)) := by
      have h := vu_runTask_block_faulted p o 98 stEntry
        validUtf8CleanupFunc.span validUtf8CleanupFunc.body
        (.unmodeledExtern 1001)
        (by simpa [stEntry, pEnv] using hBody98)
      simpa [stEntry] using h
    have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
      simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
    have hLen : ([argVal] : List Val).length =
        validUtf8CleanupFunc.params.length := by
      simp [validUtf8CleanupFunc]
    have hCallRun := vu_runTask_call_faulted p o 99 0 [argVal] initialState
      validUtf8CleanupFunc (.unmodeledExtern 1001) stEntry hFunc hLen
      (by simpa [stEntry, pEnv] using hBlock99)
    have hCallRun' : runTask validUtf8CleanupProgram o 100
        (.call 0 [argVal] initialState) =
        .run (.fault (.unmodeledExtern 1001)) := by
      simpa [p] using hCallRun
    unfold call
    rw [hCallRun']
    rfl
  · let p := validUtf8CleanupProgram
    let o := validUtf8CleanupStrictArgOracle
    have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
      simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
    have hCallRun : runTask p o 100 (.call 0 [] initialState) =
        .run (.fault .arityMismatch) := by
      have hne : ([] : List Val).length ≠
          validUtf8CleanupFunc.params.length := by
        simp [validUtf8CleanupFunc]
      simpa using vu_runTask_call_arityMismatch p o 99 0 [] initialState
        validUtf8CleanupFunc hFunc hne
    unfold call
    rw [show runTask validUtf8CleanupProgram o 100
        (.call 0 [] initialState) = .run (.fault .arityMismatch) by
      simpa [p] using hCallRun]
    rfl

private theorem vu_deferbody_some_fault (p : Program) (o : ExternOracle)
    (N : Nat) (st : State) (d : PtrDesc) (hd : d.isConst = false)
    (hheap : Env.lookup st.env 0 =
      some ⟨0, .opt (.ptr false .opaque) (some (.singlePtr d .opaque)), .const⟩)
    (hfree : ∀ args h, o.call 1000 args h = none) :
    runTask p o (N + 6) (.stmt st validUtf8CleanupDeferBody) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
  let payload : Val := .singlePtr d .opaque
  let castVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let stBr : State := { st with env := ⟨1, payload, .const⟩ :: st.env }
  have hscrut : runTask p o (N + 5)
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok (.opt (.ptr false .opaque) (some payload)) st) :=
    runTask_expr_local p o (N + 4) st s100 0 validUtf8CleanupHeapTy
      ⟨0, .opt (.ptr false .opaque) (some (.singlePtr d .opaque)), .const⟩
      hheap
  have hlook1 : Env.lookup stBr.env 1 =
      some ⟨1, payload, .const⟩ := by
    simp [stBr, Env.lookup]
  have hLocalN1 : runTask p o (N + 1)
      (.expr stBr (.local s100 1 (.ptr false .opaque))) =
      .ev (.ok payload stBr) :=
    runTask_expr_local p o N stBr s100 1 (.ptr false .opaque)
      ⟨1, payload, .const⟩ hlook1
  have hCastVal : evalCast .ascribe validUtf8CleanupHeapTy payload =
      .ok castVal := by
    simpa [payload, castVal] using vu_evalCast_ascribe_singlePtr d hd
  have hCastN2 : runTask p o (N + 2)
      (.expr stBr validUtf8CleanupFreeArg) =
      .ev (.ok castVal stBr) := by
    have h := vu_runTask_expr_cast p o (N + 1) stBr s100 .ascribe
      validUtf8CleanupHeapTy (.local s100 1 (.ptr false .opaque))
      payload stBr castVal hLocalN1 hCastVal
    simpa [validUtf8CleanupFreeArg] using h
  have hNilN2 : runTask p o (N + 2) (.args stBr []) =
      .evArgs (.ok [] stBr) := by
    simpa using runTask_args_nil p o (N + 1) stBr
  have hArgsN3 : runTask p o (N + 3) (.args stBr [validUtf8CleanupFreeArg]) =
      .evArgs (.ok [castVal] stBr) := by
    have h := runTask_args_cons p o (N + 2) stBr
      validUtf8CleanupFreeArg [] castVal stBr [] stBr hCastN2 hNilN2
    simpa using h
  have hcall : o.call 1000 [castVal] stBr.heap = none :=
    hfree [castVal] stBr.heap
  have hCallN4 : runTask p o (N + 4)
      (.expr stBr (.callExtern s100 1000 .unit
        [validUtf8CleanupFreeArg])) =
      .ev (.fault (.unmodeledExtern 1000)) := by
    have h := vu_runTask_expr_callExtern_fault p o (N + 3) stBr stBr s100
      1000 .unit [validUtf8CleanupFreeArg] [castVal] hArgsN3 hcall
    simpa using h
  have hExprStmtN5 : runTask p o (N + 5)
      (.stmt stBr (.exprStmt s100
        (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))) =
      .ex (.faulted (.unmodeledExtern 1000)) :=
    vu_runTask_stmt_exprStmt_fault p o (N + 4) stBr s100
      (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg])
      (.unmodeledExtern 1000) hCallN4
  have hBranch : runTask p o (N + 5)
      (.stmt { st with env := ⟨1, payload, .const⟩ :: st.env }
        (.exprStmt s100
          (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    simpa [stBr] using hExprStmtN5
  have hIfOpt := vu_runTask_stmt_ifOpt_some p o (N + 5) st st s100
    (.local s100 0 validUtf8CleanupHeapTy) 1
    (.exprStmt s100 (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))
    (.skip s100) (.ptr false .opaque) payload
    (.ex (.faulted (.unmodeledExtern 1000))) hscrut hBranch
  simpa [validUtf8CleanupDeferBody] using hIfOpt

private theorem vu_runTask_defers_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (onError : Bool) (d : Defer) (rest : List Defer)
    (f : SemFault)
    (hrun : (d.isErr && !onError) = false)
    (hbody : runTask p o fuel (.stmt { st with defers := [] } d.body) =
      .ex (.faulted f)) :
    runTask p o (fuel + 1) (.defers st onError (d :: rest)) =
      .defs (.error f) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hrun, hbody]

def validUtf8CleanupConcreteDesc : PtrDesc :=
  { alloc := 7, offset := 0, elem := .u8, isConst := false, many := false }

def validUtf8CleanupFreeRejectsAllOracle : ExternOracle :=
  ⟨fun fid _ h =>
    if fid = 1001 then some (.ok (.ok sinkFailTy (.scalar .unit), h))
    else none⟩

theorem witness_validUtf8Cleanup_free_rejection_at_1000 :
    call validUtf8CleanupProgram validUtf8CleanupFreeRejectsAllOracle 100 0
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] initialState =
      .fault (.unmodeledExtern 1000) := by
  let p := validUtf8CleanupProgram
  let o := validUtf8CleanupFreeRejectsAllOracle
  let argVal : Val := .opt (.ptr false .opaque)
    (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { initialState with env := pEnv, defers := [] }
  let stDef : State :=
    { stEntry with defers := [⟨false, validUtf8CleanupDeferBody⟩] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hlook0Def : Env.lookup stDef.env 0 = some ⟨0, argVal, .const⟩ := by
    simpa [stDef] using hlook0
  have hfreeNone : ∀ args h, o.call 1000 args h = none := by
    intro args h
    simp [o, validUtf8CleanupFreeRejectsAllOracle]
  have hcheck : o.call 1001 [argVal] initialState.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), initialState.heap)) := by
    simp [o, validUtf8CleanupFreeRejectsAllOracle]
  have hDeferStmt97 : runTask p o 97
      (.stmt stEntry validUtf8CleanupDeferStmt) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_defer p o 96 stEntry s100
      validUtf8CleanupDeferBody
    simpa [validUtf8CleanupDeferStmt, stDef, stEntry] using h
  have hCheck97 : runTask p o 97
      (.stmt stDef validUtf8CleanupCheckStmt) =
      .ex (.normal stDef) := by
    have h := vu_check_stmt_ok p o stDef argVal initialState.heap
      hlook0Def hcheck
    simpa [stDef, stEntry, initialState] using h
  have hBody98 : runTask p o 98 (.stmt stEntry validUtf8CleanupFunc.body) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_seq p o 97 stEntry s100
      validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt stDef
      (.ex (.normal stDef)) hDeferStmt97 hCheck97
    simpa [validUtf8CleanupFunc] using h
  have hrev : stDef.defers.reverse =
      [⟨false, validUtf8CleanupDeferBody⟩] := by simp [stDef]
  have hs0 : { stDef with defers := [] } = stEntry := by
    simp [stDef, stEntry]
  have hrun : (((⟨false, validUtf8CleanupDeferBody⟩ : Defer).isErr &&
      !false) = false) := by decide
  have hDeferBody97 : runTask p o 97
      (.stmt { stEntry with defers := [] } validUtf8CleanupDeferBody) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    have h := vu_deferbody_some_fault p o 91 stEntry
      validUtf8CleanupConcreteDesc rfl
      (by simpa [argVal] using hlook0) hfreeNone
    simpa [stEntry] using h
  have hDefers98 : runTask p o 98
      (.defers { stDef with defers := [] } false stDef.defers.reverse) =
      .defs (.error (.unmodeledExtern 1000)) := by
    rw [hrev, hs0]
    have h := vu_runTask_defers_fault p o 97 stEntry false
      ⟨false, validUtf8CleanupDeferBody⟩ [] (.unmodeledExtern 1000)
      hrun hDeferBody97
    simpa using h
  have hBody98' : runTask p o 98
      (.stmt { stEntry with defers := [] } validUtf8CleanupFunc.body) =
      .ex (.normal stDef) := by simpa [stEntry] using hBody98
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (.block validUtf8CleanupFunc.span validUtf8CleanupFunc.body)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    rw [show (99 : Nat) = 98 + 1 from rfl, runTask.eq_def]
    simp [TaskRes.asExit, TaskRes.asDefs, hBody98', hDefers98]
  have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
    simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
  have hLen : ([argVal] : List Val).length =
      validUtf8CleanupFunc.params.length := by
    simp [validUtf8CleanupFunc]
  have hCallRun := vu_runTask_call_faulted p o 99 0 [argVal] initialState
    validUtf8CleanupFunc (.unmodeledExtern 1000) stEntry hFunc hLen
    (by simpa [stEntry, pEnv] using hBlock99)
  have hCallRun' : runTask validUtf8CleanupProgram o 100
      (.call 0 [argVal] initialState) =
      .run (.fault (.unmodeledExtern 1000)) := by
    simpa [p] using hCallRun
  unfold call
  rw [hCallRun']
  rfl

private theorem vu_state_restore (st0 stDefer : State)
    (h : stDefer.nextAlloc = st0.nextAlloc) :
    ({ stDefer with env := st0.env, defers := st0.defers } : State) =
      { st0 with heap := stDefer.heap } := by
  cases st0 with
  | mk env0 heap0 def0 next0 =>
    cases stDefer with
    | mk envD heapD defD nextD =>
      simp_all

private theorem vu_deferbody_some_pointwise
    (p : Program) (o : ExternOracle) (N : Nat) (st : State)
    (d : PtrDesc) (hd : d.isConst = false)
    (hheap : Env.lookup st.env 0 =
      some ⟨0, .opt (.ptr false .opaque) (some (.singlePtr d .opaque)), .const⟩)
    (hOut : Heap)
    (hfree : o.call 1000
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st.heap =
      some (.ok (.scalar .unit, hOut))) :
    runTask p o (N + 6) (.stmt st validUtf8CleanupDeferBody) =
      .ex (.normal { st with
        env := ⟨1, .singlePtr d .opaque, .const⟩ :: st.env,
        heap := hOut }) := by
  let payload : Val := .singlePtr d .opaque
  let castVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let stBr : State := { st with env := ⟨1, payload, .const⟩ :: st.env }
  have hscrut : runTask p o (N + 5)
      (.expr st (.local s100 0 validUtf8CleanupHeapTy)) =
      .ev (.ok (.opt (.ptr false .opaque) (some payload)) st) :=
    runTask_expr_local p o (N + 4) st s100 0 validUtf8CleanupHeapTy
      ⟨0, .opt (.ptr false .opaque) (some (.singlePtr d .opaque)), .const⟩
      hheap
  have hlook1 : Env.lookup stBr.env 1 =
      some ⟨1, payload, .const⟩ := by
    simp [stBr, Env.lookup]
  have hLocalN1 : runTask p o (N + 1)
      (.expr stBr (.local s100 1 (.ptr false .opaque))) =
      .ev (.ok payload stBr) :=
    runTask_expr_local p o N stBr s100 1 (.ptr false .opaque)
      ⟨1, payload, .const⟩ hlook1
  have hCastVal : evalCast .ascribe validUtf8CleanupHeapTy payload =
      .ok castVal := by
    simpa [payload, castVal] using vu_evalCast_ascribe_singlePtr d hd
  have hCastN2 : runTask p o (N + 2)
      (.expr stBr validUtf8CleanupFreeArg) =
      .ev (.ok castVal stBr) := by
    have h := vu_runTask_expr_cast p o (N + 1) stBr s100 .ascribe
      validUtf8CleanupHeapTy (.local s100 1 (.ptr false .opaque))
      payload stBr castVal hLocalN1 hCastVal
    simpa [validUtf8CleanupFreeArg] using h
  have hNilN2 : runTask p o (N + 2) (.args stBr []) =
      .evArgs (.ok [] stBr) := by
    simpa using runTask_args_nil p o (N + 1) stBr
  have hArgsN3 : runTask p o (N + 3) (.args stBr [validUtf8CleanupFreeArg]) =
      .evArgs (.ok [castVal] stBr) := by
    have h := runTask_args_cons p o (N + 2) stBr
      validUtf8CleanupFreeArg [] castVal stBr [] stBr hCastN2 hNilN2
    simpa using h
  have hcall : o.call 1000 [castVal] stBr.heap =
      some (.ok (.scalar .unit, hOut)) := by
    have h := hfree
    have hargs : ([castVal] : List Val) =
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] := by
      simp [castVal]
    rw [← hargs] at h
    simpa [stBr] using h
  have hCallN4 : runTask p o (N + 4)
      (.expr stBr (.callExtern s100 1000 .unit
        [validUtf8CleanupFreeArg])) =
      .ev (.ok (.scalar .unit) { stBr with heap := hOut }) := by
    have h := vu_runTask_expr_callExtern_ok p o (N + 3) stBr stBr s100
      1000 .unit [validUtf8CleanupFreeArg] [castVal] (.scalar .unit)
      hOut hArgsN3 hcall
    simpa using h
  have hExprStmtN5 : runTask p o (N + 5)
      (.stmt stBr (.exprStmt s100
        (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))) =
      .ex (.normal { stBr with heap := hOut }) :=
    vu_runTask_stmt_exprStmt_ok p o (N + 4) stBr
      { stBr with heap := hOut } s100
      (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg])
      (.scalar .unit) hCallN4
  have hBranch : runTask p o (N + 5)
      (.stmt { st with env := ⟨1, payload, .const⟩ :: st.env }
        (.exprStmt s100
          (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))) =
      .ex (.normal { stBr with heap := hOut }) := by
    simpa [stBr] using hExprStmtN5
  have hIfOpt := vu_runTask_stmt_ifOpt_some p o (N + 5) st st s100
    (.local s100 0 validUtf8CleanupHeapTy) 1
    (.exprStmt s100 (.callExtern s100 1000 .unit [validUtf8CleanupFreeArg]))
    (.skip s100) (.ptr false .opaque) payload
    (.ex (.normal { stBr with heap := hOut })) hscrut hBranch
  have hstate : ({ stBr with heap := hOut } : State) =
      { st with env := ⟨1, .singlePtr d .opaque, .const⟩ :: st.env, heap := hOut } := by
    simp [stBr, payload]
  simpa [validUtf8CleanupDeferBody, hstate] using hIfOpt

private theorem vu_call_normal_generic_from
    (st0 : State) (o : ExternOracle) (argVal : Val) (stDefer : State)
    (hcheck : o.call 1001 [argVal] st0.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), st0.heap)))
    (hDefer : runTask validUtf8CleanupProgram o 97
      (.stmt { st0 with
        env := Env.ofParams validUtf8CleanupFunc.params [argVal],
        defers := [] } validUtf8CleanupDeferBody) = .ex (.normal stDefer))
    (hDeferDefers : stDefer.defers = [])
    (hDeferNext : stDefer.nextAlloc = st0.nextAlloc) :
    call validUtf8CleanupProgram o 100 0 [argVal] st0 =
      .ok (.ok sinkFailTy (.scalar .unit))
        { st0 with heap := stDefer.heap } := by
  let p := validUtf8CleanupProgram
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { st0 with env := pEnv, defers := [] }
  let stDef : State :=
    { stEntry with defers := [⟨false, validUtf8CleanupDeferBody⟩] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hlook0Def : Env.lookup stDef.env 0 = some ⟨0, argVal, .const⟩ := by
    simpa [stDef] using hlook0
  have hDeferStmt97 : runTask p o 97
      (.stmt stEntry validUtf8CleanupDeferStmt) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_defer p o 96 stEntry s100
      validUtf8CleanupDeferBody
    simpa [validUtf8CleanupDeferStmt, stDef, stEntry] using h
  have hCheck97 : runTask p o 97
      (.stmt stDef validUtf8CleanupCheckStmt) =
      .ex (.normal stDef) := by
    have h := vu_check_stmt_ok p o stDef argVal st0.heap hlook0Def
      (by simpa [stDef, stEntry] using hcheck)
    have hstateDef : ({ stDef with heap := st0.heap } : State) = stDef := by
      simp [stDef, stEntry]
    simpa [hstateDef] using h
  have hBody98 : runTask p o 98 (.stmt stEntry validUtf8CleanupFunc.body) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_seq p o 97 stEntry s100
      validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt stDef
      (.ex (.normal stDef)) hDeferStmt97 hCheck97
    simpa [validUtf8CleanupFunc] using h
  have hrev : stDef.defers.reverse =
      [⟨false, validUtf8CleanupDeferBody⟩] := by simp [stDef]
  have hs0 : { stDef with defers := [] } = stEntry := by
    simp [stDef, stEntry]
  have hrunCond : (((⟨false, validUtf8CleanupDeferBody⟩ : Defer).isErr &&
      !false) = false) := by decide
  have hNil97 : runTask p o 97 (.defers stDefer false []) =
      .defs (.ok stDefer) := by
    have h := runTask_defers_nil_succ p o 96 stDefer false
    simpa using h
  have hinner : runTask p o 97
      (.defers { stDefer with defers := [] } false stDefer.defers) =
      .defs (.ok stDefer) := by
    rw [hDeferDefers]
    have hsD : ({ stDefer with defers := [] } : State) = stDefer :=
      vu_state_defers_nil stDefer hDeferDefers
    rw [hsD]
    exact hNil97
  have hbodyDef : runTask p o 97
      (.stmt { stEntry with defers := [] } validUtf8CleanupDeferBody) =
      .ex (.normal stDefer) := by
    have hsE : { stEntry with defers := [] } = stEntry := by simp [stEntry]
    rw [hsE]
    simpa [stEntry, pEnv] using hDefer
  have hDefers98 : runTask p o 98
      (.defers { stDef with defers := [] } false stDef.defers.reverse) =
      .defs (.ok stDefer) := by
    rw [hrev, hs0]
    have h := vu_runTask_defers_run_normal p o 97 stEntry false
      ⟨false, validUtf8CleanupDeferBody⟩ [] stDefer stDefer
      (.defs (.ok stDefer)) hrunCond hbodyDef hinner hNil97
    simpa using h
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (.block validUtf8CleanupFunc.span validUtf8CleanupFunc.body)) =
      .ex (.normal stDefer) := by
    have h := vu_runTask_block_normal p o 98 stEntry
      validUtf8CleanupFunc.span validUtf8CleanupFunc.body stDef stDefer
      (by simpa [stEntry, pEnv] using hBody98) hDefers98
    have hsd : stEntry.defers = [] := by simp [stEntry]
    have hsD : ({ stDefer with defers := stEntry.defers } : State) = stDefer := by
      rw [hsd]
      exact vu_state_defers_nil stDefer hDeferDefers
    simpa [hsD] using h
  have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
    simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
  have hLen : ([argVal] : List Val).length =
      validUtf8CleanupFunc.params.length := by
    simp [validUtf8CleanupFunc]
  have hCallRun := vu_runTask_call_normal_errorUnion p o 99 0 [argVal]
    st0 validUtf8CleanupFunc [0, 1, 2] stDefer hFunc hLen rfl
    (by simpa [stEntry, pEnv] using hBlock99)
  have hrestore := vu_state_restore st0 stDefer hDeferNext
  have hCallRun' : runTask validUtf8CleanupProgram o 100
      (.call 0 [argVal] st0) =
      .run (.ok (.ok sinkFailTy (.scalar .unit))
        { st0 with heap := stDefer.heap }) := by
    simpa [p, hrestore, validUtf8CleanupFunc] using hCallRun
  unfold call
  rw [hCallRun']
  rfl

private theorem vu_call_error_generic_from
    (st0 : State) (o : ExternOracle) (argVal : Val) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) (stDefer : State)
    (hcheck : o.call 1001 [argVal] st0.heap =
      some (.ok (.err sinkFailTy code, st0.heap)))
    (hDefer : runTask validUtf8CleanupProgram o 97
      (.stmt { st0 with
        env := Env.ofParams validUtf8CleanupFunc.params [argVal],
        defers := [] } validUtf8CleanupDeferBody) = .ex (.normal stDefer))
    (hDeferDefers : stDefer.defers = [])
    (hDeferNext : stDefer.nextAlloc = st0.nextAlloc) :
    call validUtf8CleanupProgram o 100 0 [argVal] st0 =
      .ok (.err sinkFailTy code)
        { st0 with heap := stDefer.heap } := by
  let p := validUtf8CleanupProgram
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { st0 with env := pEnv, defers := [] }
  let stDef : State :=
    { stEntry with defers := [⟨false, validUtf8CleanupDeferBody⟩] }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hlook0Def : Env.lookup stDef.env 0 = some ⟨0, argVal, .const⟩ := by
    simpa [stDef] using hlook0
  have hDeferStmt97 : runTask p o 97
      (.stmt stEntry validUtf8CleanupDeferStmt) =
      .ex (.normal stDef) := by
    have h := vu_runTask_stmt_defer p o 96 stEntry s100
      validUtf8CleanupDeferBody
    simpa [validUtf8CleanupDeferStmt, stDef, stEntry] using h
  have hCheck97 : runTask p o 97
      (.stmt stDef validUtf8CleanupCheckStmt) =
      .ex (.errored code stDef) := by
    have h := vu_check_stmt_err p o stDef argVal st0.heap code
      hlook0Def (by simpa [stDef, stEntry] using hcheck)
    have hstateDef : ({ stDef with heap := st0.heap } : State) = stDef := by
      simp [stDef, stEntry]
    simpa [hstateDef] using h
  have hBody98 : runTask p o 98 (.stmt stEntry validUtf8CleanupFunc.body) =
      .ex (.errored code stDef) := by
    have h := vu_runTask_stmt_seq p o 97 stEntry s100
      validUtf8CleanupDeferStmt validUtf8CleanupCheckStmt stDef
      (.ex (.errored code stDef)) hDeferStmt97 hCheck97
    simpa [validUtf8CleanupFunc] using h
  have hrev : stDef.defers.reverse =
      [⟨false, validUtf8CleanupDeferBody⟩] := by simp [stDef]
  have hs0 : { stDef with defers := [] } = stEntry := by
    simp [stDef, stEntry]
  have hrunCond : (((⟨false, validUtf8CleanupDeferBody⟩ : Defer).isErr &&
      !true) = false) := by decide
  have hNil97 : runTask p o 97 (.defers stDefer true []) =
      .defs (.ok stDefer) := by
    have h := runTask_defers_nil_succ p o 96 stDefer true
    simpa using h
  have hinner : runTask p o 97
      (.defers { stDefer with defers := [] } true stDefer.defers) =
      .defs (.ok stDefer) := by
    rw [hDeferDefers]
    have hsD : ({ stDefer with defers := [] } : State) = stDefer :=
      vu_state_defers_nil stDefer hDeferDefers
    rw [hsD]
    exact hNil97
  have hbodyDef : runTask p o 97
      (.stmt { stEntry with defers := [] } validUtf8CleanupDeferBody) =
      .ex (.normal stDefer) := by
    have hsE : { stEntry with defers := [] } = stEntry := by simp [stEntry]
    rw [hsE]
    simpa [stEntry, pEnv] using hDefer
  have hDefers98 : runTask p o 98
      (.defers { stDef with defers := [] } true stDef.defers.reverse) =
      .defs (.ok stDefer) := by
    rw [hrev, hs0]
    have h := vu_runTask_defers_run_normal p o 97 stEntry true
      ⟨false, validUtf8CleanupDeferBody⟩ [] stDefer stDefer
      (.defs (.ok stDefer)) hrunCond hbodyDef hinner hNil97
    simpa using h
  have hBlock99 : runTask p o 99
      (.stmt stEntry
        (.block validUtf8CleanupFunc.span validUtf8CleanupFunc.body)) =
      .ex (.errored code stDefer) := by
    have h := vu_runTask_block_errored p o 98 stEntry
      validUtf8CleanupFunc.span validUtf8CleanupFunc.body code stDef stDefer
      (by simpa [stEntry, pEnv] using hBody98) hDefers98
    have hsd : stEntry.defers = [] := by simp [stEntry]
    have hsD : ({ stDefer with defers := stEntry.defers } : State) = stDefer := by
      rw [hsd]
      exact vu_state_defers_nil stDefer hDeferDefers
    simpa [hsD] using h
  have hFunc : p.func? 0 = some validUtf8CleanupFunc := by
    simp [p, validUtf8CleanupProgram, Program.func?, validUtf8CleanupFunc]
  have hLen : ([argVal] : List Val).length =
      validUtf8CleanupFunc.params.length := by
    simp [validUtf8CleanupFunc]
  have hCallRun := vu_runTask_call_errored_errorUnion p o 99 0 [argVal]
    st0 validUtf8CleanupFunc [0, 1, 2] .unit code stDefer hFunc
    hLen rfl (vu_contains_fail_code code hcode)
    (by simpa [stEntry, pEnv] using hBlock99)
  have hrestore := vu_state_restore st0 stDefer hDeferNext
  have hCallRun' : runTask validUtf8CleanupProgram o 100
      (.call 0 [argVal] st0) =
      .run (.ok (.err sinkFailTy code)
        { st0 with heap := stDefer.heap }) := by
    simpa [p, hrestore, validUtf8CleanupFunc] using hCallRun
  unfold call
  rw [hCallRun']
  rfl

theorem validUtf8Cleanup_normal_some_from
    (st0 : State) (d : PtrDesc) (hd : d.isConst = false)
    (hF : Heap) (hFne : hF ≠ st0.heap) (o : ExternOracle)
    (hfree : o.call 1000
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st0.heap =
      some (.ok (.scalar .unit, hF)))
    (hfreeReject : ∀ args h,
      args ≠ [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] →
      o.call 1000 args h = none)
    (hcheck : o.call 1001
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st0.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), st0.heap))) :
    call validUtf8CleanupProgram o 100 0
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st0 =
      .ok (.ok sinkFailTy (.scalar .unit)) { st0 with heap := hF } := by
  let argVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { st0 with env := pEnv, defers := [] }
  let stDefer : State :=
    { stEntry with
      env := ⟨1, .singlePtr d .opaque, .const⟩ :: stEntry.env,
      heap := hF }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hD : runTask validUtf8CleanupProgram o 97
      (.stmt stEntry validUtf8CleanupDeferBody) = .ex (.normal stDefer) := by
    have h := vu_deferbody_some_pointwise validUtf8CleanupProgram o 91 stEntry
      d hd (by simpa [argVal] using hlook0) hF
      (by simpa [argVal, stEntry] using hfree)
    simpa [argVal, stDefer] using h
  have hDefers : stDefer.defers = [] := by simp [stDefer, stEntry]
  have hNext : stDefer.nextAlloc = st0.nextAlloc := by
    simp [stDefer, stEntry]
  have hc := vu_call_normal_generic_from st0 o argVal stDefer
    (by simpa [argVal] using hcheck)
    (by simpa [stEntry, pEnv] using hD) hDefers hNext
  simpa [argVal, stDefer] using hc

theorem validUtf8Cleanup_error_some_from
    (st0 : State) (d : PtrDesc) (hd : d.isConst = false)
    (code : Nat) (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (hF : Heap) (hFne : hF ≠ st0.heap) (o : ExternOracle)
    (hfree : o.call 1000
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st0.heap =
      some (.ok (.scalar .unit, hF)))
    (hfreeReject : ∀ args h,
      args ≠ [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] →
      o.call 1000 args h = none)
    (hcheck : o.call 1001
        [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st0.heap =
      some (.ok (.err sinkFailTy code, st0.heap))) :
    call validUtf8CleanupProgram o 100 0
      [.opt (.ptr false .opaque) (some (.singlePtr d .opaque))] st0 =
      .ok (.err sinkFailTy code) { st0 with heap := hF } := by
  let argVal : Val := .opt (.ptr false .opaque) (some (.singlePtr d .opaque))
  let pEnv := Env.ofParams validUtf8CleanupFunc.params [argVal]
  let stEntry : State := { st0 with env := pEnv, defers := [] }
  let stDefer : State :=
    { stEntry with
      env := ⟨1, .singlePtr d .opaque, .const⟩ :: stEntry.env,
      heap := hF }
  have hpEnv : pEnv = [⟨0, argVal, .const⟩] := by
    simp [pEnv, validUtf8CleanupFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, argVal, .const⟩ := by
    simp [stEntry, hpEnv, Env.lookup]
  have hD : runTask validUtf8CleanupProgram o 97
      (.stmt stEntry validUtf8CleanupDeferBody) = .ex (.normal stDefer) := by
    have h := vu_deferbody_some_pointwise validUtf8CleanupProgram o 91 stEntry
      d hd (by simpa [argVal] using hlook0) hF
      (by simpa [argVal, stEntry] using hfree)
    simpa [argVal, stDefer] using h
  have hDefers : stDefer.defers = [] := by simp [stDefer, stEntry]
  have hNext : stDefer.nextAlloc = st0.nextAlloc := by
    simp [stDefer, stEntry]
  have hc := vu_call_error_generic_from st0 o argVal code hcode stDefer
    (by simpa [argVal] using hcheck)
    (by simpa [stEntry, pEnv] using hD) hDefers hNext
  simpa [argVal, stDefer] using hc

def validUtf8CleanupLiveHeap : Heap :=
  (Heap.empty.setAlloc 7 (Alloc.empty 8)).setAlloc 8 (Alloc.empty 8)

def validUtf8CleanupReleasedHeap : Heap :=
  Heap.empty.setAlloc 8 (Alloc.empty 8)

private theorem vu_liveHeap_lookup7 :
    validUtf8CleanupLiveHeap.lookup 7 = some (Alloc.empty 8) := by
  simp [validUtf8CleanupLiveHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem vu_liveHeap_lookup8 :
    validUtf8CleanupLiveHeap.lookup 8 = some (Alloc.empty 8) := by
  simp [validUtf8CleanupLiveHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem vu_releasedHeap_lookup7 :
    validUtf8CleanupReleasedHeap.lookup 7 = none := by
  simp [validUtf8CleanupReleasedHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem vu_releasedHeap_lookup8 :
    validUtf8CleanupReleasedHeap.lookup 8 = some (Alloc.empty 8) := by
  simp [validUtf8CleanupReleasedHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem vu_released_ne_live :
    validUtf8CleanupReleasedHeap ≠ validUtf8CleanupLiveHeap := by
  intro h
  have hl := vu_liveHeap_lookup7
  have hr := vu_releasedHeap_lookup7
  rw [h] at hr
  rw [hl] at hr
  simp at hr

def validUtf8CleanupReleaseOracle : ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1000 then
      if args = [.opt (.ptr false .opaque)
          (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))]
      then
        match h.lookup 7 with
        | some _ => some (.ok (.scalar .unit, validUtf8CleanupReleasedHeap))
        | none => none
      else none
    else if fid = 1001 then
      some (.ok (.ok sinkFailTy (.scalar .unit), h))
    else none⟩

def validUtf8CleanupReleaseOracleErr (code : Nat) : ExternOracle :=
  ⟨fun fid args h =>
    if fid = 1000 then
      if args = [.opt (.ptr false .opaque)
          (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))]
      then
        match h.lookup 7 with
        | some _ => some (.ok (.scalar .unit, validUtf8CleanupReleasedHeap))
        | none => none
      else none
    else if fid = 1001 then
      some (.ok (.err sinkFailTy code, h))
    else none⟩

theorem witness_validUtf8Cleanup_defer_releases_live_normal :
    call validUtf8CleanupProgram validUtf8CleanupReleaseOracle 100 0
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))]
      { initialState with heap := validUtf8CleanupLiveHeap } =
      .ok (.ok sinkFailTy (.scalar .unit))
        { initialState with heap := validUtf8CleanupReleasedHeap } ∧
    validUtf8CleanupLiveHeap.lookup 7 = some (Alloc.empty 8) ∧
    validUtf8CleanupReleasedHeap.lookup 7 = none ∧
    validUtf8CleanupReleasedHeap.lookup 8 = validUtf8CleanupLiveHeap.lookup 8 := by
  let st0 : State := { initialState with heap := validUtf8CleanupLiveHeap }
  have hFne : validUtf8CleanupReleasedHeap ≠ st0.heap := by
    simpa [st0] using vu_released_ne_live
  have hfree : validUtf8CleanupReleaseOracle.call 1000
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] st0.heap =
      some (.ok (.scalar .unit, validUtf8CleanupReleasedHeap)) := by
    simp [validUtf8CleanupReleaseOracle, st0, validUtf8CleanupLiveHeap,
      Heap.setAlloc, Heap.lookup, Heap.empty]
  have hfreeReject : ∀ args h,
      args ≠ [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] →
      validUtf8CleanupReleaseOracle.call 1000 args h = none := by
    intro args h hne
    simp [validUtf8CleanupReleaseOracle, hne]
  have hcheck : validUtf8CleanupReleaseOracle.call 1001
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] st0.heap =
      some (.ok (.ok sinkFailTy (.scalar .unit), st0.heap)) := by
    simp [validUtf8CleanupReleaseOracle]
  have hcall := validUtf8Cleanup_normal_some_from st0
    validUtf8CleanupConcreteDesc rfl validUtf8CleanupReleasedHeap hFne
    validUtf8CleanupReleaseOracle hfree hfreeReject hcheck
  refine ⟨?_, vu_liveHeap_lookup7, vu_releasedHeap_lookup7, ?_⟩
  · simpa [st0, initialState] using hcall
  · rw [vu_releasedHeap_lookup8, vu_liveHeap_lookup8]

theorem witness_validUtf8Cleanup_defer_releases_live_error (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    call validUtf8CleanupProgram (validUtf8CleanupReleaseOracleErr code) 100 0
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))]
      { initialState with heap := validUtf8CleanupLiveHeap } =
      .ok (.err sinkFailTy code)
        { initialState with heap := validUtf8CleanupReleasedHeap } ∧
    validUtf8CleanupReleasedHeap.lookup 7 = none := by
  let st0 : State := { initialState with heap := validUtf8CleanupLiveHeap }
  have hFne : validUtf8CleanupReleasedHeap ≠ st0.heap := by
    simpa [st0] using vu_released_ne_live
  have hfree : (validUtf8CleanupReleaseOracleErr code).call 1000
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] st0.heap =
      some (.ok (.scalar .unit, validUtf8CleanupReleasedHeap)) := by
    simp [validUtf8CleanupReleaseOracleErr, st0, validUtf8CleanupLiveHeap,
      Heap.setAlloc, Heap.lookup, Heap.empty]
  have hfreeReject : ∀ args h,
      args ≠ [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] →
      (validUtf8CleanupReleaseOracleErr code).call 1000 args h = none := by
    intro args h hne
    simp [validUtf8CleanupReleaseOracleErr, hne]
  have hcheck : (validUtf8CleanupReleaseOracleErr code).call 1001
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] st0.heap =
      some (.ok (.err sinkFailTy code, st0.heap)) := by
    simp [validUtf8CleanupReleaseOracleErr]
  have hcall := validUtf8Cleanup_error_some_from st0
    validUtf8CleanupConcreteDesc rfl code hcode validUtf8CleanupReleasedHeap
    hFne (validUtf8CleanupReleaseOracleErr code) hfree hfreeReject hcheck
  refine ⟨?_, vu_releasedHeap_lookup7⟩
  simpa [st0, initialState] using hcall

theorem witness_validUtf8Cleanup_bare_free_arg_rejected
    (st : State) (d : PtrDesc) (hd : d.isConst = false)
    (hlocal : Env.lookup st.env 1 =
      some ⟨1, .singlePtr d .opaque, .const⟩) :
    runTask validUtf8CleanupProgram
        (validUtf8CleanupReleaseOracle) 12
      (.expr st (.callExtern s100 1000 .unit
        [.local s100 1 (.ptr false .opaque)])) =
      .ev (.fault (.unmodeledExtern 1000)) := by
  let p := validUtf8CleanupProgram
  let o := validUtf8CleanupReleaseOracle
  have hLocal10 : runTask p o 10
      (.expr st (.local s100 1 (.ptr false .opaque))) =
      .ev (.ok (.singlePtr d .opaque) st) :=
    runTask_expr_local p o 9 st s100 1 (.ptr false .opaque)
      ⟨1, .singlePtr d .opaque, .const⟩ hlocal
  have hNil10 : runTask p o 10 (.args st []) =
      .evArgs (.ok [] st) := by
    simpa using runTask_args_nil p o 9 st
  have hArgs11 : runTask p o 11
      (.args st [.local s100 1 (.ptr false .opaque)]) =
      .evArgs (.ok [.singlePtr d .opaque] st) :=
    runTask_args_cons p o 10 st (.local s100 1 (.ptr false .opaque))
      [] (.singlePtr d .opaque) st [] st hLocal10 hNil10
  have hne : ([.singlePtr d .opaque] : List Val) ≠
      [.opt (.ptr false .opaque)
        (some (.singlePtr validUtf8CleanupConcreteDesc .opaque))] := by
    intro h
    simp at h
  have hcallNone : o.call 1000 [.singlePtr d .opaque] st.heap = none := by
    simp only [o, validUtf8CleanupReleaseOracle]
    simp [hne]
  have h := vu_runTask_expr_callExtern_fault p o 11 st st s100 1000 .unit
    [.local s100 1 (.ptr false .opaque)] [.singlePtr d .opaque]
    hArgs11 hcallNone
  simpa [p] using h

#print axioms validUtf8CleanupPins_count
#print axioms validUtf8CleanupPins_digests
#print axioms validUtf8Cleanup_program_wf
#print axioms validUtf8Cleanup_defer_denotation
#print axioms validUtf8Cleanup_normal_none_denotation
#print axioms validUtf8Cleanup_error_none_denotation
#print axioms validUtf8Cleanup_normal_some_denotation
#print axioms validUtf8Cleanup_error_some_denotation
#print axioms validUtf8Cleanup_ifOpt_capture_semantics
#print axioms validUtf8Cleanup_ifOpt_capture_none
#print axioms validUtf8Cleanup_witness_normal_exit_none_heap
#print axioms validUtf8Cleanup_witness_error_exit
#print axioms validUtf8Cleanup_witness_normal_some_heap
#print axioms validUtf8Cleanup_witness_error_some_heap
#print axioms validUtf8Cleanup_witness_wrong_arg_fault
#print axioms validUtf8CleanupConcreteDesc
#print axioms validUtf8Cleanup_normal_some_from
#print axioms validUtf8Cleanup_error_some_from
#print axioms validUtf8CleanupLiveHeap
#print axioms validUtf8CleanupReleasedHeap
#print axioms validUtf8CleanupReleaseOracle
#print axioms validUtf8CleanupReleaseOracleErr
#print axioms witness_validUtf8Cleanup_defer_releases_live_normal
#print axioms witness_validUtf8Cleanup_defer_releases_live_error
#print axioms validUtf8CleanupFreeRejectsAllOracle
#print axioms witness_validUtf8Cleanup_free_rejection_at_1000
#print axioms witness_validUtf8Cleanup_bare_free_arg_rejected

end Zjson.Theory.ZigSubset.SourceClosure
