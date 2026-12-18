/-
Source closure of the shipped `validUtf8` error-union signature
(`python/src/zigolean_fused_ext.zig:1463-1464`):

    fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {
        if (n <= 64) return shortUtf8(doc, n);

The exact signature and first return line are pinned in a synthetic harness
that closes `shortUtf8` as an explicit `ExternOracle` boundary and supplies the
error return `error.NoMemory`.  The extended parser and encoder resolve
`Fail!bool` to the three-member `Fail` error union with a `bool` payload, and
the program is proved to return the wrapped boolean on the short path and the
`NoMemory` error on the long path, with concrete witnesses.  The full remaining
`validUtf8` body (its stack/heap staging) is not claimed encoded here.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def vfSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pin -/

def validUtf8FailSigPinnedText : String :=
  "fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {\n" ++
  "    if (n <= 64) return shortUtf8(doc, n);\n"

def validUtf8FailSigSha256 : String :=
  "301a0a6f81f9a04be3ab932155cfd64c7bcf821e235a4342304b86c4216c2d3f"

def validUtf8FailSigPins : List SourcePin :=
  [⟨"validUtf8 Fail!bool signature", "python/src/zigolean_fused_ext.zig",
      1463, 1464, validUtf8FailSigPinnedText, validUtf8FailSigSha256⟩]

private def vfDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem validUtf8FailSigPins_count : validUtf8FailSigPins.length = 1 := by
  decide

theorem validUtf8FailSigPins_digests :
    validUtf8FailSigPins.all (fun p => vfDigestShape p.sha256) = true := by
  decide

#eval do
  for p in validUtf8FailSigPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"ValidUtf8FailSig source pin missing: {p.symbol}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"ValidUtf8FailSig source pin line mismatch: {p.symbol}")
  IO.println s!"ValidUtf8FailSig source pins: {validUtf8FailSigPins.length} slices, all occur verbatim"

/-! ## Harness and recorded Z0 program -/

def validUtf8FailSigHarnessText : String :=
  validUtf8FailSigPinnedText ++
  "    return error.NoMemory;\n" ++
  "}\n"

def vfFailTy : Ty := .errorUnion [0, 1, 2] .unit

def vfBoolTy : Ty := .errorUnion [0, 1, 2] .bool

def vfShortUtf8Decl : ExternDecl :=
  { id := 1000,
    params := [.manyPtr true Ty.u8, Ty.u64],
    ret := Ty.bool, variadic := false, cCall := false }

def vfDocExpr : Expr := .local s100 0 (.manyPtr true Ty.u8)

def vfNExpr : Expr := .local s100 1 Ty.u64

def vfCondExpr : Expr :=
  .binop s100 .bool .le vfNExpr (.intLit s100 Ty.u64 64)

def vfShortCallExpr : Expr :=
  .callExtern s100 1000 Ty.bool [vfDocExpr, vfNExpr]

def vfThenStmt : Stmt :=
  .ret s100 (.callExtern s100 1000 Ty.bool [vfDocExpr, vfNExpr])

def vfErrStmt : Stmt :=
  .ret s100 (.errLit s100 vfBoolTy 1)

def vfBodyStmt : Stmt :=
  .seq s100
    (.ite s100 vfCondExpr vfThenStmt (.skip s100))
    vfErrStmt

def vfFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .manyPtr true Ty.u8⟩, ⟨s100, 1, Ty.u64⟩]
    ret := vfBoolTy
    body := vfBodyStmt }

def vfProgram : Program :=
  { funcs := [vfFunc], externs := [vfShortUtf8Decl], asserts := [],
    entry := 0, layout := [], globals := [], tables := [] }

private def vfCtx : EncCtx :=
  { types := [("Fail", vfFailTy)],
    errorNames := failDomMembers,
    externs := [vfShortUtf8Decl],
    externSigs := [("shortUtf8", 1000,
      [.manyPtr true Ty.u8, Ty.u64], Ty.bool)],
    spans := vfSpans }

#guard (match encodeSourceExt? vfCtx validUtf8FailSigHarnessText with
  | some p =>
      p.funcs == [vfFunc] &&
        p.externs == [vfShortUtf8Decl] &&
        p.asserts.isEmpty &&
        p.entry == vfProgram.entry &&
        p.layout == vfProgram.layout &&
        p.globals == vfProgram.globals &&
        p.tables == vfProgram.tables
  | none => false)

theorem validUtf8FailSig_program_wf : vfProgram.wf = true := by
  decide

/-! ## Run helpers -/

private theorem vf_expr_local (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (x : LocalId) (ty : Ty) (b : Binding)
    (h : Env.lookup st.env x = some b) :
    runTask p o (fuel + 1) (.expr st (.local s x ty)) =
      .ev (.ok b.val st) := by
  rw [runTask.eq_def]; simp [h]

private theorem vf_expr_intLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (n : Nat) (v : Val)
    (h : Val.ofIntAt? ty n = some v) :
    runTask p o (fuel + 1) (.expr st (.intLit s ty n)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]; simp [h]

private theorem vf_expr_errLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (t : Ty) (n : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s t n)) =
      .ev (.ok (.err t n) st) := by
  rw [runTask.eq_def]

private theorem vf_expr_binop (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (op : BinOp) (a b : Expr)
    (va vb r : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st))
    (hb : runTask p o fuel (.expr st b) = .ev (.ok vb st))
    (hr : evalBin op va vb = .ok r) :
    runTask p o (fuel + 1) (.expr st (.binop s ty op a b)) =
      .ev (.ok r st) :=
  runTask_expr_binop p o fuel st s ty op a b va vb r ha hb hr

private theorem vf_args_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) :
    runTask p o (fuel + 1) (.args st []) = .evArgs (.ok [] st) := by
  rw [runTask.eq_def]

private theorem vf_args_cons (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (rest : List Expr) (v : Val)
    (st1 : State) (vs : List Val) (st2 : State)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st1))
    (hr : runTask p o fuel (.args st1 rest) = .evArgs (.ok vs st2)) :
    runTask p o (fuel + 1) (.args st (e :: rest)) =
      .evArgs (.ok (v :: vs) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs, he, hr]

private theorem vf_expr_callExtern (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st' with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem vf_stmt_skip (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem vf_stmt_ret (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

private theorem vf_stmt_ite_true (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (cond : Expr) (t e : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st'))
    (hbr : runTask p o fuel (.stmt st' t) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbr]

private theorem vf_stmt_ite_false (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (cond : Expr) (t e : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st'))
    (hbr : runTask p o fuel (.stmt st' e) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbr]

private theorem vf_stmt_seq_normal (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (a b : Stmt) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem vf_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (v : Val) (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem vf_stmt_block_returned (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (v : Val) (st' : State)
    (hbody : runTask p o (F + 1)
      (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.returned v { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers,
    runTask_defers_nil_succ]

private theorem vf_call_returned_errorUnion_ok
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
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hnotret, hvok, TaskRes.asExit]

private theorem vf_call_returned (p : Program) (o : ExternOracle) (fuel : Nat)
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

/-! ## Denotations -/

def vfOracle (b : Bool) : ExternOracle :=
  ⟨fun fid _args _h =>
    if fid = 1000 then some (.ok (.scalar (.bool b), Heap.empty))
    else none⟩

private theorem vf_eval_le64 (n : Nat) :
    evalBin .le (.scalar (.int false 64 n))
      (.scalar (.int false 64 64)) =
      .ok (.scalar (.bool (decide (n ≤ 64)))) := by
  simp [evalBin, Val.asNat?]

private theorem validUtf8FailSig_ok_denotation
    (docDesc : PtrDesc) (n : Nat) (b : Bool) (hn : n ≤ 64) :
    call vfProgram (vfOracle b) 100 0
      [.manyPtr docDesc Ty.u8, .scalar (.int false 64 n)] initialState =
    .ok (.ok vfBoolTy (.scalar (.bool b))) initialState := by
  let p := vfProgram
  let o := vfOracle b
  let docVal : Val := .manyPtr docDesc Ty.u8
  let nVal : Val := .scalar (.int false 64 n)
  let args := [docVal, nVal]
  let penv := Env.ofParams vfFunc.params args
  let stEntry : State := { initialState with env := penv, defers := [] }
  have hlookDoc : Env.lookup stEntry.env 0 = some ⟨0, docVal, .const⟩ := by
    simp [stEntry, penv, args, vfFunc, Env.ofParams, Env.lookup, docVal, nVal]
  have hlookN : Env.lookup stEntry.env 1 = some ⟨1, nVal, .const⟩ := by
    simp [stEntry, penv, args, vfFunc, Env.ofParams, Env.lookup, docVal, nVal]
  have hdoc93 : runTask p o 93 (.expr stEntry vfDocExpr) =
      .ev (.ok docVal stEntry) := by
    unfold vfDocExpr
    exact vf_expr_local p o 92 stEntry s100 0 (.manyPtr true Ty.u8)
      ⟨0, docVal, .const⟩ hlookDoc
  have hn93 : runTask p o 93 (.expr stEntry vfNExpr) =
      .ev (.ok nVal stEntry) := by
    unfold vfNExpr
    exact vf_expr_local p o 92 stEntry s100 1 Ty.u64
      ⟨1, nVal, .const⟩ hlookN
  have hn92 : runTask p o 92 (.expr stEntry vfNExpr) =
      .ev (.ok nVal stEntry) := by
    unfold vfNExpr
    exact vf_expr_local p o 91 stEntry s100 1 Ty.u64
      ⟨1, nVal, .const⟩ hlookN
  have hnil92 : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) := vf_args_nil p o 91 stEntry
  have hargsN93 : runTask p o 93 (.args stEntry [vfNExpr]) =
      .evArgs (.ok [nVal] stEntry) := by
    have h := vf_args_cons p o 92 stEntry vfNExpr [] nVal stEntry [] stEntry
      hn92 hnil92
    simpa using h
  have hargs94 : runTask p o 94 (.args stEntry [vfDocExpr, vfNExpr]) =
      .evArgs (.ok [docVal, nVal] stEntry) := by
    have h := vf_args_cons p o 93 stEntry vfDocExpr [vfNExpr]
      docVal stEntry [nVal] stEntry hdoc93 hargsN93
    simpa using h
  have horacle : o.call 1000 [docVal, nVal] Heap.empty =
      some (.ok (.scalar (.bool b), Heap.empty)) := by
    simp [o, vfOracle]
  have hcall95 : runTask p o 95 (.expr stEntry vfShortCallExpr) =
      .ev (.ok (.scalar (.bool b)) stEntry) := by
    unfold vfShortCallExpr
    have h := vf_expr_callExtern p o 94 stEntry stEntry s100 1000 Ty.bool
      [vfDocExpr, vfNExpr] [docVal, nVal] (.scalar (.bool b))
      Heap.empty hargs94 horacle
    simpa [stEntry, initialState] using h
  have hret96 : runTask p o 96 (.stmt stEntry vfThenStmt) =
      .ex (.returned (.scalar (.bool b)) stEntry) := by
    unfold vfThenStmt
    exact vf_stmt_ret p o 95 stEntry s100 _ (.scalar (.bool b)) stEntry hcall95
  have hn95 : runTask p o 95 (.expr stEntry vfNExpr) =
      .ev (.ok nVal stEntry) := by
    unfold vfNExpr
    exact vf_expr_local p o 94 stEntry s100 1 Ty.u64
      ⟨1, nVal, .const⟩ hlookN
  have hlit64_95 : runTask p o 95
      (.expr stEntry (.intLit s100 Ty.u64 64)) =
      .ev (.ok (.scalar (.int false 64 64)) stEntry) := by
    apply vf_expr_intLit p o 94 stEntry s100 Ty.u64 64
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  have hcond96 : runTask p o 96 (.expr stEntry vfCondExpr) =
      .ev (.ok (.scalar (.bool true)) stEntry) := by
    unfold vfCondExpr
    have hbin := vf_expr_binop p o 95 stEntry s100 .bool .le
      vfNExpr (.intLit s100 Ty.u64 64) nVal (.scalar (.int false 64 64))
      (.scalar (.bool true)) hn95 hlit64_95
      (by
        rw [vf_eval_le64 n]
        have ht : decide (n ≤ 64) = true := by simp [hn]
        rw [ht])
    simpa using hbin
  have hite97 : runTask p o 97 (.stmt stEntry
      (.ite s100 vfCondExpr vfThenStmt (.skip s100))) =
      .ex (.returned (.scalar (.bool b)) stEntry) :=
    vf_stmt_ite_true p o 96 stEntry stEntry s100 vfCondExpr
      vfThenStmt (.skip s100) (.ex (.returned (.scalar (.bool b)) stEntry))
      hcond96 hret96
  have hseq98 : runTask p o 98 (.stmt stEntry vfBodyStmt) =
      .ex (.returned (.scalar (.bool b)) stEntry) := by
    unfold vfBodyStmt
    have h := vf_stmt_seq_returned p o 97 stEntry s100
      (.ite s100 vfCondExpr vfThenStmt (.skip s100)) vfErrStmt
      (.scalar (.bool b)) stEntry hite97
    simpa using h
  have hblock99 : runTask p o 99
      (.stmt stEntry (Stmt.block vfFunc.span vfFunc.body)) =
      .ex (.returned (.scalar (.bool b)) stEntry) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } vfFunc.body) =
        .ex (.returned (.scalar (.bool b)) stEntry) := by
      simpa [vfFunc, stEntry] using hseq98
    have hdef : stEntry.defers = [] := rfl
    simpa [stEntry] using vf_stmt_block_returned p o 97 stEntry
      vfFunc.span vfFunc.body (.scalar (.bool b)) stEntry hb hdef
  have hfunc : p.func? 0 = some vfFunc := by
    simp [p, vfProgram, Program.func?, vfFunc]
  have hlen : args.length = vfFunc.params.length := rfl
  let boolVal : Val := .scalar (.bool b)
  have hnotret : boolVal.hasTy (.errorUnion [0, 1, 2] .bool) = false := by
    simp [boolVal, Val.hasTy, Val.ty?]
    decide
  have hvok : boolVal.hasTy Ty.bool = true := by
    simp [boolVal, Val.hasTy, Val.ty?, ty_beq_self]
  have hrun := vf_call_returned_errorUnion_ok p o 99 0 args initialState
    vfFunc [0, 1, 2] Ty.bool boolVal stEntry hfunc hlen rfl hvok hnotret
    (by simpa [stEntry, vfFunc, penv, args, boolVal] using hblock99)
  have hrun' : runTask p o 100 (.call 0 args initialState) =
      .run (.ok (.ok vfBoolTy boolVal) initialState) := by
    simpa [stEntry, initialState, vfFunc] using hrun
  have hcall : call p o 100 0 args initialState =
      .ok (.ok vfBoolTy boolVal) initialState := by
    simp only [call]; rw [hrun']; simp [TaskRes.asRun]
  simpa [p, o, args, docVal, nVal, boolVal] using hcall

private theorem validUtf8FailSig_err_denotation
    (docDesc : PtrDesc) (n : Nat) (hn : ¬ n ≤ 64) :
    call vfProgram ExternOracle.never 100 0
      [.manyPtr docDesc Ty.u8, .scalar (.int false 64 n)] initialState =
    .ok (.err vfBoolTy 1) initialState := by
  let p := vfProgram
  let o := ExternOracle.never
  let docVal : Val := .manyPtr docDesc Ty.u8
  let nVal : Val := .scalar (.int false 64 n)
  let args := [docVal, nVal]
  let penv := Env.ofParams vfFunc.params args
  let stEntry : State := { initialState with env := penv, defers := [] }
  have hlookN : Env.lookup stEntry.env 1 = some ⟨1, nVal, .const⟩ := by
    simp [stEntry, penv, args, vfFunc, Env.ofParams, Env.lookup, docVal, nVal]
  have hn95 : runTask p o 95 (.expr stEntry vfNExpr) =
      .ev (.ok nVal stEntry) := by
    unfold vfNExpr
    exact vf_expr_local p o 94 stEntry s100 1 Ty.u64
      ⟨1, nVal, .const⟩ hlookN
  have hlit64_95 : runTask p o 95
      (.expr stEntry (.intLit s100 Ty.u64 64)) =
      .ev (.ok (.scalar (.int false 64 64)) stEntry) := by
    apply vf_expr_intLit p o 94 stEntry s100 Ty.u64 64
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  have hcond96 : runTask p o 96 (.expr stEntry vfCondExpr) =
      .ev (.ok (.scalar (.bool false)) stEntry) := by
    unfold vfCondExpr
    have hbin := vf_expr_binop p o 95 stEntry s100 .bool .le
      vfNExpr (.intLit s100 Ty.u64 64) nVal (.scalar (.int false 64 64))
      (.scalar (.bool false)) hn95 hlit64_95
      (by
        rw [vf_eval_le64 n]
        have ht : decide (n ≤ 64) = false := by simp [hn]
        rw [ht])
    simpa using hbin
  have hskip96 : runTask p o 96 (.stmt stEntry (.skip s100)) =
      .ex (.normal stEntry) := vf_stmt_skip p o 95 stEntry s100
  have hite97 : runTask p o 97 (.stmt stEntry
      (.ite s100 vfCondExpr vfThenStmt (.skip s100))) =
      .ex (.normal stEntry) :=
    vf_stmt_ite_false p o 96 stEntry stEntry s100 vfCondExpr
      vfThenStmt (.skip s100) (.ex (.normal stEntry)) hcond96 hskip96
  have herr96 : runTask p o 96 (.expr stEntry (.errLit s100 vfBoolTy 1)) =
      .ev (.ok (.err vfBoolTy 1) stEntry) :=
    vf_expr_errLit p o 95 stEntry s100 vfBoolTy 1
  have herrRet97 : runTask p o 97 (.stmt stEntry vfErrStmt) =
      .ex (.returned (.err vfBoolTy 1) stEntry) := by
    unfold vfErrStmt
    exact vf_stmt_ret p o 96 stEntry s100 _ (.err vfBoolTy 1) stEntry herr96
  have hseq98 : runTask p o 98 (.stmt stEntry vfBodyStmt) =
      .ex (.returned (.err vfBoolTy 1) stEntry) := by
    unfold vfBodyStmt
    have h := vf_stmt_seq_normal p o 97 stEntry stEntry s100
      (.ite s100 vfCondExpr vfThenStmt (.skip s100)) vfErrStmt
      (.ex (.returned (.err vfBoolTy 1) stEntry)) hite97 herrRet97
    simpa using h
  have hblock99 : runTask p o 99
      (.stmt stEntry (Stmt.block vfFunc.span vfFunc.body)) =
      .ex (.returned (.err vfBoolTy 1) stEntry) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } vfFunc.body) =
        .ex (.returned (.err vfBoolTy 1) stEntry) := by
      simpa [vfFunc, stEntry] using hseq98
    have hdef : stEntry.defers = [] := rfl
    simpa [stEntry] using vf_stmt_block_returned p o 97 stEntry
      vfFunc.span vfFunc.body (.err vfBoolTy 1) stEntry hb hdef
  have hfunc : p.func? 0 = some vfFunc := by
    simp [p, vfProgram, Program.func?, vfFunc]
  have hlen : args.length = vfFunc.params.length := rfl
  let errVal : Val := .err vfBoolTy 1
  have hty : errVal.hasTy vfFunc.ret = true := by
    simp [errVal, vfFunc, vfBoolTy, Val.hasTy, Val.ty?, ty_beq_self]
  have hrun := vf_call_returned p o 99 0 args initialState vfFunc
    errVal stEntry hfunc hlen
    (by simpa [stEntry, vfFunc, penv, args, errVal] using hblock99) hty
  have hrun' : runTask p o 100 (.call 0 args initialState) =
      .run (.ok errVal initialState) := by
    simpa [stEntry, initialState, vfFunc] using hrun
  have hcall : call p o 100 0 args initialState =
      .ok errVal initialState := by
    simp only [call]; rw [hrun']; simp [TaskRes.asRun]
  simpa [p, o, args, docVal, nVal, errVal] using hcall

def vfWitnessDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

theorem witness_validUtf8FailSig_ok :
    call vfProgram (vfOracle true) 100 0
      [.manyPtr vfWitnessDesc Ty.u8, .scalar (.int false 64 64)]
      initialState =
    .ok (.ok vfBoolTy (.scalar (.bool true))) initialState :=
  validUtf8FailSig_ok_denotation vfWitnessDesc 64 true (by decide)

theorem witness_validUtf8FailSig_err :
    call vfProgram ExternOracle.never 100 0
      [.manyPtr vfWitnessDesc Ty.u8, .scalar (.int false 64 65)]
      initialState =
    .ok (.err vfBoolTy 1) initialState :=
  validUtf8FailSig_err_denotation vfWitnessDesc 65 (by decide)

#print axioms validUtf8FailSigPins_count
#print axioms validUtf8FailSigPins_digests
#print axioms validUtf8FailSig_program_wf
#print axioms validUtf8FailSig_ok_denotation
#print axioms validUtf8FailSig_err_denotation
#print axioms witness_validUtf8FailSig_ok
#print axioms witness_validUtf8FailSig_err

end Zjson.Theory.ZigSubset.SourceClosure
