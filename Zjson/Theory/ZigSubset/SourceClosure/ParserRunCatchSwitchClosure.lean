/-
Source closure scaffold for the fused parser catch-switch row
(`python/src/zigolean_fused_ext.zig:1547-1573`):

    parser.run() catch |e| switch (e) {
        ...
    };

The slice catches the `ScanError` result of `parser.run()` into `e`, switches
on the error value, and handles the `Refused` verdict through the parser and
sink state before returning `null`.  This module pins the exact source text
and sink constants, source-encodes the slice inside a synthetic harness with
`run`, `isAscii`, `validUtf8`, and `sink.rejectOf` as explicit extern
boundaries, records the expected Z0 program, and establishes its static
well-formedness.
-/
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def parserRunCatchSwitchSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pins -/

def parserRunCatchSwitchSourceText : String :=
  "    parser.run() catch |e| switch (e) {\n" ++
  "        error.Refused => {\n" ++
  "            // A document verdict about UTF-8 precedes every structural one:\n" ++
  "            // the parser may have stopped before the invalid byte, so a\n" ++
  "            // refusal re-checks the whole document.\n" ++
  "            if (parser.saw_high or !isAscii(doc, n)) {\n" ++
  "                if (!try validUtf8(doc, n)) {\n" ++
  "                    out.status = sink.status_invalid;\n" ++
  "                    out.reason = sink.reason_bad_utf8;\n" ++
  "                    out.offset = n;\n" ++
  "                    return null;\n" ++
  "                }\n" ++
  "            }\n" ++
  "            if (parser.refusal.depth) {\n" ++
  "                out.status = sink.status_depth_exceeded;\n" ++
  "                out.offset = parser.refusal.offset;\n" ++
  "            } else {\n" ++
  "                out.status = sink.status_invalid;\n" ++
  "                out.reason = sink.rejectOf(parser.refusal.reason);\n" ++
  "                out.offset = parser.refusal.offset;\n" ++
  "            }\n" ++
  "            return null;\n" ++
  "        },\n" ++
  "        error.PyError => return error.PyError,\n" ++
  "        error.NoMemory => return error.NoMemory,\n" ++
  "        error.BadTape => return error.BadTape,\n" ++
  "    };\n"

def parserRunCatchSwitchSha256 : String :=
  "35143026b8110859ace1e7cf2968524a8403c5d1431e2e58a85e1c22e9c8b989"

def parserRunCatchSwitchSinkStatusSourceText : String :=
  "pub const status_invalid: u64 = 1;\n" ++
  "pub const status_input_too_long: u64 = 2;\n" ++
  "pub const status_depth_exceeded: u64 = 3;\n"

def parserRunCatchSwitchSinkStatusSha256 : String :=
  "76c389c16d37ca9de21ca3479b88fea317cc72a7f6b1a376330745fad0377573"

def parserRunCatchSwitchReasonSourceText : String :=
  "pub const reason_bad_utf8: c_int = 7;\n"

def parserRunCatchSwitchReasonSha256 : String :=
  "487ff66c3b6ba8c831e6c6548c90c8db8c3e71ee3e83e6dc9ce39f0d625a3a80"

def parserRunCatchSwitchPins : List SourcePin :=
  [⟨"parser.run catch-switch", "python/src/zigolean_fused_ext.zig",
      1547, 1573, parserRunCatchSwitchSourceText,
      parserRunCatchSwitchSha256⟩,
   ⟨"sink status_invalid/status_depth_exceeded",
      "python/src/zigolean_sink.zig", 73, 75,
      parserRunCatchSwitchSinkStatusSourceText,
      parserRunCatchSwitchSinkStatusSha256⟩,
   ⟨"sink reason_bad_utf8", "python/src/zigolean_sink.zig", 93, 93,
      parserRunCatchSwitchReasonSourceText,
      parserRunCatchSwitchReasonSha256⟩]

private def parserRunCatchSwitchDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem parserRunCatchSwitchPins_count :
    parserRunCatchSwitchPins.length = 3 := by
  decide

theorem parserRunCatchSwitchPins_digests :
    parserRunCatchSwitchPins.all
      (fun p => parserRunCatchSwitchDigestShape p.sha256) = true := by
  decide

#eval do
  for p in parserRunCatchSwitchPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"ParserRunCatchSwitch source pin missing: {p.symbol}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"ParserRunCatchSwitch source pin line mismatch: {p.symbol}")
  IO.println s!"ParserRunCatchSwitch source pins: {parserRunCatchSwitchPins.length} slices, all occur verbatim"

/-! ## Encoder context and extern boundaries -/

def parserRunCatchSwitchLayout : LayoutTable :=
  parserErrorLayout ++ materializeOutcomeLayout

def parserRunCatchSwitchGlobals : List GlobalDecl :=
  [⟨"status_invalid", Ty.u64, 1⟩,
   ⟨"status_depth_exceeded", Ty.u64, 3⟩,
   ⟨"reason_bad_utf8", Ty.cInt, 7⟩]

def parserRunCatchSwitchRunDecl : ExternDecl :=
  { id := 1000,
    params := [parserPtrTy],
    ret := scanErrorTy,
    variadic := false,
    cCall := false }

def parserRunCatchSwitchIsAsciiDecl : ExternDecl :=
  { id := 1001,
    params := [.manyPtr true Ty.u8, Ty.u64],
    ret := Ty.bool,
    variadic := false,
    cCall := false }

def parserRunCatchSwitchValidUtf8Decl : ExternDecl :=
  { id := 1002,
    params := [.manyPtr true Ty.u8, Ty.u64],
    ret := .errorUnion [0, 1, 2] Ty.bool,
    variadic := false,
    cCall := false }

def parserRunCatchSwitchRejectOfDecl : ExternDecl :=
  { id := 1003,
    params := [Ty.cInt],
    ret := Ty.u64,
    variadic := false,
    cCall := false }

def parserRunCatchSwitchExterns : List ExternDecl :=
  [parserRunCatchSwitchRunDecl,
   parserRunCatchSwitchIsAsciiDecl,
   parserRunCatchSwitchValidUtf8Decl,
   parserRunCatchSwitchRejectOfDecl]

def parserRunCatchSwitchExternSigs :
    List (String × Nat × List Ty × Ty) :=
  [("run", 1000, [parserPtrTy], scanErrorTy),
   ("isAscii", 1001, [.manyPtr true Ty.u8, Ty.u64], Ty.bool),
   ("validUtf8", 1002, [.manyPtr true Ty.u8, Ty.u64],
      .errorUnion [0, 1, 2] Ty.bool),
   ("rejectOf", 1003, [Ty.cInt], Ty.u64)]

def parserRunCatchSwitchCtx : EncCtx :=
  { types :=
      [("Parser", parserTy), ("Refusal", refusalTy),
       ("Fail", .errorUnion [0, 1, 2] .unit),
       ("PyObject", sinkPyObjectTy), ("sink.Outcome", sinkOutcomeTy)],
    errorNames := errorNameTable,
    layout := parserRunCatchSwitchLayout,
    globals := parserRunCatchSwitchGlobals,
    externs := parserRunCatchSwitchExterns,
    externSigs := parserRunCatchSwitchExternSigs,
    spans := parserRunCatchSwitchSpans }

/-! ## Harness and recorded Z0 program -/

def parserRunCatchSwitchHarnessText : String :=
  "fn __fragment(parser: *Parser, doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {\n" ++
  parserRunCatchSwitchSourceText ++
  "    return null;\n" ++
  "}\n"

private def parserRunCatchSwitchOutExpr : Expr :=
  .local s100 3 (.ptr false sinkOutcomeTy)

private def parserRunCatchSwitchRefusalExpr : Expr :=
  .field s100 refusalTy (.local s100 0 parserPtrTy) "refusal"

private def parserRunCatchSwitchSawHighCond : Expr :=
  .binop s100 Ty.bool .or
    (.field s100 Ty.bool (.local s100 0 parserPtrTy) "saw_high")
    (.unop s100 Ty.bool .not
      (.callExtern s100 1001 Ty.bool
        [.local s100 1 (.manyPtr true Ty.u8), .local s100 2 Ty.u64]))

private def parserRunCatchSwitchValidUtf8Cond : Expr :=
  .unop s100 Ty.bool .not
    (.tryE s100 Ty.bool [0, 1, 2]
      (.callExtern s100 1002 (.errorUnion [0, 1, 2] Ty.bool)
        [.local s100 1 (.manyPtr true Ty.u8), .local s100 2 Ty.u64]))

private def parserRunCatchSwitchDepthCond : Expr :=
  .field s100 Ty.bool parserRunCatchSwitchRefusalExpr "depth"

private def parserRunCatchSwitchRefusalOffset : Expr :=
  .field s100 Ty.u64 parserRunCatchSwitchRefusalExpr "offset"

private def parserRunCatchSwitchRejectCall : Expr :=
  .callExtern s100 1003 Ty.u64
    [.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason"]

private def parserRunCatchSwitchRetNull : Stmt :=
  .ret s100 (.nullLit s100 materializeRetTy)

private def parserRunCatchSwitchUtf8Then : Stmt :=
  .seq s100
    (.storeField s100 parserRunCatchSwitchOutExpr "status"
      (.comptimeConst s100 Ty.u64 "status_invalid"))
    (.seq s100
      (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        (.cast s100 .intCast Ty.u64
          (.comptimeConst s100 Ty.cInt "reason_bad_utf8")))
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          (.local s100 2 Ty.u64))
        parserRunCatchSwitchRetNull))

private def parserRunCatchSwitchValidUtf8If : Stmt :=
  .seq s100
    (.ite s100 parserRunCatchSwitchValidUtf8Cond
      parserRunCatchSwitchUtf8Then (.skip s100))
    (.skip s100)

private def parserRunCatchSwitchDepthThen : Stmt :=
  .seq s100
    (.storeField s100 parserRunCatchSwitchOutExpr "status"
      (.comptimeConst s100 Ty.u64 "status_depth_exceeded"))
    (.seq s100
      (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        parserRunCatchSwitchRefusalOffset)
      (.skip s100))

private def parserRunCatchSwitchDepthElse : Stmt :=
  .seq s100
    (.storeField s100 parserRunCatchSwitchOutExpr "status"
      (.comptimeConst s100 Ty.u64 "status_invalid"))
    (.seq s100
      (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        parserRunCatchSwitchRejectCall)
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          parserRunCatchSwitchRefusalOffset)
        (.skip s100)))

private def parserRunCatchSwitchRefusedBody : Stmt :=
  .seq s100
    (.ite s100 parserRunCatchSwitchSawHighCond
      parserRunCatchSwitchValidUtf8If (.skip s100))
    (.seq s100
      (.ite s100 parserRunCatchSwitchDepthCond
        parserRunCatchSwitchDepthThen parserRunCatchSwitchDepthElse)
      parserRunCatchSwitchRetNull)

private def parserRunCatchSwitchRefusedArm : Pat × Stmt :=
  (Pat.errorName 3,
   .decl s100 .const 5 scanErrorTy
     (.errLit s100 scanErrorTy 3)
     parserRunCatchSwitchRefusedBody)

private def parserRunCatchSwitchRetArm (code : Nat) : Pat × Stmt :=
  (Pat.errorName code,
   .decl s100 .const 5 scanErrorTy
     (.errLit s100 scanErrorTy code)
     (.ret s100 (.errLit s100 materializeInnerRetTy code)))

private def parserRunCatchSwitchRunCall : Expr :=
  .callExtern s100 1000 scanErrorTy [.local s100 0 parserPtrTy]

private def parserRunCatchSwitchSwitchStmt : Stmt :=
  .switchStmt s100
    (.local s100 4 scanErrorTy)
    [parserRunCatchSwitchRefusedArm,
     parserRunCatchSwitchRetArm 0,
     parserRunCatchSwitchRetArm 1,
     parserRunCatchSwitchRetArm 2]
    (some (.skip s100))

private def parserRunCatchSwitchCatchStmt : Stmt :=
  .decl s100 .const 4 scanErrorTy
    parserRunCatchSwitchRunCall
    parserRunCatchSwitchSwitchStmt

def parserRunCatchSwitchFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, parserPtrTy⟩,
       ⟨s100, 1, .manyPtr true Ty.u8⟩,
       ⟨s100, 2, Ty.u64⟩,
       ⟨s100, 3, .ptr false sinkOutcomeTy⟩]
    ret := materializeInnerRetTy
    body :=
      .seq s100
        parserRunCatchSwitchCatchStmt
        (.ret s100 (.nullLit s100 materializeRetTy)) }

def parserRunCatchSwitchProgram : Program :=
  { funcs := [parserRunCatchSwitchFunc],
    externs := parserRunCatchSwitchExterns,
    asserts := [],
    entry := 0,
    layout := parserRunCatchSwitchLayout,
    globals := parserRunCatchSwitchGlobals,
    tables := [] }

#guard (match encodeSourceExt? parserRunCatchSwitchCtx
    parserRunCatchSwitchHarnessText with
  | some p =>
      p.funcs == [parserRunCatchSwitchFunc] &&
        p.externs == parserRunCatchSwitchExterns &&
        p.asserts.isEmpty &&
        p.entry == parserRunCatchSwitchProgram.entry &&
        p.layout == parserRunCatchSwitchProgram.layout &&
        p.globals == parserRunCatchSwitchProgram.globals &&
        p.tables == parserRunCatchSwitchProgram.tables &&
        p.exports == parserRunCatchSwitchProgram.exports
  | none => false)

theorem parserRunCatchSwitch_program_wf :
    parserRunCatchSwitchProgram.wf = true := by
  decide

/-! ## Operational proof helpers -/

private theorem runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem runTask_stmt_seq_faulted (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (f : SemFault)
    (ha : runTask p o fuel (.stmt st a) = .ex (.faulted f)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem runTask_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem runTask_stmt_decl_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt) (f : SemFault)
    (hinit : runTask p o fuel (.expr st init) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit]

private theorem runTask_stmt_block_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (st : State) (s : Span) (body : Stmt)
    (fault : SemFault)
    (hbody : runTask p o (F - 1)
        (.stmt { st with defers := [] } body) = .ex (.faulted fault)) :
    runTask p o F (.stmt st (.block s body)) = .ex (.faulted fault) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K
      (.stmt { st with defers := [] } body) = .ex (.faulted fault) := by
    simpa using hbody
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbodyK]

private theorem runTask_call_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State)
    (fn : Func) (fault : SemFault)
    (hfunc : p.func? fid = some fn)
    (hlen : args.length = fn.params.length)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams fn.params args, defers := [] }
          (Stmt.block fn.span fn.body)) = .ex (.faulted fault)) :
    runTask p o F (.call fid args st) = .run (.fault fault) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K
      (.stmt { st with env := Env.ofParams fn.params args, defers := [] }
        (Stmt.block fn.span fn.body)) = .ex (.faulted fault) := by
    simpa using hbody
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbodyK]

private theorem runTask_call_returned_errorUnion_ok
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

private theorem runTask_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s ty name)) =
      .ev (.ok (.err ty name) st) := by
  rw [runTask.eq_def]

private theorem runTask_expr_nullLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (elem : Ty) :
    runTask p o (fuel + 1) (.expr st (.nullLit s (.optional elem))) =
      .ev (.ok (.opt elem none) st) := by
  rw [runTask.eq_def]

private theorem runTask_stmt_switchStmt (p : Program) (o : ExternOracle)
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
  cases firstArm arms v with
  | some body => simp
  | none =>
      cases dflt with
      | none => simp
      | some body => simp

private theorem runTask_expr_callExtern_result (p : Program) (o : ExternOracle)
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

private theorem runTask_expr_unop_not (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (a : Expr) (b : Bool)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool b)) st)) :
    runTask p o (fuel + 1) (.expr st (.unop s ty .not a)) =
      .ev (.ok (.scalar (.bool (!b))) st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, evalUn, Val.asBool?]

private theorem parserRunCatchSwitch_firstArm_refused :
    firstArm
        [parserRunCatchSwitchRefusedArm,
         parserRunCatchSwitchRetArm 0,
         parserRunCatchSwitchRetArm 1,
         parserRunCatchSwitchRetArm 2]
        (.err scanErrorTy 3) =
      some parserRunCatchSwitchRefusedArm.2 := by
  simp [firstArm, Pat.matches, parserRunCatchSwitchRefusedArm, Val.asErr?]

private theorem parserRunCatchSwitch_firstArm_ret (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    firstArm
        [parserRunCatchSwitchRefusedArm,
         parserRunCatchSwitchRetArm 0,
         parserRunCatchSwitchRetArm 1,
         parserRunCatchSwitchRetArm 2]
        (.err scanErrorTy code) =
      some (parserRunCatchSwitchRetArm code).2 := by
  rcases hcode with rfl | rfl | rfl <;>
    simp [firstArm, Pat.matches, parserRunCatchSwitchRefusedArm,
      parserRunCatchSwitchRetArm, Val.asErr?]

private theorem parserRunCatchSwitch_firstArm_ok (payload : Val) :
    firstArm
        [parserRunCatchSwitchRefusedArm,
         parserRunCatchSwitchRetArm 0,
         parserRunCatchSwitchRetArm 1,
         parserRunCatchSwitchRetArm 2]
        (.ok scanErrorTy payload) = none := by
  simp [firstArm, Pat.matches, parserRunCatchSwitchRefusedArm,
    parserRunCatchSwitchRetArm, Val.asErr?]

private theorem parserRunCatchSwitch_runArgs_eval
    (o : ExternOracle) (st : State) (parserVal : Val) (K : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩) :
    runTask parserRunCatchSwitchProgram o (K + 2)
      (.args st [.local s100 0 parserPtrTy]) =
      .evArgs (.ok [parserVal] st) := by
  have hlocal : runTask parserRunCatchSwitchProgram o (K + 1)
      (.expr st (.local s100 0 parserPtrTy)) =
      .ev (.ok parserVal st) :=
    runTask_expr_local parserRunCatchSwitchProgram o K st s100 0 parserPtrTy
      ⟨0, parserVal, .const⟩ h0
  have hnil : runTask parserRunCatchSwitchProgram o (K + 1)
      (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil parserRunCatchSwitchProgram o K st
  exact runTask_args_cons parserRunCatchSwitchProgram o (K + 1) st
    (.local s100 0 parserPtrTy) [] parserVal st [] st hlocal hnil

private theorem parserRunCatchSwitch_runCall_eval
    (o : ExternOracle) (st : State) (parserVal : Val) (K : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (r : Except Nat (Val × Heap))
    (hcall : o.call 1000 [parserVal] st.heap = some r) :
    runTask parserRunCatchSwitchProgram o (K + 3)
        (.expr st parserRunCatchSwitchRunCall) =
      match r with
      | .ok (v, h') => .ev (.ok v { st with heap := h' })
      | .error e => .ev (.err e st) := by
  have hargs : runTask parserRunCatchSwitchProgram o (K + 2)
      (.args st [.local s100 0 parserPtrTy]) =
      .evArgs (.ok [parserVal] st) :=
    parserRunCatchSwitch_runArgs_eval o st parserVal K h0
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      have h := runTask_expr_callExtern_result parserRunCatchSwitchProgram o (K + 2)
        st st s100 1000 scanErrorTy
        [.local s100 0 parserPtrTy] [parserVal] (.ok (v, h')) hargs hcall
      simpa [parserRunCatchSwitchRunCall] using h
  | error e =>
      have h := runTask_expr_callExtern_result parserRunCatchSwitchProgram o (K + 2)
        st st s100 1000 scanErrorTy
        [.local s100 0 parserPtrTy] [parserVal] (.error e) hargs hcall
      simpa [parserRunCatchSwitchRunCall] using h

private theorem parserRunCatchSwitch_runCall_eval_none
    (o : ExternOracle) (st : State) (parserVal : Val) (K : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hcall : o.call 1000 [parserVal] st.heap = none) :
    runTask parserRunCatchSwitchProgram o (K + 3)
        (.expr st parserRunCatchSwitchRunCall) =
      .ev (.fault (.unmodeledExtern 1000)) := by
  have hargs : runTask parserRunCatchSwitchProgram o (K + 2)
      (.args st [.local s100 0 parserPtrTy]) =
      .evArgs (.ok [parserVal] st) :=
    parserRunCatchSwitch_runArgs_eval o st parserVal K h0
  rw [show parserRunCatchSwitchRunCall =
      .callExtern s100 1000 scanErrorTy
        [.local s100 0 parserPtrTy] from rfl]
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

/-! ## Run-path denotation theorems -/

theorem parserRunCatchSwitch_run_unmodeled
    (o : ExternOracle) (parserVal docVal nVal outVal : Val) (hIn : Heap)
    (hRun : o.call 1000 [parserVal] hIn = none) :
    call parserRunCatchSwitchProgram o 100 0 [parserVal, docVal, nVal, outVal]
      { initialState with heap := hIn } =
    .fault (.unmodeledExtern 1000) := by
  let st : State := { initialState with heap := hIn }
  let args : List Val := [parserVal, docVal, nVal, outVal]
  let penv : Env := Env.ofParams parserRunCatchSwitchFunc.params args
  let stEntry : State := { st with env := penv, defers := [] }
  have hpenv : penv = [⟨0, parserVal, .const⟩, ⟨1, docVal, .const⟩,
      ⟨2, nVal, .const⟩, ⟨3, outVal, .const⟩] := by
    simp [penv, args, parserRunCatchSwitchFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, parserVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hcallEntry : o.call 1000 [parserVal] stEntry.heap = none := by
    simpa [stEntry, st] using hRun
  have hrun : runTask parserRunCatchSwitchProgram o 96
      (.expr stEntry parserRunCatchSwitchRunCall) =
      .ev (.fault (.unmodeledExtern 1000)) :=
    parserRunCatchSwitch_runCall_eval_none o stEntry parserVal 93 hlook0 hcallEntry
  have hdecl : runTask parserRunCatchSwitchProgram o 97
      (.stmt stEntry parserRunCatchSwitchCatchStmt) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    have h := runTask_stmt_decl_fault parserRunCatchSwitchProgram o 96 stEntry
      s100 .const 4 scanErrorTy parserRunCatchSwitchRunCall
      parserRunCatchSwitchSwitchStmt (.unmodeledExtern 1000) hrun
    simpa [parserRunCatchSwitchCatchStmt] using h
  have hseq : runTask parserRunCatchSwitchProgram o 98
      (.stmt stEntry parserRunCatchSwitchFunc.body) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    have h := runTask_stmt_seq_faulted parserRunCatchSwitchProgram o 97 stEntry
      s100 parserRunCatchSwitchCatchStmt parserRunCatchSwitchRetNull
      (.unmodeledExtern 1000) hdecl
    simpa [parserRunCatchSwitchFunc, parserRunCatchSwitchRetNull] using h
  have hblock : runTask parserRunCatchSwitchProgram o 99
      (.stmt stEntry (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    have hb : runTask parserRunCatchSwitchProgram o 98
        (.stmt { stEntry with defers := [] } parserRunCatchSwitchFunc.body) =
        .ex (.faulted (.unmodeledExtern 1000)) := by
      simpa [stEntry] using hseq
    have h := runTask_stmt_block_faulted parserRunCatchSwitchProgram o 99
      (by decide) stEntry parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body
      (.unmodeledExtern 1000) hb
    simpa using h
  have hfunc : parserRunCatchSwitchProgram.func? 0 = some parserRunCatchSwitchFunc := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchFunc, Program.func?]
  have hlen : args.length = parserRunCatchSwitchFunc.params.length := by
    simp [args, parserRunCatchSwitchFunc]
  have hCallRun : runTask parserRunCatchSwitchProgram o 100 (.call 0 args st) =
      .run (.fault (.unmodeledExtern 1000)) := by
    have hbodyCall : runTask parserRunCatchSwitchProgram o 99
        (.stmt { st with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] }
          (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
        .ex (.faulted (.unmodeledExtern 1000)) := by
      simpa [stEntry, penv] using hblock
    exact runTask_call_faulted parserRunCatchSwitchProgram o 100 (by decide) 0 args
      st parserRunCatchSwitchFunc (.unmodeledExtern 1000) hfunc hlen hbodyCall
  have hCallRunLit : runTask parserRunCatchSwitchProgram o 100
      (.call 0 [parserVal, docVal, nVal, outVal]
        { initialState with heap := hIn }) =
      .run (.fault (.unmodeledExtern 1000)) := by
    simpa [st, args] using hCallRun
  simp only [call]
  rw [hCallRunLit]
  rfl

theorem parserRunCatchSwitch_run_success
    (o : ExternOracle) (parserVal docVal nVal outVal payload : Val)
    (hIn hR : Heap)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.ok scanErrorTy payload, hR))) :
    call parserRunCatchSwitchProgram o 100 0 [parserVal, docVal, nVal, outVal]
      { initialState with heap := hIn } =
    .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
      { initialState with heap := hR } := by
  let st : State := { initialState with heap := hIn }
  let args : List Val := [parserVal, docVal, nVal, outVal]
  let penv : Env := Env.ofParams parserRunCatchSwitchFunc.params args
  let stEntry : State := { st with env := penv, defers := [] }
  let stAfterCall : State := { stEntry with heap := hR }
  let stSw : State :=
    { stAfterCall with env := ⟨4, .ok scanErrorTy payload, .const⟩ :: stAfterCall.env }
  let vNull : Val := .opt (.ptr false sinkPyObjectTy) none
  have hpenv : penv = [⟨0, parserVal, .const⟩, ⟨1, docVal, .const⟩,
      ⟨2, nVal, .const⟩, ⟨3, outVal, .const⟩] := by
    simp [penv, args, parserRunCatchSwitchFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, parserVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hcallEntry : o.call 1000 [parserVal] stEntry.heap =
      some (.ok (.ok scanErrorTy payload, hR)) := by
    simpa [stEntry, st] using hRun
  have hrun : runTask parserRunCatchSwitchProgram o 96
      (.expr stEntry parserRunCatchSwitchRunCall) =
      .ev (.ok (.ok scanErrorTy payload) stAfterCall) := by
    have h := parserRunCatchSwitch_runCall_eval o stEntry parserVal 93 hlook0
      (.ok (.ok scanErrorTy payload, hR)) hcallEntry
    simpa [stAfterCall] using h
  have hlook4 : Env.lookup stSw.env 4 = some ⟨4, .ok scanErrorTy payload, .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut : runTask parserRunCatchSwitchProgram o 95
      (.expr stSw (.local s100 4 scanErrorTy)) =
      .ev (.ok (.ok scanErrorTy payload) stSw) :=
    runTask_expr_local parserRunCatchSwitchProgram o 94 stSw s100 4 scanErrorTy
      ⟨4, .ok scanErrorTy payload, .const⟩ hlook4
  have hfirst : firstArm
      [parserRunCatchSwitchRefusedArm,
       parserRunCatchSwitchRetArm 0,
       parserRunCatchSwitchRetArm 1,
       parserRunCatchSwitchRetArm 2]
      (.ok scanErrorTy payload) = none :=
    parserRunCatchSwitch_firstArm_ok payload
  have hswitch : runTask parserRunCatchSwitchProgram o 96
      (.stmt stSw parserRunCatchSwitchSwitchStmt) =
      .ex (.normal stSw) := by
    have h := runTask_stmt_switchStmt parserRunCatchSwitchProgram o 95 stSw s100
      (.local s100 4 scanErrorTy)
      [parserRunCatchSwitchRefusedArm, parserRunCatchSwitchRetArm 0,
       parserRunCatchSwitchRetArm 1, parserRunCatchSwitchRetArm 2]
      (some (.skip s100)) (.ok scanErrorTy payload) stSw hscrut
    have hskip : runTask parserRunCatchSwitchProgram o 95
        (.stmt stSw (.skip s100)) = .ex (.normal stSw) :=
      runTask_stmt_skip parserRunCatchSwitchProgram o 94 stSw s100
    rw [hfirst] at h
    simpa [parserRunCatchSwitchSwitchStmt, hskip] using h
  have hcatch : runTask parserRunCatchSwitchProgram o 97
      (.stmt stEntry parserRunCatchSwitchCatchStmt) =
      .ex (.normal stSw) := by
    have hbody : runTask parserRunCatchSwitchProgram o 96
        (.stmt { stAfterCall with env :=
            ⟨4, .ok scanErrorTy payload, .const⟩ :: stAfterCall.env }
          parserRunCatchSwitchSwitchStmt) =
        .ex (.normal stSw) := by
      simpa [stSw] using hswitch
    have h := runTask_stmt_decl parserRunCatchSwitchProgram o 96 stEntry s100
      .const 4 scanErrorTy parserRunCatchSwitchRunCall
      parserRunCatchSwitchSwitchStmt (.ok scanErrorTy payload) stAfterCall
      (.ex (.normal stSw)) hrun hbody
    simpa [parserRunCatchSwitchCatchStmt] using h
  have hnull : runTask parserRunCatchSwitchProgram o 96
      (.expr stSw (.nullLit s100 materializeRetTy)) =
      .ev (.ok vNull stSw) := by
    have h := runTask_expr_nullLit parserRunCatchSwitchProgram o 95 stSw s100
      (.ptr false sinkPyObjectTy)
    simpa [vNull, materializeRetTy] using h
  have hret : runTask parserRunCatchSwitchProgram o 97
      (.stmt stSw parserRunCatchSwitchRetNull) =
      .ex (.returned vNull stSw) := by
    have h := runTask_stmt_ret parserRunCatchSwitchProgram o 96 stSw s100
      (.nullLit s100 materializeRetTy) vNull stSw hnull
    simpa [parserRunCatchSwitchRetNull] using h
  have hseq : runTask parserRunCatchSwitchProgram o 98
      (.stmt stEntry parserRunCatchSwitchFunc.body) =
      .ex (.returned vNull stSw) := by
    have h := runTask_stmt_seq parserRunCatchSwitchProgram o 97 stEntry s100
      parserRunCatchSwitchCatchStmt parserRunCatchSwitchRetNull
      stSw (.ex (.returned vNull stSw)) hcatch hret
    simpa [parserRunCatchSwitchFunc, parserRunCatchSwitchRetNull] using h
  have hdefers : stSw.defers = [] := by
    simp [stSw, stAfterCall, stEntry]
  have hblock : runTask parserRunCatchSwitchProgram o 99
      (.stmt stEntry (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
      .ex (.returned vNull stSw) := by
    have hb : runTask parserRunCatchSwitchProgram o 98
        (.stmt { stEntry with defers := [] } parserRunCatchSwitchFunc.body) =
        .ex (.returned vNull stSw) := by
      simpa [stEntry] using hseq
    have h := runTask_stmt_block_returned parserRunCatchSwitchProgram o 97
      stEntry parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body
      vNull stSw hb hdefers
    simpa [stEntry, hdefers] using h
  have hfunc : parserRunCatchSwitchProgram.func? 0 = some parserRunCatchSwitchFunc := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchFunc, Program.func?]
  have hlen : args.length = parserRunCatchSwitchFunc.params.length := by
    simp [args, parserRunCatchSwitchFunc]
  have hvok : vNull.hasTy materializeRetTy = true := by
    change (materializeRetTy == materializeRetTy) = true
    exact ty_beq_self materializeRetTy
  have hnotret : vNull.hasTy (.errorUnion materializeFailErrs materializeRetTy) = false := by
    change tyEqD (Ty.optional (Ty.ptr false sinkPyObjectTy))
      (Ty.errorUnion materializeFailErrs
        (Ty.optional (Ty.ptr false sinkPyObjectTy))) = false
    rfl
  have hCallRun : runTask parserRunCatchSwitchProgram o 100 (.call 0 args st) =
      .run (.ok (.ok materializeInnerRetTy vNull)
        { stSw with env := st.env, defers := st.defers }) := by
    have hbodyCall : runTask parserRunCatchSwitchProgram o 99
        (.stmt { st with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] }
          (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
        .ex (.returned vNull stSw) := by
      simpa [stEntry, penv] using hblock
    have h := runTask_call_returned_errorUnion_ok parserRunCatchSwitchProgram o 99
      0 args st parserRunCatchSwitchFunc materializeFailErrs materializeRetTy
      vNull stSw hfunc hlen rfl hvok hnotret hbodyCall
    simpa [parserRunCatchSwitchFunc] using h
  have hCallRunLit : runTask parserRunCatchSwitchProgram o 100
      (.call 0 [parserVal, docVal, nVal, outVal]
        { initialState with heap := hIn }) =
      .run (.ok (.ok materializeInnerRetTy vNull)
        { stSw with env := st.env, defers := st.defers }) := by
    simpa [st, args] using hCallRun
  have hstate : { stSw with env := st.env, defers := st.defers } =
      { initialState with heap := hR } := by
    simp [stSw, stAfterCall, stEntry, st, initialState]
  simp only [call]
  rw [hCallRunLit, hstate]
  rfl

theorem parserRunCatchSwitch_run_error_other
    (o : ExternOracle) (parserVal docVal nVal outVal : Val) (code : Nat)
    (hIn hR : Heap)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy code, hR))) :
    call parserRunCatchSwitchProgram o 100 0 [parserVal, docVal, nVal, outVal]
      { initialState with heap := hIn } =
    .ok (.err materializeInnerRetTy code)
      { initialState with heap := hR } := by
  let st : State := { initialState with heap := hIn }
  let args : List Val := [parserVal, docVal, nVal, outVal]
  let penv : Env := Env.ofParams parserRunCatchSwitchFunc.params args
  let stEntry : State := { st with env := penv, defers := [] }
  let stAfterCall : State := { stEntry with heap := hR }
  let stSw : State :=
    { stAfterCall with env := ⟨4, .err scanErrorTy code, .const⟩ :: stAfterCall.env }
  let vFinal : Val := .err materializeInnerRetTy code
  have hpenv : penv = [⟨0, parserVal, .const⟩, ⟨1, docVal, .const⟩,
      ⟨2, nVal, .const⟩, ⟨3, outVal, .const⟩] := by
    simp [penv, args, parserRunCatchSwitchFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, parserVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hcallEntry : o.call 1000 [parserVal] stEntry.heap =
      some (.ok (.err scanErrorTy code, hR)) := by
    simpa [stEntry, st] using hRun
  have hrun : runTask parserRunCatchSwitchProgram o 96
      (.expr stEntry parserRunCatchSwitchRunCall) =
      .ev (.ok (.err scanErrorTy code) stAfterCall) := by
    have h := parserRunCatchSwitch_runCall_eval o stEntry parserVal 93 hlook0
      (.ok (.err scanErrorTy code, hR)) hcallEntry
    simpa [stAfterCall] using h
  have hlook4 : Env.lookup stSw.env 4 = some ⟨4, .err scanErrorTy code, .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut : runTask parserRunCatchSwitchProgram o 95
      (.expr stSw (.local s100 4 scanErrorTy)) =
      .ev (.ok (.err scanErrorTy code) stSw) :=
    runTask_expr_local parserRunCatchSwitchProgram o 94 stSw s100 4 scanErrorTy
      ⟨4, .err scanErrorTy code, .const⟩ hlook4
  have hfirst : firstArm
      [parserRunCatchSwitchRefusedArm,
       parserRunCatchSwitchRetArm 0,
       parserRunCatchSwitchRetArm 1,
       parserRunCatchSwitchRetArm 2]
      (.err scanErrorTy code) =
      some (parserRunCatchSwitchRetArm code).2 :=
    parserRunCatchSwitch_firstArm_ret code hcode
  let stBind5 : State :=
    { stSw with env := ⟨5, .err scanErrorTy code, .const⟩ :: stSw.env }
  have harmInit : runTask parserRunCatchSwitchProgram o 94
      (.expr stSw (.errLit s100 scanErrorTy code)) =
      .ev (.ok (.err scanErrorTy code) stSw) :=
    runTask_expr_errLit parserRunCatchSwitchProgram o 93 stSw s100 scanErrorTy code
  have harmRetExpr : runTask parserRunCatchSwitchProgram o 93
      (.expr stBind5 (.errLit s100 materializeInnerRetTy code)) =
      .ev (.ok vFinal stBind5) := by
    have h := runTask_expr_errLit parserRunCatchSwitchProgram o 92 stBind5 s100
      materializeInnerRetTy code
    simpa [vFinal] using h
  have harmRet : runTask parserRunCatchSwitchProgram o 94
      (.stmt stBind5 (.ret s100 (.errLit s100 materializeInnerRetTy code))) =
      .ex (.returned vFinal stBind5) := by
    have h := runTask_stmt_ret parserRunCatchSwitchProgram o 93 stBind5 s100
      (.errLit s100 materializeInnerRetTy code) vFinal stBind5 harmRetExpr
    simpa using h
  have harm : runTask parserRunCatchSwitchProgram o 95
      (.stmt stSw (parserRunCatchSwitchRetArm code).2) =
      .ex (.returned vFinal stBind5) := by
    have h := runTask_stmt_decl parserRunCatchSwitchProgram o 94 stSw s100
      .const 5 scanErrorTy (.errLit s100 scanErrorTy code)
      (.ret s100 (.errLit s100 materializeInnerRetTy code))
      (.err scanErrorTy code) stSw (.ex (.returned vFinal stBind5))
      harmInit harmRet
    simpa [parserRunCatchSwitchRetArm] using h
  have hswitch : runTask parserRunCatchSwitchProgram o 96
      (.stmt stSw parserRunCatchSwitchSwitchStmt) =
      .ex (.returned vFinal stBind5) := by
    have h := runTask_stmt_switchStmt parserRunCatchSwitchProgram o 95 stSw s100
      (.local s100 4 scanErrorTy)
      [parserRunCatchSwitchRefusedArm, parserRunCatchSwitchRetArm 0,
       parserRunCatchSwitchRetArm 1, parserRunCatchSwitchRetArm 2]
      (some (.skip s100)) (.err scanErrorTy code) stSw hscrut
    rw [hfirst] at h
    simpa [parserRunCatchSwitchSwitchStmt, harm] using h
  have hcatch : runTask parserRunCatchSwitchProgram o 97
      (.stmt stEntry parserRunCatchSwitchCatchStmt) =
      .ex (.returned vFinal stBind5) := by
    have hbody : runTask parserRunCatchSwitchProgram o 96
        (.stmt { stAfterCall with env :=
            ⟨4, .err scanErrorTy code, .const⟩ :: stAfterCall.env }
          parserRunCatchSwitchSwitchStmt) =
        .ex (.returned vFinal stBind5) := by
      simpa [stSw] using hswitch
    have h := runTask_stmt_decl parserRunCatchSwitchProgram o 96 stEntry s100
      .const 4 scanErrorTy parserRunCatchSwitchRunCall
      parserRunCatchSwitchSwitchStmt (.err scanErrorTy code) stAfterCall
      (.ex (.returned vFinal stBind5)) hrun hbody
    simpa [parserRunCatchSwitchCatchStmt] using h
  have hseq : runTask parserRunCatchSwitchProgram o 98
      (.stmt stEntry parserRunCatchSwitchFunc.body) =
      .ex (.returned vFinal stBind5) := by
    have h := runTask_stmt_seq_returned parserRunCatchSwitchProgram o 97 stEntry
      s100 parserRunCatchSwitchCatchStmt parserRunCatchSwitchRetNull
      vFinal stBind5 hcatch
    simpa [parserRunCatchSwitchFunc, parserRunCatchSwitchRetNull] using h
  have hdefers : stBind5.defers = [] := by
    simp [stBind5, stSw, stAfterCall, stEntry]
  have hblock : runTask parserRunCatchSwitchProgram o 99
      (.stmt stEntry (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
      .ex (.returned vFinal stBind5) := by
    have hb : runTask parserRunCatchSwitchProgram o 98
        (.stmt { stEntry with defers := [] } parserRunCatchSwitchFunc.body) =
        .ex (.returned vFinal stBind5) := by
      simpa [stEntry] using hseq
    have h := runTask_stmt_block_returned parserRunCatchSwitchProgram o 97
      stEntry parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body
      vFinal stBind5 hb hdefers
    simpa [stEntry, hdefers] using h
  have hfunc : parserRunCatchSwitchProgram.func? 0 = some parserRunCatchSwitchFunc := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchFunc, Program.func?]
  have hlen : args.length = parserRunCatchSwitchFunc.params.length := by
    simp [args, parserRunCatchSwitchFunc]
  have hty : vFinal.hasTy parserRunCatchSwitchFunc.ret = true := by
    change (materializeInnerRetTy == materializeInnerRetTy) = true
    exact ty_beq_self materializeInnerRetTy
  have hCallRun : runTask parserRunCatchSwitchProgram o 100 (.call 0 args st) =
      .run (.ok vFinal
        { stBind5 with env := st.env, defers := st.defers }) := by
    have hbodyCall : runTask parserRunCatchSwitchProgram o 99
        (.stmt { st with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] }
          (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
        .ex (.returned vFinal stBind5) := by
      simpa [stEntry, penv] using hblock
    have h := runTask_call_returned parserRunCatchSwitchProgram o 99 0 args st
      parserRunCatchSwitchFunc vFinal stBind5 hfunc hlen hbodyCall hty
    simpa using h
  have hCallRunLit : runTask parserRunCatchSwitchProgram o 100
      (.call 0 [parserVal, docVal, nVal, outVal]
        { initialState with heap := hIn }) =
      .run (.ok vFinal
        { stBind5 with env := st.env, defers := st.defers }) := by
    simpa [st, args] using hCallRun
  have hstate : { stBind5 with env := st.env, defers := st.defers } =
      { initialState with heap := hR } := by
    simp [stBind5, stSw, stAfterCall, stEntry, st, initialState]
  simp only [call]
  rw [hCallRunLit, hstate]
  rfl

#print axioms parserRunCatchSwitchPins_count
#print axioms parserRunCatchSwitchPins_digests
#print axioms parserRunCatchSwitch_program_wf
#print axioms parserRunCatchSwitch_run_unmodeled
#print axioms parserRunCatchSwitch_run_success
#print axioms parserRunCatchSwitch_run_error_other

/-! ## Generic Refused-arm denotation helpers -/

/-- Canonical initialized `sink.Outcome` record allocation at byte base `base`. -/
def csOutcomeAllocAt (base status reason offset : Nat) : Alloc :=
  { extent := base + 24,
    bytes := fun j =>
      if base ≤ j ∧ j < base + 8 then
        UInt8.ofNat (Nat.shiftRight status (8 * (j - base)))
      else if base + 8 ≤ j ∧ j < base + 16 then
        UInt8.ofNat (Nat.shiftRight reason (8 * (j - (base + 8))))
      else if base + 16 ≤ j ∧ j < base + 24 then
        UInt8.ofNat (Nat.shiftRight offset (8 * (j - (base + 16))))
      else 0,
    init := fun j => decide (base ≤ j ∧ j < base + 24) }

/-- Canonical `sink.Outcome` allocation at byte base `0`. -/
def csOutcomeAlloc (status reason offset : Nat) : Alloc :=
  csOutcomeAllocAt 0 status reason offset

/-- Heap holding the canonical `sink.Outcome` allocation at `alloc`. -/
def csOutcomeHeap (alloc status reason offset : Nat) : Heap :=
  Heap.empty.setAlloc alloc (csOutcomeAlloc status reason offset)

/-- The three outcome fields read back through the heap layout. -/
def csOutcomeAt (d : PtrDesc) (h : Heap) (status reason offset : Nat) : Prop :=
  readPtrField? parserRunCatchSwitchProgram d sinkOutcomeTy "status" h =
    .ok (.scalar (.int false 64 status)) ∧
  readPtrField? parserRunCatchSwitchProgram d sinkOutcomeTy "reason" h =
    .ok (.scalar (.int false 64 reason)) ∧
  readPtrField? parserRunCatchSwitchProgram d sinkOutcomeTy "offset" h =
    .ok (.scalar (.int false 64 offset))

/-- The outer guard `parser.saw_high or !isAscii(doc, n)` is true, either by
short-circuiting on `saw_high = true` or through a heap-preserving `isAscii`
returning `false`. -/
def csOuterGuardTrue (o : ExternOracle) (dP : PtrDesc)
    (docVal nVal : Val) (hR : Heap) : Prop :=
  readPtrField? parserRunCatchSwitchProgram dP parserTy "saw_high" hR =
    .ok (.scalar (.bool true)) ∨
  (readPtrField? parserRunCatchSwitchProgram dP parserTy "saw_high" hR =
    .ok (.scalar (.bool false)) ∧
   o.call 1001 [docVal, nVal] hR =
    some (.ok (.scalar (.bool false), hR)))

/-- A read of one field of `parser.refusal` through its containing `Parser`
allocation on heap `h`. -/
def csRefusalField (dP : PtrDesc) (h : Heap) (name : String) (v : Val) : Prop :=
  ∃ rfields : List (String × Val),
    readPtrField? parserRunCatchSwitchProgram dP parserTy "refusal" h =
      .ok (.strct refusalTy rfields) ∧
    lookupPair? rfields name = some v

/-- Final outcome heap for the depth branch: status and offset are written and
the initial reason slot is preserved. -/
def csDepthTrueHeap (h : Heap) (d : PtrDesc) (status offset : Nat) : Heap :=
  materializeHeapWrite
    (materializeHeapWrite h d.alloc d.offset status 8)
    d.alloc (d.offset + 16) offset 8

private theorem cs_env_lookup_skip (b : Binding) (bs : Env) (x : LocalId)
    (b' : Binding) (hne : b.id ≠ x) (h : Env.lookup bs x = some b') :
    Env.lookup (b :: bs) x = some b' := by
  simp [Env.lookup, hne, h]

private theorem cs_runTask_stmt_seq_errored (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (code : Nat) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.errored code st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.errored code st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem cs_runTask_stmt_block_errored (p : Program) (o : ExternOracle)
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

private theorem cs_runTask_call_errored (p : Program) (o : ExternOracle)
    (fuel : Nat) (fid : Nat) (args : List Val) (st : State) (f : Func)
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
  simp [hfunc, hlen, hret, hcontains, TaskRes.asExit, hbody]

private theorem cs_runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr) (t e : Stmt)
    (st1 : State) (r : TaskRes)
    (hc : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hb : runTask p o fuel (.stmt st1 t) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hc, Val.asBool?, hb]

private theorem cs_runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr) (t e : Stmt)
    (st1 : State) (r : TaskRes)
    (hc : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st1))
    (hb : runTask p o fuel (.stmt st1 e) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hc, Val.asBool?, hb]

private theorem cs_runTask_stmt_ite_errored (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr) (t e : Stmt)
    (code : Nat) (st1 : State)
    (hc : runTask p o fuel (.expr st cond) = .ev (.err code st1)) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) =
      .ex (.errored code st1) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hc]

private theorem cs_runTask_stmt_ite_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr) (t e : Stmt)
    (f : SemFault)
    (hc : runTask p o fuel (.expr st cond) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hc]

private theorem cs_runTask_expr_binop_or_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (a b : Expr)
    (st1 : State)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool true)) st1)) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .or a b)) =
      .ev (.ok (.scalar (.bool true)) st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?]

private theorem cs_runTask_expr_binop_or_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (a b : Expr)
    (st1 st2 : State) (bval : Bool)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool false)) st1))
    (hb : runTask p o fuel (.expr st1 b) =
      .ev (.ok (.scalar (.bool bval)) st2)) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .or a b)) =
      .ev (.ok (.scalar (.bool bval)) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?, hb]

private theorem cs_runTask_expr_binop_or_false_fault
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (s : Span) (ty : Ty) (a b : Expr) (st1 : State) (f : SemFault)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool false)) st1))
    (hb : runTask p o fuel (.expr st1 b) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .or a b)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?, hb]

private theorem cs_runTask_expr_unop_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (op : UnOp) (a : Expr)
    (f : SemFault)
    (ha : runTask p o fuel (.expr st a) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.unop s ty op a)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

private theorem cs_runTask_expr_unop_errored (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (op : UnOp) (a : Expr)
    (code : Nat) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.err code st1)) :
    runTask p o (fuel + 1) (.expr st (.unop s ty op a)) =
      .ev (.err code st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

private theorem cs_runTask_expr_unop_not_at (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty) (a : Expr) (b : Bool)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool b)) st1)) :
    runTask p o (fuel + 1) (.expr st (.unop s ty .not a)) =
      .ev (.ok (.scalar (.bool (!b))) st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, evalUn, Val.asBool?]

private theorem cs_runTask_expr_tryE_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a : Expr) (f : SemFault)
    (ha : runTask p o fuel (.expr st a) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

private theorem cs_runTask_expr_tryE_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a : Expr) (t : Ty) (x : Val)
    (h : runTask p o fuel (.expr st a) = .ev (.ok (.ok t x) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.ok x st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem cs_runTask_expr_tryE_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a : Expr) (t : Ty) (code : Nat)
    (h : runTask p o fuel (.expr st a) = .ev (.ok (.err t code) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem cs_runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (to : Ty)
    (a : Expr) (va v : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st))
    (hcast : evalCast k to va = .ok v) :
    runTask p o (fuel + 1) (.expr st (.cast s k to a)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hcast]

private theorem cs_runTask_expr_field_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty) (base : Expr)
    (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hread : readPtrField? p d elemTy name st1.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem cs_runTask_expr_field_val (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty) (base : Expr)
    (name : String) (v fv : Val)
    (hbase : runTask p o fuel (.expr st base) = .ev (.ok v st1))
    (hfield : v.field? name = some fv) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok fv st1) := by
  rw [runTask.eq_def]
  cases v with
  | strct t fields =>
      have hf : lookupPair? fields name = some fv := by
        simpa [Val.field?] using hfield
      simp only [evalThen, TaskRes.asEval, hbase, Val.field?]
      rw [hf]
  | scalar sv =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | slice d e =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | manyPtr d e =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | singlePtr d e =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | opt e vo =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | array e xs =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | vector e xs =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | err t n =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | ok t v0 =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | enum t vn n =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield
  | fnPtr t fid =>
      simp [evalThen, TaskRes.asEval, hbase, Val.field?] at hfield

private theorem cs_runTask_stmt_storeField_ptr (p : Program) (o : ExternOracle)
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

private theorem cs_runTask_stmt_storeField_fault_rhs
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (s : Span) (base : Expr) (field : String) (rhs : Expr)
    (v : Val) (st1 : State) (f : SemFault)
    (hbase : runTask p o fuel (.expr st base) = .ev (.ok v st1))
    (hrhs : runTask p o fuel (.expr st1 rhs) = .ev (.fault f)) :
    runTask p o (fuel + 1)
        (.stmt st (.storeField s base field rhs)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hrhs]

private theorem cs_runTask_stmt_storeField_errored_rhs
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (s : Span) (base : Expr) (field : String) (rhs : Expr)
    (v : Val) (st1 : State) (code : Nat) (st2 : State)
    (hbase : runTask p o fuel (.expr st base) = .ev (.ok v st1))
    (hrhs : runTask p o fuel (.expr st1 rhs) = .ev (.err code st2)) :
    runTask p o (fuel + 1)
        (.stmt st (.storeField s base field rhs)) =
      .ex (.errored code st2) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hrhs]

private theorem cs_runTask_args_two_locals
    (p : Program) (o : ExternOracle) (F : Nat) (st : State)
    (s : Span) (x1 x2 : LocalId) (ty1 ty2 : Ty)
    (b1 b2 : Binding) (v1 v2 : Val)
    (h1 : Env.lookup st.env x1 = some b1) (hv1 : b1.val = v1)
    (h2 : Env.lookup st.env x2 = some b2) (hv2 : b2.val = v2) :
    runTask p o (F + 3)
        (.args st [.local s x1 ty1, .local s x2 ty2]) =
      .evArgs (.ok [v1, v2] st) := by
  have he2 : runTask p o (F + 1) (.expr st (.local s x2 ty2)) =
      .ev (.ok v2 st) := by
    simpa [hv2] using runTask_expr_local p o F st s x2 ty2 b2 h2
  have hnil : runTask p o (F + 1) (.args st []) =
      .evArgs (.ok [] st) :=
    runTask_args_nil p o F st
  have hcons2 : runTask p o (F + 2)
      (.args st [.local s x2 ty2]) =
      .evArgs (.ok [v2] st) :=
    runTask_args_cons p o (F + 1) st (.local s x2 ty2) [] v2 st [] st
      he2 hnil
  have he1 : runTask p o (F + 2) (.expr st (.local s x1 ty1)) =
      .ev (.ok v1 st) := by
    simpa [hv1] using runTask_expr_local p o (F + 1) st s x1 ty1 b1 h1
  exact runTask_args_cons p o (F + 2) st (.local s x1 ty1)
    [.local s x2 ty2] v1 st [v2] st he1 hcons2

private theorem cs_runTask_expr_callExtern_two_locals
    (p : Program) (o : ExternOracle) (F : Nat) (st : State)
    (s : Span) (fid : Nat) (ty : Ty) (x1 x2 : LocalId)
    (ty1 ty2 : Ty) (b1 b2 : Binding) (v1 v2 : Val)
    (r : Except Nat (Val × Heap))
    (h1 : Env.lookup st.env x1 = some b1) (hv1 : b1.val = v1)
    (h2 : Env.lookup st.env x2 = some b2) (hv2 : b2.val = v2)
    (hcall : o.call fid [v1, v2] st.heap = some r) :
    runTask p o (F + 4)
        (.expr st (.callExtern s fid ty
          [.local s x1 ty1, .local s x2 ty2])) =
      match r with
      | .ok (v, h') => .ev (.ok v { st with heap := h' })
      | .error e => .ev (.err e st) := by
  have hargs := cs_runTask_args_two_locals p o F st s x1 x2 ty1 ty2
    b1 b2 v1 v2 h1 hv1 h2 hv2
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      have hh := runTask_expr_callExtern_result p o (F + 3) st st s fid ty
        [.local s x1 ty1, .local s x2 ty2] [v1, v2]
        (.ok (v, h')) hargs hcall
      simpa using hh
  | error e =>
      have hh := runTask_expr_callExtern_result p o (F + 3) st st s fid ty
        [.local s x1 ty1, .local s x2 ty2] [v1, v2]
        (.error e) hargs hcall
      simpa using hh

private theorem cs_runTask_expr_callExtern_two_locals_none
    (p : Program) (o : ExternOracle) (F : Nat) (st : State)
    (s : Span) (fid : Nat) (ty : Ty) (x1 x2 : LocalId)
    (ty1 ty2 : Ty) (b1 b2 : Binding) (v1 v2 : Val)
    (h1 : Env.lookup st.env x1 = some b1) (hv1 : b1.val = v1)
    (h2 : Env.lookup st.env x2 = some b2) (hv2 : b2.val = v2)
    (hcall : o.call fid [v1, v2] st.heap = none) :
    runTask p o (F + 4)
        (.expr st (.callExtern s fid ty
          [.local s x1 ty1, .local s x2 ty2])) =
      .ev (.fault (.unmodeledExtern fid)) := by
  have hargs := cs_runTask_args_two_locals p o F st s x1 x2 ty1 ty2
    b1 b2 v1 v2 h1 hv1 h2 hv2
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem csRuntime_lookup_ne (h : Heap) (id base v n id' : Nat)
    (hne : id' ≠ id) :
    (materializeHeapWrite h id base v n).lookup id' = h.lookup id' := by
  unfold materializeHeapWrite
  cases h.lookup id with
  | none => rfl
  | some a =>
      simp [Heap.setAlloc, Heap.lookup, hne]

private theorem csHeapWrite_lookup_exact (h : Heap) (id base v n : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) :
    (materializeHeapWrite h id base v n).lookup id =
      some { a with
        bytes := fun j =>
          if j < base + n ∧ base ≤ j then
            UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
          else a.bytes j
        init := fun j =>
          if j < base + n ∧ base ≤ j then true else a.init j } := by
  simp only [Heap.lookup] at hlook
  simp [materializeHeapWrite, hlook, Heap.setAlloc, Heap.lookup]

private theorem csHeapWrite_lookup_some (h : Heap) (id : Nat)
    (base v n : Nat) (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (materializeHeapWrite h id base v n).lookup id = some a' ∧
      a'.extent = a.extent := by
  let a' : Alloc :=
    { a with
      bytes := fun j =>
        if j < base + n ∧ base ≤ j then
          UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
        else a.bytes j
      init := fun j =>
        if j < base + n ∧ base ≤ j then true else a.init j }
  simp only [Heap.lookup] at hlook
  refine ⟨a', ?_, rfl⟩
  simp [materializeHeapWrite, hlook, a', Heap.setAlloc, Heap.lookup]

private theorem cs_writeVal_u64 (h : Heap) (id base val : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (materializeHeapWrite h id base val 8) := by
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
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h id a hlook base val 8 0
    (by omega)]
  simp [materializeHeapWrite, hlook]

private theorem cs_storePtrField_status (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false) (hbound : d.offset + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? parserRunCatchSwitchProgram d sinkOutcomeTy "status"
        (.scalar (.int false 64 val)) h =
      .ok (materializeHeapWrite h d.alloc d.offset val 8) := by
  have hw := cs_writeVal_u64 h d.alloc d.offset val a hlook hval hbound
  simp [storePtrField?, parserRunCatchSwitchProgram, parserRunCatchSwitchLayout,
    parserErrorLayout, materializeOutcomeLayout, sinkOutcomeTy,
    LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, hconst]
  rw [hw]

private theorem cs_storePtrField_reason (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false)
    (hbound : (d.offset + 8) + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? parserRunCatchSwitchProgram d sinkOutcomeTy "reason"
        (.scalar (.int false 64 val)) h =
      .ok (materializeHeapWrite h d.alloc (d.offset + 8) val 8) := by
  have hw := cs_writeVal_u64 h d.alloc (d.offset + 8) val a hlook hval hbound
  simp [storePtrField?, parserRunCatchSwitchProgram, parserRunCatchSwitchLayout,
    parserErrorLayout, materializeOutcomeLayout, sinkOutcomeTy,
    LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, hconst]
  rw [hw]

private theorem cs_storePtrField_offset (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false)
    (hbound : (d.offset + 16) + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? parserRunCatchSwitchProgram d sinkOutcomeTy "offset"
        (.scalar (.int false 64 val)) h =
      .ok (materializeHeapWrite h d.alloc (d.offset + 16) val 8) := by
  have hw := cs_writeVal_u64 h d.alloc (d.offset + 16) val a hlook hval hbound
  simp [storePtrField?, parserRunCatchSwitchProgram, parserRunCatchSwitchLayout,
    parserErrorLayout, materializeOutcomeLayout, sinkOutcomeTy,
    LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, hconst]
  rw [hw]

private theorem cs_bytesNat_of_shiftBytes (a : Alloc) (base v : Nat) :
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

private theorem cs_bytesNat_eq_of_shift8 (a : Alloc) (base v : Nat)
    (h : ∀ j, j < 8 → a.bytes (base + j) =
      UInt8.ofNat (Nat.shiftRight v (8 * j)))
    (hv : v < 2 ^ 64) :
    Ptr.bytesNat a base 8 = v := by
  have hh := cs_bytesNat_of_shiftBytes a base v 8 h
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hv] at hh
  exact hh

private theorem cs_uninit_none_of_readable_range (a : Alloc) (base n : Nat)
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      simp only [Ptr.uninit?, hk]
      exact ih base (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem cs_readVal_u64_at (h : Heap) (alloc off val : Nat) (a : Alloc)
    (ic : Bool)
    (hlook : h.lookup alloc = some a)
    (hbound : off + 8 ≤ a.extent)
    (hreadable : ∀ j, j < 8 → a.readable (off + j) = true)
    (hbytes : Ptr.bytesNat a off 8 = val)
    (hval : val < 2 ^ 64) :
    PtrOps.readVal?
        { alloc := alloc, offset := off, elem := .u64, isConst := ic,
          many := false } Ty.u64 h 0 =
      .ok (.scalar (.int false 64 val)) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := off, elem := .u64, isConst := ic,
      many := false }
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have huninit := cs_uninit_none_of_readable_range a off 8 hreadable
  have hle : decide (off + 8 ≤ a.extent) = true := decide_eq_true hbound
  have hfault : Ptr.readFault? fd h 0 = none := by
    unfold Ptr.readFault?
    simp [fd, hlook, hcore, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok val := by
    unfold Ptr.read?
    simp [fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? Ty.u64 val =
      some (.scalar (.int false 64 val)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64, hval]
  unfold PtrOps.readVal?
  simp [fd, Ty.u64, Ty.byteSize?, hcore, hread, hof]

private theorem cs_readPtrField_u64_at
    (p : Program) (d : PtrDesc) (sn : String) (ext : Bool)
    (fts : List (String × Ty)) (entry : LayoutEntry) (name : String)
    (h : Heap) (a : Alloc) (off val : Nat)
    (hlayout : p.layout.lookup sn = some entry)
    (hfield : lookupPair? fts name = some Ty.u64)
    (hoff : lookupPair? entry.offsets name = some off)
    (hoffSize : off + 8 ≤ entry.size)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + off + 8 ≤ a.extent)
    (hreadable : ∀ j, j < 8 → a.readable (d.offset + off + j) = true)
    (hbytes : Ptr.bytesNat a (d.offset + off) 8 = val)
    (hval : val < 2 ^ 64) :
    readPtrField? p d (.strct sn ext fts) name h =
      .ok (.scalar (.int false 64 val)) := by
  let fd : PtrDesc :=
    { alloc := d.alloc, offset := d.offset + off, elem := .u64,
      isConst := d.isConst, many := false }
  have hvalRead : PtrOps.readVal? fd Ty.u64 h 0 =
      .ok (.scalar (.int false 64 val)) :=
    cs_readVal_u64_at h d.alloc (d.offset + off) val a d.isConst hlook
      hbound hreadable hbytes hval
  unfold readPtrField?
  simp [hfield, hlayout, hoff, hoffSize, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, fd, hvalRead]

private theorem cs_readable_of_init (a : Alloc) (i : Nat)
    (hi : i < a.extent) (hinit : a.init i = true) :
    a.readable i = true := by
  unfold Alloc.readable Alloc.inBounds
  simp [hi, hinit]

private theorem cs_readOutcome_u64
    (d : PtrDesc) (field : String) (off val : Nat)
    (h : Heap) (aF : Alloc)
    (hlook : h.lookup d.alloc = some aF)
    (hbound : d.offset + off + 8 ≤ aF.extent)
    (hreadable : ∀ k, k < 8 → aF.readable (d.offset + off + k) = true)
    (hbytes : Ptr.bytesNat aF (d.offset + off) 8 = val)
    (hval : val < 2 ^ 64)
    (hfield : lookupPair? [("status", Ty.u64), ("reason", Ty.u64),
      ("offset", Ty.u64)] field = some Ty.u64)
    (hoff : lookupPair? [("status", 0), ("reason", 8), ("offset", 16)]
      field = some off)
    (hoffSize : off + 8 ≤ 24) :
    readPtrField? parserRunCatchSwitchProgram d sinkOutcomeTy field h =
      .ok (.scalar (.int false 64 val)) := by
  have hlayout : parserRunCatchSwitchProgram.layout.lookup "Outcome" =
      some ⟨24, [("status", 0), ("reason", 8), ("offset", 16)]⟩ := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchLayout,
      parserErrorLayout, materializeOutcomeLayout, LayoutTable.lookup,
      lookupPair?]
  have hread := cs_readPtrField_u64_at parserRunCatchSwitchProgram d
    "Outcome" true
    [("status", Ty.u64), ("reason", Ty.u64), ("offset", Ty.u64)]
    ⟨24, [("status", 0), ("reason", 8), ("offset", 16)]⟩ field h aF off val
    hlayout hfield hoff hoffSize hlook hbound hreadable hbytes hval
  simpa [sinkOutcomeTy] using hread

private theorem cs_outcomeAt_of_facts
    (d : PtrDesc) (h : Heap) (aF : Alloc)
    (status reason offset : Nat)
    (hlook : h.lookup d.alloc = some aF)
    (hext : d.offset + 24 ≤ aF.extent)
    (hSbytes : ∀ k, k < 8 → aF.bytes (d.offset + k) =
      UInt8.ofNat (Nat.shiftRight status (8 * k)))
    (hSinit : ∀ k, k < 8 → aF.init (d.offset + k) = true)
    (hRbytes : ∀ k, k < 8 → aF.bytes (d.offset + 8 + k) =
      UInt8.ofNat (Nat.shiftRight reason (8 * k)))
    (hRinit : ∀ k, k < 8 → aF.init (d.offset + 8 + k) = true)
    (hObytes : ∀ k, k < 8 → aF.bytes (d.offset + 16 + k) =
      UInt8.ofNat (Nat.shiftRight offset (8 * k)))
    (hOinit : ∀ k, k < 8 → aF.init (d.offset + 16 + k) = true)
    (hs : status < 2 ^ 64) (hr : reason < 2 ^ 64)
    (ho : offset < 2 ^ 64) :
    csOutcomeAt d h status reason offset := by
  refine ⟨?_, ?_, ?_⟩
  · apply cs_readOutcome_u64 d "status" 0 status h aF hlook (by omega)
    · intro k hk
      exact cs_readable_of_init aF (d.offset + k) (by omega) (hSinit k hk)
    · exact cs_bytesNat_eq_of_shift8 aF d.offset status hSbytes hs
    · exact hs
    · simp [lookupPair?]
    · simp [lookupPair?]
    · decide
  · apply cs_readOutcome_u64 d "reason" 8 reason h aF hlook (by omega)
    · intro k hk
      exact cs_readable_of_init aF (d.offset + 8 + k) (by omega)
        (hRinit k hk)
    · exact cs_bytesNat_eq_of_shift8 aF (d.offset + 8) reason hRbytes hr
    · exact hr
    · simp [lookupPair?]
    · simp [lookupPair?]
    · decide
  · apply cs_readOutcome_u64 d "offset" 16 offset h aF hlook (by omega)
    · intro k hk
      exact cs_readable_of_init aF (d.offset + 16 + k) (by omega)
        (hOinit k hk)
    · exact cs_bytesNat_eq_of_shift8 aF (d.offset + 16) offset hObytes ho
    · exact ho
    · simp [lookupPair?]
    · simp [lookupPair?]
    · decide

private theorem cs_materializeOutcomeHeap_facts
    (h : Heap) (d : PtrDesc) (status reason offset : Nat) (a : Alloc)
    (hlook : h.lookup d.alloc = some a) :
    ∃ aF, (materializeOutcomeHeap h d status reason offset).lookup d.alloc =
        some aF ∧
      aF.extent = a.extent ∧
      (∀ k, k < 8 → aF.bytes (d.offset + k) =
        UInt8.ofNat (Nat.shiftRight status (8 * k))) ∧
      (∀ k, k < 8 → aF.init (d.offset + k) = true) ∧
      (∀ k, k < 8 → aF.bytes (d.offset + 8 + k) =
        UInt8.ofNat (Nat.shiftRight reason (8 * k))) ∧
      (∀ k, k < 8 → aF.init (d.offset + 8 + k) = true) ∧
      (∀ k, k < 8 → aF.bytes (d.offset + 16 + k) =
        UInt8.ofNat (Nat.shiftRight offset (8 * k))) ∧
      (∀ k, k < 8 → aF.init (d.offset + 16 + k) = true) := by
  let a1 : Alloc :=
    { a with
      bytes := fun j =>
        if j < d.offset + 8 ∧ d.offset ≤ j then
          UInt8.ofNat (Nat.shiftRight status (8 * (j - d.offset)))
        else a.bytes j
      init := fun j =>
        if j < d.offset + 8 ∧ d.offset ≤ j then true else a.init j }
  have hl1 : (materializeHeapWrite h d.alloc d.offset status 8).lookup
      d.alloc = some a1 := by
    simpa [a1] using csHeapWrite_lookup_exact h d.alloc d.offset status 8 a hlook
  let a2 : Alloc :=
    { a1 with
      bytes := fun j =>
        if j < (d.offset + 8) + 8 ∧ d.offset + 8 ≤ j then
          UInt8.ofNat (Nat.shiftRight reason (8 * (j - (d.offset + 8))))
        else a1.bytes j
      init := fun j =>
        if j < (d.offset + 8) + 8 ∧ d.offset + 8 ≤ j then true
        else a1.init j }
  have hl2 :
      (materializeHeapWrite
        (materializeHeapWrite h d.alloc d.offset status 8)
        d.alloc (d.offset + 8) reason 8).lookup d.alloc = some a2 := by
    simpa [a2] using csHeapWrite_lookup_exact
      (materializeHeapWrite h d.alloc d.offset status 8) d.alloc
      (d.offset + 8) reason 8 a1 hl1
  let a3 : Alloc :=
    { a2 with
      bytes := fun j =>
        if j < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ j then
          UInt8.ofNat (Nat.shiftRight offset (8 * (j - (d.offset + 16))))
        else a2.bytes j
      init := fun j =>
        if j < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ j then true
        else a2.init j }
  have hl3 : (materializeOutcomeHeap h d status reason offset).lookup
      d.alloc = some a3 := by
    have h3 := csHeapWrite_lookup_exact
      (materializeHeapWrite
        (materializeHeapWrite h d.alloc d.offset status 8)
        d.alloc (d.offset + 8) reason 8)
      d.alloc (d.offset + 16) offset 8 a2 hl2
    simpa [materializeOutcomeHeap, a3] using h3
  refine ⟨a3, hl3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a3, a2, a1]
  · intro k hk
    have h3 : ¬ (d.offset + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + k) := by omega
    have h2 : ¬ (d.offset + k < (d.offset + 8) + 8 ∧
        d.offset + 8 ≤ d.offset + k) := by omega
    have h1 : d.offset + k < d.offset + 8 ∧ d.offset ≤ d.offset + k := by omega
    have hsub : d.offset + k - d.offset = k := by omega
    simp only [a3, a2, a1]
    rw [if_neg h3, if_neg h2, if_pos h1, hsub]
  · intro k hk
    have h3 : ¬ (d.offset + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + k) := by omega
    have h2 : ¬ (d.offset + k < (d.offset + 8) + 8 ∧
        d.offset + 8 ≤ d.offset + k) := by omega
    have h1 : d.offset + k < d.offset + 8 ∧ d.offset ≤ d.offset + k := by omega
    simp only [a3, a2, a1]
    rw [if_neg h3, if_neg h2, if_pos h1]
  · intro k hk
    have h3 : ¬ (d.offset + 8 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 8 + k) := by omega
    have h2 : d.offset + 8 + k < (d.offset + 8) + 8 ∧
        d.offset + 8 ≤ d.offset + 8 + k := by omega
    have hsub : d.offset + 8 + k - (d.offset + 8) = k := by omega
    simp only [a3, a2, a1]
    rw [if_neg h3, if_pos h2, hsub]
  · intro k hk
    have h3 : ¬ (d.offset + 8 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 8 + k) := by omega
    have h2 : d.offset + 8 + k < (d.offset + 8) + 8 ∧
        d.offset + 8 ≤ d.offset + 8 + k := by omega
    simp only [a3, a2, a1]
    rw [if_neg h3, if_pos h2]
  · intro k hk
    have h3 : d.offset + 16 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 16 + k := by omega
    have hsub : d.offset + 16 + k - (d.offset + 16) = k := by omega
    simp only [a3, a2, a1]
    rw [if_pos h3, hsub]
  · intro k hk
    have h3 : d.offset + 16 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 16 + k := by omega
    simp only [a3, a2, a1]
    rw [if_pos h3]

private theorem cs_outcomeAt_materializeOutcomeHeap
    (h : Heap) (d : PtrDesc) (status reason offset : Nat) (a : Alloc)
    (hlook : h.lookup d.alloc = some a)
    (hbound0 : d.offset + 24 ≤ a.extent)
    (hs : status < 2 ^ 64) (hr : reason < 2 ^ 64)
    (ho : offset < 2 ^ 64) :
    csOutcomeAt d (materializeOutcomeHeap h d status reason offset)
      status reason offset := by
  obtain ⟨aF, hlookF, hext, hSb, hSi, hRb, hRi, hOb, hOi⟩ :=
    cs_materializeOutcomeHeap_facts h d status reason offset a hlook
  exact cs_outcomeAt_of_facts d _ aF status reason offset hlookF
    (by omega) hSb hSi hRb hRi hOb hOi hs hr ho

private theorem csOutcomeAllocAt_reason_bytes
    (base s r o k : Nat) (hk : k < 8) :
    (csOutcomeAllocAt base s r o).bytes (base + 8 + k) =
      UInt8.ofNat (Nat.shiftRight r (8 * k)) := by
  have h1 : ¬ (base ≤ base + 8 + k ∧ base + 8 + k < base + 8) := by omega
  have h2 : base + 8 ≤ base + 8 + k ∧ base + 8 + k < base + 16 := by omega
  have hsub : base + 8 + k - (base + 8) = k := by omega
  simp [csOutcomeAllocAt, h1, h2, hsub]

private theorem csOutcomeAllocAt_reason_init
    (base s r o k : Nat) (hk : k < 8) :
    (csOutcomeAllocAt base s r o).init (base + 8 + k) = true := by
  have hcond : base ≤ base + 8 + k ∧ base + 8 + k < base + 24 := by omega
  simp [csOutcomeAllocAt, hcond]

private theorem csDepthTrueHeap_outcomeAt
    (h : Heap) (d : PtrDesc) (initS initR initO status off : Nat)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hcanon : a = csOutcomeAllocAt d.offset initS initR initO)
    (hs : status < 2 ^ 64) (hr : initR < 2 ^ 64)
    (ho : off < 2 ^ 64) :
    csOutcomeAt d (csDepthTrueHeap h d status off) status initR off := by
  rw [hcanon] at hlook
  let a0 : Alloc := csOutcomeAllocAt d.offset initS initR initO
  have hlook0 : h.lookup d.alloc = some a0 := by
    simpa [a0] using hlook
  let a1 : Alloc :=
    { a0 with
      bytes := fun j =>
        if j < d.offset + 8 ∧ d.offset ≤ j then
          UInt8.ofNat (Nat.shiftRight status (8 * (j - d.offset)))
        else a0.bytes j
      init := fun j =>
        if j < d.offset + 8 ∧ d.offset ≤ j then true else a0.init j }
  have hl1 : (materializeHeapWrite h d.alloc d.offset status 8).lookup
      d.alloc = some a1 := by
    simpa [a1] using csHeapWrite_lookup_exact h d.alloc d.offset status 8 a0 hlook0
  let a2 : Alloc :=
    { a1 with
      bytes := fun j =>
        if j < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ j then
          UInt8.ofNat (Nat.shiftRight off (8 * (j - (d.offset + 16))))
        else a1.bytes j
      init := fun j =>
        if j < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ j then true
        else a1.init j }
  have hl2 : (csDepthTrueHeap h d status off).lookup d.alloc = some a2 := by
    have h2 := csHeapWrite_lookup_exact
      (materializeHeapWrite h d.alloc d.offset status 8)
      d.alloc (d.offset + 16) off 8 a1 hl1
    simpa [csDepthTrueHeap, a2] using h2
  have hext : d.offset + 24 ≤ a2.extent := by
    simp [a2, a1, a0, csOutcomeAllocAt]
  refine cs_outcomeAt_of_facts d _ a2 status initR off hl2 hext ?_ ?_ ?_ ?_ ?_ ?_
    hs hr ho
  · intro k hk
    have h3 : ¬ (d.offset + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + k) := by omega
    have h1 : d.offset + k < d.offset + 8 ∧ d.offset ≤ d.offset + k := by omega
    have hsub : d.offset + k - d.offset = k := by omega
    simp only [a2, a1, a0, csOutcomeAllocAt]
    rw [if_neg h3, if_pos h1, hsub]
  · intro k hk
    have h3 : ¬ (d.offset + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + k) := by omega
    have h1 : d.offset + k < d.offset + 8 ∧ d.offset ≤ d.offset + k := by omega
    simp only [a2, a1, a0, csOutcomeAllocAt]
    rw [if_neg h3, if_pos h1]
  · intro k hk
    have h3 : ¬ (d.offset + 8 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 8 + k) := by omega
    have h1 : ¬ (d.offset + 8 + k < d.offset + 8 ∧
        d.offset ≤ d.offset + 8 + k) := by omega
    simp only [a2, a1, a0]
    rw [if_neg h3, if_neg h1]
    exact csOutcomeAllocAt_reason_bytes d.offset initS initR initO k hk
  · intro k hk
    have h3 : ¬ (d.offset + 8 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 8 + k) := by omega
    have h1 : ¬ (d.offset + 8 + k < d.offset + 8 ∧
        d.offset ≤ d.offset + 8 + k) := by omega
    simp only [a2, a1, a0]
    rw [if_neg h3, if_neg h1]
    exact csOutcomeAllocAt_reason_init d.offset initS initR initO k hk
  · intro k hk
    have h3 : d.offset + 16 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 16 + k := by omega
    have hsub : d.offset + 16 + k - (d.offset + 16) = k := by omega
    simp only [a2, a1, a0]
    rw [if_pos h3, hsub]
  · intro k hk
    have h3 : d.offset + 16 + k < (d.offset + 16) + 8 ∧
        d.offset + 16 ≤ d.offset + 16 + k := by omega
    simp only [a2, a1, a0]
    rw [if_pos h3]

private abbrev csP : Program := parserRunCatchSwitchProgram

private abbrev csNullVal : Val :=
  .opt (.ptr false sinkPyObjectTy) none

private abbrev csSawHighFieldExpr : Expr :=
  .field s100 Ty.bool (.local s100 0 parserPtrTy) "saw_high"

private abbrev csIsAsciiCallExpr : Expr :=
  .callExtern s100 1001 Ty.bool
    [.local s100 1 (.manyPtr true Ty.u8), .local s100 2 Ty.u64]

private abbrev csNotIsAsciiExpr : Expr :=
  .unop s100 Ty.bool .not csIsAsciiCallExpr

private abbrev csValidUtf8CallExpr : Expr :=
  .callExtern s100 1002 (.errorUnion [0, 1, 2] Ty.bool)
    [.local s100 1 (.manyPtr true Ty.u8), .local s100 2 Ty.u64]

private abbrev csTryValidUtf8Expr : Expr :=
  .tryE s100 Ty.bool [0, 1, 2] csValidUtf8CallExpr

private abbrev csParamsArgs (parserVal docVal nVal outVal : Val) : List Val :=
  [parserVal, docVal, nVal, outVal]

private def csEntryEnv (parserVal docVal nVal outVal : Val) : Env :=
  [⟨0, parserVal, .const⟩, ⟨1, docVal, .const⟩,
   ⟨2, nVal, .const⟩, ⟨3, outVal, .const⟩]

private def csEntryState (parserVal docVal nVal outVal : Val) (hIn : Heap) : State :=
  { initialState with
    heap := hIn,
    env := csEntryEnv parserVal docVal nVal outVal,
    defers := [] }

private def csRefusedArmState (parserVal docVal nVal outVal : Val) (hR : Heap) : State :=
  { initialState with
    heap := hR,
    env := [⟨5, .err scanErrorTy 3, .const⟩,
            ⟨4, .err scanErrorTy 3, .const⟩,
            ⟨0, parserVal, .const⟩, ⟨1, docVal, .const⟩,
            ⟨2, nVal, .const⟩, ⟨3, outVal, .const⟩],
    defers := [] }

private theorem csRefusedArmState_lookup0 (parserVal docVal nVal outVal : Val) (hR : Heap) :
    Env.lookup (csRefusedArmState parserVal docVal nVal outVal hR).env 0 =
      some ⟨0, parserVal, .const⟩ := by
  simp [csRefusedArmState, Env.lookup]

private theorem csRefusedArmState_lookup1 (parserVal docVal nVal outVal : Val) (hR : Heap) :
    Env.lookup (csRefusedArmState parserVal docVal nVal outVal hR).env 1 =
      some ⟨1, docVal, .const⟩ := by
  simp [csRefusedArmState, Env.lookup]

private theorem csRefusedArmState_lookup2 (parserVal docVal nVal outVal : Val) (hR : Heap) :
    Env.lookup (csRefusedArmState parserVal docVal nVal outVal hR).env 2 =
      some ⟨2, nVal, .const⟩ := by
  simp [csRefusedArmState, Env.lookup]

private theorem csRefusedArmState_lookup3 (parserVal docVal nVal outVal : Val) (hR : Heap) :
    Env.lookup (csRefusedArmState parserVal docVal nVal outVal hR).env 3 =
      some ⟨3, outVal, .const⟩ := by
  simp [csRefusedArmState, Env.lookup]

private theorem csEntryState_lookup0 (parserVal docVal nVal outVal : Val) (hIn : Heap) :
    Env.lookup (csEntryState parserVal docVal nVal outVal hIn).env 0 =
      some ⟨0, parserVal, .const⟩ := by
  simp [csEntryState, csEntryEnv, Env.lookup]

private theorem cs_local0_parser_expr
    (p : Program) (o : ExternOracle) (F : Nat) (st : State)
    (dP : PtrDesc) (parserVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy) :
    runTask p o (F + 1) (.expr st (.local s100 0 parserPtrTy)) =
      .ev (.ok (.singlePtr dP parserTy) st) := by
  have h := runTask_expr_local p o F st s100 0 parserPtrTy
    ⟨0, parserVal, .const⟩ h0
  simpa [hParser] using h

private theorem cs_local2_n_expr
    (p : Program) (o : ExternOracle) (F : Nat) (st : State) (n : Nat)
    (nVal : Val)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hNVal : nVal = .scalar (.int false 64 n)) :
    runTask p o (F + 1) (.expr st (.local s100 2 Ty.u64)) =
      .ev (.ok (.scalar (.int false 64 n)) st) := by
  have h := runTask_expr_local p o F st s100 2 Ty.u64
    ⟨2, nVal, .const⟩ h2
  simpa [hNVal] using h

private theorem cs_local3_ptr_expr
    (p : Program) (o : ExternOracle) (F : Nat) (st : State)
    (dOut : PtrDesc) (outVal : Val)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy) :
    runTask p o (F + 1)
        (.expr st (.local s100 3 (.ptr false sinkOutcomeTy))) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st) := by
  have h := runTask_expr_local p o F st s100 3
    (.ptr false sinkOutcomeTy) ⟨3, outVal, .const⟩ h3
  simpa [hOut] using h

private theorem cs_global_status_invalid_find :
    parserRunCatchSwitchProgram.globals.find?
        (fun d => d.name == "status_invalid") =
      some ⟨"status_invalid", Ty.u64, 1⟩ := by
  simp [parserRunCatchSwitchProgram, parserRunCatchSwitchGlobals]

private theorem cs_global_status_depth_find :
    parserRunCatchSwitchProgram.globals.find?
        (fun d => d.name == "status_depth_exceeded") =
      some ⟨"status_depth_exceeded", Ty.u64, 3⟩ := by
  simp [parserRunCatchSwitchProgram, parserRunCatchSwitchGlobals]

private theorem cs_global_reason_bad_utf8_find :
    parserRunCatchSwitchProgram.globals.find?
        (fun d => d.name == "reason_bad_utf8") =
      some ⟨"reason_bad_utf8", Ty.cInt, 7⟩ := by
  simp [parserRunCatchSwitchProgram, parserRunCatchSwitchGlobals]

private theorem cs_comptimeConst_status_invalid
    (o : ExternOracle) (F : Nat) (st : State) :
    runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st (.comptimeConst s100 Ty.u64 "status_invalid")) =
      .ev (.ok (.scalar (.int false 64 1)) st) := by
  have hof : Val.ofIntAt? Ty.u64 1 =
      some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  exact comptimeConst_eval_global parserRunCatchSwitchProgram o F st s100 Ty.u64
    "status_invalid" ⟨"status_invalid", Ty.u64, 1⟩
    (.scalar (.int false 64 1)) cs_global_status_invalid_find rfl hof

private theorem cs_comptimeConst_status_depth
    (o : ExternOracle) (F : Nat) (st : State) :
    runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st (.comptimeConst s100 Ty.u64 "status_depth_exceeded")) =
      .ev (.ok (.scalar (.int false 64 3)) st) := by
  have hof : Val.ofIntAt? Ty.u64 3 =
      some (.scalar (.int false 64 3)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  exact comptimeConst_eval_global parserRunCatchSwitchProgram o F st s100 Ty.u64
    "status_depth_exceeded" ⟨"status_depth_exceeded", Ty.u64, 3⟩
    (.scalar (.int false 64 3)) cs_global_status_depth_find rfl hof

private theorem cs_reasonBadUtf8Cast_expr
    (o : ExternOracle) (F : Nat) (st : State) :
    runTask parserRunCatchSwitchProgram o (F + 2)
      (.expr st (.cast s100 .intCast Ty.u64
        (.comptimeConst s100 Ty.cInt "reason_bad_utf8"))) =
      .ev (.ok (.scalar (.int false 64 7)) st) := by
  have hof : Val.ofIntAt? Ty.cInt 7 =
      some (.scalar (.int true 32 7)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt]
  have hglob : runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st (.comptimeConst s100 Ty.cInt "reason_bad_utf8")) =
      .ev (.ok (.scalar (.int true 32 7)) st) :=
    comptimeConst_eval_global parserRunCatchSwitchProgram o F st s100 Ty.cInt
      "reason_bad_utf8" ⟨"reason_bad_utf8", Ty.cInt, 7⟩
      (.scalar (.int true 32 7)) cs_global_reason_bad_utf8_find rfl hof
  have hcast : evalCast .intCast Ty.u64 (.scalar (.int true 32 7)) =
      .ok (.scalar (.int false 64 7)) := by
    simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt]
  exact cs_runTask_expr_cast parserRunCatchSwitchProgram o (F + 1) st s100
    .intCast Ty.u64 (.comptimeConst s100 Ty.cInt "reason_bad_utf8")
    (.scalar (.int true 32 7)) (.scalar (.int false 64 7)) hglob hcast

private theorem cs_storeStatusInvalid_stmt
    (o : ExternOracle) (F : Nat) (st : State) (dOut : PtrDesc) (outVal : Val)
    (a : Alloc)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hlook : st.heap.lookup dOut.alloc = some a)
    (hbound : dOut.offset + 8 ≤ a.extent) :
    runTask parserRunCatchSwitchProgram o (F + 2)
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))) =
      .ex (.normal { st with
        heap := materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8 }) := by
  have hbase : runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st) :=
    cs_local3_ptr_expr parserRunCatchSwitchProgram o F st dOut outVal h3 hOut
  have hrhs : runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st (.comptimeConst s100 Ty.u64 "status_invalid")) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    cs_comptimeConst_status_invalid o F st
  have hstore : storePtrField? parserRunCatchSwitchProgram dOut sinkOutcomeTy
      "status" (.scalar (.int false 64 1)) st.heap =
      .ok (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) :=
    cs_storePtrField_status st.heap dOut a hlook hOutConst hbound 1 (by decide)
  have h := cs_runTask_stmt_storeField_ptr parserRunCatchSwitchProgram o (F + 1)
    st s100 3 (.ptr false sinkOutcomeTy) "status"
    (.comptimeConst s100 Ty.u64 "status_invalid")
    dOut sinkOutcomeTy (.scalar (.int false 64 1)) st st
    ⟨3, outVal, .const⟩ _ hbase hrhs h3 hstore
  simpa [parserRunCatchSwitchOutExpr] using h

private theorem cs_storeStatusDepth_stmt
    (o : ExternOracle) (F : Nat) (st : State) (dOut : PtrDesc) (outVal : Val)
    (a : Alloc)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hlook : st.heap.lookup dOut.alloc = some a)
    (hbound : dOut.offset + 8 ≤ a.extent) :
    runTask parserRunCatchSwitchProgram o (F + 2)
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_depth_exceeded"))) =
      .ex (.normal { st with
        heap := materializeHeapWrite st.heap dOut.alloc dOut.offset 3 8 }) := by
  have hbase : runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st) :=
    cs_local3_ptr_expr parserRunCatchSwitchProgram o F st dOut outVal h3 hOut
  have hrhs : runTask parserRunCatchSwitchProgram o (F + 1)
      (.expr st (.comptimeConst s100 Ty.u64 "status_depth_exceeded")) =
      .ev (.ok (.scalar (.int false 64 3)) st) :=
    cs_comptimeConst_status_depth o F st
  have hstore : storePtrField? parserRunCatchSwitchProgram dOut sinkOutcomeTy
      "status" (.scalar (.int false 64 3)) st.heap =
      .ok (materializeHeapWrite st.heap dOut.alloc dOut.offset 3 8) :=
    cs_storePtrField_status st.heap dOut a hlook hOutConst hbound 3 (by decide)
  have h := cs_runTask_stmt_storeField_ptr parserRunCatchSwitchProgram o (F + 1)
    st s100 3 (.ptr false sinkOutcomeTy) "status"
    (.comptimeConst s100 Ty.u64 "status_depth_exceeded")
    dOut sinkOutcomeTy (.scalar (.int false 64 3)) st st
    ⟨3, outVal, .const⟩ _ hbase hrhs h3 hstore
  simpa [parserRunCatchSwitchOutExpr] using h

private theorem cs_storeReasonBadUtf8_stmt
    (o : ExternOracle) (F : Nat) (st : State) (dOut : PtrDesc) (outVal : Val)
    (a : Alloc)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hlook : st.heap.lookup dOut.alloc = some a)
    (hbound : (dOut.offset + 8) + 8 ≤ a.extent) :
    runTask parserRunCatchSwitchProgram o (F + 3)
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        (.cast s100 .intCast Ty.u64
          (.comptimeConst s100 Ty.cInt "reason_bad_utf8")))) =
      .ex (.normal { st with
        heap := materializeHeapWrite st.heap dOut.alloc (dOut.offset + 8) 7 8 }) := by
  have hbase : runTask parserRunCatchSwitchProgram o (F + 2)
      (.expr st parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st) :=
    cs_local3_ptr_expr parserRunCatchSwitchProgram o (F + 1) st dOut outVal h3 hOut
  have hrhs : runTask parserRunCatchSwitchProgram o (F + 2)
      (.expr st (.cast s100 .intCast Ty.u64
        (.comptimeConst s100 Ty.cInt "reason_bad_utf8"))) =
      .ev (.ok (.scalar (.int false 64 7)) st) :=
    cs_reasonBadUtf8Cast_expr o F st
  have hstore : storePtrField? parserRunCatchSwitchProgram dOut sinkOutcomeTy
      "reason" (.scalar (.int false 64 7)) st.heap =
      .ok (materializeHeapWrite st.heap dOut.alloc (dOut.offset + 8) 7 8) :=
    cs_storePtrField_reason st.heap dOut a hlook hOutConst hbound 7 (by decide)
  have h := cs_runTask_stmt_storeField_ptr parserRunCatchSwitchProgram o (F + 2)
    st s100 3 (.ptr false sinkOutcomeTy) "reason"
    (.cast s100 .intCast Ty.u64
      (.comptimeConst s100 Ty.cInt "reason_bad_utf8"))
    dOut sinkOutcomeTy (.scalar (.int false 64 7)) st st
    ⟨3, outVal, .const⟩ _ hbase hrhs h3 hstore
  simpa [parserRunCatchSwitchOutExpr] using h

private theorem cs_refusalFieldExpr_eval
    (p : Program) (o : ExternOracle) (st : State) (dP : PtrDesc)
    (parserVal : Val) (name : String) (ty : Ty)
    (rfields : List (String × Val)) (fv : Val) (K : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hread : readPtrField? p dP parserTy "refusal" st.heap =
      .ok (.strct refusalTy rfields))
    (hlookup : lookupPair? rfields name = some fv) :
    runTask p o (K + 3)
        (.expr st (.field s100 ty parserRunCatchSwitchRefusalExpr name)) =
      .ev (.ok fv st) := by
  have hlocal : runTask p o (K + 1) (.expr st (.local s100 0 parserPtrTy)) =
      .ev (.ok parserVal st) :=
    runTask_expr_local p o K st s100 0 parserPtrTy
      ⟨0, parserVal, .const⟩ h0
  have hlocal' : runTask p o (K + 1) (.expr st (.local s100 0 parserPtrTy)) =
      .ev (.ok (.singlePtr dP parserTy) st) := by
    simpa [hParser] using hlocal
  have hinner : runTask p o (K + 2)
      (.expr st parserRunCatchSwitchRefusalExpr) =
      .ev (.ok (.strct refusalTy rfields) st) := by
    have h := cs_runTask_expr_field_ptr p o (K + 1) st st s100 refusalTy
      (.local s100 0 parserPtrTy) "refusal" dP parserTy
      (.strct refusalTy rfields) hlocal' hread
    simpa [parserRunCatchSwitchRefusalExpr] using h
  have hfieldVal : (.strct refusalTy rfields : Val).field? name = some fv := by
    simpa [Val.field?] using hlookup
  exact cs_runTask_expr_field_val p o (K + 2) st st s100 ty
    parserRunCatchSwitchRefusalExpr name (.strct refusalTy rfields) fv
    hinner hfieldVal

private theorem cs_rejectCall_eval
    (p : Program) (o : ExternOracle) (st : State) (dP : PtrDesc)
    (parserVal reasonArgVal : Val) (rfields : List (String × Val))
    (K : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hread : readPtrField? p dP parserTy "refusal" st.heap =
      .ok (.strct refusalTy rfields))
    (hlookup : lookupPair? rfields "reason" = some reasonArgVal)
    (r : Except Nat (Val × Heap))
    (hcall : o.call 1003 [reasonArgVal] st.heap = some r) :
    runTask p o (K + 5) (.expr st parserRunCatchSwitchRejectCall) =
      match r with
      | .ok (v, h') => .ev (.ok v { st with heap := h' })
      | .error e => .ev (.err e st) := by
  have hlocal := cs_local0_parser_expr p o K st dP parserVal h0 hParser
  have hinner : runTask p o (K + 2) (.expr st parserRunCatchSwitchRefusalExpr) =
      .ev (.ok (.strct refusalTy rfields) st) := by
    have h := cs_runTask_expr_field_ptr p o (K + 1) st st s100 refusalTy
      (.local s100 0 parserPtrTy) "refusal" dP parserTy
      (.strct refusalTy rfields) hlocal hread
    simpa [parserRunCatchSwitchRefusalExpr] using h
  have hfieldVal : (.strct refusalTy rfields : Val).field? "reason" =
      some reasonArgVal := by
    simpa [Val.field?] using hlookup
  have hreason : runTask p o (K + 3)
      (.expr st (.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason")) =
      .ev (.ok reasonArgVal st) :=
    cs_runTask_expr_field_val p o (K + 2) st st s100 Ty.cInt
      parserRunCatchSwitchRefusalExpr "reason" (.strct refusalTy rfields)
      reasonArgVal hinner hfieldVal
  have hnil : runTask p o (K + 3) (.args st []) =
      .evArgs (.ok [] st) :=
    runTask_args_nil p o (K + 2) st
  have hargs : runTask p o (K + 4)
      (.args st [.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason"]) =
      .evArgs (.ok [reasonArgVal] st) :=
    runTask_args_cons p o (K + 3) st
      (.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason") []
      reasonArgVal st [] st hreason hnil
  have h := runTask_expr_callExtern_result p o (K + 4) st st s100 1003 Ty.u64
    [.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason"]
    [reasonArgVal] r hargs hcall
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      simpa [parserRunCatchSwitchRejectCall] using h
  | error e =>
      simpa [parserRunCatchSwitchRejectCall] using h

private theorem cs_rejectCall_none
    (p : Program) (o : ExternOracle) (st : State) (dP : PtrDesc)
    (parserVal reasonArgVal : Val) (rfields : List (String × Val))
    (K : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hread : readPtrField? p dP parserTy "refusal" st.heap =
      .ok (.strct refusalTy rfields))
    (hlookup : lookupPair? rfields "reason" = some reasonArgVal)
    (hcall : o.call 1003 [reasonArgVal] st.heap = none) :
    runTask p o (K + 5) (.expr st parserRunCatchSwitchRejectCall) =
      .ev (.fault (.unmodeledExtern 1003)) := by
  have hlocal := cs_local0_parser_expr p o K st dP parserVal h0 hParser
  have hinner : runTask p o (K + 2) (.expr st parserRunCatchSwitchRefusalExpr) =
      .ev (.ok (.strct refusalTy rfields) st) := by
    have h := cs_runTask_expr_field_ptr p o (K + 1) st st s100 refusalTy
      (.local s100 0 parserPtrTy) "refusal" dP parserTy
      (.strct refusalTy rfields) hlocal hread
    simpa [parserRunCatchSwitchRefusalExpr] using h
  have hfieldVal : (.strct refusalTy rfields : Val).field? "reason" =
      some reasonArgVal := by
    simpa [Val.field?] using hlookup
  have hreason : runTask p o (K + 3)
      (.expr st (.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason")) =
      .ev (.ok reasonArgVal st) :=
    cs_runTask_expr_field_val p o (K + 2) st st s100 Ty.cInt
      parserRunCatchSwitchRefusalExpr "reason" (.strct refusalTy rfields)
      reasonArgVal hinner hfieldVal
  have hnil : runTask p o (K + 3) (.args st []) =
      .evArgs (.ok [] st) :=
    runTask_args_nil p o (K + 2) st
  have hargs : runTask p o (K + 4)
      (.args st [.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason"]) =
      .evArgs (.ok [reasonArgVal] st) :=
    runTask_args_cons p o (K + 3) st
      (.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason") []
      reasonArgVal st [] st hreason hnil
  rw [show parserRunCatchSwitchRejectCall =
      .callExtern s100 1003 Ty.u64
        [.field s100 Ty.cInt parserRunCatchSwitchRefusalExpr "reason"] from rfl]
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem cs_sawField_eval
    (o : ExternOracle) (st : State) (dP : PtrDesc) (parserVal sawVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hread : readPtrField? csP dP parserTy "saw_high" st.heap = .ok sawVal) :
    runTask csP o 91 (.expr st csSawHighFieldExpr) =
      .ev (.ok sawVal st) := by
  have hlocal := cs_local0_parser_expr csP o 89 st dP parserVal h0 hParser
  exact cs_runTask_expr_field_ptr csP o 90 st st s100 Ty.bool
    (.local s100 0 parserPtrTy) "saw_high" dP parserTy sawVal hlocal hread

private theorem cs_notIsAscii_call_bool
    (o : ExternOracle) (st : State) (docVal nVal : Val) (b : Bool)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1001 [docVal, nVal] st.heap =
      some (.ok (.scalar (.bool b), st.heap))) :
    runTask csP o 91 (.expr st csNotIsAsciiExpr) =
      .ev (.ok (.scalar (.bool (!b))) st) := by
  have hcallRaw := cs_runTask_expr_callExtern_two_locals csP o 86 st s100 1001
    Ty.bool 1 2 (.manyPtr true Ty.u8) Ty.u64
    ⟨1, docVal, .const⟩ ⟨2, nVal, .const⟩ docVal nVal
    (.ok (.scalar (.bool b), st.heap)) h1 rfl h2 rfl hcall
  have hcallEval : runTask csP o 90 (.expr st csIsAsciiCallExpr) =
      .ev (.ok (.scalar (.bool b)) st) := by
    simpa [csIsAsciiCallExpr] using hcallRaw
  have hunop := runTask_expr_unop_not csP o 90 st s100 Ty.bool
    csIsAsciiCallExpr b hcallEval
  simpa [csNotIsAsciiExpr] using hunop

private theorem cs_notIsAscii_call_none
    (o : ExternOracle) (st : State) (docVal nVal : Val)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1001 [docVal, nVal] st.heap = none) :
    runTask csP o 91 (.expr st csNotIsAsciiExpr) =
      .ev (.fault (.unmodeledExtern 1001)) := by
  have hcallRaw := cs_runTask_expr_callExtern_two_locals_none csP o 86 st s100
    1001 Ty.bool 1 2 (.manyPtr true Ty.u8) Ty.u64
    ⟨1, docVal, .const⟩ ⟨2, nVal, .const⟩ docVal nVal h1 rfl h2 rfl hcall
  have hcallEval : runTask csP o 90 (.expr st csIsAsciiCallExpr) =
      .ev (.fault (.unmodeledExtern 1001)) := by
    simpa [csIsAsciiCallExpr] using hcallRaw
  have hunop := cs_runTask_expr_unop_fault csP o 90 st s100 Ty.bool .not
    csIsAsciiCallExpr (.unmodeledExtern 1001) hcallEval
  simpa [csNotIsAsciiExpr] using hunop

private theorem cs_sawHighCond_true_saw
    (o : ExternOracle) (st : State) (dP : PtrDesc) (parserVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hSaw : readPtrField? csP dP parserTy "saw_high" st.heap =
      .ok (.scalar (.bool true))) :
    runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool true)) st) := by
  have hfield := cs_sawField_eval o st dP parserVal (.scalar (.bool true))
    h0 hParser hSaw
  have hor := cs_runTask_expr_binop_or_true csP o 91 st s100 Ty.bool
    csSawHighFieldExpr csNotIsAsciiExpr st hfield
  simpa [parserRunCatchSwitchSawHighCond] using hor

private theorem cs_sawHighCond_true_ascii_false
    (o : ExternOracle) (st : State) (dP : PtrDesc) (parserVal docVal nVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hSaw : readPtrField? csP dP parserTy "saw_high" st.heap =
      .ok (.scalar (.bool false)))
    (hAscii : o.call 1001 [docVal, nVal] st.heap =
      some (.ok (.scalar (.bool false), st.heap))) :
    runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool true)) st) := by
  have hfield := cs_sawField_eval o st dP parserVal (.scalar (.bool false))
    h0 hParser hSaw
  have hright := cs_notIsAscii_call_bool o st docVal nVal false h1 h2 hAscii
  have hright' : runTask csP o 91 (.expr st csNotIsAsciiExpr) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa using hright
  have hor := cs_runTask_expr_binop_or_false csP o 91 st s100 Ty.bool
    csSawHighFieldExpr csNotIsAsciiExpr st st true hfield hright'
  simpa [parserRunCatchSwitchSawHighCond] using hor

private theorem cs_sawHighCond_false_ascii_true
    (o : ExternOracle) (st : State) (dP : PtrDesc) (parserVal docVal nVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hSaw : readPtrField? csP dP parserTy "saw_high" st.heap =
      .ok (.scalar (.bool false)))
    (hAscii : o.call 1001 [docVal, nVal] st.heap =
      some (.ok (.scalar (.bool true), st.heap))) :
    runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool false)) st) := by
  have hfield := cs_sawField_eval o st dP parserVal (.scalar (.bool false))
    h0 hParser hSaw
  have hright := cs_notIsAscii_call_bool o st docVal nVal true h1 h2 hAscii
  have hright' : runTask csP o 91 (.expr st csNotIsAsciiExpr) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa using hright
  have hor := cs_runTask_expr_binop_or_false csP o 91 st s100 Ty.bool
    csSawHighFieldExpr csNotIsAsciiExpr st st false hfield hright'
  simpa [parserRunCatchSwitchSawHighCond] using hor

private theorem cs_sawHighCond_fault_ascii_none
    (o : ExternOracle) (st : State) (dP : PtrDesc) (parserVal docVal nVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hSaw : readPtrField? csP dP parserTy "saw_high" st.heap =
      .ok (.scalar (.bool false)))
    (hAsciiNone : o.call 1001 [docVal, nVal] st.heap = none) :
    runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.fault (.unmodeledExtern 1001)) := by
  have hfield := cs_sawField_eval o st dP parserVal (.scalar (.bool false))
    h0 hParser hSaw
  have hright := cs_notIsAscii_call_none o st docVal nVal h1 h2 hAsciiNone
  have hor := cs_runTask_expr_binop_or_false_fault csP o 91 st s100 Ty.bool
    csSawHighFieldExpr csNotIsAsciiExpr st (.unmodeledExtern 1001)
    hfield hright
  simpa [parserRunCatchSwitchSawHighCond] using hor

private theorem cs_validUtf8Cond_ok
    (o : ExternOracle) (st : State) (docVal nVal : Val) (hV : Heap)
    (b : Bool)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool b)), hV))) :
    runTask csP o 90 (.expr st parserRunCatchSwitchValidUtf8Cond) =
      .ev (.ok (.scalar (.bool (!b))) { st with heap := hV }) := by
  have hcallRaw := cs_runTask_expr_callExtern_two_locals csP o 84 st s100 1002
    (.errorUnion [0, 1, 2] Ty.bool) 1 2 (.manyPtr true Ty.u8) Ty.u64
    ⟨1, docVal, .const⟩ ⟨2, nVal, .const⟩ docVal nVal
    (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool) (.scalar (.bool b)), hV))
    h1 rfl h2 rfl hcall
  have hcallEval : runTask csP o 88 (.expr st csValidUtf8CallExpr) =
      .ev (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool) (.scalar (.bool b)))
        { st with heap := hV }) := by
    simpa [csValidUtf8CallExpr] using hcallRaw
  have htry := cs_runTask_expr_tryE_ok csP o 88 st { st with heap := hV } s100
    Ty.bool [0, 1, 2] csValidUtf8CallExpr (.errorUnion [0, 1, 2] Ty.bool)
    (.scalar (.bool b)) hcallEval
  have htry' : runTask csP o 89 (.expr st csTryValidUtf8Expr) =
      .ev (.ok (.scalar (.bool b)) { st with heap := hV }) := by
    simpa [csTryValidUtf8Expr] using htry
  have hunop := cs_runTask_expr_unop_not_at csP o 89 st { st with heap := hV }
    s100 Ty.bool csTryValidUtf8Expr b htry'
  simpa [parserRunCatchSwitchValidUtf8Cond, csTryValidUtf8Expr,
    csValidUtf8CallExpr] using hunop


private theorem cs_validUtf8Cond_err
    (o : ExternOracle) (st : State) (docVal nVal : Val) (e : Nat) (hV : Heap)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) e, hV))) :
    runTask csP o 90 (.expr st parserRunCatchSwitchValidUtf8Cond) =
      .ev (.err e { st with heap := hV }) := by
  have hcallRaw := cs_runTask_expr_callExtern_two_locals csP o 84 st s100 1002
    (.errorUnion [0, 1, 2] Ty.bool) 1 2 (.manyPtr true Ty.u8) Ty.u64
    ⟨1, docVal, .const⟩ ⟨2, nVal, .const⟩ docVal nVal
    (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) e, hV))
    h1 rfl h2 rfl hcall
  have hcallEval : runTask csP o 88 (.expr st csValidUtf8CallExpr) =
      .ev (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) e)
        { st with heap := hV }) := by
    simpa [csValidUtf8CallExpr] using hcallRaw
  have htry := cs_runTask_expr_tryE_err csP o 88 st { st with heap := hV } s100
    Ty.bool [0, 1, 2] csValidUtf8CallExpr (.errorUnion [0, 1, 2] Ty.bool) e
    hcallEval
  have htry' : runTask csP o 89 (.expr st csTryValidUtf8Expr) =
      .ev (.err e { st with heap := hV }) := by
    simpa [csTryValidUtf8Expr] using htry
  have hunop := cs_runTask_expr_unop_errored csP o 89 st s100 Ty.bool .not
    csTryValidUtf8Expr e { st with heap := hV } htry'
  simpa [parserRunCatchSwitchValidUtf8Cond, csTryValidUtf8Expr,
    csValidUtf8CallExpr] using hunop

private theorem cs_validUtf8Cond_fault
    (o : ExternOracle) (st : State) (docVal nVal : Val)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1002 [docVal, nVal] st.heap = none) :
    runTask csP o 90 (.expr st parserRunCatchSwitchValidUtf8Cond) =
      .ev (.fault (.unmodeledExtern 1002)) := by
  have hcallRaw := cs_runTask_expr_callExtern_two_locals_none csP o 84 st s100
    1002 (.errorUnion [0, 1, 2] Ty.bool) 1 2 (.manyPtr true Ty.u8) Ty.u64
    ⟨1, docVal, .const⟩ ⟨2, nVal, .const⟩ docVal nVal h1 rfl h2 rfl hcall
  have hcallEval : runTask csP o 88 (.expr st csValidUtf8CallExpr) =
      .ev (.fault (.unmodeledExtern 1002)) := by
    simpa [csValidUtf8CallExpr] using hcallRaw
  have htry := cs_runTask_expr_tryE_fault csP o 88 st s100 Ty.bool [0, 1, 2]
    csValidUtf8CallExpr (.unmodeledExtern 1002) hcallEval
  have htry' : runTask csP o 89 (.expr st csTryValidUtf8Expr) =
      .ev (.fault (.unmodeledExtern 1002)) := by
    simpa [csTryValidUtf8Expr] using htry
  have hunop := cs_runTask_expr_unop_fault csP o 89 st s100 Ty.bool .not
    csTryValidUtf8Expr (.unmodeledExtern 1002) htry'
  simpa [parserRunCatchSwitchValidUtf8Cond, csTryValidUtf8Expr,
    csValidUtf8CallExpr] using hunop

private theorem cs_utf8Then_eval
    (o : ExternOracle) (st : State) (dOut : PtrDesc) (outVal nVal : Val)
    (n initS initR initO : Nat)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hNVal : nVal = .scalar (.int false 64 n)) (hNlt : n < 2 ^ 64)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO)) :
    runTask csP o 90 (.stmt st parserRunCatchSwitchUtf8Then) =
      .ex (.returned csNullVal
        { st with heap := materializeOutcomeHeap st.heap dOut 1 7 n }) := by
  let aOut : Alloc := csOutcomeAllocAt dOut.offset initS initR initO
  have hlookOut : st.heap.lookup dOut.alloc = some aOut := by
    simpa [aOut] using hOutAlloc
  have hAext : aOut.extent = dOut.offset + 24 := rfl
  have hbound8 : dOut.offset + 8 ≤ aOut.extent := by omega
  let h1 : Heap := materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8
  let st1 : State := { st with heap := h1 }
  have hstatus : runTask csP o 89
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))) =
      .ex (.normal st1) := by
    have h := cs_storeStatusInvalid_stmt o 87 st dOut outVal aOut h3 hOut
      hOutConst hlookOut hbound8
    simpa [h1, st1, csP] using h
  obtain ⟨a1, hlook1raw, hext1⟩ :=
    csHeapWrite_lookup_some st.heap dOut.alloc dOut.offset 1 8 aOut hlookOut
  have hlook1 : h1.lookup dOut.alloc = some a1 := by
    simpa [h1] using hlook1raw
  have hext1' : a1.extent = dOut.offset + 24 := by omega
  have h3_st1 : Env.lookup st1.env 3 = some ⟨3, outVal, .const⟩ := by
    simpa [st1] using h3
  have hboundR : (dOut.offset + 8) + 8 ≤ a1.extent := by omega
  let h2Heap : Heap :=
    materializeHeapWrite h1 dOut.alloc (dOut.offset + 8) 7 8
  let st2 : State := { st1 with heap := h2Heap }
  have hreason : runTask csP o 88
      (.stmt st1 (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        (.cast s100 .intCast Ty.u64
          (.comptimeConst s100 Ty.cInt "reason_bad_utf8")))) =
      .ex (.normal st2) := by
    have h := cs_storeReasonBadUtf8_stmt o 85 st1 dOut outVal a1 h3_st1 hOut
      hOutConst hlook1 hboundR
    simpa [h2Heap, st2, csP] using h
  obtain ⟨a2, hlook2raw, hext2⟩ :=
    csHeapWrite_lookup_some h1 dOut.alloc (dOut.offset + 8) 7 8 a1 hlook1
  have hlook2 : h2Heap.lookup dOut.alloc = some a2 := by
    simpa [h2Heap] using hlook2raw
  have hext2' : a2.extent = dOut.offset + 24 := by omega
  have h2_st2 : Env.lookup st2.env 2 = some ⟨2, nVal, .const⟩ := by
    simpa [st2, st1] using h2
  have h3_st2 : Env.lookup st2.env 3 = some ⟨3, outVal, .const⟩ := by
    simpa [st2, st1] using h3
  let h3Heap : Heap :=
    materializeHeapWrite h2Heap dOut.alloc (dOut.offset + 16) n 8
  let st3 : State := { st2 with heap := h3Heap }
  have hbaseO : runTask csP o 86 (.expr st2 parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st2) :=
    cs_local3_ptr_expr csP o 85 st2 dOut outVal h3_st2 hOut
  have hrhsO : runTask csP o 86 (.expr st2 (.local s100 2 Ty.u64)) =
      .ev (.ok (.scalar (.int false 64 n)) st2) :=
    cs_local2_n_expr csP o 85 st2 n nVal h2_st2 hNVal
  have hboundO : (dOut.offset + 16) + 8 ≤ a2.extent := by omega
  have hstoreO : storePtrField? csP dOut sinkOutcomeTy "offset"
      (.scalar (.int false 64 n)) h2Heap = .ok h3Heap :=
    cs_storePtrField_offset h2Heap dOut a2 hlook2 hOutConst hboundO n hNlt
  have hoffset : runTask csP o 87
      (.stmt st2 (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        (.local s100 2 Ty.u64))) =
      .ex (.normal st3) := by
    have h := cs_runTask_stmt_storeField_ptr csP o 86 st2 s100 3
      (.ptr false sinkOutcomeTy) "offset" (.local s100 2 Ty.u64)
      dOut sinkOutcomeTy (.scalar (.int false 64 n)) st2 st2
      ⟨3, outVal, .const⟩ h3Heap hbaseO hrhsO h3_st2 hstoreO
    simpa [st3, parserRunCatchSwitchOutExpr] using h
  have hnull : runTask csP o 86
      (.expr st3 (.nullLit s100 materializeRetTy)) =
      .ev (.ok csNullVal st3) := by
    have h := runTask_expr_nullLit csP o 85 st3 s100
      (.ptr false sinkPyObjectTy)
    simpa [csNullVal, materializeRetTy] using h
  have hret : runTask csP o 87
      (.stmt st3 parserRunCatchSwitchRetNull) =
      .ex (.returned csNullVal st3) := by
    have h := runTask_stmt_ret csP o 86 st3 s100
      (.nullLit s100 materializeRetTy) csNullVal st3 hnull
    simpa [parserRunCatchSwitchRetNull] using h
  have hrest2 : runTask csP o 88
      (.stmt st2 (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          (.local s100 2 Ty.u64))
        parserRunCatchSwitchRetNull)) =
      .ex (.returned csNullVal st3) :=
    runTask_stmt_seq csP o 87 st2 s100
      (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        (.local s100 2 Ty.u64))
      parserRunCatchSwitchRetNull st3 (.ex (.returned csNullVal st3))
      hoffset hret
  have hrest1 : runTask csP o 89
      (.stmt st1 (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "reason"
          (.cast s100 .intCast Ty.u64
            (.comptimeConst s100 Ty.cInt "reason_bad_utf8")))
        (.seq s100
          (.storeField s100 parserRunCatchSwitchOutExpr "offset"
            (.local s100 2 Ty.u64))
          parserRunCatchSwitchRetNull))) =
      .ex (.returned csNullVal st3) :=
    runTask_stmt_seq csP o 88 st1 s100
      (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        (.cast s100 .intCast Ty.u64
          (.comptimeConst s100 Ty.cInt "reason_bad_utf8")))
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          (.local s100 2 Ty.u64))
        parserRunCatchSwitchRetNull)
      st2 (.ex (.returned csNullVal st3)) hreason hrest2
  have hutf8 : runTask csP o 90 (.stmt st parserRunCatchSwitchUtf8Then) =
      .ex (.returned csNullVal st3) := by
    have h := runTask_stmt_seq csP o 89 st s100
      (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "reason"
          (.cast s100 .intCast Ty.u64
            (.comptimeConst s100 Ty.cInt "reason_bad_utf8")))
        (.seq s100
          (.storeField s100 parserRunCatchSwitchOutExpr "offset"
            (.local s100 2 Ty.u64))
          parserRunCatchSwitchRetNull))
      st1 (.ex (.returned csNullVal st3)) hstatus hrest1
    simpa [parserRunCatchSwitchUtf8Then, parserRunCatchSwitchOutExpr,
      parserRunCatchSwitchRetNull] using h
  have hstate : st3 =
      { st with heap := materializeOutcomeHeap st.heap dOut 1 7 n } := by
    simp [st3, st2, st1, h3Heap, h2Heap, h1, materializeOutcomeHeap]
  simpa [hstate] using hutf8

private theorem cs_refusalFieldExpr_depth_eval
    (o : ExternOracle) (st : State) (dP : PtrDesc)
    (parserVal : Val) (depthVal : Bool)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hDepth : csRefusalField dP st.heap "depth" (.scalar (.bool depthVal))) :
    runTask csP o 91 (.expr st parserRunCatchSwitchDepthCond) =
      .ev (.ok (.scalar (.bool depthVal)) st) := by
  obtain ⟨rfields, hread, hlookup⟩ := hDepth
  have h := cs_refusalFieldExpr_eval csP o st dP parserVal "depth" Ty.bool
    rfields (.scalar (.bool depthVal)) 88 h0 hParser hread hlookup
  simpa [parserRunCatchSwitchDepthCond] using h


private theorem cs_depthThen_eval
    (o : ExternOracle) (st : State) (dP dOut : PtrDesc)
    (parserVal outVal : Val) (offsetVal initS initR initO : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hOffsetRead : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 3 8)
      "offset" (.scalar (.int false 64 offsetVal)))
    (hOffsetLt : offsetVal < 2 ^ 64) :
    runTask csP o 91 (.stmt st parserRunCatchSwitchDepthThen) =
      .ex (.normal { st with
        heap := csDepthTrueHeap st.heap dOut 3 offsetVal }) := by
  let aOut : Alloc := csOutcomeAllocAt dOut.offset initS initR initO
  have hlookOut : st.heap.lookup dOut.alloc = some aOut := by
    simpa [aOut] using hOutAlloc
  have hAext : aOut.extent = dOut.offset + 24 := rfl
  let h1 : Heap := materializeHeapWrite st.heap dOut.alloc dOut.offset 3 8
  let st1 : State := { st with heap := h1 }
  have hstatus : runTask csP o 90
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_depth_exceeded"))) =
      .ex (.normal st1) := by
    have h := cs_storeStatusDepth_stmt o 88 st dOut outVal aOut h3 hOut
      hOutConst hlookOut (by omega)
    simpa [h1, st1, csP] using h
  obtain ⟨a1, hlook1raw, hext1⟩ :=
    csHeapWrite_lookup_some st.heap dOut.alloc dOut.offset 3 8 aOut hlookOut
  have hlook1 : h1.lookup dOut.alloc = some a1 := by
    simpa [h1] using hlook1raw
  have hext1' : a1.extent = dOut.offset + 24 := by omega
  have h0_st1 : Env.lookup st1.env 0 = some ⟨0, parserVal, .const⟩ := by
    simpa [st1] using h0
  have h3_st1 : Env.lookup st1.env 3 = some ⟨3, outVal, .const⟩ := by
    simpa [st1] using h3
  obtain ⟨rfields1, hread1, hlookup1⟩ := hOffsetRead
  have hread1' : readPtrField? csP dP parserTy "refusal" st1.heap =
      .ok (.strct refusalTy rfields1) := by
    simpa [st1, h1] using hread1
  have hrhsOffset : runTask csP o 88
      (.expr st1 (.field s100 Ty.u64 parserRunCatchSwitchRefusalExpr "offset")) =
      .ev (.ok (.scalar (.int false 64 offsetVal)) st1) :=
    cs_refusalFieldExpr_eval csP o st1 dP parserVal "offset" Ty.u64
      rfields1 (.scalar (.int false 64 offsetVal)) 85 h0_st1 hParser hread1' hlookup1
  have hbaseO : runTask csP o 88 (.expr st1 parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st1) :=
    cs_local3_ptr_expr csP o 87 st1 dOut outVal h3_st1 hOut
  have hboundO : (dOut.offset + 16) + 8 ≤ a1.extent := by omega
  have hstoreO : storePtrField? csP dOut sinkOutcomeTy "offset"
      (.scalar (.int false 64 offsetVal)) h1 =
      .ok (materializeHeapWrite h1 dOut.alloc (dOut.offset + 16) offsetVal 8) :=
    cs_storePtrField_offset h1 dOut a1 hlook1 hOutConst hboundO offsetVal hOffsetLt
  let h2 : Heap := materializeHeapWrite h1 dOut.alloc (dOut.offset + 16) offsetVal 8
  let st2 : State := { st1 with heap := h2 }
  have hoffset : runTask csP o 89
      (.stmt st1 (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        parserRunCatchSwitchRefusalOffset)) =
      .ex (.normal st2) := by
    have h := cs_runTask_stmt_storeField_ptr csP o 88 st1 s100 3
      (.ptr false sinkOutcomeTy) "offset" parserRunCatchSwitchRefusalOffset
      dOut sinkOutcomeTy (.scalar (.int false 64 offsetVal)) st1 st1
      ⟨3, outVal, .const⟩ h2 hbaseO hrhsOffset h3_st1 hstoreO
    simpa [st2, parserRunCatchSwitchOutExpr,
      parserRunCatchSwitchRefusalOffset] using h
  have hskip : runTask csP o 89 (.stmt st2 (.skip s100)) =
      .ex (.normal st2) :=
    runTask_stmt_skip csP o 88 st2 s100
  have hrest1 : runTask csP o 90
      (.stmt st1 (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          parserRunCatchSwitchRefusalOffset)
        (.skip s100))) =
      .ex (.normal st2) :=
    runTask_stmt_seq csP o 89 st1 s100
      (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        parserRunCatchSwitchRefusalOffset)
      (.skip s100) st2 (.ex (.normal st2)) hoffset hskip
  have hdepthThen : runTask csP o 91
      (.stmt st parserRunCatchSwitchDepthThen) =
      .ex (.normal st2) := by
    have h := runTask_stmt_seq csP o 90 st s100
      (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_depth_exceeded"))
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          parserRunCatchSwitchRefusalOffset)
        (.skip s100))
      st1 (.ex (.normal st2)) hstatus hrest1
    simpa [parserRunCatchSwitchDepthThen, parserRunCatchSwitchOutExpr] using h
  have hstate : st2 =
      { st with heap := csDepthTrueHeap st.heap dOut 3 offsetVal } := by
    simp [st2, st1, h2, h1, csDepthTrueHeap]
  simpa [hstate] using hdepthThen

private theorem cs_depthElse_eval
    (o : ExternOracle) (st : State) (dP dOut : PtrDesc)
    (parserVal outVal reasonArgVal : Val)
    (rejectVal offsetVal initS initR initO : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hReasonRead : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal)
    (hReject : o.call 1003 [reasonArgVal]
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) =
      some (.ok (.scalar (.int false 64 rejectVal),
        materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)))
    (hRejectLt : rejectVal < 2 ^ 64)
    (hOffsetRead : csRefusalField dP
      (materializeHeapWrite
        (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
        dOut.alloc (dOut.offset + 8) rejectVal 8)
      "offset" (.scalar (.int false 64 offsetVal)))
    (hOffsetLt : offsetVal < 2 ^ 64) :
    runTask csP o 91 (.stmt st parserRunCatchSwitchDepthElse) =
      .ex (.normal { st with
        heap := materializeOutcomeHeap st.heap dOut 1 rejectVal offsetVal }) := by
  let aOut : Alloc := csOutcomeAllocAt dOut.offset initS initR initO
  have hlookOut : st.heap.lookup dOut.alloc = some aOut := by
    simpa [aOut] using hOutAlloc
  have hAext : aOut.extent = dOut.offset + 24 := rfl
  let h1 : Heap := materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8
  let st1 : State := { st with heap := h1 }
  have hstatus : runTask csP o 90
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))) =
      .ex (.normal st1) := by
    have h := cs_storeStatusInvalid_stmt o 88 st dOut outVal aOut h3 hOut
      hOutConst hlookOut (by omega)
    simpa [h1, st1, csP] using h
  obtain ⟨a1, hlook1raw, hext1⟩ :=
    csHeapWrite_lookup_some st.heap dOut.alloc dOut.offset 1 8 aOut hlookOut
  have hlook1 : h1.lookup dOut.alloc = some a1 := by
    simpa [h1] using hlook1raw
  have hext1' : a1.extent = dOut.offset + 24 := by omega
  have h0_st1 : Env.lookup st1.env 0 = some ⟨0, parserVal, .const⟩ := by
    simpa [st1] using h0
  have h3_st1 : Env.lookup st1.env 3 = some ⟨3, outVal, .const⟩ := by
    simpa [st1] using h3
  obtain ⟨rfields1, hread1, hlookup1⟩ := hReasonRead
  have hread1' : readPtrField? csP dP parserTy "refusal" st1.heap =
      .ok (.strct refusalTy rfields1) := by
    simpa [st1, h1] using hread1
  have hbaseReason : runTask csP o 88 (.expr st1 parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st1) :=
    cs_local3_ptr_expr csP o 87 st1 dOut outVal h3_st1 hOut
  have hrejectEval : runTask csP o 88
      (.expr st1 parserRunCatchSwitchRejectCall) =
      .ev (.ok (.scalar (.int false 64 rejectVal)) st1) := by
    have hrej := hReject
    have hrej' : o.call 1003 [reasonArgVal] h1 =
        some (.ok (.scalar (.int false 64 rejectVal), h1)) := by
      simpa [h1] using hrej
    have h := cs_rejectCall_eval csP o st1 dP parserVal reasonArgVal
      rfields1 83 h0_st1 hParser hread1' hlookup1
      (.ok (.scalar (.int false 64 rejectVal), h1)) hrej'
    simpa [st1] using h
  have hboundR : (dOut.offset + 8) + 8 ≤ a1.extent := by omega
  have hstoreR : storePtrField? csP dOut sinkOutcomeTy "reason"
      (.scalar (.int false 64 rejectVal)) h1 =
      .ok (materializeHeapWrite h1 dOut.alloc (dOut.offset + 8) rejectVal 8) :=
    cs_storePtrField_reason h1 dOut a1 hlook1 hOutConst hboundR rejectVal hRejectLt
  let h2 : Heap := materializeHeapWrite h1 dOut.alloc (dOut.offset + 8) rejectVal 8
  let st2 : State := { st1 with heap := h2 }
  have hreason : runTask csP o 89
      (.stmt st1 (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        parserRunCatchSwitchRejectCall)) =
      .ex (.normal st2) := by
    have h := cs_runTask_stmt_storeField_ptr csP o 88 st1 s100 3
      (.ptr false sinkOutcomeTy) "reason" parserRunCatchSwitchRejectCall
      dOut sinkOutcomeTy (.scalar (.int false 64 rejectVal)) st1 st1
      ⟨3, outVal, .const⟩ h2 hbaseReason hrejectEval h3_st1 hstoreR
    simpa [st2, parserRunCatchSwitchOutExpr] using h
  obtain ⟨a2, hlook2raw, hext2⟩ :=
    csHeapWrite_lookup_some h1 dOut.alloc (dOut.offset + 8) rejectVal 8
      a1 hlook1
  have hlook2 : h2.lookup dOut.alloc = some a2 := by
    simpa [h2] using hlook2raw
  have hext2' : a2.extent = dOut.offset + 24 := by omega
  have h0_st2 : Env.lookup st2.env 0 = some ⟨0, parserVal, .const⟩ := by
    simpa [st2, st1] using h0
  have h3_st2 : Env.lookup st2.env 3 = some ⟨3, outVal, .const⟩ := by
    simpa [st2, st1] using h3
  obtain ⟨rfields2, hread2, hlookup2⟩ := hOffsetRead
  have hread2' : readPtrField? csP dP parserTy "refusal" st2.heap =
      .ok (.strct refusalTy rfields2) := by
    simpa [st2, h2, h1] using hread2
  have hrhsOffset : runTask csP o 87
      (.expr st2 (.field s100 Ty.u64 parserRunCatchSwitchRefusalExpr "offset")) =
      .ev (.ok (.scalar (.int false 64 offsetVal)) st2) :=
    cs_refusalFieldExpr_eval csP o st2 dP parserVal "offset" Ty.u64
      rfields2 (.scalar (.int false 64 offsetVal)) 84 h0_st2 hParser hread2' hlookup2
  have hbaseO : runTask csP o 87 (.expr st2 parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st2) :=
    cs_local3_ptr_expr csP o 86 st2 dOut outVal h3_st2 hOut
  have hboundO : (dOut.offset + 16) + 8 ≤ a2.extent := by omega
  have hstoreO : storePtrField? csP dOut sinkOutcomeTy "offset"
      (.scalar (.int false 64 offsetVal)) h2 =
      .ok (materializeHeapWrite h2 dOut.alloc (dOut.offset + 16) offsetVal 8) :=
    cs_storePtrField_offset h2 dOut a2 hlook2 hOutConst hboundO offsetVal hOffsetLt
  let h3Heap : Heap :=
    materializeHeapWrite h2 dOut.alloc (dOut.offset + 16) offsetVal 8
  let st3 : State := { st2 with heap := h3Heap }
  have hoffset : runTask csP o 88
      (.stmt st2 (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        parserRunCatchSwitchRefusalOffset)) =
      .ex (.normal st3) := by
    have h := cs_runTask_stmt_storeField_ptr csP o 87 st2 s100 3
      (.ptr false sinkOutcomeTy) "offset" parserRunCatchSwitchRefusalOffset
      dOut sinkOutcomeTy (.scalar (.int false 64 offsetVal)) st2 st2
      ⟨3, outVal, .const⟩ h3Heap hbaseO hrhsOffset h3_st2 hstoreO
    simpa [st3, parserRunCatchSwitchOutExpr,
      parserRunCatchSwitchRefusalOffset] using h
  have hskip : runTask csP o 88 (.stmt st3 (.skip s100)) =
      .ex (.normal st3) :=
    runTask_stmt_skip csP o 87 st3 s100
  have hrest2 : runTask csP o 89
      (.stmt st2 (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          parserRunCatchSwitchRefusalOffset)
        (.skip s100))) =
      .ex (.normal st3) :=
    runTask_stmt_seq csP o 88 st2 s100
      (.storeField s100 parserRunCatchSwitchOutExpr "offset"
        parserRunCatchSwitchRefusalOffset)
      (.skip s100) st3 (.ex (.normal st3)) hoffset hskip
  have hrest1 : runTask csP o 90
      (.stmt st1 (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "reason"
          parserRunCatchSwitchRejectCall)
        (.seq s100
          (.storeField s100 parserRunCatchSwitchOutExpr "offset"
            parserRunCatchSwitchRefusalOffset)
          (.skip s100)))) =
      .ex (.normal st3) :=
    runTask_stmt_seq csP o 89 st1 s100
      (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        parserRunCatchSwitchRejectCall)
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          parserRunCatchSwitchRefusalOffset)
        (.skip s100))
      st2 (.ex (.normal st3)) hreason hrest2
  have hdepthElse : runTask csP o 91
      (.stmt st parserRunCatchSwitchDepthElse) =
      .ex (.normal st3) := by
    have h := runTask_stmt_seq csP o 90 st s100
      (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "reason"
          parserRunCatchSwitchRejectCall)
        (.seq s100
          (.storeField s100 parserRunCatchSwitchOutExpr "offset"
            parserRunCatchSwitchRefusalOffset)
          (.skip s100)))
      st1 (.ex (.normal st3)) hstatus hrest1
    simpa [parserRunCatchSwitchDepthElse, parserRunCatchSwitchOutExpr] using h
  have hstate : st3 =
      { st with heap := materializeOutcomeHeap st.heap dOut 1 rejectVal offsetVal } := by
    simp [st3, st2, st1, h3Heap, h2, h1, materializeOutcomeHeap]
  simpa [hstate] using hdepthElse

private theorem cs_depthElse_reject_unmodeled
    (o : ExternOracle) (st : State) (dP dOut : PtrDesc)
    (parserVal outVal reasonArgVal : Val)
    (initS initR initO : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hReasonRead : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal)
    (hRejectNone : o.call 1003 [reasonArgVal]
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) = none) :
    runTask csP o 91 (.stmt st parserRunCatchSwitchDepthElse) =
      .ex (.faulted (.unmodeledExtern 1003)) := by
  let aOut : Alloc := csOutcomeAllocAt dOut.offset initS initR initO
  have hlookOut : st.heap.lookup dOut.alloc = some aOut := by
    simpa [aOut] using hOutAlloc
  have hAext : aOut.extent = dOut.offset + 24 := rfl
  let h1 : Heap := materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8
  let st1 : State := { st with heap := h1 }
  have hstatus : runTask csP o 90
      (.stmt st (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))) =
      .ex (.normal st1) := by
    have h := cs_storeStatusInvalid_stmt o 88 st dOut outVal aOut h3 hOut
      hOutConst hlookOut (by omega)
    simpa [h1, st1, csP] using h
  have h0_st1 : Env.lookup st1.env 0 = some ⟨0, parserVal, .const⟩ := by
    simpa [st1] using h0
  have h3_st1 : Env.lookup st1.env 3 = some ⟨3, outVal, .const⟩ := by
    simpa [st1] using h3
  obtain ⟨rfields1, hread1, hlookup1⟩ := hReasonRead
  have hread1' : readPtrField? csP dP parserTy "refusal" st1.heap =
      .ok (.strct refusalTy rfields1) := by
    simpa [st1, h1] using hread1
  have hbaseReason : runTask csP o 88 (.expr st1 parserRunCatchSwitchOutExpr) =
      .ev (.ok (.singlePtr dOut sinkOutcomeTy) st1) :=
    cs_local3_ptr_expr csP o 87 st1 dOut outVal h3_st1 hOut
  have hrejectEval : runTask csP o 88
      (.expr st1 parserRunCatchSwitchRejectCall) =
      .ev (.fault (.unmodeledExtern 1003)) := by
    have hnone' : o.call 1003 [reasonArgVal] h1 = none := by
      simpa [h1] using hRejectNone
    exact cs_rejectCall_none csP o st1 dP parserVal reasonArgVal
      rfields1 83 h0_st1 hParser hread1' hlookup1 hnone'
  have hreasonFault : runTask csP o 89
      (.stmt st1 (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        parserRunCatchSwitchRejectCall)) =
      .ex (.faulted (.unmodeledExtern 1003)) := by
    have h := cs_runTask_stmt_storeField_fault_rhs csP o 88 st1 s100
      parserRunCatchSwitchOutExpr "reason" parserRunCatchSwitchRejectCall
      (.singlePtr dOut sinkOutcomeTy) st1 (.unmodeledExtern 1003)
      hbaseReason hrejectEval
    simpa [parserRunCatchSwitchOutExpr] using h
  have hrest1 : runTask csP o 90
      (.stmt st1 (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "reason"
          parserRunCatchSwitchRejectCall)
        (.seq s100
          (.storeField s100 parserRunCatchSwitchOutExpr "offset"
            parserRunCatchSwitchRefusalOffset)
          (.skip s100)))) =
      .ex (.faulted (.unmodeledExtern 1003)) := by
    have h := runTask_stmt_seq_faulted csP o 89 st1 s100
      (.storeField s100 parserRunCatchSwitchOutExpr "reason"
        parserRunCatchSwitchRejectCall)
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "offset"
          parserRunCatchSwitchRefusalOffset)
        (.skip s100))
      (.unmodeledExtern 1003) hreasonFault
    simpa using h
  have hdepthElse : runTask csP o 91
      (.stmt st parserRunCatchSwitchDepthElse) =
      .ex (.faulted (.unmodeledExtern 1003)) := by
    have hseq := runTask_stmt_seq csP o 90 st s100
      (.storeField s100 parserRunCatchSwitchOutExpr "status"
        (.comptimeConst s100 Ty.u64 "status_invalid"))
      (.seq s100
        (.storeField s100 parserRunCatchSwitchOutExpr "reason"
          parserRunCatchSwitchRejectCall)
        (.seq s100
          (.storeField s100 parserRunCatchSwitchOutExpr "offset"
            parserRunCatchSwitchRefusalOffset)
          (.skip s100)))
      st1 (.ex (.faulted (.unmodeledExtern 1003))) hstatus hrest1
    simpa [parserRunCatchSwitchDepthElse, parserRunCatchSwitchOutExpr] using hseq
  exact hdepthElse

private theorem cs_if1_normal_false
    (o : ExternOracle) (st : State)
    (hcond : runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool false)) st)) :
    runTask csP o 93
      (.stmt st (.ite s100 parserRunCatchSwitchSawHighCond
        parserRunCatchSwitchValidUtf8If (.skip s100))) =
      .ex (.normal st) := by
  have hskip : runTask csP o 92 (.stmt st (.skip s100)) =
      .ex (.normal st) :=
    runTask_stmt_skip csP o 91 st s100
  exact cs_runTask_stmt_ite_false csP o 92 st s100
    parserRunCatchSwitchSawHighCond parserRunCatchSwitchValidUtf8If
    (.skip s100) st (.ex (.normal st)) hcond hskip

private theorem cs_if1_fault
    (o : ExternOracle) (st : State) (f : SemFault)
    (hcond : runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.fault f)) :
    runTask csP o 93
      (.stmt st (.ite s100 parserRunCatchSwitchSawHighCond
        parserRunCatchSwitchValidUtf8If (.skip s100))) =
      .ex (.faulted f) :=
  cs_runTask_stmt_ite_fault csP o 92 st s100
    parserRunCatchSwitchSawHighCond parserRunCatchSwitchValidUtf8If
    (.skip s100) f hcond

private theorem cs_validUtf8If_invalid
    (o : ExternOracle) (st : State) (docVal nVal outVal : Val)
    (dOut : PtrDesc) (n initS initR initO : Nat)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hNVal : nVal = .scalar (.int false 64 n)) (hNlt : n < 2 ^ 64)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hUtf8 : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool false)), st.heap))) :
    runTask csP o 92 (.stmt st parserRunCatchSwitchValidUtf8If) =
      .ex (.returned csNullVal
        { st with heap := materializeOutcomeHeap st.heap dOut 1 7 n }) := by
  have hcondRaw := cs_validUtf8Cond_ok o st docVal nVal st.heap false h1 h2 hUtf8
  have hcond : runTask csP o 90 (.expr st parserRunCatchSwitchValidUtf8Cond) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa using hcondRaw
  have hutf8Then := cs_utf8Then_eval o st dOut outVal nVal n initS initR initO
    h2 h3 hOut hOutConst hNVal hNlt hOutAlloc
  let stFinal := { st with heap := materializeOutcomeHeap st.heap dOut 1 7 n }
  have hite : runTask csP o 91
      (.stmt st (.ite s100 parserRunCatchSwitchValidUtf8Cond
        parserRunCatchSwitchUtf8Then (.skip s100))) =
      .ex (.returned csNullVal stFinal) := by
    have h := cs_runTask_stmt_ite_true csP o 90 st s100
      parserRunCatchSwitchValidUtf8Cond parserRunCatchSwitchUtf8Then
      (.skip s100) st (runTask csP o 90
        (.stmt st parserRunCatchSwitchUtf8Then)) hcond (by rfl)
    rw [hutf8Then] at h
    simpa [stFinal] using h
  have hseq := runTask_stmt_seq_returned csP o 91 st s100
    (.ite s100 parserRunCatchSwitchValidUtf8Cond
      parserRunCatchSwitchUtf8Then (.skip s100))
    (.skip s100) csNullVal stFinal hite
  simpa [parserRunCatchSwitchValidUtf8If, stFinal] using hseq

private theorem cs_validUtf8If_ok_true
    (o : ExternOracle) (st : State) (docVal nVal : Val)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hUtf8 : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool true)), st.heap))) :
    runTask csP o 92 (.stmt st parserRunCatchSwitchValidUtf8If) =
      .ex (.normal st) := by
  have hcondRaw := cs_validUtf8Cond_ok o st docVal nVal st.heap true h1 h2 hUtf8
  have hcond : runTask csP o 90 (.expr st parserRunCatchSwitchValidUtf8Cond) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa using hcondRaw
  have hskip90 : runTask csP o 90 (.stmt st (.skip s100)) =
      .ex (.normal st) :=
    runTask_stmt_skip csP o 89 st s100
  have hite : runTask csP o 91
      (.stmt st (.ite s100 parserRunCatchSwitchValidUtf8Cond
        parserRunCatchSwitchUtf8Then (.skip s100))) =
      .ex (.normal st) :=
    cs_runTask_stmt_ite_false csP o 90 st s100
      parserRunCatchSwitchValidUtf8Cond parserRunCatchSwitchUtf8Then
      (.skip s100) st (.ex (.normal st)) hcond hskip90
  have hskip91 : runTask csP o 91 (.stmt st (.skip s100)) =
      .ex (.normal st) :=
    runTask_stmt_skip csP o 90 st s100
  have hseq := runTask_stmt_seq csP o 91 st s100
    (.ite s100 parserRunCatchSwitchValidUtf8Cond
      parserRunCatchSwitchUtf8Then (.skip s100))
    (.skip s100) st (.ex (.normal st)) hite hskip91
  simpa [parserRunCatchSwitchValidUtf8If] using hseq

private theorem cs_validUtf8If_errored
    (o : ExternOracle) (st : State) (docVal nVal : Val)
    (e : Nat) (hV : Heap)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) e, hV))) :
    runTask csP o 92 (.stmt st parserRunCatchSwitchValidUtf8If) =
      .ex (.errored e { st with heap := hV }) := by
  have hcond := cs_validUtf8Cond_err o st docVal nVal e hV h1 h2 hcall
  have hite := cs_runTask_stmt_ite_errored csP o 90 st s100
    parserRunCatchSwitchValidUtf8Cond parserRunCatchSwitchUtf8Then
    (.skip s100) e { st with heap := hV } hcond
  have hseq := cs_runTask_stmt_seq_errored csP o 91 st s100
    (.ite s100 parserRunCatchSwitchValidUtf8Cond
      parserRunCatchSwitchUtf8Then (.skip s100))
    (.skip s100) e { st with heap := hV } hite
  simpa [parserRunCatchSwitchValidUtf8If] using hseq

private theorem cs_validUtf8If_fault
    (o : ExternOracle) (st : State) (docVal nVal : Val)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hcall : o.call 1002 [docVal, nVal] st.heap = none) :
    runTask csP o 92 (.stmt st parserRunCatchSwitchValidUtf8If) =
      .ex (.faulted (.unmodeledExtern 1002)) := by
  have hcond := cs_validUtf8Cond_fault o st docVal nVal h1 h2 hcall
  have hite := cs_runTask_stmt_ite_fault csP o 90 st s100
    parserRunCatchSwitchValidUtf8Cond parserRunCatchSwitchUtf8Then
    (.skip s100) (.unmodeledExtern 1002) hcond
  have hseq := runTask_stmt_seq_faulted csP o 91 st s100
    (.ite s100 parserRunCatchSwitchValidUtf8Cond
      parserRunCatchSwitchUtf8Then (.skip s100))
    (.skip s100) (.unmodeledExtern 1002) hite
  simpa [parserRunCatchSwitchValidUtf8If] using hseq

private theorem cs_if1_normal_reach
    (o : ExternOracle) (parserVal docVal nVal outVal : Val) (hR : Heap)
    (dP : PtrDesc)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hReach :
      (readPtrField? csP dP parserTy "saw_high" hR =
         .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] hR =
         some (.ok (.scalar (.bool true), hR))) ∨
      (csOuterGuardTrue o dP docVal nVal hR ∧
       o.call 1002 [docVal, nVal] hR =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hR)))) :
    runTask csP o 93
      (.stmt (csRefusedArmState parserVal docVal nVal outVal hR)
        (.ite s100 parserRunCatchSwitchSawHighCond
          parserRunCatchSwitchValidUtf8If (.skip s100))) =
      .ex (.normal (csRefusedArmState parserVal docVal nVal outVal hR)) := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  rcases hReach with ⟨hSawFalse, hAsciiTrue⟩ | ⟨hGuard, hUtf8True⟩
  · have hcond := cs_sawHighCond_false_ascii_true o st dP parserVal
      docVal nVal h0 h1 h2 hParser hSawFalse hAsciiTrue
    exact cs_if1_normal_false o st hcond
  · have hgt : runTask csP o 92
        (.expr st parserRunCatchSwitchSawHighCond) =
        .ev (.ok (.scalar (.bool true)) st) := by
      rcases hGuard with hSawTrue | ⟨hSawFalse, hAsciiFalse⟩
      · exact cs_sawHighCond_true_saw o st dP parserVal h0 hParser hSawTrue
      · exact cs_sawHighCond_true_ascii_false o st dP parserVal docVal nVal
          h0 h1 h2 hParser hSawFalse hAsciiFalse
    have hif := cs_validUtf8If_ok_true o st docVal nVal h1 h2 hUtf8True
    have h := cs_runTask_stmt_ite_true csP o 92 st s100
      parserRunCatchSwitchSawHighCond parserRunCatchSwitchValidUtf8If
      (.skip s100) st (.ex (.normal st)) hgt hif
    simpa [st] using h

private abbrev csIf1Stmt : Stmt :=
  .ite s100 parserRunCatchSwitchSawHighCond
    parserRunCatchSwitchValidUtf8If (.skip s100)

private abbrev csDepthIteStmt : Stmt :=
  .ite s100 parserRunCatchSwitchDepthCond
    parserRunCatchSwitchDepthThen parserRunCatchSwitchDepthElse

private abbrev csIf2SeqStmt : Stmt :=
  .seq s100 csDepthIteStmt parserRunCatchSwitchRetNull

private theorem cs_runTask_stmt_seq_nonnormal
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State) (s : Span)
    (a b : Stmt) (e : Exit) (hne : ∀ st', e ≠ .normal st')
    (ha : runTask p o fuel (.stmt st a) = .ex e) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = .ex e := by
  cases e with
  | normal st' => exact absurd rfl (hne st')
  | returned v st' =>
      rw [runTask.eq_def]
      simp [execThen, TaskRes.asExit, ha]
  | errored code st' =>
      rw [runTask.eq_def]
      simp [execThen, TaskRes.asExit, ha]
  | broke st' =>
      rw [runTask.eq_def]
      simp [execThen, TaskRes.asExit, ha]
  | continued st' =>
      rw [runTask.eq_def]
      simp [execThen, TaskRes.asExit, ha]
  | faulted f =>
      rw [runTask.eq_def]
      simp [execThen, TaskRes.asExit, ha]
  | exhausted =>
      rw [runTask.eq_def]
      simp [execThen, TaskRes.asExit, ha]

private theorem cs_if1_true_branch
    (o : ExternOracle) (st : State) (r : TaskRes)
    (hg : runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hb : runTask csP o 92 (.stmt st parserRunCatchSwitchValidUtf8If) = r) :
    runTask csP o 93 (.stmt st csIf1Stmt) = r :=
  cs_runTask_stmt_ite_true csP o 92 st s100
    parserRunCatchSwitchSawHighCond parserRunCatchSwitchValidUtf8If
    (.skip s100) st r hg hb

private theorem cs_body_from_if1_returned
    (o : ExternOracle) (st : State) (v : Val) (st' : State)
    (hif1 : runTask csP o 93 (.stmt st csIf1Stmt) =
      .ex (.returned v st')) :
    runTask csP o 94 (.stmt st parserRunCatchSwitchRefusedBody) =
      .ex (.returned v st') := by
  have h := runTask_stmt_seq_returned csP o 93 st s100
    csIf1Stmt csIf2SeqStmt v st' hif1
  simpa [parserRunCatchSwitchRefusedBody, csIf1Stmt, csIf2SeqStmt,
    csDepthIteStmt] using h

private theorem cs_body_from_if1_errored
    (o : ExternOracle) (st : State) (code : Nat) (st' : State)
    (hif1 : runTask csP o 93 (.stmt st csIf1Stmt) =
      .ex (.errored code st')) :
    runTask csP o 94 (.stmt st parserRunCatchSwitchRefusedBody) =
      .ex (.errored code st') := by
  have h := cs_runTask_stmt_seq_errored csP o 93 st s100
    csIf1Stmt csIf2SeqStmt code st' hif1
  simpa [parserRunCatchSwitchRefusedBody, csIf1Stmt, csIf2SeqStmt,
    csDepthIteStmt] using h

private theorem cs_body_from_if1_faulted
    (o : ExternOracle) (st : State) (f : SemFault)
    (hif1 : runTask csP o 93 (.stmt st csIf1Stmt) =
      .ex (.faulted f)) :
    runTask csP o 94 (.stmt st parserRunCatchSwitchRefusedBody) =
      .ex (.faulted f) := by
  have h := runTask_stmt_seq_faulted csP o 93 st s100
    csIf1Stmt csIf2SeqStmt f hif1
  simpa [parserRunCatchSwitchRefusedBody, csIf1Stmt, csIf2SeqStmt,
    csDepthIteStmt] using h

private theorem cs_retNull_at_92
    (o : ExternOracle) (st : State) :
    runTask csP o 92 (.stmt st parserRunCatchSwitchRetNull) =
      .ex (.returned csNullVal st) := by
  have hnull : runTask csP o 91
      (.expr st (.nullLit s100 materializeRetTy)) =
      .ev (.ok csNullVal st) := by
    have h := runTask_expr_nullLit csP o 90 st s100
      (.ptr false sinkPyObjectTy)
    simpa [csNullVal, materializeRetTy] using h
  have hret := runTask_stmt_ret csP o 91 st s100
    (.nullLit s100 materializeRetTy) csNullVal st hnull
  simpa [parserRunCatchSwitchRetNull] using hret

private theorem cs_body_from_depth_normal_returned
    (o : ExternOracle) (st stA : State)
    (hif1 : runTask csP o 93 (.stmt st csIf1Stmt) =
      .ex (.normal st))
    (hdepthIte : runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.normal stA)) :
    runTask csP o 94 (.stmt st parserRunCatchSwitchRefusedBody) =
      .ex (.returned csNullVal stA) := by
  have hret := cs_retNull_at_92 o stA
  have hif2 : runTask csP o 93 (.stmt st csIf2SeqStmt) =
      .ex (.returned csNullVal stA) := by
    have h := runTask_stmt_seq csP o 92 st s100 csDepthIteStmt
      parserRunCatchSwitchRetNull stA (.ex (.returned csNullVal stA))
      hdepthIte hret
    simpa [csIf2SeqStmt] using h
  have hbody := runTask_stmt_seq csP o 93 st s100 csIf1Stmt csIf2SeqStmt
    st (.ex (.returned csNullVal stA)) hif1 hif2
  simpa [parserRunCatchSwitchRefusedBody, csIf1Stmt, csIf2SeqStmt,
    csDepthIteStmt] using hbody

private theorem cs_body_from_depth_faulted
    (o : ExternOracle) (st : State) (f : SemFault)
    (hif1 : runTask csP o 93 (.stmt st csIf1Stmt) =
      .ex (.normal st))
    (hdepthIte : runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.faulted f)) :
    runTask csP o 94 (.stmt st parserRunCatchSwitchRefusedBody) =
      .ex (.faulted f) := by
  have hif2 : runTask csP o 93 (.stmt st csIf2SeqStmt) =
      .ex (.faulted f) := by
    have h := runTask_stmt_seq_faulted csP o 92 st s100 csDepthIteStmt
      parserRunCatchSwitchRetNull f hdepthIte
    simpa [csIf2SeqStmt] using h
  have hbody := runTask_stmt_seq csP o 93 st s100 csIf1Stmt csIf2SeqStmt
    st (.ex (.faulted f)) hif1 hif2
  simpa [parserRunCatchSwitchRefusedBody, csIf1Stmt, csIf2SeqStmt,
    csDepthIteStmt] using hbody

private theorem cs_refused_prefix
    (o : ExternOracle) (parserVal docVal nVal outVal : Val) (hIn hR : Heap)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (e : Exit) (hne : ∀ st', e ≠ .normal st')
    (hbody : runTask csP o 94
      (.stmt (csRefusedArmState parserVal docVal nVal outVal hR)
        parserRunCatchSwitchRefusedBody) = .ex e) :
    runTask csP o 98
      (.stmt (csEntryState parserVal docVal nVal outVal hIn)
        parserRunCatchSwitchFunc.body) = .ex e := by
  let stEntry := csEntryState parserVal docVal nVal outVal hIn
  let args : List Val := [parserVal, docVal, nVal, outVal]
  let stAfterCall : State := { stEntry with heap := hR }
  let stSw : State :=
    { stAfterCall with env := ⟨4, .err scanErrorTy 3, .const⟩ :: stAfterCall.env }
  let stArm : State :=
    { stSw with env := ⟨5, .err scanErrorTy 3, .const⟩ :: stSw.env }
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, parserVal, .const⟩ := by
    simpa [stEntry] using csEntryState_lookup0 parserVal docVal nVal outVal hIn
  have hcallEntry : o.call 1000 [parserVal] stEntry.heap =
      some (.ok (.err scanErrorTy 3, hR)) := by
    simpa [stEntry, csEntryState] using hRun
  have hrun : runTask csP o 96 (.expr stEntry parserRunCatchSwitchRunCall) =
      .ev (.ok (.err scanErrorTy 3) stAfterCall) := by
    have h := parserRunCatchSwitch_runCall_eval o stEntry parserVal 93 hlook0
      (.ok (.err scanErrorTy 3, hR)) hcallEntry
    simpa [stAfterCall] using h
  have hlook4 : Env.lookup stSw.env 4 =
      some ⟨4, .err scanErrorTy 3, .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut : runTask csP o 95 (.expr stSw (.local s100 4 scanErrorTy)) =
      .ev (.ok (.err scanErrorTy 3) stSw) :=
    runTask_expr_local csP o 94 stSw s100 4 scanErrorTy
      ⟨4, .err scanErrorTy 3, .const⟩ hlook4
  have hstArmEq : stArm = csRefusedArmState parserVal docVal nVal outVal hR := by
    simp [stArm, stSw, stAfterCall, stEntry, csRefusedArmState, csEntryState,
      csEntryEnv]
  have harmInit : runTask csP o 94
      (.expr stSw (.errLit s100 scanErrorTy 3)) =
      .ev (.ok (.err scanErrorTy 3) stSw) :=
    runTask_expr_errLit csP o 93 stSw s100 scanErrorTy 3
  have hbodyArm : runTask csP o 94
      (.stmt { stSw with env :=
          ⟨5, .err scanErrorTy 3, .const⟩ :: stSw.env }
        parserRunCatchSwitchRefusedBody) = .ex e := by
    have hstate : { stSw with env :=
        ⟨5, .err scanErrorTy 3, .const⟩ :: stSw.env } = stArm := rfl
    rw [hstate]
    simpa [hstArmEq] using hbody
  have harm : runTask csP o 95
      (.stmt stSw parserRunCatchSwitchRefusedArm.2) = .ex e := by
    have h := runTask_stmt_decl csP o 94 stSw s100 .const 5 scanErrorTy
      (.errLit s100 scanErrorTy 3) parserRunCatchSwitchRefusedBody
      (.err scanErrorTy 3) stSw (.ex e) harmInit hbodyArm
    simpa [parserRunCatchSwitchRefusedArm] using h
  have hswitch : runTask csP o 96
      (.stmt stSw parserRunCatchSwitchSwitchStmt) = .ex e := by
    have h := runTask_stmt_switchStmt csP o 95 stSw s100
      (.local s100 4 scanErrorTy)
      [parserRunCatchSwitchRefusedArm, parserRunCatchSwitchRetArm 0,
       parserRunCatchSwitchRetArm 1, parserRunCatchSwitchRetArm 2]
      (some (.skip s100)) (.err scanErrorTy 3) stSw hscrut
    rw [parserRunCatchSwitch_firstArm_refused] at h
    simpa [parserRunCatchSwitchSwitchStmt, harm] using h
  have hcatch : runTask csP o 97
      (.stmt stEntry parserRunCatchSwitchCatchStmt) = .ex e := by
    have hbodySw : runTask csP o 96
        (.stmt { stAfterCall with env :=
            ⟨4, .err scanErrorTy 3, .const⟩ :: stAfterCall.env }
          parserRunCatchSwitchSwitchStmt) = .ex e := by
      simpa [stSw] using hswitch
    have h := runTask_stmt_decl csP o 96 stEntry s100 .const 4 scanErrorTy
      parserRunCatchSwitchRunCall parserRunCatchSwitchSwitchStmt
      (.err scanErrorTy 3) stAfterCall (.ex e) hrun hbodySw
    simpa [parserRunCatchSwitchCatchStmt] using h
  have hbody98 : runTask csP o 98
      (.stmt stEntry parserRunCatchSwitchFunc.body) = .ex e := by
    have h := cs_runTask_stmt_seq_nonnormal csP o 97 stEntry s100
      parserRunCatchSwitchCatchStmt parserRunCatchSwitchRetNull e hne hcatch
    simpa [parserRunCatchSwitchFunc, parserRunCatchSwitchRetNull] using h
  simpa [stEntry] using hbody98

private theorem cs_call_of_body_returned
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (st' : State)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hbody : runTask csP o 94
      (.stmt (csRefusedArmState parserVal docVal nVal outVal hR)
        parserRunCatchSwitchRefusedBody) = .ex (.returned csNullVal st'))
    (hdefers : st'.defers = [])
    (hnext : st'.nextAlloc = initialState.nextAlloc) :
    call parserRunCatchSwitchProgram o 100 0
      [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with heap := st'.heap } := by
  let st0 : State := { initialState with heap := hIn }
  let args : List Val := csParamsArgs parserVal docVal nVal outVal
  let stEntry := csEntryState parserVal docVal nVal outVal hIn
  have hne : ∀ st : State, Exit.returned csNullVal st' ≠ .normal st := by
    intro st h
    cases h
  have hbody98 := cs_refused_prefix o parserVal docVal nVal outVal hIn hR
    hRun (.returned csNullVal st') hne hbody
  have hstEntryEq :
      ({ st0 with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] } : State) = stEntry := by
    simp [st0, stEntry, csEntryState, csEntryEnv, args, csParamsArgs,
      Env.ofParams, parserRunCatchSwitchFunc]
  have hblock : runTask parserRunCatchSwitchProgram o 99
      (.stmt stEntry (Stmt.block parserRunCatchSwitchFunc.span
        parserRunCatchSwitchFunc.body)) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st') := by
    have hb : runTask parserRunCatchSwitchProgram o 98
        (.stmt { stEntry with defers := [] } parserRunCatchSwitchFunc.body) =
        .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st') := by
      simpa [stEntry, csEntryState, csNullVal] using hbody98
    have hst' : { st' with defers := stEntry.defers } = st' := by
      have h0 : stEntry.defers = [] := rfl
      rw [h0]
      cases st'
      simp_all
    have h := runTask_stmt_block_returned parserRunCatchSwitchProgram o 97
      stEntry parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body
      (.opt (.ptr false sinkPyObjectTy) none) st' hb hdefers
    simpa [hst'] using h
  have hfunc : parserRunCatchSwitchProgram.func? 0 =
      some parserRunCatchSwitchFunc := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchFunc, Program.func?]
  have hlen : args.length = parserRunCatchSwitchFunc.params.length := by
    simp [args, csParamsArgs, parserRunCatchSwitchFunc]
  have hvok : (.opt (.ptr false sinkPyObjectTy) none : Val).hasTy
      materializeRetTy = true := by
    change (materializeRetTy == materializeRetTy) = true
    exact ty_beq_self materializeRetTy
  have hnotret : (.opt (.ptr false sinkPyObjectTy) none : Val).hasTy
      (.errorUnion materializeFailErrs materializeRetTy) = false := by
    change tyEqD (Ty.optional (Ty.ptr false sinkPyObjectTy))
      (Ty.errorUnion materializeFailErrs
        (Ty.optional (Ty.ptr false sinkPyObjectTy))) = false
    rfl
  have hCallRun : runTask parserRunCatchSwitchProgram o 100 (.call 0 args st0) =
      .run (.ok (.ok materializeInnerRetTy
          (.opt (.ptr false sinkPyObjectTy) none))
        { st' with env := st0.env, defers := st0.defers }) := by
    have hbodyCall : runTask parserRunCatchSwitchProgram o 99
        (.stmt { st0 with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] }
          (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
        .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st') := by
      rw [hstEntryEq]
      exact hblock
    have h := runTask_call_returned_errorUnion_ok parserRunCatchSwitchProgram o 99
      0 args st0 parserRunCatchSwitchFunc materializeFailErrs materializeRetTy
      (.opt (.ptr false sinkPyObjectTy) none) st' hfunc hlen rfl hvok hnotret
      hbodyCall
    simpa [parserRunCatchSwitchFunc] using h
  have hCallRunLit : runTask parserRunCatchSwitchProgram o 100
      (.call 0 [parserVal, docVal, nVal, outVal]
        { initialState with heap := hIn }) =
      .run (.ok (.ok materializeInnerRetTy
          (.opt (.ptr false sinkPyObjectTy) none))
        { st' with env := st0.env, defers := st0.defers }) := by
    simpa [st0, args, csParamsArgs] using hCallRun
  have hstate : { st' with env := st0.env, defers := st0.defers } =
      { initialState with heap := st'.heap } := by
    simp [st0, initialState, hdefers, hnext]
  simp only [call]
  rw [hCallRunLit, hstate]
  rfl

private theorem cs_materializeFailErrs_contains (e : Nat)
    (he : e = 0 ∨ e = 1 ∨ e = 2) :
    materializeFailErrs.contains e = true := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem cs_call_of_body_errored
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (e : Nat) (st' : State)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (he : e = 0 ∨ e = 1 ∨ e = 2)
    (hbody : runTask csP o 94
      (.stmt (csRefusedArmState parserVal docVal nVal outVal hR)
        parserRunCatchSwitchRefusedBody) = .ex (.errored e st'))
    (hdefers : st'.defers = [])
    (hnext : st'.nextAlloc = initialState.nextAlloc) :
    call parserRunCatchSwitchProgram o 100 0
      [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.err materializeInnerRetTy e) { initialState with heap := st'.heap } := by
  let st0 : State := { initialState with heap := hIn }
  let args : List Val := csParamsArgs parserVal docVal nVal outVal
  let stEntry := csEntryState parserVal docVal nVal outVal hIn
  have hne : ∀ st : State, Exit.errored e st' ≠ .normal st := by
    intro st h
    cases h
  have hbody98 := cs_refused_prefix o parserVal docVal nVal outVal hIn hR
    hRun (.errored e st') hne hbody
  have hstEntryEq :
      ({ st0 with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] } : State) = stEntry := by
    simp [st0, stEntry, csEntryState, csEntryEnv, args, csParamsArgs,
      Env.ofParams, parserRunCatchSwitchFunc]
  have hblock : runTask parserRunCatchSwitchProgram o 99
      (.stmt stEntry (Stmt.block parserRunCatchSwitchFunc.span
        parserRunCatchSwitchFunc.body)) =
      .ex (.errored e st') := by
    have hb : runTask parserRunCatchSwitchProgram o 98
        (.stmt { stEntry with defers := [] } parserRunCatchSwitchFunc.body) =
        .ex (.errored e st') := by
      simpa [stEntry, csEntryState] using hbody98
    have hst' : { st' with defers := stEntry.defers } = st' := by
      have h0 : stEntry.defers = [] := rfl
      rw [h0]
      cases st'
      simp_all
    have h := cs_runTask_stmt_block_errored parserRunCatchSwitchProgram o 97
      stEntry parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body
      e st' hb hdefers
    simpa [hst'] using h
  have hfunc : parserRunCatchSwitchProgram.func? 0 =
      some parserRunCatchSwitchFunc := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchFunc, Program.func?]
  have hlen : args.length = parserRunCatchSwitchFunc.params.length := by
    simp [args, csParamsArgs, parserRunCatchSwitchFunc]
  have hCallRun : runTask parserRunCatchSwitchProgram o 100 (.call 0 args st0) =
      .run (.ok (.err materializeInnerRetTy e)
        { st' with env := st0.env, defers := st0.defers }) := by
    have hbodyCall : runTask parserRunCatchSwitchProgram o 99
        (.stmt { st0 with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] }
          (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
        .ex (.errored e st') := by
      rw [hstEntryEq]
      exact hblock
    have h := cs_runTask_call_errored parserRunCatchSwitchProgram o 99
      0 args st0 parserRunCatchSwitchFunc materializeFailErrs materializeRetTy
      e st' hfunc hlen rfl (cs_materializeFailErrs_contains e he) hbodyCall
    simpa [parserRunCatchSwitchFunc] using h
  have hCallRunLit : runTask parserRunCatchSwitchProgram o 100
      (.call 0 [parserVal, docVal, nVal, outVal]
        { initialState with heap := hIn }) =
      .run (.ok (.err materializeInnerRetTy e)
        { st' with env := st0.env, defers := st0.defers }) := by
    simpa [st0, args, csParamsArgs] using hCallRun
  have hstate : { st' with env := st0.env, defers := st0.defers } =
      { initialState with heap := st'.heap } := by
    simp [st0, initialState, hdefers, hnext]
  simp only [call]
  rw [hCallRunLit, hstate]
  rfl

private theorem cs_call_of_body_faulted
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (f : SemFault)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hbody : runTask csP o 94
      (.stmt (csRefusedArmState parserVal docVal nVal outVal hR)
        parserRunCatchSwitchRefusedBody) = .ex (.faulted f)) :
    call parserRunCatchSwitchProgram o 100 0
      [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .fault f := by
  let st0 : State := { initialState with heap := hIn }
  let args : List Val := csParamsArgs parserVal docVal nVal outVal
  let stEntry := csEntryState parserVal docVal nVal outVal hIn
  have hne : ∀ st : State, Exit.faulted f ≠ .normal st := by
    intro st h
    cases h
  have hbody98 := cs_refused_prefix o parserVal docVal nVal outVal hIn hR
    hRun (.faulted f) hne hbody
  have hstEntryEq :
      ({ st0 with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] } : State) = stEntry := by
    simp [st0, stEntry, csEntryState, csEntryEnv, args, csParamsArgs,
      Env.ofParams, parserRunCatchSwitchFunc]
  have hblock : runTask parserRunCatchSwitchProgram o 99
      (.stmt stEntry (Stmt.block parserRunCatchSwitchFunc.span
        parserRunCatchSwitchFunc.body)) =
      .ex (.faulted f) := by
    have hb : runTask parserRunCatchSwitchProgram o 98
        (.stmt { stEntry with defers := [] } parserRunCatchSwitchFunc.body) =
        .ex (.faulted f) := by
      simpa [stEntry, csEntryState] using hbody98
    exact runTask_stmt_block_faulted parserRunCatchSwitchProgram o 99 (by decide)
      stEntry parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body f hb
  have hfunc : parserRunCatchSwitchProgram.func? 0 =
      some parserRunCatchSwitchFunc := by
    simp [parserRunCatchSwitchProgram, parserRunCatchSwitchFunc, Program.func?]
  have hlen : args.length = parserRunCatchSwitchFunc.params.length := by
    simp [args, csParamsArgs, parserRunCatchSwitchFunc]
  have hCallRun : runTask parserRunCatchSwitchProgram o 100 (.call 0 args st0) =
      .run (.fault f) := by
    have hbodyCall : runTask parserRunCatchSwitchProgram o 99
        (.stmt { st0 with env := Env.ofParams parserRunCatchSwitchFunc.params args, defers := [] }
          (Stmt.block parserRunCatchSwitchFunc.span parserRunCatchSwitchFunc.body)) =
        .ex (.faulted f) := by
      rw [hstEntryEq]
      exact hblock
    have h := runTask_call_faulted parserRunCatchSwitchProgram o 100 (by decide)
      0 args st0 parserRunCatchSwitchFunc f hfunc hlen hbodyCall
    simpa [parserRunCatchSwitchFunc] using h
  have hCallRunLit : runTask parserRunCatchSwitchProgram o 100
      (.call 0 [parserVal, docVal, nVal, outVal]
        { initialState with heap := hIn }) =
      .run (.fault f) := by
    simpa [st0, args, csParamsArgs] using hCallRun
  simp only [call]
  rw [hCallRunLit]
  rfl

private theorem cs_guard_true_expr
    (o : ExternOracle) (st : State) (dP : PtrDesc)
    (parserVal docVal nVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h1 : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, nVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hG : csOuterGuardTrue o dP docVal nVal st.heap) :
    runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool true)) st) := by
  rcases hG with hSawTrue | ⟨hSawFalse, hAsciiFalse⟩
  · exact cs_sawHighCond_true_saw o st dP parserVal h0 hParser hSawTrue
  · exact cs_sawHighCond_true_ascii_false o st dP parserVal docVal nVal
      h0 h1 h2 hParser hSawFalse hAsciiFalse

private theorem cs_depthIte_true_at_92
    (o : ExternOracle) (st : State) (dP dOut : PtrDesc)
    (parserVal outVal : Val) (offsetVal initS initR initO : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hDepth : csRefusalField dP st.heap "depth" (.scalar (.bool true)))
    (hOffsetRead : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 3 8)
      "offset" (.scalar (.int false 64 offsetVal)))
    (hOffsetLt : offsetVal < 2 ^ 64) :
    runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.normal { st with
        heap := csDepthTrueHeap st.heap dOut 3 offsetVal }) := by
  have hcond := cs_refusalFieldExpr_depth_eval o st dP parserVal true
    h0 hParser hDepth
  have hthen := cs_depthThen_eval o st dP dOut parserVal outVal offsetVal
    initS initR initO h0 h3 hParser hOut hOutConst hOutAlloc hOffsetRead hOffsetLt
  have h := cs_runTask_stmt_ite_true csP o 91 st s100
    parserRunCatchSwitchDepthCond parserRunCatchSwitchDepthThen
    parserRunCatchSwitchDepthElse st (runTask csP o 91
      (.stmt st parserRunCatchSwitchDepthThen)) hcond (by rfl)
  rw [hthen] at h
  simpa [csDepthIteStmt] using h

private theorem cs_depthIte_false_at_92
    (o : ExternOracle) (st : State) (dP dOut : PtrDesc)
    (parserVal outVal reasonArgVal : Val)
    (rejectVal offsetVal initS initR initO : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hDepth : csRefusalField dP st.heap "depth" (.scalar (.bool false)))
    (hReasonRead : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal)
    (hReject : o.call 1003 [reasonArgVal]
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) =
      some (.ok (.scalar (.int false 64 rejectVal),
        materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)))
    (hRejectLt : rejectVal < 2 ^ 64)
    (hOffsetRead : csRefusalField dP
      (materializeHeapWrite
        (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
        dOut.alloc (dOut.offset + 8) rejectVal 8)
      "offset" (.scalar (.int false 64 offsetVal)))
    (hOffsetLt : offsetVal < 2 ^ 64) :
    runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.normal { st with
        heap := materializeOutcomeHeap st.heap dOut 1 rejectVal offsetVal }) := by
  have hcond := cs_refusalFieldExpr_depth_eval o st dP parserVal false
    h0 hParser hDepth
  have helse := cs_depthElse_eval o st dP dOut parserVal outVal reasonArgVal
    rejectVal offsetVal initS initR initO h0 h3 hParser hOut hOutConst
    hOutAlloc hReasonRead hReject hRejectLt hOffsetRead hOffsetLt
  have h := cs_runTask_stmt_ite_false csP o 91 st s100
    parserRunCatchSwitchDepthCond parserRunCatchSwitchDepthThen
    parserRunCatchSwitchDepthElse st (runTask csP o 91
      (.stmt st parserRunCatchSwitchDepthElse)) hcond (by rfl)
  rw [helse] at h
  simpa [csDepthIteStmt] using h

private theorem cs_depthIte_reject_unmodeled_at_92
    (o : ExternOracle) (st : State) (dP dOut : PtrDesc)
    (parserVal outVal reasonArgVal : Val)
    (initS initR initO : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, parserVal, .const⟩)
    (h3 : Env.lookup st.env 3 = some ⟨3, outVal, .const⟩)
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initS initR initO))
    (hDepth : csRefusalField dP st.heap "depth" (.scalar (.bool false)))
    (hReasonRead : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal)
    (hRejectNone : o.call 1003 [reasonArgVal]
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) = none) :
    runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.faulted (.unmodeledExtern 1003)) := by
  have hcond := cs_refusalFieldExpr_depth_eval o st dP parserVal false
    h0 hParser hDepth
  have helse := cs_depthElse_reject_unmodeled o st dP dOut parserVal outVal
    reasonArgVal initS initR initO h0 h3 hParser hOut hOutConst hOutAlloc
    hReasonRead hRejectNone
  have h := cs_runTask_stmt_ite_false csP o 91 st s100
    parserRunCatchSwitchDepthCond parserRunCatchSwitchDepthThen
    parserRunCatchSwitchDepthElse st (runTask csP o 91
      (.stmt st parserRunCatchSwitchDepthElse)) hcond (by rfl)
  rw [helse] at h
  simpa [csDepthIteStmt] using h

theorem parserRunCatchSwitch_refused_utf8_invalid
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (dP dOut : PtrDesc)
    (n initStatus initReason initOffset : Nat)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hNVal : nVal = .scalar (.int false 64 n)) (hNlt : n < 2 ^ 64)
    (hOutAlloc : hR.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset))
    (hGuard : csOuterGuardTrue o dP docVal nVal hR)
    (hUtf8 : o.call 1002 [docVal, nVal] hR =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool false)), hR))) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with heap := materializeOutcomeHeap hR dOut 1 7 n } ∧
    csOutcomeAt dOut (materializeOutcomeHeap hR dOut 1 7 n) 1 7 n := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have h3 := csRefusedArmState_lookup3 parserVal docVal nVal outVal hR
  have hg : runTask csP o 92 (.expr st parserRunCatchSwitchSawHighCond) =
      .ev (.ok (.scalar (.bool true)) st) :=
    cs_guard_true_expr o st dP parserVal docVal nVal h0 h1 h2 hParser
      (by simpa [st, csRefusedArmState] using hGuard)
  have hOutAllocSt : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset) := by
    simpa [st, csRefusedArmState] using hOutAlloc
  have hUtf8St : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool false)), st.heap)) := by
    simpa [st, csRefusedArmState] using hUtf8
  let stFinal : State :=
    { st with heap := materializeOutcomeHeap st.heap dOut 1 7 n }
  have hif : runTask csP o 92
      (.stmt st parserRunCatchSwitchValidUtf8If) =
      .ex (.returned csNullVal stFinal) := by
    have h := cs_validUtf8If_invalid o st docVal nVal outVal dOut n
      initStatus initReason initOffset h1 h2 h3 hOut hOutConst hNVal hNlt
      hOutAllocSt hUtf8St
    simpa [stFinal] using h
  have hif1 := cs_if1_true_branch o st (.ex (.returned csNullVal stFinal)) hg hif
  have hbody := cs_body_from_if1_returned o st csNullVal stFinal hif1
  have hdefers : stFinal.defers = [] := by
    simp [stFinal, st, csRefusedArmState]
  have hnext : stFinal.nextAlloc = initialState.nextAlloc := by
    simp [stFinal, st, csRefusedArmState, initialState]
  have hcall := cs_call_of_body_returned o parserVal docVal nVal outVal
    hIn hR stFinal hRun hbody hdefers hnext
  have hcall' : call parserRunCatchSwitchProgram o 100 0
      [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with heap := materializeOutcomeHeap hR dOut 1 7 n } := by
    simpa [stFinal, st, csRefusedArmState] using hcall
  have houtcome := cs_outcomeAt_materializeOutcomeHeap hR dOut 1 7 n
    (csOutcomeAllocAt dOut.offset initStatus initReason initOffset)
    hOutAlloc (by simp [csOutcomeAllocAt]) (by decide) (by decide) hNlt
  exact ⟨hcall', houtcome⟩

theorem parserRunCatchSwitch_refused_validUtf8_error
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR hE : Heap) (dP : PtrDesc) (e : Nat)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hGuard : csOuterGuardTrue o dP docVal nVal hR)
    (hUtf8 : o.call 1002 [docVal, nVal] hR =
      some (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) e, hE)))
    (he : e = 0 ∨ e = 1 ∨ e = 2) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.err materializeInnerRetTy e) { initialState with heap := hE } := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have hg := cs_guard_true_expr o st dP parserVal docVal nVal h0 h1 h2
    hParser (by simpa [st, csRefusedArmState] using hGuard)
  have hUtf8St : o.call 1002 [docVal, nVal] st.heap =
      some (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) e, hE)) := by
    simpa [st, csRefusedArmState] using hUtf8
  let stE : State := { st with heap := hE }
  have hif : runTask csP o 92
      (.stmt st parserRunCatchSwitchValidUtf8If) = .ex (.errored e stE) := by
    have h := cs_validUtf8If_errored o st docVal nVal e hE h1 h2 hUtf8St
    simpa [stE] using h
  have hif1 := cs_if1_true_branch o st (.ex (.errored e stE)) hg hif
  have hbody := cs_body_from_if1_errored o st e stE hif1
  have hdefers : stE.defers = [] := by
    simp [stE, st, csRefusedArmState]
  have hnext : stE.nextAlloc = initialState.nextAlloc := by
    simp [stE, st, csRefusedArmState, initialState]
  have hcall := cs_call_of_body_errored o parserVal docVal nVal outVal
    hIn hR e stE hRun he hbody hdefers hnext
  simpa [stE, st, csRefusedArmState] using hcall

theorem parserRunCatchSwitch_validUtf8_unmodeled
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (dP : PtrDesc)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hGuard : csOuterGuardTrue o dP docVal nVal hR)
    (hUtf8None : o.call 1002 [docVal, nVal] hR = none) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .fault (.unmodeledExtern 1002) := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have hg := cs_guard_true_expr o st dP parserVal docVal nVal h0 h1 h2
    hParser (by simpa [st, csRefusedArmState] using hGuard)
  have hnoneSt : o.call 1002 [docVal, nVal] st.heap = none := by
    simpa [st, csRefusedArmState] using hUtf8None
  have hif : runTask csP o 92
      (.stmt st parserRunCatchSwitchValidUtf8If) =
      .ex (.faulted (.unmodeledExtern 1002)) :=
    cs_validUtf8If_fault o st docVal nVal h1 h2 hnoneSt
  have hif1 := cs_if1_true_branch o st
    (.ex (.faulted (.unmodeledExtern 1002))) hg hif
  have hbody := cs_body_from_if1_faulted o st (.unmodeledExtern 1002) hif1
  exact cs_call_of_body_faulted o parserVal docVal nVal outVal hIn hR
    (.unmodeledExtern 1002) hRun hbody

theorem parserRunCatchSwitch_isAscii_unmodeled
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (dP : PtrDesc)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hSawFalse : readPtrField? parserRunCatchSwitchProgram dP parserTy
        "saw_high" hR = .ok (.scalar (.bool false)))
    (hAsciiNone : o.call 1001 [docVal, nVal] hR = none) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .fault (.unmodeledExtern 1001) := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have hSawSt : readPtrField? csP dP parserTy "saw_high" st.heap =
      .ok (.scalar (.bool false)) := by
    simpa [st, csRefusedArmState] using hSawFalse
  have hAsciiSt : o.call 1001 [docVal, nVal] st.heap = none := by
    simpa [st, csRefusedArmState] using hAsciiNone
  have hcond := cs_sawHighCond_fault_ascii_none o st dP parserVal
    docVal nVal h0 h1 h2 hParser hSawSt hAsciiSt
  have hif1 := cs_if1_fault o st (.unmodeledExtern 1001) hcond
  have hbody := cs_body_from_if1_faulted o st (.unmodeledExtern 1001) hif1
  exact cs_call_of_body_faulted o parserVal docVal nVal outVal hIn hR
    (.unmodeledExtern 1001) hRun hbody

theorem parserRunCatchSwitch_refused_depth_true
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (dP dOut : PtrDesc)
    (offsetVal initStatus initReason initOffset : Nat)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : hR.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset))
    (hReach :
      (readPtrField? parserRunCatchSwitchProgram dP parserTy
          "saw_high" hR = .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] hR =
         some (.ok (.scalar (.bool true), hR))) ∨
      (csOuterGuardTrue o dP docVal nVal hR ∧
       o.call 1002 [docVal, nVal] hR =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hR))))
    (hDepth : csRefusalField dP hR "depth" (.scalar (.bool true)))
    (hOffsetRead : csRefusalField dP
      (materializeHeapWrite hR dOut.alloc dOut.offset 3 8)
      "offset" (.scalar (.int false 64 offsetVal)))
    (hOffsetLt : offsetVal < 2 ^ 64)
    (hInitReasonLt : initReason < 2 ^ 64) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with heap := csDepthTrueHeap hR dOut 3 offsetVal } ∧
    csOutcomeAt dOut (csDepthTrueHeap hR dOut 3 offsetVal) 3 initReason offsetVal := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have h3 := csRefusedArmState_lookup3 parserVal docVal nVal outVal hR
  have hOutAllocSt : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset) := by
    simpa [st, csRefusedArmState] using hOutAlloc
  have hDepthSt : csRefusalField dP st.heap "depth" (.scalar (.bool true)) := by
    simpa [st, csRefusedArmState] using hDepth
  have hOffsetReadSt : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 3 8)
      "offset" (.scalar (.int false 64 offsetVal)) := by
    simpa [st, csRefusedArmState] using hOffsetRead
  have hReachSt :
      (readPtrField? csP dP parserTy "saw_high" st.heap =
         .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] st.heap =
         some (.ok (.scalar (.bool true), st.heap))) ∨
      (csOuterGuardTrue o dP docVal nVal st.heap ∧
       o.call 1002 [docVal, nVal] st.heap =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), st.heap))) := by
    simpa [st, csRefusedArmState] using hReach
  have hif1 := cs_if1_normal_reach o parserVal docVal nVal outVal hR dP
    hParser hReachSt
  have hif1' : runTask csP o 93 (.stmt st csIf1Stmt) = .ex (.normal st) := by
    simpa [st, csIf1Stmt] using hif1
  have hdepthIte := cs_depthIte_true_at_92 o st dP dOut parserVal outVal
    offsetVal initStatus initReason initOffset h0 h3 hParser hOut hOutConst
    hOutAllocSt hDepthSt hOffsetReadSt hOffsetLt
  let stA : State := { st with
    heap := csDepthTrueHeap st.heap dOut 3 offsetVal }
  have hdepthIte' : runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.normal stA) := by
    simpa [stA] using hdepthIte
  have hbody := cs_body_from_depth_normal_returned o st stA hif1' hdepthIte'
  have hdefers : stA.defers = [] := by
    simp [stA, st, csRefusedArmState]
  have hnext : stA.nextAlloc = initialState.nextAlloc := by
    simp [stA, st, csRefusedArmState, initialState]
  have hcall := cs_call_of_body_returned o parserVal docVal nVal outVal
    hIn hR stA hRun hbody hdefers hnext
  have hcall' : call parserRunCatchSwitchProgram o 100 0
      [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with heap := csDepthTrueHeap hR dOut 3 offsetVal } := by
    simpa [stA, st, csRefusedArmState] using hcall
  have houtcome := csDepthTrueHeap_outcomeAt hR dOut initStatus initReason
    initOffset 3 offsetVal
    (csOutcomeAllocAt dOut.offset initStatus initReason initOffset)
    hOutAlloc rfl (by decide) hInitReasonLt hOffsetLt
  exact ⟨hcall', houtcome⟩

theorem parserRunCatchSwitch_refused_depth_false
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (dP dOut : PtrDesc)
    (reasonArgVal : Val) (rejectVal offsetVal : Nat)
    (initStatus initReason initOffset : Nat)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : hR.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset))
    (hReach :
      (readPtrField? parserRunCatchSwitchProgram dP parserTy
          "saw_high" hR = .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] hR =
         some (.ok (.scalar (.bool true), hR))) ∨
      (csOuterGuardTrue o dP docVal nVal hR ∧
       o.call 1002 [docVal, nVal] hR =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hR))))
    (hDepth : csRefusalField dP hR "depth" (.scalar (.bool false)))
    (hReasonRead : csRefusalField dP
      (materializeHeapWrite hR dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal)
    (hReject : o.call 1003 [reasonArgVal]
      (materializeHeapWrite hR dOut.alloc dOut.offset 1 8) =
      some (.ok (.scalar (.int false 64 rejectVal),
        materializeHeapWrite hR dOut.alloc dOut.offset 1 8)))
    (hRejectLt : rejectVal < 2 ^ 64)
    (hOffsetRead : csRefusalField dP
      (materializeHeapWrite
        (materializeHeapWrite hR dOut.alloc dOut.offset 1 8)
        dOut.alloc (dOut.offset + 8) rejectVal 8)
      "offset" (.scalar (.int false 64 offsetVal)))
    (hOffsetLt : offsetVal < 2 ^ 64) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with
          heap := materializeOutcomeHeap hR dOut 1 rejectVal offsetVal } ∧
    csOutcomeAt dOut
      (materializeOutcomeHeap hR dOut 1 rejectVal offsetVal)
      1 rejectVal offsetVal := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have h3 := csRefusedArmState_lookup3 parserVal docVal nVal outVal hR
  have hOutAllocSt : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset) := by
    simpa [st, csRefusedArmState] using hOutAlloc
  have hDepthSt : csRefusalField dP st.heap "depth" (.scalar (.bool false)) := by
    simpa [st, csRefusedArmState] using hDepth
  have hReasonReadSt : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal := by
    simpa [st, csRefusedArmState] using hReasonRead
  have hRejectSt : o.call 1003 [reasonArgVal]
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) =
      some (.ok (.scalar (.int false 64 rejectVal),
        materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)) := by
    simpa [st, csRefusedArmState] using hReject
  have hOffsetReadSt : csRefusalField dP
      (materializeHeapWrite
        (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
        dOut.alloc (dOut.offset + 8) rejectVal 8)
      "offset" (.scalar (.int false 64 offsetVal)) := by
    simpa [st, csRefusedArmState] using hOffsetRead
  have hReachSt :
      (readPtrField? csP dP parserTy "saw_high" st.heap =
         .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] st.heap =
         some (.ok (.scalar (.bool true), st.heap))) ∨
      (csOuterGuardTrue o dP docVal nVal st.heap ∧
       o.call 1002 [docVal, nVal] st.heap =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), st.heap))) := by
    simpa [st, csRefusedArmState] using hReach
  have hif1 := cs_if1_normal_reach o parserVal docVal nVal outVal hR dP
    hParser hReachSt
  have hif1' : runTask csP o 93 (.stmt st csIf1Stmt) = .ex (.normal st) := by
    simpa [st, csIf1Stmt] using hif1
  have hdepthIte := cs_depthIte_false_at_92 o st dP dOut parserVal outVal
    reasonArgVal rejectVal offsetVal initStatus initReason initOffset
    h0 h3 hParser hOut hOutConst hOutAllocSt hDepthSt hReasonReadSt
    hRejectSt hRejectLt hOffsetReadSt hOffsetLt
  let stA : State := { st with
    heap := materializeOutcomeHeap st.heap dOut 1 rejectVal offsetVal }
  have hdepthIte' : runTask csP o 92 (.stmt st csDepthIteStmt) =
      .ex (.normal stA) := by
    simpa [stA] using hdepthIte
  have hbody := cs_body_from_depth_normal_returned o st stA hif1' hdepthIte'
  have hdefers : stA.defers = [] := by
    simp [stA, st, csRefusedArmState]
  have hnext : stA.nextAlloc = initialState.nextAlloc := by
    simp [stA, st, csRefusedArmState, initialState]
  have hcall := cs_call_of_body_returned o parserVal docVal nVal outVal
    hIn hR stA hRun hbody hdefers hnext
  have hcall' : call parserRunCatchSwitchProgram o 100 0
      [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .ok (.ok materializeInnerRetTy (.opt (.ptr false sinkPyObjectTy) none))
        { initialState with
          heap := materializeOutcomeHeap hR dOut 1 rejectVal offsetVal } := by
    simpa [stA, st, csRefusedArmState] using hcall
  have houtcome := cs_outcomeAt_materializeOutcomeHeap hR dOut 1 rejectVal
    offsetVal (csOutcomeAllocAt dOut.offset initStatus initReason initOffset)
    hOutAlloc (by simp [csOutcomeAllocAt]) (by decide) hRejectLt hOffsetLt
  exact ⟨hcall', houtcome⟩

theorem parserRunCatchSwitch_refused_rejectOf_unmodeled
    (o : ExternOracle) (parserVal docVal nVal outVal : Val)
    (hIn hR : Heap) (dP dOut : PtrDesc)
    (reasonArgVal : Val) (initStatus initReason initOffset : Nat)
    (hRun : o.call 1000 [parserVal] hIn =
      some (.ok (.err scanErrorTy 3, hR)))
    (hParser : parserVal = .singlePtr dP parserTy)
    (hOut : outVal = .singlePtr dOut sinkOutcomeTy)
    (hOutConst : dOut.isConst = false)
    (hOutAlloc : hR.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset))
    (hReach :
      (readPtrField? parserRunCatchSwitchProgram dP parserTy
          "saw_high" hR = .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] hR =
         some (.ok (.scalar (.bool true), hR))) ∨
      (csOuterGuardTrue o dP docVal nVal hR ∧
       o.call 1002 [docVal, nVal] hR =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hR))))
    (hDepth : csRefusalField dP hR "depth" (.scalar (.bool false)))
    (hReasonRead : csRefusalField dP
      (materializeHeapWrite hR dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal)
    (hRejectNone : o.call 1003 [reasonArgVal]
      (materializeHeapWrite hR dOut.alloc dOut.offset 1 8) = none) :
    call parserRunCatchSwitchProgram o 100 0
        [parserVal, docVal, nVal, outVal] { initialState with heap := hIn } =
      .fault (.unmodeledExtern 1003) := by
  let st := csRefusedArmState parserVal docVal nVal outVal hR
  have h0 := csRefusedArmState_lookup0 parserVal docVal nVal outVal hR
  have h1 := csRefusedArmState_lookup1 parserVal docVal nVal outVal hR
  have h2 := csRefusedArmState_lookup2 parserVal docVal nVal outVal hR
  have h3 := csRefusedArmState_lookup3 parserVal docVal nVal outVal hR
  have hOutAllocSt : st.heap.lookup dOut.alloc =
      some (csOutcomeAllocAt dOut.offset initStatus initReason initOffset) := by
    simpa [st, csRefusedArmState] using hOutAlloc
  have hDepthSt : csRefusalField dP st.heap "depth" (.scalar (.bool false)) := by
    simpa [st, csRefusedArmState] using hDepth
  have hReasonReadSt : csRefusalField dP
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8)
      "reason" reasonArgVal := by
    simpa [st, csRefusedArmState] using hReasonRead
  have hRejectNoneSt : o.call 1003 [reasonArgVal]
      (materializeHeapWrite st.heap dOut.alloc dOut.offset 1 8) = none := by
    simpa [st, csRefusedArmState] using hRejectNone
  have hReachSt :
      (readPtrField? csP dP parserTy "saw_high" st.heap =
         .ok (.scalar (.bool false)) ∧
       o.call 1001 [docVal, nVal] st.heap =
         some (.ok (.scalar (.bool true), st.heap))) ∨
      (csOuterGuardTrue o dP docVal nVal st.heap ∧
       o.call 1002 [docVal, nVal] st.heap =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), st.heap))) := by
    simpa [st, csRefusedArmState] using hReach
  have hif1 := cs_if1_normal_reach o parserVal docVal nVal outVal hR dP
    hParser hReachSt
  have hif1' : runTask csP o 93 (.stmt st csIf1Stmt) = .ex (.normal st) := by
    simpa [st, csIf1Stmt] using hif1
  have hdepthIte := cs_depthIte_reject_unmodeled_at_92 o st dP dOut
    parserVal outVal reasonArgVal initStatus initReason initOffset
    h0 h3 hParser hOut hOutConst hOutAllocSt hDepthSt hReasonReadSt
    hRejectNoneSt
  have hbody := cs_body_from_depth_faulted o st (.unmodeledExtern 1003)
    hif1' hdepthIte
  exact cs_call_of_body_faulted o parserVal docVal nVal outVal hIn hR
    (.unmodeledExtern 1003) hRun hbody

#print axioms parserRunCatchSwitch_refused_utf8_invalid
#print axioms parserRunCatchSwitch_refused_validUtf8_error
#print axioms parserRunCatchSwitch_validUtf8_unmodeled
#print axioms parserRunCatchSwitch_isAscii_unmodeled
#print axioms parserRunCatchSwitch_refused_depth_true
#print axioms parserRunCatchSwitch_refused_depth_false
#print axioms parserRunCatchSwitch_refused_rejectOf_unmodeled

/-! ## Concrete heaps, oracles, and non-vacuity witnesses -/

private def csWitnessParserAlloc (saw : Bool) (reason offset : Nat) (depth : Bool) : Alloc :=
  { extent := 72
    bytes := fun j =>
      if j = 32 then UInt8.ofNat (if saw then 1 else 0)
      else if 40 ≤ j ∧ j < 44 then UInt8.ofNat (Nat.shiftRight reason (8 * (j - 40)))
      else if 48 ≤ j ∧ j < 56 then UInt8.ofNat (Nat.shiftRight offset (8 * (j - 48)))
      else if j = 56 then UInt8.ofNat (if depth then 1 else 0)
      else 0
    init := fun _ => true }

private def csWitnessParserDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

private def csWitnessOutDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u8, isConst := false, many := false }

private def csWitnessDocDesc : PtrDesc :=
  { alloc := 2, offset := 0, elem := .u8, isConst := true, many := true }

private def csWitnessHeap (saw : Bool) (reason offset : Nat) (depth : Bool)
    (outStatus outReason outOffset : Nat) : Heap :=
  (Heap.empty.setAlloc 0 (csWitnessParserAlloc saw reason offset depth)).setAlloc 1
    (csOutcomeAlloc outStatus outReason outOffset)

private def csWitnessParserVal : Val :=
  .singlePtr csWitnessParserDesc parserTy

private def csWitnessDocVal : Val :=
  .manyPtr csWitnessDocDesc Ty.u8

private def csWitnessOutVal : Val :=
  .singlePtr csWitnessOutDesc sinkOutcomeTy

private def csWitnessUtf8Ty : Ty := .errorUnion [0, 1, 2] Ty.bool

private def csWitnessOracle (runVal : Option Val) (asciiVal : Option Bool)
    (utf8Val : Option (Except Nat Bool)) (rejectVal : Option Nat) : ExternOracle :=
  { call := fun fid args h =>
      match fid with
      | 1000 =>
          match runVal with
          | some v => some (.ok (v, h))
          | none => none
      | 1001 =>
          match asciiVal with
          | some b => some (.ok (.scalar (.bool b), h))
          | none => none
      | 1002 =>
          match utf8Val with
          | some (.ok b) => some (.ok (.ok csWitnessUtf8Ty (.scalar (.bool b)), h))
          | some (.error e) => some (.ok (.err csWitnessUtf8Ty e, h))
          | none => none
      | 1003 =>
          match rejectVal with
          | some r => some (.ok (.scalar (.int false 64 r), h))
          | none => none
      | _ => none }

private theorem csWitnessHeap_lookup0 (saw : Bool) (reason offset : Nat)
    (depth : Bool) (os orr oo : Nat) :
    (csWitnessHeap saw reason offset depth os orr oo).lookup 0 =
      some (csWitnessParserAlloc saw reason offset depth) := by
  simp [csWitnessHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem csWitnessHeap_lookup1 (saw : Bool) (reason offset : Nat)
    (depth : Bool) (os orr oo : Nat) :
    (csWitnessHeap saw reason offset depth os orr oo).lookup 1 =
      some (csOutcomeAlloc os orr oo) := by
  simp [csWitnessHeap, csOutcomeAlloc, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem cs_readVal_bool_at (h : Heap) (alloc off : Nat) (a : Alloc)
    (ic b : Bool)
    (hlook : h.lookup alloc = some a)
    (hbound : off + 1 ≤ a.extent)
    (huninit : Ptr.uninit? a off 1 = none)
    (hbytes : Ptr.bytesNat a off 1 = if b then 1 else 0) :
    PtrOps.readVal?
      { alloc := alloc, offset := off, elem := .bool, isConst := ic, many := false }
      Ty.bool h 0 = .ok (.scalar (.bool b)) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := off, elem := .bool, isConst := ic, many := false }
  have hcore : (Zjson.Core.Ty.bool).bytes = 1 := rfl
  have hle : decide (off + 1 ≤ a.extent) = true := decide_eq_true hbound
  have hfault : Ptr.readFault? fd h 0 = none := by
    simp [Ptr.readFault?, fd, hlook, hcore, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok (if b then 1 else 0) := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes]
  cases b <;>
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, hread,
      Val.ofIntAt?, SVal.ofIntAt?]

private theorem cs_readVal_cInt_at (h : Heap) (alloc off : Nat) (a : Alloc)
    (ic : Bool) (val : Nat)
    (hlook : h.lookup alloc = some a)
    (hbound : off + 4 ≤ a.extent)
    (huninit : Ptr.uninit? a off 4 = none)
    (hbytes : Ptr.bytesNat a off 4 = val)
    (hval : val < 2 ^ 32) :
    PtrOps.readVal?
      { alloc := alloc, offset := off, elem := .u32, isConst := ic, many := false }
      Ty.cInt h 0 = .ok (.scalar (.int true 32 val)) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := off, elem := .u32, isConst := ic, many := false }
  have hcore : (Zjson.Core.Ty.u32).bytes = 4 := rfl
  have hle : decide (off + 4 ≤ a.extent) = true := decide_eq_true hbound
  have hfault : Ptr.readFault? fd h 0 = none := by
    simp [Ptr.readFault?, fd, hlook, hcore, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok val := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes]
  simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, hread,
    Val.ofIntAt?, SVal.ofIntAt?, hval]

private theorem csWitnessParserAlloc_readable (saw : Bool) (reason offset : Nat)
    (depth : Bool) (j : Nat) (hj : j < 72) :
    (csWitnessParserAlloc saw reason offset depth).readable j = true := by
  simp [csWitnessParserAlloc, Alloc.readable, Alloc.inBounds, hj]

private theorem csWitnessParserAlloc_uninit (saw : Bool) (reason offset : Nat)
    (depth : Bool) (base n : Nat) (h : base + n ≤ 72) :
    Ptr.uninit? (csWitnessParserAlloc saw reason offset depth) base n = none := by
  apply cs_uninit_none_of_readable_range
  intro k hk
  apply csWitnessParserAlloc_readable
  omega

private theorem csWitnessParserAlloc_sawBytes (saw : Bool) (reason offset : Nat)
    (depth : Bool) :
    Ptr.bytesNat (csWitnessParserAlloc saw reason offset depth) 32 1 =
      if saw then 1 else 0 := by
  have hb : ∀ j, j < 1 → (csWitnessParserAlloc saw reason offset depth).bytes (32 + j) =
      UInt8.ofNat (Nat.shiftRight (if saw then 1 else 0) (8 * j)) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [csWitnessParserAlloc]
  have h := cs_bytesNat_of_shiftBytes (csWitnessParserAlloc saw reason offset depth) 32
    (if saw then 1 else 0) 1 hb
  have hmod : (if saw then 1 else 0) % 256 = if saw then 1 else 0 := by
    cases saw <;> decide
  rw [show 8 * 1 = 8 by decide, hmod] at h
  exact h

private theorem csWitnessParserAlloc_reasonBytes (saw : Bool) (reason offset : Nat)
    (depth : Bool) (hr : reason < 2 ^ 32) :
    Ptr.bytesNat (csWitnessParserAlloc saw reason offset depth) 40 4 = reason := by
  have hb : ∀ j, j < 4 → (csWitnessParserAlloc saw reason offset depth).bytes (40 + j) =
      UInt8.ofNat (Nat.shiftRight reason (8 * j)) := by
    intro j hj
    have h1 : 40 + j ≠ 32 := by omega
    have h2 : 40 ≤ 40 + j ∧ 40 + j < 44 := by omega
    have h3 : 40 + j - 40 = j := by omega
    simp [csWitnessParserAlloc, h1, h2, h3]
  have h := cs_bytesNat_of_shiftBytes (csWitnessParserAlloc saw reason offset depth) 40
    reason 4 hb
  rw [show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt hr] at h
  exact h

private theorem csWitnessParserAlloc_offsetBytes (saw : Bool) (reason offset : Nat)
    (depth : Bool) (ho : offset < 2 ^ 64) :
    Ptr.bytesNat (csWitnessParserAlloc saw reason offset depth) 48 8 = offset := by
  have hb : ∀ j, j < 8 → (csWitnessParserAlloc saw reason offset depth).bytes (48 + j) =
      UInt8.ofNat (Nat.shiftRight offset (8 * j)) := by
    intro j hj
    have h1 : 48 + j ≠ 32 := by omega
    have h2 : ¬ (40 ≤ 48 + j ∧ 48 + j < 44) := by omega
    have h3 : 48 ≤ 48 + j ∧ 48 + j < 56 := by omega
    have h4 : 48 + j - 48 = j := by omega
    simp [csWitnessParserAlloc, h1, h2, h3, h4]
  have h := cs_bytesNat_of_shiftBytes (csWitnessParserAlloc saw reason offset depth) 48
    offset 8 hb
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt ho] at h
  exact h

private theorem csWitnessParserAlloc_depthBytes (saw : Bool) (reason offset : Nat)
    (depth : Bool) :
    Ptr.bytesNat (csWitnessParserAlloc saw reason offset depth) 56 1 =
      if depth then 1 else 0 := by
  have hb : ∀ j, j < 1 → (csWitnessParserAlloc saw reason offset depth).bytes (56 + j) =
      UInt8.ofNat (Nat.shiftRight (if depth then 1 else 0) (8 * j)) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h1 : 56 + 0 ≠ 32 := by decide
    have h2 : ¬ (40 ≤ 56 + 0 ∧ 56 + 0 < 44) := by decide
    have h3 : ¬ (48 ≤ 56 + 0 ∧ 56 + 0 < 56) := by decide
    simp [csWitnessParserAlloc, h1, h2, h3]
  have h := cs_bytesNat_of_shiftBytes (csWitnessParserAlloc saw reason offset depth) 56
    (if depth then 1 else 0) 1 hb
  have hmod : (if depth then 1 else 0) % 256 = if depth then 1 else 0 := by
    cases depth <;> decide
  rw [show 8 * 1 = 8 by decide, hmod] at h
  exact h

private theorem cs_readPtrField_saw_at (h : Heap) (saw : Bool) (reason offset : Nat)
    (depth : Bool)
    (hlook : h.lookup 0 = some (csWitnessParserAlloc saw reason offset depth)) :
    readPtrField? parserRunCatchSwitchProgram csWitnessParserDesc parserTy "saw_high" h =
      .ok (.scalar (.bool saw)) := by
  let a := csWitnessParserAlloc saw reason offset depth
  have hlook0 : h.lookup csWitnessParserDesc.alloc = some a := by
    simpa [csWitnessParserDesc, a] using hlook
  have hbound : 32 + 1 ≤ a.extent := by simp [a, csWitnessParserAlloc]
  have huninit : Ptr.uninit? a 32 1 = none := by
    apply csWitnessParserAlloc_uninit <;> decide
  have hbytes : Ptr.bytesNat a 32 1 = if saw then 1 else 0 :=
    csWitnessParserAlloc_sawBytes saw reason offset depth
  have hread := cs_readVal_bool_at h 0 32 a false saw
    hlook0 hbound huninit hbytes
  unfold readPtrField?
  simp only [parserTy]
  simp [csWitnessParserDesc, parserRunCatchSwitchProgram,
    parserRunCatchSwitchLayout, parserErrorLayout, materializeOutcomeLayout,
    LayoutTable.lookup, lookupPair?, parserLayoutEntry,
    Ty.toCoreTy?, Ty.byteSize?, liftAccessExcept, hread]

private theorem cs_readPtrField_refusal_at (h : Heap) (saw : Bool)
    (reason offset : Nat) (depth : Bool) (hr : reason < 2 ^ 32)
    (ho : offset < 2 ^ 64)
    (hlook : h.lookup 0 = some (csWitnessParserAlloc saw reason offset depth)) :
    readPtrField? parserRunCatchSwitchProgram csWitnessParserDesc parserTy "refusal" h =
      .ok (.strct refusalTy
        [("reason", .scalar (.int true 32 reason)),
         ("offset", .scalar (.int false 64 offset)),
         ("depth", .scalar (.bool depth))]) := by
  let a := csWitnessParserAlloc saw reason offset depth
  have hlook0 : h.lookup csWitnessParserDesc.alloc = some a := by
    simpa [csWitnessParserDesc, a] using hlook
  have hRe := cs_readVal_cInt_at h 0 40 a false reason
    hlook0 (by simp [a, csWitnessParserAlloc])
    (by apply csWitnessParserAlloc_uninit <;> decide)
    (csWitnessParserAlloc_reasonBytes saw reason offset depth hr) hr
  have hOff := cs_readVal_u64_at h 0 48 offset a false hlook0
    (by simp [a, csWitnessParserAlloc])
    (fun j hj => by
      apply csWitnessParserAlloc_readable
      omega)
    (csWitnessParserAlloc_offsetBytes saw reason offset depth ho) ho
  have hDep := cs_readVal_bool_at h 0 56 a false depth
    hlook0 (by simp [a, csWitnessParserAlloc])
    (by apply csWitnessParserAlloc_uninit <;> decide)
    (csWitnessParserAlloc_depthBytes saw reason offset depth)
  unfold readPtrField?
  simp only [parserTy]
  simp [csWitnessParserDesc, parserRunCatchSwitchProgram,
    parserRunCatchSwitchLayout, parserErrorLayout, materializeOutcomeLayout,
    LayoutTable.lookup, lookupPair?, parserLayoutEntry, refusalLayoutEntry,
    refusalTy, Ty.toCoreTy?, Ty.byteSize?, fieldSlotSize?, leafSlotSize?,
    readStructFields?, readStructField?, liftAccessExcept, hRe, hOff, hDep]

private theorem cs_refusalField_reason (h : Heap) (saw : Bool)
    (reason offset : Nat) (depth : Bool) (hr : reason < 2 ^ 32)
    (ho : offset < 2 ^ 64)
    (hlook : h.lookup 0 = some (csWitnessParserAlloc saw reason offset depth)) :
    csRefusalField csWitnessParserDesc h "reason" (.scalar (.int true 32 reason)) := by
  refine ⟨[("reason", .scalar (.int true 32 reason)),
    ("offset", .scalar (.int false 64 offset)),
    ("depth", .scalar (.bool depth))], ?_, ?_⟩
  · exact cs_readPtrField_refusal_at h saw reason offset depth hr ho hlook
  · simp [lookupPair?]

private theorem cs_refusalField_offset (h : Heap) (saw : Bool)
    (reason offset : Nat) (depth : Bool) (hr : reason < 2 ^ 32)
    (ho : offset < 2 ^ 64)
    (hlook : h.lookup 0 = some (csWitnessParserAlloc saw reason offset depth)) :
    csRefusalField csWitnessParserDesc h "offset" (.scalar (.int false 64 offset)) := by
  refine ⟨[("reason", .scalar (.int true 32 reason)),
    ("offset", .scalar (.int false 64 offset)),
    ("depth", .scalar (.bool depth))], ?_, ?_⟩
  · exact cs_readPtrField_refusal_at h saw reason offset depth hr ho hlook
  · simp [lookupPair?]

private theorem cs_refusalField_depth (h : Heap) (saw : Bool)
    (reason offset : Nat) (depth : Bool) (hr : reason < 2 ^ 32)
    (ho : offset < 2 ^ 64)
    (hlook : h.lookup 0 = some (csWitnessParserAlloc saw reason offset depth)) :
    csRefusalField csWitnessParserDesc h "depth" (.scalar (.bool depth)) := by
  refine ⟨[("reason", .scalar (.int true 32 reason)),
    ("offset", .scalar (.int false 64 offset)),
    ("depth", .scalar (.bool depth))], ?_, ?_⟩
  · exact cs_readPtrField_refusal_at h saw reason offset depth hr ho hlook
  · simp [lookupPair?]

private theorem csHeapWrite_idem (h : Heap) (id : Nat) (a : Alloc)
    (base v n : Nat) (hlook : h.lookup id = some a)
    (hbytes : ∀ j, j < base + n ∧ base ≤ j →
      a.bytes j = UInt8.ofNat (Nat.shiftRight v (8 * (j - base))))
    (hinit : ∀ j, j < base + n ∧ base ≤ j → a.init j = true) :
    materializeHeapWrite h id base v n = h := by
  cases h with
  | mk allocs =>
    have hlook' : allocs id = some a := by
      simpa [Heap.lookup] using hlook
    unfold materializeHeapWrite
    simp only [Heap.lookup, hlook']
    unfold Heap.setAlloc
    simp only
    congr 1
    funext id'
    by_cases hid : id' = id
    · subst hid
      simp only [if_true]
      rw [hlook']
      congr 1
      cases a with
      | mk ext bytes init =>
        simp only
        congr 1
        · funext j
          by_cases hj : j < base + n ∧ base ≤ j
          · simp only [if_pos hj]
            exact (hbytes j hj).symm
          · simp only [if_neg hj]
        · funext j
          by_cases hj : j < base + n ∧ base ≤ j
          · simp only [if_pos hj]
            exact (hinit j hj).symm
          · simp only [if_neg hj]
    · simp only [hid, if_false]

private theorem csHeapWrite_status_idem (h : Heap) (d : PtrDesc) (s r o : Nat)
    (hlook : h.lookup d.alloc = some (csOutcomeAllocAt d.offset s r o)) :
    materializeHeapWrite h d.alloc d.offset s 8 = h := by
  apply csHeapWrite_idem h d.alloc (csOutcomeAllocAt d.offset s r o)
    d.offset s 8 hlook
  · intro j hj
    have hcond : d.offset ≤ j ∧ j < d.offset + 8 := ⟨hj.2, hj.1⟩
    simp [csOutcomeAllocAt, hcond]
  · intro j hj
    change decide (d.offset ≤ j ∧ j < d.offset + 24) = true
    exact decide_eq_true (by omega)

private theorem csHeapWrite_reason_idem (h : Heap) (d : PtrDesc) (s r o : Nat)
    (hlook : h.lookup d.alloc = some (csOutcomeAllocAt d.offset s r o)) :
    materializeHeapWrite h d.alloc (d.offset + 8) r 8 = h := by
  apply csHeapWrite_idem h d.alloc (csOutcomeAllocAt d.offset s r o)
    (d.offset + 8) r 8 hlook
  · intro j hj
    have hc1 : ¬ (d.offset ≤ j ∧ j < d.offset + 8) := by omega
    have hc2 : d.offset + 8 ≤ j ∧ j < d.offset + 16 := by omega
    simp [csOutcomeAllocAt, hc1, hc2]
  · intro j hj
    change decide (d.offset ≤ j ∧ j < d.offset + 24) = true
    exact decide_eq_true (by omega)

private theorem csWitnessOutAllocLookup (hW : Heap) (s r o : Nat)
    (hlook : hW.lookup 1 = some (csOutcomeAlloc s r o)) :
    hW.lookup csWitnessOutDesc.alloc =
      some (csOutcomeAllocAt csWitnessOutDesc.offset s r o) := by
  simpa [csWitnessOutDesc, csOutcomeAlloc] using hlook

/-- Success witness: a successful `parser.run` skips every handler and returns
null with the oracle's heap unchanged. -/
theorem witness_parserRunCatchSwitch_run_success :
    let hW := csWitnessHeap false 0 0 false 0 0 0
    let o := csWitnessOracle (some (.ok scanErrorTy (.scalar .unit))) none none none
    call parserRunCatchSwitchProgram o 100 0
      [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
      { initialState with heap := hW } =
    .ok (.ok materializeInnerRetTy csNullVal) { initialState with heap := hW } := by
  intro hW o
  apply parserRunCatchSwitch_run_success o _ _ _ _ (.scalar .unit) hW hW
  simp [o, csWitnessOracle, csWitnessUtf8Ty]

/-- Error witness: a non-`Refused` `ScanError` arm returns that error. -/
theorem witness_parserRunCatchSwitch_run_error :
    let hW := csWitnessHeap false 0 0 false 0 0 0
    let o := csWitnessOracle (some (.err scanErrorTy 0)) none none none
    call parserRunCatchSwitchProgram o 100 0
      [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
      { initialState with heap := hW } =
    .ok (.err materializeInnerRetTy 0) { initialState with heap := hW } := by
  intro hW o
  apply parserRunCatchSwitch_run_error_other o _ _ _ _ 0 hW hW (by decide)
  simp [o, csWitnessOracle, csWitnessUtf8Ty]

/-- Refused + invalid UTF-8 witness with `saw_high = true`: writes status 1,
reason 7, offset n and returns null. -/
theorem witness_parserRunCatchSwitch_refused_utf8_invalid :
    let hW := csWitnessHeap true 0 0 true 0 9 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) none (some (.ok false)) none
    call parserRunCatchSwitchProgram o 100 0
        [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
        { initialState with heap := hW } =
      .ok (.ok materializeInnerRetTy csNullVal)
        { initialState with heap := materializeOutcomeHeap hW csWitnessOutDesc 1 7 7 } ∧
    csOutcomeAt csWitnessOutDesc
      (materializeOutcomeHeap hW csWitnessOutDesc 1 7 7) 1 7 7 := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 true 0 0 true 0 9 0
  have hOutAlloc : hW.lookup csWitnessOutDesc.alloc =
      some (csOutcomeAllocAt csWitnessOutDesc.offset 0 9 0) :=
    csWitnessOutAllocLookup hW 0 9 0 (csWitnessHeap_lookup1 true 0 0 true 0 9 0)
  have hSaw := cs_readPtrField_saw_at hW true 0 0 true h0
  have hGuard : csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
      (.scalar (.int false 64 7)) hW := Or.inl hSaw
  have hUtf8 : o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool false)), hW)) := by
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  exact parserRunCatchSwitch_refused_utf8_invalid o _ _ _ _ hW hW
    csWitnessParserDesc csWitnessOutDesc 7 0 9 0
    (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl rfl rfl rfl (by decide)
    hOutAlloc hGuard hUtf8

/-- Refused + validUtf8 error witness. -/
theorem witness_parserRunCatchSwitch_refused_validUtf8_error :
    let hW := csWitnessHeap true 0 0 true 0 9 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) none (some (.error 1)) none
    call parserRunCatchSwitchProgram o 100 0
      [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
      { initialState with heap := hW } =
    .ok (.err materializeInnerRetTy 1) { initialState with heap := hW } := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 true 0 0 true 0 9 0
  have hSaw := cs_readPtrField_saw_at hW true 0 0 true h0
  have hGuard : csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
      (.scalar (.int false 64 7)) hW := Or.inl hSaw
  have hUtf8 : o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
      some (.ok (.err (.errorUnion [0, 1, 2] Ty.bool) 1, hW)) := by
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  exact parserRunCatchSwitch_refused_validUtf8_error o _ _ _ _ hW hW hW
    csWitnessParserDesc 1
    (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl hGuard hUtf8 (by decide)

/-- Refusal depth-true witness with `saw_high = false`, `isAscii = false`,
`validUtf8 = ok true`: status 3, refusal offset, preserved reason. -/
theorem witness_parserRunCatchSwitch_refused_ascii_false_depth_true :
    let hW := csWitnessHeap false 3 5 true 3 9 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) (some false)
      (some (.ok true)) none
    call parserRunCatchSwitchProgram o 100 0
        [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
        { initialState with heap := hW } =
      .ok (.ok materializeInnerRetTy csNullVal)
        { initialState with heap := csDepthTrueHeap hW csWitnessOutDesc 3 5 } ∧
    csOutcomeAt csWitnessOutDesc (csDepthTrueHeap hW csWitnessOutDesc 3 5) 3 9 5 := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 false 3 5 true 3 9 0
  have hOutAlloc : hW.lookup csWitnessOutDesc.alloc =
      some (csOutcomeAllocAt csWitnessOutDesc.offset 3 9 0) :=
    csWitnessOutAllocLookup hW 3 9 0 (csWitnessHeap_lookup1 false 3 5 true 3 9 0)
  have hSawFalse := cs_readPtrField_saw_at hW false 3 5 true h0
  have hGuard : csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
      (.scalar (.int false 64 7)) hW :=
    Or.inr ⟨hSawFalse, by simp [o, csWitnessOracle, csWitnessUtf8Ty]⟩
  have hUtf8 : o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
      some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
        (.scalar (.bool true)), hW)) := by
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  have hReach : (readPtrField? parserRunCatchSwitchProgram csWitnessParserDesc parserTy
        "saw_high" hW = .ok (.scalar (.bool false)) ∧
      o.call 1001 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
        some (.ok (.scalar (.bool true), hW))) ∨
      (csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
        (.scalar (.int false 64 7)) hW ∧
       o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hW))) :=
    Or.inr ⟨hGuard, hUtf8⟩
  have hDepth := cs_refusalField_depth hW false 3 5 true (by decide) (by decide) h0
  have hStatusIdem : materializeHeapWrite hW csWitnessOutDesc.alloc
      csWitnessOutDesc.offset 3 8 = hW :=
    csHeapWrite_status_idem hW csWitnessOutDesc 3 9 0
      (by simpa [csOutcomeAlloc, csOutcomeAllocAt] using hOutAlloc)
  have hOffsetRead : csRefusalField csWitnessParserDesc
      (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 3 8)
      "offset" (.scalar (.int false 64 5)) := by
    rw [hStatusIdem]
    exact cs_refusalField_offset hW false 3 5 true (by decide) (by decide) h0
  exact parserRunCatchSwitch_refused_depth_true o _ _ _ _ hW hW
    csWitnessParserDesc csWitnessOutDesc 5 3 9 0
    (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl rfl rfl hOutAlloc hReach hDepth
    hOffsetRead (by decide) (by decide)

/-- Refusal depth-true witness with `saw_high = false` and `isAscii = true`:
the UTF-8 guard is skipped, writing status 3 and refusal offset while
preserving the initial reason. -/
theorem witness_parserRunCatchSwitch_refused_ascii_true_depth_true :
    let hW := csWitnessHeap false 3 5 true 3 9 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) (some true) none none
    call parserRunCatchSwitchProgram o 100 0
        [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
        { initialState with heap := hW } =
      .ok (.ok materializeInnerRetTy csNullVal)
        { initialState with heap := csDepthTrueHeap hW csWitnessOutDesc 3 5 } ∧
    csOutcomeAt csWitnessOutDesc (csDepthTrueHeap hW csWitnessOutDesc 3 5) 3 9 5 := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 false 3 5 true 3 9 0
  have hOutAlloc : hW.lookup csWitnessOutDesc.alloc =
      some (csOutcomeAllocAt csWitnessOutDesc.offset 3 9 0) :=
    csWitnessOutAllocLookup hW 3 9 0 (csWitnessHeap_lookup1 false 3 5 true 3 9 0)
  have hSawFalse := cs_readPtrField_saw_at hW false 3 5 true h0
  have hReach : (readPtrField? parserRunCatchSwitchProgram csWitnessParserDesc parserTy
        "saw_high" hW = .ok (.scalar (.bool false)) ∧
      o.call 1001 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
        some (.ok (.scalar (.bool true), hW))) ∨
      (csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
        (.scalar (.int false 64 7)) hW ∧
       o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hW))) :=
    Or.inl ⟨hSawFalse, by simp [o, csWitnessOracle, csWitnessUtf8Ty]⟩
  have hDepth := cs_refusalField_depth hW false 3 5 true (by decide) (by decide) h0
  have hStatusIdem : materializeHeapWrite hW csWitnessOutDesc.alloc
      csWitnessOutDesc.offset 3 8 = hW :=
    csHeapWrite_status_idem hW csWitnessOutDesc 3 9 0
      (by simpa [csOutcomeAlloc, csOutcomeAllocAt] using hOutAlloc)
  have hOffsetRead : csRefusalField csWitnessParserDesc
      (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 3 8)
      "offset" (.scalar (.int false 64 5)) := by
    rw [hStatusIdem]
    exact cs_refusalField_offset hW false 3 5 true (by decide) (by decide) h0
  exact parserRunCatchSwitch_refused_depth_true o _ _ _ _ hW hW
    csWitnessParserDesc csWitnessOutDesc 5 3 9 0
    (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl rfl rfl hOutAlloc hReach hDepth
    hOffsetRead (by decide) (by decide)

/-- Refused depth-false witness: rejectOf maps the reason to 11; status 1,
reason 11, offset refusal offset. -/
theorem witness_parserRunCatchSwitch_refused_depth_false_reject :
    let hW := csWitnessHeap false 3 5 false 1 11 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) (some true) none (some 11)
    call parserRunCatchSwitchProgram o 100 0
        [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
        { initialState with heap := hW } =
      .ok (.ok materializeInnerRetTy csNullVal)
        { initialState with heap := materializeOutcomeHeap hW csWitnessOutDesc 1 11 5 } ∧
    csOutcomeAt csWitnessOutDesc
      (materializeOutcomeHeap hW csWitnessOutDesc 1 11 5) 1 11 5 := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 false 3 5 false 1 11 0
  have hOutAlloc : hW.lookup csWitnessOutDesc.alloc =
      some (csOutcomeAllocAt csWitnessOutDesc.offset 1 11 0) :=
    csWitnessOutAllocLookup hW 1 11 0 (csWitnessHeap_lookup1 false 3 5 false 1 11 0)
  have hSawFalse := cs_readPtrField_saw_at hW false 3 5 false h0
  have hReach : (readPtrField? parserRunCatchSwitchProgram csWitnessParserDesc parserTy
        "saw_high" hW = .ok (.scalar (.bool false)) ∧
      o.call 1001 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
        some (.ok (.scalar (.bool true), hW))) ∨
      (csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
        (.scalar (.int false 64 7)) hW ∧
       o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hW))) :=
    Or.inl ⟨hSawFalse, by simp [o, csWitnessOracle, csWitnessUtf8Ty]⟩
  have hDepth := cs_refusalField_depth hW false 3 5 false (by decide) (by decide) h0
  have hStatusIdem : materializeHeapWrite hW csWitnessOutDesc.alloc
      csWitnessOutDesc.offset 1 8 = hW :=
    csHeapWrite_status_idem hW csWitnessOutDesc 1 11 0
      (by simpa [csOutcomeAlloc, csOutcomeAllocAt] using hOutAlloc)
  have hReasonRead : csRefusalField csWitnessParserDesc
      (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8)
      "reason" (.scalar (.int true 32 3)) := by
    rw [hStatusIdem]
    exact cs_refusalField_reason hW false 3 5 false (by decide) (by decide) h0
  have hReject : o.call 1003 [.scalar (.int true 32 3)]
      (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8) =
      some (.ok (.scalar (.int false 64 11),
        materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8)) := by
    rw [hStatusIdem]
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  have hOffsetHeap :
      materializeHeapWrite
        (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8)
        csWitnessOutDesc.alloc (csWitnessOutDesc.offset + 8) 11 8 = hW := by
    rw [hStatusIdem]
    exact csHeapWrite_reason_idem hW csWitnessOutDesc 1 11 0
      (by simpa [csOutcomeAlloc, csOutcomeAllocAt] using hOutAlloc)
  have hOffsetRead : csRefusalField csWitnessParserDesc
      (materializeHeapWrite
        (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8)
        csWitnessOutDesc.alloc (csWitnessOutDesc.offset + 8) 11 8)
      "offset" (.scalar (.int false 64 5)) := by
    rw [hOffsetHeap]
    exact cs_refusalField_offset hW false 3 5 false (by decide) (by decide) h0
  exact parserRunCatchSwitch_refused_depth_false o _ _ _ _ hW hW
    csWitnessParserDesc csWitnessOutDesc (.scalar (.int true 32 3)) 11 5 1 11 0
    (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl rfl rfl hOutAlloc hReach hDepth
    hReasonRead hReject (by decide) hOffsetRead (by decide)

/-- Unmodeled `validUtf8` witness. -/
theorem witness_parserRunCatchSwitch_validUtf8_unmodeled :
    let hW := csWitnessHeap true 0 0 true 0 9 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) none none none
    call parserRunCatchSwitchProgram o 100 0
      [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
      { initialState with heap := hW } =
    .fault (.unmodeledExtern 1002) := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 true 0 0 true 0 9 0
  have hSaw := cs_readPtrField_saw_at hW true 0 0 true h0
  have hGuard : csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
      (.scalar (.int false 64 7)) hW := Or.inl hSaw
  have hNone : o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW = none := by
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  exact parserRunCatchSwitch_validUtf8_unmodeled o _ _ _ _ hW hW
    csWitnessParserDesc (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl hGuard hNone

/-- Unmodeled `isAscii` witness. -/
theorem witness_parserRunCatchSwitch_isAscii_unmodeled :
    let hW := csWitnessHeap false 0 0 false 0 0 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) none none none
    call parserRunCatchSwitchProgram o 100 0
      [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
      { initialState with heap := hW } =
    .fault (.unmodeledExtern 1001) := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 false 0 0 false 0 0 0
  have hSawFalse := cs_readPtrField_saw_at hW false 0 0 false h0
  have hNone : o.call 1001 [csWitnessDocVal, .scalar (.int false 64 7)] hW = none := by
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  exact parserRunCatchSwitch_isAscii_unmodeled o _ _ _ _ hW hW
    csWitnessParserDesc (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl hSawFalse hNone

/-- Unmodeled `rejectOf` witness. -/
theorem witness_parserRunCatchSwitch_rejectOf_unmodeled :
    let hW := csWitnessHeap false 3 5 false 1 11 0
    let o := csWitnessOracle (some (.err scanErrorTy 3)) (some true) none none
    call parserRunCatchSwitchProgram o 100 0
      [csWitnessParserVal, csWitnessDocVal, .scalar (.int false 64 7), csWitnessOutVal]
      { initialState with heap := hW } =
    .fault (.unmodeledExtern 1003) := by
  intro hW o
  have h0 := csWitnessHeap_lookup0 false 3 5 false 1 11 0
  have hOutAlloc : hW.lookup csWitnessOutDesc.alloc =
      some (csOutcomeAllocAt csWitnessOutDesc.offset 1 11 0) :=
    csWitnessOutAllocLookup hW 1 11 0 (csWitnessHeap_lookup1 false 3 5 false 1 11 0)
  have hSawFalse := cs_readPtrField_saw_at hW false 3 5 false h0
  have hReach : (readPtrField? parserRunCatchSwitchProgram csWitnessParserDesc parserTy
        "saw_high" hW = .ok (.scalar (.bool false)) ∧
      o.call 1001 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
        some (.ok (.scalar (.bool true), hW))) ∨
      (csOuterGuardTrue o csWitnessParserDesc csWitnessDocVal
        (.scalar (.int false 64 7)) hW ∧
       o.call 1002 [csWitnessDocVal, .scalar (.int false 64 7)] hW =
         some (.ok (.ok (.errorUnion [0, 1, 2] Ty.bool)
           (.scalar (.bool true)), hW))) :=
    Or.inl ⟨hSawFalse, by simp [o, csWitnessOracle, csWitnessUtf8Ty]⟩
  have hDepth := cs_refusalField_depth hW false 3 5 false (by decide) (by decide) h0
  have hStatusIdem : materializeHeapWrite hW csWitnessOutDesc.alloc
      csWitnessOutDesc.offset 1 8 = hW :=
    csHeapWrite_status_idem hW csWitnessOutDesc 1 11 0
      (by simpa [csOutcomeAlloc, csOutcomeAllocAt] using hOutAlloc)
  have hReasonRead : csRefusalField csWitnessParserDesc
      (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8)
      "reason" (.scalar (.int true 32 3)) := by
    rw [hStatusIdem]
    exact cs_refusalField_reason hW false 3 5 false (by decide) (by decide) h0
  have hNone : o.call 1003 [.scalar (.int true 32 3)]
      (materializeHeapWrite hW csWitnessOutDesc.alloc csWitnessOutDesc.offset 1 8) = none := by
    rw [hStatusIdem]
    simp [o, csWitnessOracle, csWitnessUtf8Ty]
  exact parserRunCatchSwitch_refused_rejectOf_unmodeled o _ _ _ _ hW hW
    csWitnessParserDesc csWitnessOutDesc (.scalar (.int true 32 3)) 1 11 0
    (by simp [o, csWitnessOracle, csWitnessUtf8Ty]) rfl rfl rfl hOutAlloc hReach hDepth
    hReasonRead hNone

#print axioms witness_parserRunCatchSwitch_run_success
#print axioms witness_parserRunCatchSwitch_run_error
#print axioms witness_parserRunCatchSwitch_refused_utf8_invalid
#print axioms witness_parserRunCatchSwitch_refused_validUtf8_error
#print axioms witness_parserRunCatchSwitch_refused_ascii_false_depth_true
#print axioms witness_parserRunCatchSwitch_refused_ascii_true_depth_true
#print axioms witness_parserRunCatchSwitch_refused_depth_false_reject
#print axioms witness_parserRunCatchSwitch_validUtf8_unmodeled
#print axioms witness_parserRunCatchSwitch_isAscii_unmodeled
#print axioms witness_parserRunCatchSwitch_rejectOf_unmodeled

end Zjson.Theory.ZigSubset.SourceClosure
