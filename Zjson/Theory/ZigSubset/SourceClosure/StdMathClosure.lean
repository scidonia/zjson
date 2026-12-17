/-
Source semantics for `std.math.maxInt`: the source encoder lowers
`std.math.maxInt(T)` for a visible fixed-width integer type `T` to the type's
largest representable value, treating the result as Zig's `comptime_int` so
it coerces to an integer expected context that can represent the value.
Shipped slices pin the form and its source contexts:

* `dom.no_parent` (`python/src/zigolean_dom.zig:366`), a top-level constant
  `const no_parent: u32 = std.math.maxInt(u32);`, encoded through the global
  initializer path and evaluated as the packed global value;
* `sink.materializeWith`'s range guard
  (`python/src/zigolean_sink.zig:780`), an exact statement fragment
  `if (bytes > @as(u64, std.math.maxInt(usize))) return error.NoMemory;` parsed
  in a synthetic harness and encoded into the conditional return. Because the
  cast value is the `usize`/`u64` maximum, the guard is false for every `u64`
  `bytes` value and the statement leaves the state unchanged;
* the removed anchor line `std.math.maxInt(u64)` at
  `python/src/zigolean_fused_ext.zig:1267` and the signed-`maxInt(i64)`
  comparison context at `python/src/zigolean_fused_ext.zig:1379`, whose
  source-encoded form lowers to a `u64` literal with no signedness-crossing
  ascription cast.

The witnesses check the concrete global value, the never-taken branch, and the
signed `maxInt(i64)` coercion into a `u64` comparison; the statements also
establish that no allocation or ownership state changes.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

private def stdMathSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Pinned source slices -/

/-- Exact text of `dom.no_parent` (`python/src/zigolean_dom.zig:366`),
sha256 `ac1de1a9….488b45`. -/
def noParentDomSourceText : String :=
  "const no_parent: u32 = std.math.maxInt(u32);\n"

def noParentDomSha256 : String :=
  "ac1de1a941f7a74ba4c039c271319f03ea15a78bf8df69a12104a4011c488b45"

/-- Exact text of the sink materialize range guard
(`python/src/zigolean_sink.zig:780`), sha256 `c00b6292…827c1c5`. -/
def sinkMaxIntGuardSourceText : String :=
  "    if (bytes > @as(u64, std.math.maxInt(usize))) return error.NoMemory;\n"

def sinkMaxIntGuardSha256 : String :=
  "c00b6292fac826e1fab64b41e684dcc30cb40dc223df610a67414beb6827c1c5"

/-- Exact removed wall-row anchor line (`python/src/zigolean_fused_ext.zig:1267`),
sha256 `183cc892…c62`. -/
def fusedMaxIntAnchorSourceText : String :=
  "                    if (mant > (std.math.maxInt(u64) - value) / scale) {\n"

def fusedMaxIntAnchorSha256 : String :=
  "183cc892ad3e5e1f4c866e772ce8f45d7179ea7d6f54d7e96f6041bbb4b57c62"

/-- The signed-`maxInt` comparison context at
`python/src/zigolean_fused_ext.zig:1379`, sha256 `bcb35ab2…29df`. -/
def fusedMaxIntSignedAnchorSourceText : String :=
  "        if (mant <= std.math.maxInt(i64)) {\n"

def fusedMaxIntSignedAnchorSha256 : String :=
  "bcb35ab2e3ef034f2548b5d17ae3ff099c71495ae0e8f26fa7a0f2e8872429df"

def stdMathClosurePins : List SourcePin :=
  [ ⟨"dom.no_parent", "python/src/zigolean_dom.zig", 366, 366,
      noParentDomSourceText, noParentDomSha256⟩,
    ⟨"sink.materializeWith maxInt guard", "python/src/zigolean_sink.zig",
      780, 780, sinkMaxIntGuardSourceText, sinkMaxIntGuardSha256⟩,
    ⟨"fused maxInt(u64) anchor", "python/src/zigolean_fused_ext.zig",
      1267, 1267, fusedMaxIntAnchorSourceText, fusedMaxIntAnchorSha256⟩,
    ⟨"fused maxInt(i64) coercion context", "python/src/zigolean_fused_ext.zig",
      1379, 1379, fusedMaxIntSignedAnchorSourceText,
      fusedMaxIntSignedAnchorSha256⟩ ]

theorem stdMathClosurePins_count : stdMathClosurePins.length = 4 := by
  decide

private def stdMathDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem stdMathClosurePins_digests :
    stdMathClosurePins.all (fun p => stdMathDigestShape p.sha256) = true := by
  decide

/-! ## `dom.no_parent` global constant -/

private def noParentCtx : EncCtx :=
  { spans := stdMathSpans }

def noParentGlobal : GlobalDecl :=
  ⟨"no_parent", Ty.u32, 0xFFFFFFFF⟩

def noParentProgram : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0,
    layout := [], globals := [noParentGlobal], tables := [] }

#guard (match encodeSourceCtx? noParentCtx noParentDomSourceText with
  | some c =>
      c.globals == [noParentGlobal] && c.funcSigs.isEmpty &&
        c.externs.isEmpty && c.asserts.isEmpty && c.tables.isEmpty
  | none => false)

theorem noParentGlobal_wf : noParentGlobal.wf = true := by decide

theorem noParentProgram_globals_wf :
    noParentProgram.globals.all GlobalDecl.wf = true := by decide

theorem witness_no_parent_global_value :
    runTask noParentProgram ExternOracle.never 1
        (.expr initialState
          (.comptimeConst s100 Ty.u32 "no_parent")) =
      .ev (.ok (.scalar (.int false 32 0xFFFFFFFF)) initialState) := by
  have hfind : noParentProgram.globals.find?
      (fun d => d.name == "no_parent") = some noParentGlobal := by
    simp [noParentProgram, noParentGlobal]
  have hval : Val.ofIntAt? noParentGlobal.ty noParentGlobal.value =
      some (.scalar (.int false 32 0xFFFFFFFF)) := by
    simp [noParentGlobal, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  exact comptimeConst_eval_global noParentProgram ExternOracle.never 0
    initialState s100 Ty.u32 "no_parent" noParentGlobal
    (.scalar (.int false 32 0xFFFFFFFF)) hfind rfl hval

/-! ## Sink `std.math.maxInt(usize)` guard -/

/-- Parse a single statement wrapped in a synthetic function harness and
return the parsed statement. -/
private def parseSinkMaxIntStmt? : Option Zjson.JsonSurface.Syntax.Stmt :=
  match Zjson.JsonSurface.Syntax.parseExt
      ("fn __fragment() Fail!u64 {\n" ++ sinkMaxIntGuardSourceText ++ "}\n") with
  | .error _ => none
  | .ok m =>
      match m.items.toList with
      | [.fnItem (.mk _ _ _ (some (.mk stmts _)) _ _ _ _ _)] =>
          match stmts.toList with
          | [s] => some s
          | _ => none
      | _ => none

private def sinkMaxIntCtx : EncCtx :=
  { locals := [("bytes", 0, Ty.u64, .const)]
    types := [("Fail", .errorUnion [1] Ty.unit)]
    errorNames := [("NoMemory", 1)]
    retTy := .errorUnion [1] Ty.u64
    spans := stdMathSpans }

def sinkMaxIntCondExpr : Expr :=
  .binop s100 .bool .gt
    (.local s100 0 Ty.u64)
    (.intLit s100 Ty.u64 18446744073709551615)

def sinkMaxIntStmt : Stmt :=
  .seq s100
    (.ite s100 sinkMaxIntCondExpr
      (.ret s100 (.errLit s100 (.errorUnion [1] Ty.u64) 1))
      (.skip s100))
    (.skip s100)

#guard (match parseSinkMaxIntStmt? with
  | some s =>
      match encodeEncBlockStmts sinkMaxIntCtx [s] with
      | .ok stmt => stmt == sinkMaxIntStmt
      | .error _ => false
  | none => false)

/-! ## Operational unfolding helpers -/

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (cond : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st))
    (hb : runTask p o fuel (.stmt st b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

/-! ## Denotation -/

theorem sinkMaxInt_valueExpr_eval (p : Program) (o : ExternOracle)
    (st : State) :
    runTask p o 3
        (.expr st (.intLit s100 Ty.u64 18446744073709551615)) =
      .ev (.ok (.scalar (.int false 64 18446744073709551615)) st) := by
  have hlt : (18446744073709551615 : Nat) < 2 ^ 64 := by decide
  have hOf : Val.ofIntAt? Ty.u64 18446744073709551615 =
      some (.scalar (.int false 64 18446744073709551615)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  exact runTask_expr_intLit p o 2 st s100 Ty.u64 18446744073709551615 _ hOf

private theorem evalBin_gt_u64_max (n : Nat) (hn : n < 2 ^ 64) :
    evalBin .gt (.scalar (.int false 64 n))
        (.scalar (.int false 64 18446744073709551615)) =
      .ok (.scalar (.bool false)) := by
  have hnot : ¬ ((18446744073709551615 : Nat) < n) := by omega
  simp [evalBin, Val.asNat?, hnot]

theorem sinkMaxInt_stmt_denotation (p : Program) (o : ExternOracle)
    (st : State) (n : Nat) (hn : n < 2 ^ 64)
    (hlook : Env.lookup st.env 0 =
      some ⟨0, .scalar (.int false 64 n), .const⟩) :
    runTask p o 6 (.stmt st sinkMaxIntStmt) = .ex (.normal st) := by
  have hLocal : runTask p o 3
      (.expr st (.local s100 0 Ty.u64)) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    runTask_expr_local p o 2 st s100 0 Ty.u64
      ⟨0, .scalar (.int false 64 n), .const⟩ hlook
  have hCast : runTask p o 3
      (.expr st (.intLit s100 Ty.u64 18446744073709551615)) =
      .ev (.ok (.scalar (.int false 64 18446744073709551615)) st) :=
    sinkMaxInt_valueExpr_eval p o st
  have hCond : runTask p o 4
      (.expr st sinkMaxIntCondExpr) =
      .ev (.ok (.scalar (.bool false)) st) :=
    runTask_expr_binop p o 3 st s100 .bool .gt
      (.local s100 0 Ty.u64)
      (.intLit s100 Ty.u64 18446744073709551615)
      (.scalar (.int false 64 n))
      (.scalar (.int false 64 18446744073709551615))
      (.scalar (.bool false)) hLocal hCast (evalBin_gt_u64_max n hn)
  have hSkip4 : runTask p o 4 (.stmt st (.skip s100)) =
      .ex (.normal st) := by
    rw [runTask.eq_def]
  have hIte5 : runTask p o 5
      (.stmt st
        (.ite s100 sinkMaxIntCondExpr
          (.ret s100 (.errLit s100 (.errorUnion [1] Ty.u64) 1))
          (.skip s100))) =
      .ex (.normal st) :=
    runTask_stmt_ite_false p o 4 st s100
      sinkMaxIntCondExpr
      (.ret s100 (.errLit s100 (.errorUnion [1] Ty.u64) 1))
      (.skip s100) (.ex (.normal st)) hCond hSkip4
  have hSkip5 : runTask p o 5 (.stmt st (.skip s100)) =
      .ex (.normal st) := by
    rw [runTask.eq_def]
  have hSeq6 : runTask p o 6
      (.stmt st
        (.seq s100
          (.ite s100 sinkMaxIntCondExpr
            (.ret s100 (.errLit s100 (.errorUnion [1] Ty.u64) 1))
            (.skip s100))
          (.skip s100))) =
      .ex (.normal st) :=
    runTask_stmt_seq p o 5 st s100 _ (.skip s100) (.ex (.normal st))
      hIte5 hSkip5
  simpa [sinkMaxIntStmt] using hSeq6

/-- The encoder accepts the shipped signed-`maxInt` comparison context as a
`u64` literal (the comptime integer coerces to the peer type), with no
signedness-crossing ascription cast. -/
def maxIntCoerceFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u64⟩]
    ret := .bool
    body := .ret s100
      (.binop s100 .bool .le (.local s100 0 Ty.u64)
        (.intLit s100 Ty.u64 9223372036854775807)) }

def maxIntCoerceProgram : Program :=
  { funcs := [maxIntCoerceFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

private def maxIntCoerceSource : String :=
  "fn coerce(mant: u64) bool {\n" ++
  "    return mant <= std.math.maxInt(i64);\n" ++
  "}\n"

private def maxIntCoerceCtx : EncCtx :=
  { spans := stdMathSpans }

#guard (match encodeSource? maxIntCoerceCtx maxIntCoerceSource with
  | some p => p.funcs == [maxIntCoerceFunc] && p.globals.isEmpty &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty &&
      p.entry == 0
  | none => false)

/-- The same coercion when `maxInt` drives inference as the left operand. -/
def maxIntCoerceLhsFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u64⟩]
    ret := .bool
    body := .ret s100
      (.binop s100 .bool .le
        (.intLit s100 Ty.u64 9223372036854775807)
        (.local s100 0 Ty.u64)) }

private def maxIntCoerceLhsSource : String :=
  "fn coerceLhs(mant: u64) bool {\n" ++
  "    return std.math.maxInt(i64) <= mant;\n" ++
  "}\n"

#guard (match encodeSource? maxIntCoerceCtx maxIntCoerceLhsSource with
  | some p => p.funcs == [maxIntCoerceLhsFunc] && p.globals.isEmpty &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty &&
      p.entry == 0
  | none => false)

theorem witness_maxInt_i64_coerces_u64 :
    let st : State :=
      { initialState with env := [⟨0, .scalar (.int false 64 5), .const⟩] }
    runTask maxIntCoerceProgram ExternOracle.never 4
        (.stmt st
          (.ret s100
            (.binop s100 .bool .le (.local s100 0 Ty.u64)
              (.intLit s100 Ty.u64 9223372036854775807)))) =
      .ex (.returned (.scalar (.bool true)) st) := by
  dsimp only
  let st : State :=
    { initialState with env := [⟨0, .scalar (.int false 64 5), .const⟩] }
  have hLocal : runTask maxIntCoerceProgram ExternOracle.never 2
      (.expr st (.local s100 0 Ty.u64)) =
      .ev (.ok (.scalar (.int false 64 5)) st) :=
    runTask_expr_local maxIntCoerceProgram ExternOracle.never 1 st s100 0
      Ty.u64 ⟨0, .scalar (.int false 64 5), .const⟩ (by simp [st, Env.lookup])
  have hlt : (9223372036854775807 : Nat) < 2 ^ 64 := by decide
  have hOf : Val.ofIntAt? Ty.u64 9223372036854775807 =
      some (.scalar (.int false 64 9223372036854775807)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  have hLit : runTask maxIntCoerceProgram ExternOracle.never 2
      (.expr st (.intLit s100 Ty.u64 9223372036854775807)) =
      .ev (.ok (.scalar (.int false 64 9223372036854775807)) st) :=
    runTask_expr_intLit maxIntCoerceProgram ExternOracle.never 1 st s100
      Ty.u64 9223372036854775807 _ hOf
  have hCmp : evalBin .le (.scalar (.int false 64 5))
      (.scalar (.int false 64 9223372036854775807)) =
      .ok (.scalar (.bool true)) := by
    have hle : (5 : Nat) ≤ 9223372036854775807 := by decide
    simp [evalBin, Val.asNat?, hle]
  have hCond : runTask maxIntCoerceProgram ExternOracle.never 3
      (.expr st (.binop s100 .bool .le (.local s100 0 Ty.u64)
        (.intLit s100 Ty.u64 9223372036854775807))) =
      .ev (.ok (.scalar (.bool true)) st) :=
    runTask_expr_binop maxIntCoerceProgram ExternOracle.never 2 st s100 .bool .le
      (.local s100 0 Ty.u64) (.intLit s100 Ty.u64 9223372036854775807)
      (.scalar (.int false 64 5))
      (.scalar (.int false 64 9223372036854775807))
      (.scalar (.bool true)) hLocal hLit hCmp
  exact runTask_stmt_ret maxIntCoerceProgram ExternOracle.never 3 st s100
    (.binop s100 .bool .le (.local s100 0 Ty.u64)
      (.intLit s100 Ty.u64 9223372036854775807))
    (.scalar (.bool true)) st hCond

theorem witness_sinkMaxInt_guard_false_zero :
    let st : State :=
      { initialState with
          env := [⟨0, .scalar (.int false 64 0), .const⟩] }
    runTask noParentProgram ExternOracle.never 6
        (.stmt st sinkMaxIntStmt) =
      .ex (.normal st) := by
  dsimp only
  have hlook : Env.lookup
      ({ initialState with
          env := [⟨0, .scalar (.int false 64 0), .const⟩] } : State).env 0 =
      some ⟨0, .scalar (.int false 64 0), .const⟩ := by
    simp [Env.lookup]
  exact sinkMaxInt_stmt_denotation noParentProgram ExternOracle.never
    { initialState with env := [⟨0, .scalar (.int false 64 0), .const⟩] }
    0 (by decide) hlook

#print axioms stdMathClosurePins_count
#print axioms stdMathClosurePins_digests
#print axioms noParentGlobal_wf
#print axioms noParentProgram_globals_wf
#print axioms witness_no_parent_global_value
#print axioms sinkMaxInt_valueExpr_eval
#print axioms sinkMaxInt_stmt_denotation
#print axioms witness_maxInt_i64_coerces_u64
#print axioms witness_sinkMaxInt_guard_false_zero

end Zjson.Theory.ZigSubset.SourceClosure
