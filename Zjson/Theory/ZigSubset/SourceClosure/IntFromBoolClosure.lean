/-
Source-encoded shipped `digitCount` slice (`python/src/zigolean_dumps.zig:238-240`),
the scalar `@intFromBool` builtin, and its denotation over `decimalDigitCount`.

The source slice is parsed with the extension grammar, encoded into Z0, checked
against the recorded `digitCountFunc` and `digitCountProgram`, and the program
is proved to return `decimalDigitCountModel magnitude + @intFromBool negative`
for every `u64` magnitude. The subcall to `decimalDigitCount` reuses the
body-evaluation lemma in `DecimalDigitCount.lean`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.DecimalDigitCount
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

private def ifbSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Encoded `digitCount` program -/

def digitCountFunc : Func :=
  { span := s100
    id := 1
    params := [⟨s100, 0, .bool⟩, ⟨s100, 1, Ty.u64⟩]
    ret := Ty.usize
    body := .ret s100
      (.binop s100 Ty.usize .add
        (.call s100 0 Ty.usize [.local s100 1 Ty.u64])
        (.builtin s100 Ty.usize .intFromBool [.local s100 0 .bool])) }

def digitCountProgram : Program :=
  { funcs := [decimalDigitCountFunc, digitCountFunc], externs := [], asserts := [],
    entry := 1, layout := [], globals := [], tables := [pow10Table] }

private def digitCountCtx : EncCtx :=
  { tables := [pow10Table]
    baseFuncs := [decimalDigitCountFunc]
    funcSigs := [("decimalDigitCount", 0, [Ty.u64], Ty.usize)]
    spans := ifbSpans }

#guard (match encodeSourceExt? digitCountCtx digitCountDumpsSourceText with
  | some p =>
      p.funcs == digitCountProgram.funcs &&
        p.entry == digitCountProgram.entry &&
        p.layout == digitCountProgram.layout &&
        p.globals == digitCountProgram.globals &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.tables == digitCountProgram.tables
  | none => false)

/-! ## Evaluation helpers -/

private theorem runTask_expr_intFromBool_usize (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a : Expr) (b : Bool) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.scalar (.bool b)) st1)) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.usize .intFromBool [a])) =
      .ev (.ok (.scalar (.int false 64 (if b then 1 else 0))) st1) := by
  have hlt : (if b then 1 else 0) < 2 ^ 64 := by cases b <;> decide
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Ty.usize, Val.asBool?,
    Val.ofIntAt?, SVal.ofIntAt?, hlt]

private theorem runTask_expr_call (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (st1 : State) (v : Val) (st2 : State)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : (runTask p o fuel (.call fid vs st1)).asRun = .ok v st2) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.ok v st2) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem bodyState_eq (st' : State)
    (hheap : st'.heap = initialState.heap)
    (hnext : st'.nextAlloc = initialState.nextAlloc)
    (hdef : st'.defers = []) (env : Env) :
    { st' with env := env, defers := [] } =
      { initialState with env := env, defers := [] } := by
  cases st' with
  | mk e h d n =>
      simp only at hheap hnext hdef
      simp [hheap, hnext, hdef]

/-! ## Program denotation -/

theorem digitCount_program_wf : digitCountProgram.wf = true := by
  decide

theorem digitCount_program_denotation (negative : Bool) (magnitude : Nat)
    (hm : magnitude < 2 ^ 64) :
    runRaw digitCountProgram ExternOracle.never 64
      [Val.scalar (.bool negative), Val.scalar (.int false 64 magnitude)] =
      (.ok (.scalar (.int false 64
        (decimalDigitCountModel magnitude + (if negative then 1 else 0)))) initialState :
        Zjson.Theory.ZigSubset.RunRes) := by
  let p := digitCountProgram
  let o := ExternOracle.never
  let f := digitCountFunc
  let negVal : Val := .scalar (.bool negative)
  let magVal : Val := .scalar (.int false 64 magnitude)
  let callResult : Val := .scalar (.int false 64 (decimalDigitCountModel magnitude))
  let flagResult : Val := .scalar (.int false 64 (if negative then 1 else 0))
  let result : Val :=
    .scalar (.int false 64 (decimalDigitCountModel magnitude + (if negative then 1 else 0)))
  let stEntry : State :=
    { initialState with env := Env.ofParams f.params [negVal, magVal], defers := [] }
  have hlookNeg : Env.lookup stEntry.env 0 = some ⟨0, negVal, .const⟩ := by
    simp [stEntry, f, digitCountFunc, Env.ofParams, Env.lookup, negVal, magVal]
  have hlookMag : Env.lookup stEntry.env 1 = some ⟨1, magVal, .const⟩ := by
    simp [stEntry, f, digitCountFunc, Env.ofParams, Env.lookup, negVal, magVal]
  have hpow : p.tables.find? (fun d => d.name == "pow10") = some pow10Table := by
    simp [p, digitCountProgram, pow10Table]
  obtain ⟨st', hbody0, hheap, hnext, hdef⟩ :=
    decimalDigitCount_body_eval p magnitude hm hpow
  have hddcFunc : p.func? 0 = some decimalDigitCountFunc := by
    simp [p, digitCountProgram, decimalDigitCountFunc, Program.func?]
  have hddcTy : callResult.hasTy decimalDigitCountFunc.ret = true := by
    simp [callResult, decimalDigitCountFunc, Ty.usize, Val.hasTy, Val.ty?, ty_beq_self]
  have hddcBody :
      runTask p o 58
        (.stmt { stEntry with
            env := Env.ofParams decimalDigitCountFunc.params [magVal],
            defers := [] }
          (Stmt.block decimalDigitCountFunc.span decimalDigitCountFunc.body)) =
        .ex (.returned callResult st') := by
    simpa [p, o, stEntry, magVal, callResult] using hbody0
  have hddcCall := runTask_call_returned p o 58 0 [magVal] stEntry
    decimalDigitCountFunc callResult st' hddcFunc rfl hddcBody hddcTy
  have hddcState : { st' with env := stEntry.env, defers := stEntry.defers } = stEntry := by
    have h := bodyState_eq st' hheap hnext hdef stEntry.env
    have hst : stEntry = { initialState with env := stEntry.env, defers := [] } := by
      simp [stEntry]
    rw [h, ← hst]
  have hcallAsRun : (runTask p o 59 (.call 0 [magVal] stEntry)).asRun =
      .ok callResult stEntry := by
    rw [hddcCall]
    simp [TaskRes.asRun, hddcState]
  have hargsNil : runTask p o 58 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 57 stEntry
  have hlocalMag : runTask p o 58 (.expr stEntry (.local s100 1 Ty.u64)) =
      .ev (.ok magVal stEntry) :=
    runTask_expr_local p o 57 stEntry s100 1 Ty.u64 ⟨1, magVal, .const⟩ hlookMag
  have hargsMag : runTask p o 59 (.args stEntry [.local s100 1 Ty.u64]) =
      .evArgs (.ok [magVal] stEntry) :=
    runTask_args_cons p o 58 stEntry (.local s100 1 Ty.u64) []
      magVal stEntry [] stEntry hlocalMag hargsNil
  have hlocalNeg : runTask p o 59 (.expr stEntry (.local s100 0 .bool)) =
      .ev (.ok negVal stEntry) :=
    runTask_expr_local p o 58 stEntry s100 0 .bool ⟨0, negVal, .const⟩ hlookNeg
  have hcallExpr : runTask p o 60
      (.expr stEntry (.call s100 0 Ty.usize [.local s100 1 Ty.u64])) =
      .ev (.ok callResult stEntry) :=
    runTask_expr_call p o 59 stEntry s100 0 Ty.usize
      [.local s100 1 Ty.u64] [magVal] stEntry callResult stEntry
      hargsMag hcallAsRun
  have hflagExpr : runTask p o 60
      (.expr stEntry
        (.builtin s100 Ty.usize .intFromBool [.local s100 0 .bool])) =
      .ev (.ok flagResult stEntry) :=
    runTask_expr_intFromBool_usize p o 59 stEntry s100
      (.local s100 0 .bool) negative stEntry hlocalNeg
  have hsumLt : decimalDigitCountModel magnitude +
      (if negative then 1 else 0) < 2 ^ 64 := by
    have hle := decimalDigitCountModel_le20 magnitude
    have hflagLe : (if negative then 1 else 0) ≤ 1 := by cases negative <;> simp
    omega
  have hadd : evalBin .add callResult flagResult = .ok result := by
    simpa [callResult, flagResult, result] using
      evalBin_add_u64 (decimalDigitCountModel magnitude)
        (if negative then 1 else 0) hsumLt
  have hbinExpr : runTask p o 61
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.call s100 0 Ty.usize [.local s100 1 Ty.u64])
          (.builtin s100 Ty.usize .intFromBool [.local s100 0 .bool]))) =
      .ev (.ok result stEntry) :=
    runTask_expr_binop p o 60 stEntry s100 Ty.usize .add
      (.call s100 0 Ty.usize [.local s100 1 Ty.u64])
      (.builtin s100 Ty.usize .intFromBool [.local s100 0 .bool])
      callResult flagResult result hcallExpr hflagExpr hadd
  have hretStmt : runTask p o 62
      (.stmt stEntry (.ret s100
        (.binop s100 Ty.usize .add
          (.call s100 0 Ty.usize [.local s100 1 Ty.u64])
          (.builtin s100 Ty.usize .intFromBool [.local s100 0 .bool])))) =
      .ex (.returned result stEntry) :=
    runTask_stmt_ret p o 61 stEntry s100 _
      result stEntry hbinExpr
  have hfBody : f.body = .ret s100
      (.binop s100 Ty.usize .add
        (.call s100 0 Ty.usize [.local s100 1 Ty.u64])
        (.builtin s100 Ty.usize .intFromBool [.local s100 0 .bool])) := rfl
  have hblock : runTask p o 63
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stEntry) := by
    have hb : runTask p o 62
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned result stEntry) := by
      rw [hfBody]
      have hdef0 : { stEntry with defers := [] } = stEntry := rfl
      rw [hdef0]
      exact hretStmt
    have hblk := runTask_stmt_block_returned p o 61 stEntry f.span f.body
      result stEntry hb (by simp [stEntry])
    simpa [stEntry] using hblk
  have hfunc : p.func? 1 = some f := by
    simp [p, digitCountProgram, f, digitCountFunc, Program.func?,
      decimalDigitCountFunc]
  have hlen : ([negVal, magVal] : List Val).length = f.params.length := rfl
  have hty : result.hasTy f.ret = true := by
    simp [result, f, digitCountFunc, Ty.usize, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallTask := runTask_call_returned p o 63 1 [negVal, magVal] initialState
    f result stEntry hfunc hlen
    (by simpa [stEntry, f, digitCountFunc, negVal, magVal] using hblock) hty
  have hfinalState :
      { stEntry with env := initialState.env, defers := initialState.defers } =
        initialState := by
    simp [stEntry, initialState]
  have hcall' : runTask p o 64 (.call 1 [negVal, magVal] initialState) =
      .run (.ok result initialState) := by
    simpa [hfinalState] using hcallTask
  have hres : call p o 64 p.entry [negVal, magVal] initialState =
      .ok result initialState := by
    change (runTask p o 64 (.call p.entry [negVal, magVal] initialState)).asRun =
      .ok result initialState
    rw [show p.entry = 1 from rfl, hcall']
    rfl
  simpa [runRaw, p, o, result, negVal, magVal] using hres

#print axioms digitCount_program_wf
#print axioms digitCount_program_denotation

end Zjson.Theory.ZigSubset.SourceClosure
