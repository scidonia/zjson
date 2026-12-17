/-
Z0 source-encoder and semantics support for parser feature families:
short-circuit logical operators, first-argument method-call lowering,
error-union error-value return coercion, function calls, optional/error-union
values and `orelse`, pointer-valued field reads, plain-struct field reads, and
pointer aliasing.

The optional/orelse, error-union, pointer-alias, and struct-field-read fixtures
each have a source-text encoding guard against the repository's JsonSurface
parser and encoder, a Z0 operational denotation, a well-formedness check, and a
non-vacuous concrete witness. Direct function-call semantics are witnessed by
`isWs_call_task` in `Encoded.lean`. The shipped `Parser.skipWs` slice is
source-encoded and pinned in `Encoded.lean`, with its operational denotation
and source refinement in `SkipWs` and `SourceParser`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

/-! ## Operational helpers -/

private theorem runTask_expr_errLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (name : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s ty name)) =
      .ev (.ok (.err ty name) st) := by
  rw [runTask.eq_def]

private theorem runTask_expr_orelse_some (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (t : Ty) (e d : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t (some v)) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem runTask_expr_call (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (st1 : State) (v : Val) (st2 : State)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : (runTask p o fuel (.call fid vs st1)).asRun = .ok v st2) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.ok v st2) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem runTask_expr_orelse_none (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (t : Ty) (e d : Expr)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t none) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      runTask p o fuel (.expr st' d) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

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

private theorem runTask_expr_field_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (x : LocalId) (bty : Ty)
    (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st (.local s x bty)) =
      .ev (.ok (.singlePtr d elemTy) st))
    (hread : readPtrField? p d elemTy name st.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty (.local s x bty) name)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem runTask_stmt_storeField_ptr (p : Program) (o : ExternOracle)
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

private theorem runTask_call_returned_errorUnion_err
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

/-! ## Optional values and `orelse` -/

def optFuncTy : Ty := .optional Ty.u32

def optFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, optFuncTy⟩]
    ret := Ty.u32
    body :=
      .ret s100
        (.orelseE s100 Ty.u32
          (.local s100 0 optFuncTy)
          (.intLit s100 Ty.u32 0)) }

def optProgram : Program :=
  { funcs := [optFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

theorem opt_program_wf : optProgram.wf = true := by decide

private def featureSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def featurePlainCtx : EncCtx :=
  { tables := [], spans := featureSpans }

private def optFeatureSource : String :=
  "fn addOrZero(a: ?u32) u32 {\n" ++
  "    return a orelse 0;\n" ++
  "}\n"

#guard (match encodeSourceExt? featurePlainCtx optFeatureSource with
  | some p => p.funcs == [optFunc] && p.globals.isEmpty &&
      p.layout.isEmpty && p.externs.isEmpty && p.asserts.isEmpty &&
      p.tables.isEmpty && p.entry == 0
  | none => false)

theorem opt_program_denotation_some (x : Nat) (hx : x < 2 ^ 32) :
    ∃ st, call optProgram ExternOracle.never 5 0
        [.opt Ty.u32 (some (.scalar (.int false 32 x)))] initialState =
      .ok (.scalar (.int false 32 x)) st ∧ st = initialState := by
  let p := optProgram
  let o := ExternOracle.never
  let arg : Val := .opt Ty.u32 (some (.scalar (.int false 32 x)))
  let res : Val := .scalar (.int false 32 x)
  let penv := Env.ofParams optFunc.params [arg]
  let stEntry : State := { initialState with env := penv, defers := [] }
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, arg, optFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlocal : runTask p o 1
      (.expr stEntry (.local s100 0 optFuncTy)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 0 stEntry s100 0 optFuncTy
      ⟨0, arg, .const⟩ (by simpa [stEntry] using hlook0)
  have horelse : runTask p o 2
      (.expr stEntry
        (.orelseE s100 Ty.u32
          (.local s100 0 optFuncTy)
          (.intLit s100 Ty.u32 0))) =
      .ev (.ok res stEntry) := by
    have hopt : runTask p o 1
        (.expr stEntry (.local s100 0 optFuncTy)) =
        .ev (.ok (.opt Ty.u32 (some res)) stEntry) := by
      simpa [arg, res] using hlocal
    exact runTask_expr_orelse_some p o 1 stEntry stEntry s100 Ty.u32
      (.local s100 0 optFuncTy) (.intLit s100 Ty.u32 0) res hopt
  have hret : runTask p o 3
      (.stmt stEntry
        (.ret s100
          (.orelseE s100 Ty.u32
            (.local s100 0 optFuncTy)
            (.intLit s100 Ty.u32 0)))) =
      .ex (.returned res stEntry) :=
    runTask_stmt_ret p o 2 stEntry s100 _ res stEntry horelse
  have hblock : runTask p o 4
      (.stmt stEntry (Stmt.block optFunc.span optFunc.body)) =
      .ex (.returned res stEntry) := by
    have hb : runTask p o 3
        (.stmt { stEntry with defers := [] } optFunc.body) =
        .ex (.returned res stEntry) := by
      simpa [optFunc, stEntry] using hret
    have hd : stEntry.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 2 stEntry optFunc.span
      optFunc.body res stEntry hb hd
    rw [show 2 + 2 = 4 by omega] at h
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some optFunc := by
    simp [p, optProgram, Program.func?, optFunc]
  have hlen : ([arg] : List Val).length = optFunc.params.length := rfl
  have hty : res.hasTy optFunc.ret = true := by
    simp [res, optFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun := runTask_call_returned p o 4 0 [arg] initialState
    optFunc res stEntry hfunc hlen (by simpa [stEntry] using hblock) hty
  have hcall : call p o 5 0 [arg] initialState = .ok res initialState := by
    simp only [call]
    have hfinal : ({ stEntry with env := initialState.env, defers := initialState.defers } : State) = initialState := by
      simp [stEntry, initialState]
    rw [hfinal] at hcallRun
    rw [hcallRun]
    simp [TaskRes.asRun, res]
  exact ⟨initialState, by simpa [p, o, arg, res] using hcall, rfl⟩

theorem opt_program_denotation_none :
    ∃ st, call optProgram ExternOracle.never 5 0
        [.opt Ty.u32 none] initialState =
      .ok (.scalar (.int false 32 0)) st ∧ st = initialState := by
  let p := optProgram
  let o := ExternOracle.never
  let arg : Val := .opt Ty.u32 none
  let res : Val := .scalar (.int false 32 0)
  let penv := Env.ofParams optFunc.params [arg]
  let stEntry : State := { initialState with env := penv, defers := [] }
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, arg, optFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlocal : runTask p o 1
      (.expr stEntry (.local s100 0 optFuncTy)) =
      .ev (.ok (.opt Ty.u32 none) stEntry) :=
    runTask_expr_local p o 0 stEntry s100 0 optFuncTy
      ⟨0, arg, .const⟩ (by simpa [stEntry] using hlook0)
  have hlit : runTask p o 1
      (.expr stEntry (.intLit s100 Ty.u32 0)) =
      .ev (.ok res stEntry) := by
    have hof : Val.ofIntAt? Ty.u32 0 = some res := by
      simp [res, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
    exact runTask_expr_intLit p o 0 stEntry s100 Ty.u32 0 res hof
  have horelse : runTask p o 2
      (.expr stEntry
        (.orelseE s100 Ty.u32
          (.local s100 0 optFuncTy)
          (.intLit s100 Ty.u32 0))) =
      .ev (.ok res stEntry) := by
    have hstep := runTask_expr_orelse_none p o 1 stEntry stEntry s100
      Ty.u32 (.local s100 0 optFuncTy) (.intLit s100 Ty.u32 0) hlocal
    rw [hstep]
    exact hlit
  have hret : runTask p o 3
      (.stmt stEntry
        (.ret s100
          (.orelseE s100 Ty.u32
            (.local s100 0 optFuncTy)
            (.intLit s100 Ty.u32 0)))) =
      .ex (.returned res stEntry) :=
    runTask_stmt_ret p o 2 stEntry s100 _ res stEntry horelse
  have hblock : runTask p o 4
      (.stmt stEntry (Stmt.block optFunc.span optFunc.body)) =
      .ex (.returned res stEntry) := by
    have hb : runTask p o 3
        (.stmt { stEntry with defers := [] } optFunc.body) =
        .ex (.returned res stEntry) := by
      simpa [optFunc, stEntry] using hret
    have hd : stEntry.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 2 stEntry optFunc.span
      optFunc.body res stEntry hb hd
    rw [show 2 + 2 = 4 by omega] at h
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some optFunc := by
    simp [p, optProgram, Program.func?, optFunc]
  have hlen : ([arg] : List Val).length = optFunc.params.length := rfl
  have hty : res.hasTy optFunc.ret = true := by
    simp [res, optFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun := runTask_call_returned p o 4 0 [arg] initialState
    optFunc res stEntry hfunc hlen (by simpa [stEntry] using hblock) hty
  have hcall : call p o 5 0 [arg] initialState = .ok res initialState := by
    simp only [call]
    have hfinal : ({ stEntry with env := initialState.env, defers := initialState.defers } : State) = initialState := by
      simp [stEntry, initialState]
    rw [hfinal] at hcallRun
    rw [hcallRun]
    simp [TaskRes.asRun, res]
  exact ⟨initialState, by simpa [p, o, arg, res] using hcall, rfl⟩

/-! ## Error-union values -/

def failTy : Ty := .errorUnion [0, 1] Ty.u32

def errKeepFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u32⟩]
    ret := failTy
    body := .ret s100 (.local s100 0 Ty.u32) }

def errKeepProgram : Program :=
  { funcs := [errKeepFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def errBadFunc : Func :=
  { span := s100
    id := 0
    params := []
    ret := failTy
    body := .ret s100 (.errLit s100 failTy 1) }

def errBadProgram : Program :=
  { funcs := [errBadFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

theorem errKeep_program_wf : errKeepProgram.wf = true := by decide
theorem errBad_program_wf : errBadProgram.wf = true := by decide

private def errFeatureCtx : EncCtx :=
  { tables := []
    types := [("Fail", .errorUnion [0, 1] .unit)]
    errorNames := [("Bad", 1)]
    spans := featureSpans }

private def errKeepSource : String :=
  "fn keep(x: u32) Fail!u32 {\n" ++
  "    return x;\n" ++
  "}\n"

private def errBadSource : String :=
  "fn bad() Fail!u32 {\n" ++
  "    return error.Bad;\n" ++
  "}\n"

#guard (match encodeSourceExt? errFeatureCtx errKeepSource with
  | some p => p.funcs == [errKeepFunc] && p.layout.isEmpty &&
      p.globals.isEmpty && p.tables.isEmpty && p.externs.isEmpty &&
      p.asserts.isEmpty && p.entry == 0
  | none => false)

#guard (match encodeSourceExt? errFeatureCtx errBadSource with
  | some p => p.funcs == [errBadFunc] && p.layout.isEmpty &&
      p.globals.isEmpty && p.tables.isEmpty && p.externs.isEmpty &&
      p.asserts.isEmpty && p.entry == 0
  | none => false)

theorem errKeep_program_denotation (x : Nat) (hx : x < 2 ^ 32) :
    ∃ st, call errKeepProgram ExternOracle.never 4 0
        [.scalar (.int false 32 x)] initialState =
      .ok (.ok failTy (.scalar (.int false 32 x))) st ∧ st = initialState := by
  let p := errKeepProgram
  let o := ExternOracle.never
  let arg : Val := .scalar (.int false 32 x)
  let res : Val := .ok failTy arg
  let penv := Env.ofParams errKeepFunc.params [arg]
  let stEntry : State := { initialState with env := penv, defers := [] }
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, arg, errKeepFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlocal : runTask p o 1
      (.expr stEntry (.local s100 0 Ty.u32)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 0 stEntry s100 0 Ty.u32
      ⟨0, arg, .const⟩ (by simpa [stEntry] using hlook0)
  have hret : runTask p o 2
      (.stmt stEntry (.ret s100 (.local s100 0 Ty.u32))) =
      .ex (.returned arg stEntry) :=
    runTask_stmt_ret p o 1 stEntry s100 _ arg stEntry hlocal
  have hblock : runTask p o 3
      (.stmt stEntry (Stmt.block errKeepFunc.span errKeepFunc.body)) =
      .ex (.returned arg stEntry) := by
    have hb : runTask p o 2
        (.stmt { stEntry with defers := [] } errKeepFunc.body) =
        .ex (.returned arg stEntry) := by
      simpa [errKeepFunc, stEntry] using hret
    have hd : stEntry.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 1 stEntry errKeepFunc.span
      errKeepFunc.body arg stEntry hb hd
    rw [show 1 + 2 = 3 by omega] at h
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some errKeepFunc := by
    simp [p, errKeepProgram, Program.func?, errKeepFunc]
  have hlen : ([arg] : List Val).length = errKeepFunc.params.length := rfl
  have hvok : arg.hasTy Ty.u32 = true := by
    simp [arg, Val.hasTy, Val.ty?, ty_beq_self]
  have hnotret : arg.hasTy (.errorUnion [0, 1] Ty.u32) = false := by
    change tyEqD (.int false 32) (.errorUnion [0, 1] (.int false 32)) = false
    decide
  have hcallRun := runTask_call_returned_errorUnion_ok p o 3 0 [arg]
    initialState errKeepFunc [0, 1] Ty.u32 arg stEntry hfunc hlen rfl
    hvok hnotret (by simpa [stEntry] using hblock)
  have hcall : call p o 4 0 [arg] initialState = .ok res initialState := by
    simp only [call]
    have hfinal : ({ stEntry with env := initialState.env, defers := initialState.defers } : State) = initialState := by
      simp [stEntry, initialState]
    rw [hfinal] at hcallRun
    rw [hcallRun]
    simp [TaskRes.asRun, res, errKeepFunc, failTy]
  exact ⟨initialState, by simpa [p, o, arg, res] using hcall, rfl⟩

theorem errBad_program_denotation :
    ∃ st, call errBadProgram ExternOracle.never 4 0 [] initialState =
      .ok (.err failTy 1) st ∧ st = initialState := by
  let p := errBadProgram
  let o := ExternOracle.never
  let res : Val := .err failTy 1
  let stEntry : State := { initialState with env := [], defers := [] }
  have hexpr : runTask p o 1
      (.expr stEntry (.errLit s100 failTy 1)) =
      .ev (.ok res stEntry) :=
    runTask_expr_errLit p o 0 stEntry s100 failTy 1
  have hret : runTask p o 2
      (.stmt stEntry (.ret s100 (.errLit s100 failTy 1))) =
      .ex (.returned res stEntry) :=
    runTask_stmt_ret p o 1 stEntry s100 _ res stEntry hexpr
  have hblock : runTask p o 3
      (.stmt stEntry (Stmt.block errBadFunc.span errBadFunc.body)) =
      .ex (.returned res stEntry) := by
    have hb : runTask p o 2
        (.stmt { stEntry with defers := [] } errBadFunc.body) =
        .ex (.returned res stEntry) := by
      simpa [errBadFunc, stEntry] using hret
    have hd : stEntry.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 1 stEntry errBadFunc.span
      errBadFunc.body res stEntry hb hd
    rw [show 1 + 2 = 3 by omega] at h
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some errBadFunc := by
    simp [p, errBadProgram, Program.func?, errBadFunc]
  have hlen : ([] : List Val).length = errBadFunc.params.length := rfl
  have hty : res.hasTy errBadFunc.ret = true := by
    simp [res, errBadFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun := runTask_call_returned p o 3 0 [] initialState
    errBadFunc res stEntry hfunc hlen
    (by simpa [stEntry, errBadFunc, Env.ofParams] using hblock) hty
  have hcall : call p o 4 0 [] initialState = .ok res initialState := by
    simp only [call]
    have hfinal : ({ stEntry with env := initialState.env, defers := initialState.defers } : State) = initialState := by
      simp [stEntry, initialState]
    rw [hfinal] at hcallRun
    rw [hcallRun]
    simp [TaskRes.asRun, res]
  exact ⟨initialState, by simpa [p, o, res] using hcall, rfl⟩

/-! ## Pointer-valued field write/read and pointer aliasing -/

def boxTy : Ty :=
  .strct "Box" false [("p", .ptr false Ty.u64), ("tag", Ty.u64)]

def boxLayout : LayoutTable :=
  [("Box", ⟨16, [("p", 0), ("tag", 8)]⟩)]

def boxPtrTy : Ty := .ptr false boxTy

def aliasFunc : Func :=
  let s := s100
  let a : Expr := .local s 0 boxPtrTy
  let b : Expr := .local s 1 boxPtrTy
  let t : Expr := .local s 2 (.ptr false Ty.u64)
  let q : Expr := .local s 3 (.ptr false Ty.u64)
  { span := s
    id := 0
    params := [⟨s, 0, boxPtrTy⟩, ⟨s, 1, boxPtrTy⟩,
      ⟨s, 2, .ptr false Ty.u64⟩]
    ret := .ptr false Ty.u64
    body :=
      .seq s
        (.storeField s a "p" t)
        (.decl s .const 3 (.ptr false Ty.u64)
          (.field s (.ptr false Ty.u64) b "p")
          (.ret s q)) }

def aliasProgram : Program :=
  { funcs := [aliasFunc], externs := [], asserts := [], entry := 0,
    layout := boxLayout, globals := [], tables := [] }

theorem alias_program_wf : aliasProgram.wf = true := by decide

private def aliasFeatureCtx : EncCtx :=
  { tables := [], types := [("Box", boxTy)],
    layout := boxLayout, spans := featureSpans }

private def aliasSource : String :=
  "fn alias(a: *Box, b: *Box, t: *u64) *u64 {\n" ++
  "    a.p = t;\n" ++
  "    const q = b.p;\n" ++
  "    return q;\n" ++
  "}\n"

#guard (match encodeSource? aliasFeatureCtx aliasSource with
  | some p => p.funcs == [aliasFunc] && p.layout == boxLayout &&
      p.globals.isEmpty && p.tables.isEmpty && p.externs.isEmpty &&
      p.asserts.isEmpty && p.entry == 0
  | none => false)

private def boxPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

/-- A second descriptor with the same allocation and offset but a distinct
declared element type: a separate aliasing view of the same struct slot. -/
private def boxAliasDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .bool, isConst := false, many := false }

private def targetDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u64, isConst := false, many := false }

private def targetVal : Val := .singlePtr targetDesc Ty.u64

private def boxAlloc : Alloc :=
  { extent := 16, bytes := fun _ => 0, init := fun _ => true }

private def boxHeap : Heap := Heap.empty.setAlloc 0 boxAlloc

private def boxWrittenAlloc : Alloc :=
  { boxAlloc with
    bytes := fun j =>
      if j < 8 ∧ 0 ≤ j then UInt8.ofNat (Nat.shiftRight (2 ^ 32) (8 * j))
      else boxAlloc.bytes j
    init := fun j => if j < 8 ∧ 0 ≤ j then true else boxAlloc.init j }

private def boxPtrFieldDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .ptr false .u8,
    isConst := false, many := false }

private theorem boxHeap_lookup :
    boxHeap.lookup 0 = some boxAlloc := by
  simp [boxHeap, Heap.empty, Heap.setAlloc, Heap.lookup]

private theorem boxHeapWrite_lookup :
    (heapWrite boxHeap 0 0 (2 ^ 32) 8).lookup 0 = some boxWrittenAlloc := by
  unfold heapWrite
  rw [boxHeap_lookup]
  simp [boxWrittenAlloc, Heap.setAlloc, Heap.lookup]

private theorem boxWrittenAlloc_readable (j : Nat) (hj : j < 8) :
    boxWrittenAlloc.readable j = true := by
  have hj16 : j < 16 := by omega
  simp [boxWrittenAlloc, boxAlloc, Alloc.readable, Alloc.inBounds, hj, hj16]

private theorem boxWrittenAlloc_uninit (n : Nat) (hn : n ≤ 8) :
    Ptr.uninit? boxWrittenAlloc 0 n = none := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hk : k < 8 := by omega
      simp [Ptr.uninit?, boxWrittenAlloc_readable k hk, ih (by omega)]

private theorem boxWrittenAlloc_bytesNat :
    Ptr.bytesNat boxWrittenAlloc 0 8 = 2 ^ 32 := by
  simp [Ptr.bytesNat, boxWrittenAlloc, boxAlloc, Nat.shiftLeft_eq]

private theorem boxHeapWrite_read :
    Ptr.read? boxPtrFieldDesc (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 =
      .ok (2 ^ 32) := by
  have hcore : (Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hfault :
      Ptr.readFault? boxPtrFieldDesc (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 =
        none := by
    unfold Ptr.readFault?
    simp only [boxPtrFieldDesc, hcore]
    rw [boxHeapWrite_lookup]
    change (if 8 ≤ boxWrittenAlloc.extent then
      Ptr.uninit? boxWrittenAlloc 0 8 else some MemFault.outOfBounds) = none
    rw [if_pos (by decide : 8 ≤ boxWrittenAlloc.extent),
      boxWrittenAlloc_uninit 8 (by omega)]
  have hfaultExp : Ptr.readFault?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 = none := by
    simpa [boxPtrFieldDesc] using hfault
  have hread : Ptr.read? boxPtrFieldDesc
      (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 = .ok (2 ^ 32) := by
    unfold Ptr.read?
    simp only [boxPtrFieldDesc, hfaultExp]
    rw [boxHeapWrite_lookup]
    simp only [hcore, Nat.zero_add, Nat.mul_zero, Nat.zero_mul,
      boxWrittenAlloc_bytesNat]
  exact hread

private theorem alias_store :
    storePtrField? aliasProgram boxPtr boxTy "p" targetVal boxHeap =
      .ok (heapWrite boxHeap 0 0 (2 ^ 32) 8) := by
  have hbytes : Ty.byteSize? (.ptr false Ty.u64) = some 8 := rfl
  have hcore : (Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hpacked : PtrOps.packedAt? (.ptr false Ty.u64) targetVal =
      some (2 ^ 32) := by
    simp [PtrOps.packedAt?, PtrOps.ptrAddr?, targetVal, targetDesc]
  have hmax : (2 ^ 32 : Nat) ≤ 2 ^ 64 - 1 := by decide
  have hfault : Ptr.writeFault? boxPtrFieldDesc boxHeap 0 = none := by
    simp [Ptr.writeFault?, boxPtrFieldDesc, boxHeap_lookup, boxAlloc, hcore]
  have hfault' : Ptr.writeFault?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false } boxHeap 0 = none := by
    simpa [boxPtrFieldDesc] using hfault
  have hwrite : Ptr.write? boxPtrFieldDesc boxHeap 0 (2 ^ 32) =
      .ok (Ptr.storeLoop boxHeap 0 0 (2 ^ 32) 8 0) := by
    simp [Ptr.write?, hfault', boxPtrFieldDesc, hcore]
  have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    boxHeap 0 boxAlloc boxHeap_lookup 0 (2 ^ 32) 8 0 (by omega)
  have hheap : Ptr.storeLoop boxHeap 0 0 (2 ^ 32) 8 0 =
      heapWrite boxHeap 0 0 (2 ^ 32) 8 := by
    rw [hloop]
    simp [heapWrite, boxHeap_lookup]
  have hwrite' : Ptr.write?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      boxHeap 0 (2 ^ 32) =
      .ok (Ptr.storeLoop boxHeap 0 0 (2 ^ 32) 8 0) := by
    simpa [boxPtrFieldDesc] using hwrite
  have hval : PtrOps.writeVal? boxPtrFieldDesc (.ptr false Ty.u64)
      boxHeap 0 targetVal = .ok (heapWrite boxHeap 0 0 (2 ^ 32) 8) := by
    unfold PtrOps.writeVal?
    rw [hbytes, hpacked]
    simp [boxPtrFieldDesc, ptrFieldOK, Ty.toCoreTy?, hcore, hmax,
      hwrite', hheap]
  have hvalExp : PtrOps.writeVal?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      (.ptr false Ty.u64) boxHeap 0 targetVal =
      .ok (heapWrite boxHeap 0 0 (2 ^ 32) 8) := by
    simpa [boxPtrFieldDesc] using hval
  have hval' : liftAccessExcept (PtrOps.writeVal?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      (.ptr false Ty.u64) boxHeap 0 targetVal) =
      .ok (heapWrite boxHeap 0 0 (2 ^ 32) 8) := by
    rw [hvalExp]
    rfl
  unfold storePtrField?
  simp [aliasProgram, boxPtr, boxTy, boxLayout, LayoutTable.lookup,
    lookupPair?, Ty.toCoreTy?, Ty.byteSize?, hval']

private theorem alias_read :
    readPtrField? aliasProgram boxAliasDesc boxTy "p"
      (heapWrite boxHeap 0 0 (2 ^ 32) 8) = .ok targetVal := by
  have hread := boxHeapWrite_read
  have hof : Val.ofIntAt? (.ptr false Ty.u64) (2 ^ 32) = some targetVal := by
    simp [Val.ofIntAt?, Val.decodePackedPtr?, targetVal, targetDesc,
      Ty.u64, Ty.toCoreTy?]
  have hcore : (Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hread' : Ptr.read?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 = .ok (2 ^ 32) := by
    simpa [boxPtrFieldDesc] using hread
  have hval : PtrOps.readVal? boxPtrFieldDesc (.ptr false Ty.u64)
      (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 = .ok targetVal := by
    simp [PtrOps.readVal?, boxPtrFieldDesc, Ty.byteSize?, Ty.toCoreTy?,
      hread', hof, hcore]
  have hvalExp : PtrOps.readVal?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      (.ptr false Ty.u64) (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0 =
      .ok targetVal := by
    simpa [boxPtrFieldDesc] using hval
  have hval' : liftAccessExcept (PtrOps.readVal?
      { alloc := 0, offset := 0, elem := .ptr false .u8,
        isConst := false, many := false }
      (.ptr false Ty.u64) (heapWrite boxHeap 0 0 (2 ^ 32) 8) 0) =
      .ok targetVal := by
    rw [hvalExp]
    rfl
  unfold readPtrField?
  simp [aliasProgram, boxAliasDesc, boxTy, boxLayout, LayoutTable.lookup,
    lookupPair?, Ty.toCoreTy?, Ty.byteSize?, ptrFieldOK, hval']

theorem boxPtrField_store_read_alias :
    ∃ h', storePtrField? aliasProgram boxPtr boxTy "p" targetVal boxHeap =
        .ok h' ∧
      readPtrField? aliasProgram boxAliasDesc boxTy "p" h' = .ok targetVal :=
  ⟨heapWrite boxHeap 0 0 (2 ^ 32) 8, alias_store, alias_read⟩

/-- The source-encoded `alias` program writes the target pointer through the
`a` view and reads it back through the distinct aliasing `b` view, returning
the same pointer and leaving one pointer-field heap write. -/
theorem alias_program_denotation :
    let aVal : Val := .singlePtr boxPtr boxTy
    let bVal : Val := .singlePtr boxAliasDesc boxTy
    call aliasProgram ExternOracle.never 12 0 [aVal, bVal, targetVal]
        { initialState with heap := boxHeap } =
      .ok targetVal
        { initialState with heap := heapWrite boxHeap 0 0 (2 ^ 32) 8 } := by
  intro aVal bVal
  let p := aliasProgram
  let o := ExternOracle.never
  let ptrU64Ty : Ty := .ptr false Ty.u64
  let st0 : State := { initialState with heap := boxHeap }
  let aBinding : Binding := ⟨0, aVal, .const⟩
  let bBinding : Binding := ⟨1, bVal, .const⟩
  let tBinding : Binding := ⟨2, targetVal, .const⟩
  let paramEnv : Env := Env.ofParams aliasFunc.params [aVal, bVal, targetVal]
  let stEntry : State := { st0 with env := paramEnv, defers := [] }
  let stStored : State :=
    { stEntry with heap := heapWrite boxHeap 0 0 (2 ^ 32) 8 }
  let qBinding : Binding := ⟨3, targetVal, .const⟩
  let qEnv : Env := qBinding :: stStored.env
  let stQ : State := { stStored with env := qEnv }
  have hparamEnv : paramEnv = [aBinding, bBinding, tBinding] := by
    simp [paramEnv, aliasFunc, Env.ofParams, aBinding, bBinding, tBinding,
      aVal, bVal]
  have hlookA : Env.lookup stEntry.env 0 = some aBinding := by
    simp [stEntry, hparamEnv, Env.lookup, aBinding]
  have hlookB : Env.lookup stEntry.env 1 = some bBinding := by
    simp [stEntry, hparamEnv, Env.lookup, bBinding, aBinding]
  have hlookT : Env.lookup stEntry.env 2 = some tBinding := by
    simp [stEntry, hparamEnv, Env.lookup, tBinding, bBinding, aBinding]
  have hlookBStored : Env.lookup stStored.env 1 = some bBinding := by
    simp [stStored, stEntry, hparamEnv, Env.lookup, bBinding, aBinding]
  have hlookQ : Env.lookup stQ.env 3 = some qBinding := by
    simp [stQ, qEnv, Env.lookup, qBinding, stStored, stEntry,
      hparamEnv, aBinding, bBinding, tBinding]
  let aExpr : Expr := .local s100 0 boxPtrTy
  let bExpr : Expr := .local s100 1 boxPtrTy
  let tExpr : Expr := .local s100 2 ptrU64Ty
  let qExpr : Expr := .local s100 3 ptrU64Ty
  let storeStmt : Stmt := .storeField s100 aExpr "p" tExpr
  let readExpr : Expr := .field s100 ptrU64Ty bExpr "p"
  let declStmt : Stmt := .decl s100 .const 3 ptrU64Ty readExpr (.ret s100 qExpr)
  have hbase : runTask p o 8 (.expr stEntry aExpr) =
      .ev (.ok aVal stEntry) :=
    runTask_expr_local p o 7 stEntry s100 0 boxPtrTy aBinding hlookA
  have hrhs : runTask p o 8 (.expr stEntry tExpr) =
      .ev (.ok targetVal stEntry) :=
    runTask_expr_local p o 7 stEntry s100 2 ptrU64Ty tBinding hlookT
  have hstore : runTask p o 9 (.stmt stEntry storeStmt) =
      .ex (.normal stStored) := by
    have hs := alias_store
    have h := runTask_stmt_storeField_ptr p o 8 stEntry s100 0 boxPtrTy
      "p" tExpr boxPtr boxTy targetVal stEntry stEntry aBinding
      (heapWrite boxHeap 0 0 (2 ^ 32) 8) hbase hrhs hlookA hs
    simpa [stStored, p] using h
  have hbaseB : runTask p o 7 (.expr stStored bExpr) =
      .ev (.ok bVal stStored) :=
    runTask_expr_local p o 6 stStored s100 1 boxPtrTy bBinding hlookBStored
  have hreadRun : runTask p o 8 (.expr stStored readExpr) =
      .ev (.ok targetVal stStored) := by
    have hread := alias_read
    exact runTask_expr_field_ptr p o 7 stStored s100 ptrU64Ty 1 boxPtrTy "p"
      boxAliasDesc boxTy targetVal hbaseB hread
  have hqRun : runTask p o 7 (.expr stQ qExpr) =
      .ev (.ok targetVal stQ) :=
    runTask_expr_local p o 6 stQ s100 3 ptrU64Ty qBinding hlookQ
  have hret : runTask p o 8 (.stmt stQ (.ret s100 qExpr)) =
      .ex (.returned targetVal stQ) :=
    runTask_stmt_ret p o 7 stQ s100 qExpr targetVal stQ hqRun
  have hdecl : runTask p o 9 (.stmt stStored declStmt) =
      .ex (.returned targetVal stQ) := by
    exact runTask_stmt_decl p o 8 stStored s100 .const 3 ptrU64Ty readExpr
      (.ret s100 qExpr) targetVal stStored (.ex (.returned targetVal stQ))
      hreadRun hret
  have hbody : runTask p o 10 (.stmt stEntry (.seq s100 storeStmt declStmt)) =
      .ex (.returned targetVal stQ) := by
    rw [runTask.eq_def]
    simp [execThen, TaskRes.asExit, hstore, hdecl]
  have hblockInput : { stEntry with defers := [] } = stEntry := rfl
  have hblock : runTask p o 11
      (.stmt stEntry (Stmt.block aliasFunc.span aliasFunc.body)) =
      .ex (.returned targetVal stQ) := by
    have h : runTask p o 11
        (.stmt stEntry (.block aliasFunc.span
          (.seq s100 storeStmt declStmt))) =
        .ex (.returned targetVal stQ) := by
      exact runTask_stmt_block_returned p o 9 stEntry aliasFunc.span
        (.seq s100 storeStmt declStmt) targetVal stQ (by
          have hb : runTask p o 10
              (.stmt { stEntry with defers := [] }
                (.seq s100 storeStmt declStmt)) =
              .ex (.returned targetVal stQ) := by
            simpa [hblockInput] using hbody
          exact hb) rfl
    simpa [aliasFunc] using h
  have hfunc : p.func? 0 = some aliasFunc := by
    simp [p, aliasProgram, Program.func?, aliasFunc]
  have hlen : ([aVal, bVal, targetVal] : List Val).length =
      aliasFunc.params.length := rfl
  have hty : targetVal.hasTy aliasFunc.ret = true := by
    simp [targetVal, targetDesc, aliasFunc, ptrU64Ty, Val.hasTy, Val.ty?,
      ty_beq_self]
  have hcallRun := runTask_call_returned p o 11 0 [aVal, bVal, targetVal]
    st0 aliasFunc targetVal stQ hfunc hlen
    (by
      have he : { st0 with env := Env.ofParams aliasFunc.params [aVal, bVal, targetVal], defers := [] } = stEntry := rfl
      have hb : runTask p o 11
          (.stmt { st0 with env := Env.ofParams aliasFunc.params [aVal, bVal, targetVal], defers := [] }
            (Stmt.block aliasFunc.span aliasFunc.body)) =
          .ex (.returned targetVal stQ) := by
        simpa [he] using hblock
      exact hb) hty
  have hcall : call p o 12 0 [aVal, bVal, targetVal] st0 =
      .ok targetVal
        { initialState with heap := heapWrite boxHeap 0 0 (2 ^ 32) 8 } := by
    simp only [call]
    rw [hcallRun]
    simp [TaskRes.asRun, st0, stQ, stStored, stEntry, initialState]
  simpa [p, o, st0, aVal, bVal] using hcall

/-! ## Struct-valued field reads -/

private def innerTy : Ty :=
  .strct "Inner" false [("n", Ty.u64)]

private def outerTy : Ty :=
  .strct "Outer" false [("inner", innerTy), ("tag", Ty.u64)]

private def structLayout : LayoutTable :=
  [("Inner", ⟨8, [("n", 0)]⟩),
   ("Outer", ⟨16, [("inner", 0), ("tag", 8)]⟩)]

private def outerPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

private def outerPtrTy : Ty := .ptr false outerTy

private def structReadFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, outerPtrTy⟩]
    ret := innerTy
    body := .ret s100 (.field s100 innerTy (.local s100 0 outerPtrTy) "inner") }

private def structReadSource : String :=
  "fn readInner(o: *Outer) Inner {\n" ++
  "    return o.inner;\n" ++
  "}\n"

private def structReadCtx : EncCtx :=
  { tables := [], types := [("Outer", outerTy), ("Inner", innerTy)],
    layout := structLayout, spans := featureSpans }

#guard (match encodeSource? structReadCtx structReadSource with
  | some p => p.funcs == [structReadFunc] && p.layout == structLayout &&
      p.entry == 0 && p.globals.isEmpty && p.tables.isEmpty &&
      p.externs.isEmpty && p.asserts.isEmpty
  | none => false)

private def innerAlloc : Alloc :=
  { extent := 16
    bytes := fun j =>
      if j < 8 then UInt8.ofNat (Nat.shiftRight 9 (8 * j)) else 0
    init := fun j => decide (j < 16) }

private def innerHeap : Heap := Heap.empty.setAlloc 0 innerAlloc

private theorem innerHeap_lookup : innerHeap.lookup 0 = some innerAlloc := by
  simp [innerHeap, Heap.empty, Heap.setAlloc, Heap.lookup]

private theorem innerAlloc_readable (j : Nat) (hj : j < 16) :
    innerAlloc.readable j = true := by
  simp [innerAlloc, Alloc.readable, Alloc.inBounds, hj]

private theorem innerAlloc_uninit (base n : Nat) (hn : base + n ≤ 16) :
    Ptr.uninit? innerAlloc base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk : base + k < 16 := by omega
      simp [Ptr.uninit?, innerAlloc_readable (base + k) hk, ih base (by omega)]

private theorem innerAlloc_bytes_0 : Ptr.bytesNat innerAlloc 0 8 = 9 := by
  simp [Ptr.bytesNat, innerAlloc, Nat.shiftLeft_eq]


private theorem innerRead_u64 :
    PtrOps.readVal?
        { alloc := 0, offset := 0, elem := .u64, isConst := false,
          many := false }
        Ty.u64 innerHeap 0 = .ok (.scalar (.int false 64 9)) := by
  have hfault :
      Ptr.readFault?
        { alloc := 0, offset := 0, elem := .u64, isConst := false,
          many := false } innerHeap 0 = none := by
    unfold Ptr.readFault?
    rw [innerHeap_lookup]
    have hle : 0 + 0 * 8 + 8 ≤ innerAlloc.extent := by simp [innerAlloc]
    simp only [hle, decide_true, if_true, innerAlloc_uninit 0 8 (by omega),
      Zjson.Core.Ty.bytes_u64]
  have hread :
      Ptr.read?
        { alloc := 0, offset := 0, elem := .u64, isConst := false,
          many := false } innerHeap 0 = .ok 9 := by
    unfold Ptr.read?
    simp only [hfault]
    rw [innerHeap_lookup]
    simp [innerAlloc_bytes_0, Zjson.Core.Ty.bytes_u64]
  have hof : Val.ofIntAt? Ty.u64 9 =
      some (.scalar (.int false 64 9)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  simp [PtrOps.readVal?, Ty.u64, Ty.byteSize?, Ty.toCoreTy?, hread, hof,
    Zjson.Core.Ty.bytes_u64]

private def structReadProgram : Program :=
  { funcs := [structReadFunc], externs := [], asserts := [], entry := 0,
    layout := structLayout, globals := [], tables := [] }

theorem structRead_program_wf : structReadProgram.wf = true := by decide

theorem structField_read_heap :
    readPtrField? structReadProgram outerPtr outerTy "inner" innerHeap =
      .ok (.strct innerTy [("n", .scalar (.int false 64 9))]) := by
  unfold readPtrField?
  simp [readStructFields?, readStructField?, structReadProgram,
    structLayout, outerTy, innerTy, outerPtr, LayoutTable.lookup,
    lookupPair?, Ty.toCoreTy?, Ty.byteSize?, leafSlotSize?, fieldSlotSize?,
    fieldLeafOK, ptrFieldOK, innerHeap_lookup, innerRead_u64,
    liftAccessExcept, Zjson.Core.Ty.bytes_u64]

/-- The source-encoded `readInner` program reads the one-level struct-valued
field `o.inner` through a `*Outer` parameter and returns the assembled value. -/
theorem structRead_program_denotation :
    call structReadProgram ExternOracle.never 10 0
        [.singlePtr outerPtr outerTy]
        { initialState with heap := innerHeap } =
      .ok (.strct innerTy [("n", .scalar (.int false 64 9))])
        { initialState with heap := innerHeap } := by
  let p := structReadProgram
  let o := ExternOracle.never
  let result : Val := .strct innerTy [("n", .scalar (.int false 64 9))]
  let outerVal : Val := .singlePtr outerPtr outerTy
  let st0 : State := { initialState with heap := innerHeap }
  let paramEnv : Env := Env.ofParams structReadFunc.params [outerVal]
  let stEntry : State := { st0 with env := paramEnv, defers := [] }
  let binding : Binding := ⟨0, outerVal, .const⟩
  have hparamEnv : paramEnv = [binding] := by
    simp [paramEnv, structReadFunc, Env.ofParams, binding, outerVal]
  have hlook : Env.lookup stEntry.env 0 = some binding := by
    simp [stEntry, hparamEnv, Env.lookup, binding]
  have hbase : runTask p o 6 (.expr stEntry (.local s100 0 outerPtrTy)) =
      .ev (.ok outerVal stEntry) :=
    runTask_expr_local p o 5 stEntry s100 0 outerPtrTy binding hlook
  have hread : runTask p o 7
      (.expr stEntry
        (.field s100 innerTy (.local s100 0 outerPtrTy) "inner")) =
      .ev (.ok result stEntry) := by
    have hr := structField_read_heap
    exact runTask_expr_field_ptr p o 6 stEntry s100 innerTy 0 outerPtrTy
      "inner" outerPtr outerTy result hbase (by simpa [result, p] using hr)
  have hret : runTask p o 8
      (.stmt stEntry
        (.ret s100
          (.field s100 innerTy (.local s100 0 outerPtrTy) "inner"))) =
      .ex (.returned result stEntry) :=
    runTask_stmt_ret p o 7 stEntry s100
      (.field s100 innerTy (.local s100 0 outerPtrTy) "inner")
      result stEntry hread
  have hblock : runTask p o 9
      (.stmt stEntry (Stmt.block structReadFunc.span structReadFunc.body)) =
      .ex (.returned result stEntry) := by
    have hb : runTask p o 8
        (.stmt { stEntry with defers := [] }
          (.ret s100
            (.field s100 innerTy (.local s100 0 outerPtrTy) "inner"))) =
        .ex (.returned result stEntry) := by
      simpa using hret
    exact runTask_stmt_block_returned p o 7 stEntry structReadFunc.span
      structReadFunc.body result stEntry hb rfl
  have hfunc : p.func? 0 = some structReadFunc := by
    simp [p, structReadProgram, Program.func?, structReadFunc]
  have hlen : ([outerVal] : List Val).length = structReadFunc.params.length := rfl
  have hty : result.hasTy structReadFunc.ret = true := by
    simp [result, structReadFunc, innerTy, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun := runTask_call_returned p o 9 0 [outerVal] st0
    structReadFunc result stEntry hfunc hlen
    (by
      have he : { st0 with env := Env.ofParams structReadFunc.params [outerVal], defers := [] } = stEntry := rfl
      have hb : runTask p o 9
          (.stmt { st0 with env := Env.ofParams structReadFunc.params [outerVal], defers := [] }
            (Stmt.block structReadFunc.span structReadFunc.body)) =
          .ex (.returned result stEntry) := by
        simpa [he] using hblock
      exact hb) hty
  have hcall : call p o 10 0 [outerVal] st0 =
      .ok result { initialState with heap := innerHeap } := by
    simp only [call]
    rw [hcallRun]
    simp [TaskRes.asRun, p, o, st0, stEntry, result, outerVal, initialState]
  simpa [p, o, result, outerVal, st0] using hcall

/-! ## Short-circuit logical evaluation -/

/-- A lazy `and` does not evaluate its right operand when the left is `false`. -/
theorem witness_shortCircuit_and_false (p : Program) (o : ExternOracle)
    (st : State) (s : Span) (b : Expr) :
    runTask p o 2 (.expr st (.binop s .bool .and (.boolLit s false) b)) =
      .ev (.ok (.scalar (.bool false)) st) := by
  have ha : runTask p o 1 (.expr st (.boolLit s false)) =
      .ev (.ok (.scalar (.bool false)) st) := by
    rw [runTask.eq_def]
  exact runTask_binop_and_false p o 1 st st s .bool (.boolLit s false) b ha

private def scZeroDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

private def scZeroAlloc : Alloc := Alloc.empty 0

private def scZeroHeap : Heap := Heap.empty.setAlloc 0 scZeroAlloc

private def scZeroState : State :=
  { initialState with
    env := [⟨0, .manyPtr scZeroDesc Ty.u8, .const⟩]
    heap := scZeroHeap }

private def scZeroExpr : Expr :=
  .binop s100 .bool .and (.boolLit s100 false)
    (.binop s100 .bool .eq
      (.index s100 Ty.u8
        (.local s100 0 (.manyPtr true Ty.u8))
        (.intLit s100 Ty.u64 0))
      (.intLit s100 Ty.u8 0))

/-- `false and (p[0] == 0)` returns `false` over a zero-extent pointer without
evaluating the indexing right operand. -/
theorem witness_shortCircuit_zeroExtent :
    runTask optProgram ExternOracle.never 2 (.expr scZeroState scZeroExpr) =
      .ev (.ok (.scalar (.bool false)) scZeroState) := by
  have ha : runTask optProgram ExternOracle.never 1
      (.expr scZeroState (.boolLit s100 false)) =
      .ev (.ok (.scalar (.bool false)) scZeroState) := by
    rw [runTask.eq_def]
  exact runTask_binop_and_false optProgram ExternOracle.never 1 scZeroState
    scZeroState s100 .bool (.boolLit s100 false) _ ha

/-! ## Source method-call lowering -/

def mcBoxTy : Ty := .strct "Box" false [("i", Ty.u32)]

def methodCall_boxLayout : LayoutTable := [("Box", ⟨4, [("i", 0)]⟩)]

def methodCall_plusFunc : Func :=
  let s := s100
  { span := s
    id := 0
    params := [⟨s, 0, .ptr false mcBoxTy⟩, ⟨s, 1, Ty.u32⟩]
    ret := Ty.u32
    body := .ret s
      (.binop s Ty.u32 .add
        (.field s Ty.u32
          (.local s 0 (.ptr false mcBoxTy)) "i")
        (.local s 1 Ty.u32)) }

def methodCall_useFunc : Func :=
  let s := s100
  { span := s
    id := 1
    params := [⟨s, 0, .ptr false mcBoxTy⟩]
    ret := Ty.u32
    body := .ret s
      (.call s 0 Ty.u32
        [.local s 0 (.ptr false mcBoxTy), .intLit s Ty.u32 7]) }

def methodCall_use_program : Program :=
  { funcs := [methodCall_plusFunc, methodCall_useFunc],
    externs := [], asserts := [], entry := 0,
    layout := methodCall_boxLayout, globals := [], tables := [] }

private def methodCall_ctx : EncCtx :=
  { tables := [], layout := methodCall_boxLayout, spans := featureSpans }

private def methodCall_source : String :=
  "const Box = struct {\n" ++
  "    i: u32,\n" ++
  "    fn plus(self: *Box, k: u32) u32 {\n" ++
  "        return self.i + k;\n" ++
  "    }\n" ++
  "};\n" ++
  "fn use(b: *Box) u32 {\n" ++
  "    return b.plus(7);\n" ++
  "}\n"

#guard (match encodeSource? methodCall_ctx methodCall_source with
  | some p => p.funcs == [methodCall_plusFunc, methodCall_useFunc] &&
      p.layout == methodCall_boxLayout && p.globals.isEmpty &&
      p.tables.isEmpty && p.externs.isEmpty && p.asserts.isEmpty &&
      p.entry == 0
  | none => false)

#guard (match encodeSource? methodCall_ctx methodCall_source with
  | some p =>
      p.funcs.any (fun f =>
        f.body == .ret s100
          (.call s100 0 Ty.u32
            [.local s100 0 (.ptr false mcBoxTy),
              .intLit s100 Ty.u32 7]))
  | none => false)

/-- The `*Box` argument descriptor: a writable single pointer at byte offset 0
of allocation 0, carrying the logical element type `Box`. -/
def mcBoxPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

private def mcBoxAlloc (i : Nat) : Alloc :=
  { extent := 4
    bytes := fun j =>
      if j < 4 then UInt8.ofNat (Nat.shiftRight i (8 * j)) else 0
    init := fun j => decide (j < 4) }

/-- A `Box` heap whose `i` field holds `i` little-endian at offset 0. -/
def mcBoxHeap (i : Nat) : Heap := Heap.empty.setAlloc 0 (mcBoxAlloc i)

theorem methodCall_use_program_wf : methodCall_use_program.wf = true := by decide

private theorem mcBoxHeap_lookup (i : Nat) :
    (mcBoxHeap i).lookup 0 = some (mcBoxAlloc i) := by
  simp [mcBoxHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem mcBoxAlloc_readable (i : Nat) (j : Nat) (hj : j < 4) :
    (mcBoxAlloc i).readable j = true := by
  simp [mcBoxAlloc, Alloc.readable, Alloc.inBounds, hj]

private theorem mcBoxAlloc_uninit (i : Nat) (base n : Nat) (hn : base + n ≤ 4) :
    Ptr.uninit? (mcBoxAlloc i) base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk : base + k < 4 := by omega
      simp [Ptr.uninit?, mcBoxAlloc_readable i (base + k) hk, ih base (by omega)]

private theorem mcBoxAlloc_bytesNat (i : Nat) (hi : i < 2 ^ 32) :
    Ptr.bytesNat (mcBoxAlloc i) 0 4 = i := by
  simp [Ptr.bytesNat, mcBoxAlloc, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private abbrev mcBoxReadDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u32, isConst := false, many := false }

private theorem mcBoxPtr_read (i : Nat) (hi : i < 2 ^ 32) :
    Ptr.read? mcBoxReadDesc (mcBoxHeap i) 0 = .ok i := by
  have hlook := mcBoxHeap_lookup i
  have hfault : Ptr.readFault? mcBoxReadDesc (mcBoxHeap i) 0 = none := by
    unfold Ptr.readFault?
    rw [hlook]
    have hle : 0 + 0 * 4 + 4 ≤ (mcBoxAlloc i).extent := by
      simp [mcBoxAlloc]
    simp only [mcBoxReadDesc, Zjson.Core.Ty.bytes_u32, Nat.zero_add,
      Nat.zero_mul, hle, decide_true, if_true,
      mcBoxAlloc_uninit i 0 4 (by omega)]
  unfold Ptr.read?
  rw [hfault]
  simp only [hlook]
  simp [mcBoxAlloc_bytesNat i hi]

private theorem mcBoxRead_i (i : Nat) (hi : i < 2 ^ 32) :
    PtrOps.readVal? mcBoxReadDesc Ty.u32 (mcBoxHeap i) 0 =
      .ok (.scalar (.int false 32 i)) := by
  have hread := mcBoxPtr_read i hi
  have hof : Val.ofIntAt? Ty.u32 i = some (.scalar (.int false 32 i)) := by
    unfold Val.ofIntAt? SVal.ofIntAt?
    dsimp only [Ty.u32]
    rw [if_pos hi]
    rfl
  unfold PtrOps.readVal?
  rw [show Ty.u32.byteSize? = some 4 from rfl]
  change (if (4 : Nat) = (Zjson.Core.Ty.u32).bytes then
    (match Ptr.read? mcBoxReadDesc (mcBoxHeap i) 0 with
      | Except.ok n =>
          match Val.ofIntAt? Ty.u32 n with
          | some v => Except.ok v
          | none => Except.error AccessFault.unsupportedLayout
      | Except.error f => Except.error (.mem f))
    else Except.error AccessFault.unsupportedLayout) =
    Except.ok (.scalar (.int false 32 i))
  rw [show (4 : Nat) = (Zjson.Core.Ty.u32).bytes from rfl, hread]
  simp [hof]

private theorem mcBoxField_read (i : Nat) (hi : i < 2 ^ 32) :
    readPtrField? methodCall_use_program mcBoxPtr mcBoxTy "i"
        (mcBoxHeap i) =
      .ok (.scalar (.int false 32 i)) := by
  have hval := mcBoxRead_i i hi
  unfold readPtrField?
  simp [methodCall_use_program, methodCall_boxLayout, mcBoxTy,
    mcBoxPtr, LayoutTable.lookup, lookupPair?, Ty.u32, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, hval]

private theorem methodCall_plus_call (i : Nat) (hi : i + 7 < 2 ^ 32)
    (st : State) (hheap : st.heap = mcBoxHeap i) :
    call methodCall_use_program ExternOracle.never 28 0
        [.singlePtr mcBoxPtr mcBoxTy,
          .scalar (.int false 32 7)] st =
      .ok (.scalar (.int false 32 (i + 7))) st := by
  let p := methodCall_use_program
  let o := ExternOracle.never
  let argVal : Val := .singlePtr mcBoxPtr mcBoxTy
  let kVal : Val := .scalar (.int false 32 7)
  let result : Val := .scalar (.int false 32 (i + 7))
  let penv := Env.ofParams methodCall_plusFunc.params [argVal, kVal]
  let stEntry : State := { st with env := penv, defers := [] }
  let selfBinding : Binding := ⟨0, argVal, .const⟩
  let kBinding : Binding := ⟨1, kVal, .const⟩
  have hpenv : penv = [selfBinding, kBinding] := by
    simp [penv, methodCall_plusFunc, Env.ofParams, selfBinding, kBinding,
      argVal, kVal]
  have hlookSelf : Env.lookup stEntry.env 0 = some selfBinding := by
    simp [stEntry, hpenv, Env.lookup, selfBinding]
  have hlookK : Env.lookup stEntry.env 1 = some kBinding := by
    simp [stEntry, hpenv, Env.lookup, kBinding, selfBinding]
  have hi32 : i < 2 ^ 32 := by omega
  have hbase : runTask p o 23
      (.expr stEntry (.local s100 0 (.ptr false mcBoxTy))) =
      .ev (.ok argVal stEntry) :=
    runTask_expr_local p o 22 stEntry s100 0 (.ptr false mcBoxTy)
      selfBinding hlookSelf
  have hfield : runTask p o 24
      (.expr stEntry
        (.field s100 Ty.u32
          (.local s100 0 (.ptr false mcBoxTy)) "i")) =
      .ev (.ok (.scalar (.int false 32 i)) stEntry) := by
    have hread : readPtrField? p mcBoxPtr mcBoxTy "i" stEntry.heap =
        .ok (.scalar (.int false 32 i)) := by
      simpa [p, stEntry, hheap] using mcBoxField_read i hi32
    exact runTask_expr_field_ptr p o 23 stEntry s100 Ty.u32 0
      (.ptr false mcBoxTy) "i" mcBoxPtr mcBoxTy
      (.scalar (.int false 32 i)) hbase hread
  have hk : runTask p o 24
      (.expr stEntry (.local s100 1 Ty.u32)) =
      .ev (.ok kVal stEntry) :=
    runTask_expr_local p o 23 stEntry s100 1 Ty.u32 kBinding hlookK
  have hadd : evalBin .add (.scalar (.int false 32 i)) kVal =
      .ok result := by
    simp [evalBin, kVal, result, Val.ty?, Val.asNat?, Val.ofIntAt?,
      SVal.ofIntAt?, Ty.u32, hi]
  have hbin : runTask p o 25
      (.expr stEntry
        (.binop s100 Ty.u32 .add
          (.field s100 Ty.u32
            (.local s100 0 (.ptr false mcBoxTy)) "i")
          (.local s100 1 Ty.u32))) =
      .ev (.ok result stEntry) :=
    runTask_expr_binop p o 24 stEntry s100 Ty.u32 .add _ _
      (.scalar (.int false 32 i)) kVal result hfield hk hadd
  have hret : runTask p o 26
      (.stmt stEntry methodCall_plusFunc.body) =
      .ex (.returned result stEntry) := by
    simpa [methodCall_plusFunc, result] using
      runTask_stmt_ret p o 25 stEntry s100 _ result stEntry hbin
  have hblock : runTask p o 27
      (.stmt stEntry
        (Stmt.block methodCall_plusFunc.span methodCall_plusFunc.body)) =
      .ex (.returned result stEntry) := by
    have hb : runTask p o 26
        (.stmt { stEntry with defers := [] } methodCall_plusFunc.body) =
        .ex (.returned result stEntry) := by
      simpa [methodCall_plusFunc, stEntry] using hret
    have hblk := runTask_stmt_block_returned p o 25 stEntry
      methodCall_plusFunc.span methodCall_plusFunc.body result stEntry hb rfl
    simpa [stEntry] using hblk
  have hfunc : p.func? 0 = some methodCall_plusFunc := by
    simp [p, methodCall_use_program, Program.func?, methodCall_plusFunc]
  have hlen : ([argVal, kVal] : List Val).length =
      methodCall_plusFunc.params.length := rfl
  have hty : result.hasTy methodCall_plusFunc.ret = true := by
    simp [result, methodCall_plusFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallTask : runTask p o 28
      (.call 0 [argVal, kVal] st) =
      .run (.ok result
        { stEntry with env := st.env, defers := st.defers }) := by
    exact runTask_call_returned p o 27 0 [argVal, kVal] st
      methodCall_plusFunc result stEntry hfunc hlen
      (by simpa [stEntry, penv, p, methodCall_plusFunc, Env.ofParams,
          argVal, kVal] using hblock) hty
  have hcall : call p o 28 0 [argVal, kVal] st =
      .ok result st := by
    simp only [call]
    rw [hcallTask]
    simp [TaskRes.asRun, stEntry]
  exact hcall

theorem methodCall_use_program_denotation
    (i : Nat) (hi : i + 7 < 2 ^ 32) :
    ∃ (v : Val) (st : State),
      call methodCall_use_program ExternOracle.never 32 1
        [.singlePtr mcBoxPtr mcBoxTy]
        { initialState with heap := mcBoxHeap i } =
      .ok (.scalar (.int false 32 (i + 7))) st ∧
      st = { initialState with heap := mcBoxHeap i } := by
  let p := methodCall_use_program
  let o := ExternOracle.never
  let argVal : Val := .singlePtr mcBoxPtr mcBoxTy
  let lit7 : Val := .scalar (.int false 32 7)
  let result : Val := .scalar (.int false 32 (i + 7))
  let st0 : State := { initialState with heap := mcBoxHeap i }
  let bBinding : Binding := ⟨0, argVal, .const⟩
  let useEnv := Env.ofParams methodCall_useFunc.params [argVal]
  let stEntry : State := { st0 with env := useEnv, defers := [] }
  have huseEnv : useEnv = [bBinding] := by
    simp [useEnv, methodCall_useFunc, Env.ofParams, bBinding, argVal]
  have hlookB : Env.lookup stEntry.env 0 = some bBinding := by
    simp [stEntry, huseEnv, Env.lookup, bBinding]
  have hof7 : Val.ofIntAt? Ty.u32 7 = some lit7 := by
    simp [lit7, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hlocalB : runTask p o 27
      (.expr stEntry (.local s100 0 (.ptr false mcBoxTy))) =
      .ev (.ok argVal stEntry) :=
    runTask_expr_local p o 26 stEntry s100 0
      (.ptr false mcBoxTy) bBinding hlookB
  have hlit7 : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.u32 7)) =
      .ev (.ok lit7 stEntry) :=
    runTask_expr_intLit p o 25 stEntry s100 Ty.u32 7 lit7 hof7
  have hargsNil : runTask p o 26 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 25 stEntry
  have hargsTail : runTask p o 27
      (.args stEntry [.intLit s100 Ty.u32 7]) =
      .evArgs (.ok [lit7] stEntry) :=
    runTask_args_cons p o 26 stEntry (.intLit s100 Ty.u32 7) []
      lit7 stEntry [] stEntry hlit7 hargsNil
  have hargs : runTask p o 28
      (.args stEntry
        [.local s100 0 (.ptr false mcBoxTy),
          .intLit s100 Ty.u32 7]) =
      .evArgs (.ok [argVal, lit7] stEntry) :=
    runTask_args_cons p o 27 stEntry
      (.local s100 0 (.ptr false mcBoxTy))
      [.intLit s100 Ty.u32 7] argVal stEntry [lit7] stEntry
      hlocalB hargsTail
  have hplusCall : call p o 28 0 [argVal, lit7] stEntry =
      .ok result stEntry :=
    methodCall_plus_call i hi stEntry (by simp [stEntry, st0])
  have hplusRun : (runTask p o 28 (.call 0 [argVal, lit7] stEntry)).asRun =
      .ok result stEntry := by
    simpa [call] using hplusCall
  have hcallExpr : runTask p o 29
      (.expr stEntry
        (.call s100 0 Ty.u32
          [.local s100 0 (.ptr false mcBoxTy),
            .intLit s100 Ty.u32 7])) =
      .ev (.ok result stEntry) :=
    runTask_expr_call p o 28 stEntry s100 0 Ty.u32
      [.local s100 0 (.ptr false mcBoxTy),
        .intLit s100 Ty.u32 7]
      [argVal, lit7] stEntry result stEntry hargs hplusRun
  have hret : runTask p o 30
      (.stmt stEntry methodCall_useFunc.body) =
      .ex (.returned result stEntry) := by
    simpa [methodCall_useFunc, result] using
      runTask_stmt_ret p o 29 stEntry s100 _ result stEntry hcallExpr
  have hblock : runTask p o 31
      (.stmt stEntry
        (Stmt.block methodCall_useFunc.span methodCall_useFunc.body)) =
      .ex (.returned result stEntry) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } methodCall_useFunc.body) =
        .ex (.returned result stEntry) := by
      simpa [methodCall_useFunc, stEntry] using hret
    have hblk := runTask_stmt_block_returned p o 29 stEntry
      methodCall_useFunc.span methodCall_useFunc.body result stEntry hb rfl
    simpa [stEntry] using hblk
  have hfunc : p.func? 1 = some methodCall_useFunc := by
    simp [p, methodCall_use_program, Program.func?, methodCall_plusFunc,
      methodCall_useFunc]
  have hlen : ([argVal] : List Val).length =
      methodCall_useFunc.params.length := rfl
  have hty : result.hasTy methodCall_useFunc.ret = true := by
    simp [result, methodCall_useFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallTask : runTask p o 32 (.call 1 [argVal] st0) =
      .run (.ok result
        { stEntry with env := st0.env, defers := st0.defers }) := by
    exact runTask_call_returned p o 31 1 [argVal] st0 methodCall_useFunc
      result stEntry hfunc hlen
      (by simpa [stEntry, useEnv, p, methodCall_useFunc, Env.ofParams,
          argVal, bBinding] using hblock) hty
  have hcall : call p o 32 1 [argVal] st0 = .ok result st0 := by
    simp only [call]
    rw [hcallTask]
    simp [TaskRes.asRun, stEntry, st0, initialState]
  exact ⟨result, st0, by simpa [p, o, argVal, result, st0] using hcall, rfl⟩

/-! ## Error-union error-value return coercion -/

def errorReturnCoercion_retTy : Ty := .errorUnion [0, 1] Ty.u32

private def errorReturnCoercion_failTy : Ty := .errorUnion [0, 1] .unit

private def errorReturnCoercion_failFunc : Func :=
  { span := s100
    id := 0
    params := []
    ret := errorReturnCoercion_failTy
    body := .ret s100 (.errLit s100 errorReturnCoercion_failTy 1) }

private def errorReturnCoercion_wrapFunc : Func :=
  { span := s100
    id := 1
    params := []
    ret := errorReturnCoercion_retTy
    body := .ret s100
      (.call s100 0 errorReturnCoercion_failTy []) }

def errorReturnCoercion_program : Program :=
  { funcs := [errorReturnCoercion_failFunc, errorReturnCoercion_wrapFunc],
    externs := [], asserts := [], entry := 1,
    layout := [], globals := [], tables := [] }

private def errorReturnCoercion_ctx : EncCtx :=
  { tables := []
    types := [("Fail", errorReturnCoercion_failTy)]
    errorNames := [("Bad", 1)]
    baseFuncs := [errorReturnCoercion_failFunc]
    funcSigs := [("failOnly", 0, [], errorReturnCoercion_failTy)]
    spans := featureSpans }

private def errorReturnCoercion_source : String :=
  "fn wrap() Fail!u32 {\n" ++
  "    return failOnly();\n" ++
  "}\n"

private def errorReturnCoercion_badCtx : EncCtx :=
  { tables := []
    types := [("Fail", errorReturnCoercion_failTy)]
    errorNames := [("Bad", 1)]
    funcSigs := [("other", 0, [], .errorUnion [2] .unit)]
    spans := featureSpans }

private def errorReturnCoercion_badSource : String :=
  "fn wrap() Fail!u32 {\n" ++
  "    return other();\n" ++
  "}\n"

#guard (match encodeSourceExt? errorReturnCoercion_ctx errorReturnCoercion_source with
  | some p => p.funcs == [errorReturnCoercion_failFunc,
        errorReturnCoercion_wrapFunc] &&
      p.entry == 1 && p.layout.isEmpty && p.globals.isEmpty &&
      p.tables.isEmpty && p.externs.isEmpty && p.asserts.isEmpty
  | none => false)

#guard (encodeSourceExt? errorReturnCoercion_badCtx
    errorReturnCoercion_badSource = none)

theorem errorReturnCoercion_program_wf :
    errorReturnCoercion_program.wf = true := by decide

theorem errorReturnCoercion_program_denotation :
    ∃ st, call errorReturnCoercion_program ExternOracle.never 16 1 [] initialState =
      .ok (.err errorReturnCoercion_retTy 1) st ∧ st = initialState := by
  let p := errorReturnCoercion_program
  let o := ExternOracle.never
  let v : Val := .err errorReturnCoercion_failTy 1
  let st0 : State := initialState
  let failEnv : Env := []
  let stFailEntry : State := { st0 with env := failEnv, defers := [] }
  -- `failOnly` evaluates its `error.Bad` literal and returns the error value.
  have herrExpr : runTask p o 9
      (.expr stFailEntry
        (.errLit s100 errorReturnCoercion_failTy 1)) =
      .ev (.ok v stFailEntry) :=
    runTask_expr_errLit p o 8 stFailEntry s100 errorReturnCoercion_failTy 1
  have hfailRet : runTask p o 10
      (.stmt stFailEntry
        (.ret s100 (.errLit s100 errorReturnCoercion_failTy 1))) =
      .ex (.returned v stFailEntry) :=
    runTask_stmt_ret p o 9 stFailEntry s100 _ v stFailEntry herrExpr
  have hfailBlock : runTask p o 11
      (.stmt stFailEntry
        (Stmt.block errorReturnCoercion_failFunc.span
          errorReturnCoercion_failFunc.body)) =
      .ex (.returned v stFailEntry) := by
    have hb : runTask p o 10
        (.stmt { stFailEntry with defers := [] }
          errorReturnCoercion_failFunc.body) =
        .ex (.returned v stFailEntry) := by
      simpa [errorReturnCoercion_failFunc, v] using hfailRet
    have hblk := runTask_stmt_block_returned p o 9 stFailEntry
      errorReturnCoercion_failFunc.span errorReturnCoercion_failFunc.body
      v stFailEntry hb rfl
    simpa [stFailEntry] using hblk
  have hfuncFail : p.func? 0 = some errorReturnCoercion_failFunc := by
    simp [p, errorReturnCoercion_program, Program.func?,
      errorReturnCoercion_failFunc]
  have hlenFail : ([] : List Val).length =
      errorReturnCoercion_failFunc.params.length := rfl
  have htyFail : v.hasTy errorReturnCoercion_failFunc.ret = true := by
    simp [v, errorReturnCoercion_failFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hfailCallTask : runTask p o 12 (.call 0 [] st0) =
      .run (.ok v st0) := by
    have hraw := runTask_call_returned p o 11 0 [] st0
      errorReturnCoercion_failFunc v stFailEntry hfuncFail hlenFail
      (by simpa [stFailEntry, st0, errorReturnCoercion_failFunc,
          Env.ofParams] using hfailBlock) htyFail
    simpa [stFailEntry, st0, initialState, TaskRes.asRun] using hraw
  let wrapEnv : Env := []
  let stWrapEntry : State := { st0 with env := wrapEnv, defers := [] }
  have hfailRun : (runTask p o 12 (.call 0 [] stWrapEntry)).asRun =
      .ok v stWrapEntry := by
    have h' : runTask p o 12 (.call 0 [] stWrapEntry) =
        .run (.ok v stWrapEntry) := by
      simpa [stWrapEntry, st0, initialState] using hfailCallTask
    rw [h']
    rfl
  have hargsNil : runTask p o 12 (.args stWrapEntry []) =
      .evArgs (.ok [] stWrapEntry) :=
    runTask_args_nil p o 11 stWrapEntry
  have hcallExpr : runTask p o 13
      (.expr stWrapEntry
        (.call s100 0 errorReturnCoercion_failTy [])) =
      .ev (.ok v stWrapEntry) :=
    runTask_expr_call p o 12 stWrapEntry s100 0
      errorReturnCoercion_failTy [] [] stWrapEntry v stWrapEntry
      hargsNil hfailRun
  have hwrapRet : runTask p o 14
      (.stmt stWrapEntry
        (.ret s100 (.call s100 0 errorReturnCoercion_failTy []))) =
      .ex (.returned v stWrapEntry) :=
    runTask_stmt_ret p o 13 stWrapEntry s100 _ v stWrapEntry hcallExpr
  have hwrapBlock : runTask p o 15
      (.stmt stWrapEntry
        (Stmt.block errorReturnCoercion_wrapFunc.span
          errorReturnCoercion_wrapFunc.body)) =
      .ex (.returned v stWrapEntry) := by
    have hb : runTask p o 14
        (.stmt { stWrapEntry with defers := [] }
          errorReturnCoercion_wrapFunc.body) =
        .ex (.returned v stWrapEntry) := by
      simpa [errorReturnCoercion_wrapFunc, stWrapEntry] using hwrapRet
    have hblk := runTask_stmt_block_returned p o 13 stWrapEntry
      errorReturnCoercion_wrapFunc.span errorReturnCoercion_wrapFunc.body
      v stWrapEntry hb rfl
    simpa [stWrapEntry] using hblk
  have hfuncWrap : p.func? 1 = some errorReturnCoercion_wrapFunc := by
    simp [p, errorReturnCoercion_program, Program.func?,
      errorReturnCoercion_failFunc, errorReturnCoercion_wrapFunc]
  have hlenWrap : ([] : List Val).length =
      errorReturnCoercion_wrapFunc.params.length := rfl
  have hnotret : v.hasTy errorReturnCoercion_wrapFunc.ret = false := by
    change tyEqD errorReturnCoercion_failTy errorReturnCoercion_retTy = false
    decide
  have hnotok : v.hasTy Ty.u32 = false := by
    change tyEqD errorReturnCoercion_failTy Ty.u32 = false
    decide
  have hcontains : ([0, 1] : ErrorSet).contains 1 = true := by decide
  have hwrapCallTask : runTask p o 16 (.call 1 [] st0) =
      .run (.ok (.err errorReturnCoercion_retTy 1) st0) := by
    have hraw := runTask_call_returned_errorUnion_err p o 15 1 [] st0
      errorReturnCoercion_wrapFunc [0, 1] Ty.u32
      errorReturnCoercion_failTy 1 stWrapEntry hfuncWrap hlenWrap rfl
      hnotret hnotok hcontains
      (by
        simpa [stWrapEntry, st0, wrapEnv, v, errorReturnCoercion_wrapFunc,
          Env.ofParams] using hwrapBlock)
    simpa [stWrapEntry, st0, wrapEnv, v, initialState, TaskRes.asRun,
      errorReturnCoercion_wrapFunc] using hraw
  have hcall : call p o 16 1 [] initialState =
      .ok (.err errorReturnCoercion_retTy 1) initialState := by
    simp only [call]
    rw [hwrapCallTask]
    simp [TaskRes.asRun, st0, initialState]
  exact ⟨initialState, by simpa [p, o] using hcall, rfl⟩

#print axioms opt_program_wf
#print axioms opt_program_denotation_some
#print axioms opt_program_denotation_none
#print axioms errKeep_program_wf
#print axioms errBad_program_wf
#print axioms errKeep_program_denotation
#print axioms errBad_program_denotation
#print axioms alias_program_wf
#print axioms boxPtrField_store_read_alias
#print axioms alias_program_denotation
#print axioms structRead_program_wf
#print axioms structField_read_heap
#print axioms structRead_program_denotation
#print axioms witness_shortCircuit_and_false
#print axioms witness_shortCircuit_zeroExtent
#print axioms methodCall_use_program_wf
#print axioms methodCall_use_program_denotation
#print axioms errorReturnCoercion_program_wf
#print axioms errorReturnCoercion_program_denotation

end Zjson.Theory.ZigSubset.SourceClosure
