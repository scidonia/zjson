/-
Source-encoded shipped `decimalDigitCount` slice
(`python/src/zigolean_dumps.zig:1172-1179`), the scalar `@clz` builtin, and the
`pow10` table it reads.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model

private abbrev ddcSpan : Span := ⟨0, 100⟩

private def ddcSpans : EncSpans :=
  { fnSpan := ddcSpan, paramSpan := ddcSpan, exprSpan := ddcSpan,
    topExprSpan := ddcSpan, stmtSpan := ddcSpan, blockSpan := ddcSpan }

private def decimalDigitCountCtx : EncCtx :=
  { tables := [pow10Table], spans := ddcSpans }

private def u7Ty : Ty := .int false 7

private def ddcArgExpr : Expr := .local ddcSpan 0 Ty.u64

private def ddcOrExpr : Expr :=
  .binop ddcSpan Ty.u64 .bitOr ddcArgExpr (.intLit ddcSpan Ty.u64 1)

private def ddcClzRaw : Expr :=
  .builtin ddcSpan u7Ty .clz [ddcOrExpr]

private def ddcClzExpr : Expr :=
  .cast ddcSpan .ascribe Ty.u32 ddcClzRaw

private def ddcLog2Init : Expr :=
  .binop ddcSpan Ty.u32 .sub (.intLit ddcSpan Ty.u32 63) ddcClzExpr

private def ddcLocal1 : Expr := .local ddcSpan 1 Ty.u32

private def ddcMulExpr : Expr :=
  .binop ddcSpan Ty.u32 .mul ddcLocal1 (.intLit ddcSpan Ty.u32 1233)

private def ddcShrExpr : Expr :=
  .binop ddcSpan Ty.u32 .shr ddcMulExpr (.intLit ddcSpan Ty.u32 12)

private def ddcDInit : Expr :=
  .cast ddcSpan .intCast Ty.usize ddcShrExpr

private def ddcLocal2 : Expr := .local ddcSpan 2 Ty.u64

private def ddcPowIdx : Expr :=
  .binop ddcSpan Ty.u64 .add ddcLocal2 (.intLit ddcSpan Ty.u64 1)

private def ddcTableExpr : Expr :=
  .tableConst ddcSpan (.array 20 Ty.u64) "pow10"

private def ddcPowExpr : Expr :=
  .index ddcSpan Ty.u64 ddcTableExpr ddcPowIdx

private def ddcCond : Expr :=
  .binop ddcSpan .bool .ge ddcArgExpr ddcPowExpr

private def ddcBumpRhs : Expr :=
  .binop ddcSpan Ty.u64 .add ddcLocal2 (.intLit ddcSpan Ty.u64 1)

private def ddcBumpStmt : Stmt :=
  .seq ddcSpan (.assign ddcSpan 2 ddcBumpRhs) (.skip ddcSpan)

private def ddcIteStmt : Stmt :=
  .ite ddcSpan ddcCond ddcBumpStmt (.skip ddcSpan)

private def ddcRetExpr : Expr :=
  .binop ddcSpan Ty.u64 .add ddcLocal2 (.intLit ddcSpan Ty.u64 1)

private def ddcRetStmt : Stmt := .ret ddcSpan ddcRetExpr

private def ddcSeqStmt : Stmt :=
  .seq ddcSpan ddcIteStmt ddcRetStmt

def decimalDigitCountFunc : Func :=
  { span := ddcSpan
    id := 0
    params := [⟨ddcSpan, 0, Ty.u64⟩]
    ret := Ty.usize
    body :=
      .decl ddcSpan .const 1 Ty.u32 ddcLog2Init
        (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt) }

def decimalDigitCountProgram : Program :=
  { funcs := [decimalDigitCountFunc], externs := [], asserts := [],
    entry := 0, layout := [], globals := [], tables := [pow10Table] }

#guard (match encodeSource? decimalDigitCountCtx
    decimalDigitCountDumpsSourceText with
  | some p =>
      p.funcs == decimalDigitCountProgram.funcs &&
        p.entry == decimalDigitCountProgram.entry &&
        p.layout == decimalDigitCountProgram.layout &&
        p.globals == decimalDigitCountProgram.globals &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.tables == decimalDigitCountProgram.tables
  | none => false)

/-! ## Source model -/

def ddcLog2v (v : Nat) : Nat :=
  63 - clzNatAux (v ||| 1) 64

def ddcBase (v : Nat) : Nat :=
  (ddcLog2v v * 1233) / 4096

def ddcPow (v : Nat) : Nat :=
  pow10Values.getD (ddcBase v + 1) 0

def decimalDigitCountModel (v : Nat) : Nat :=
  if ddcPow v ≤ v then ddcBase v + 2 else ddcBase v + 1

/-! ## Arithmetic, bound, and cast facts -/

private theorem clzNatAux_le (n w : Nat) : clzNatAux n w ≤ w := by
  induction w with
  | zero => simp [clzNatAux]
  | succ w ih =>
      by_cases h : n < 2 ^ w
      · simp [clzNatAux, h]
        omega
      · simp [clzNatAux, h]

private theorem clzNatAux_lt_width_of_pos (n w : Nat) (hpos : 0 < n)
    (hlt : n < 2 ^ w) : clzNatAux n w < w := by
  cases w with
  | zero =>
      simp at hlt
      omega
  | succ w =>
      by_cases h : n < 2 ^ w
      · simp [clzNatAux, h]
        cases w with
        | zero =>
            simp at h
            omega
        | succ w' =>
            have ih := clzNatAux_lt_width_of_pos n (w' + 1) hpos h
            omega
      · simp [clzNatAux, h]

private theorem ddcLog2v_le63 (v : Nat) : ddcLog2v v ≤ 63 := by
  unfold ddcLog2v
  have h := clzNatAux_le (v ||| 1) 64
  omega

private theorem ddcBase_le18 (v : Nat) : ddcBase v ≤ 18 := by
  unfold ddcBase
  have hle := ddcLog2v_le63 v
  have hprod : ddcLog2v v * 1233 ≤ 63 * 1233 :=
    Nat.mul_le_mul_right 1233 hle
  have hlt : ddcLog2v v * 1233 < 19 * 4096 := by omega
  have hdiv : (ddcLog2v v * 1233) / 4096 < 19 :=
    Nat.div_lt_of_lt_mul hlt
  omega

/-- The decimal digit count of a `u64` is at most 20. -/
theorem decimalDigitCountModel_le20 (v : Nat) : decimalDigitCountModel v ≤ 20 := by
  unfold decimalDigitCountModel
  have h := ddcBase_le18 v
  split <;> omega

private theorem ddcBase_lt_two32 (v : Nat) : ddcBase v < 2 ^ 32 := by
  unfold ddcBase
  have hle := ddcLog2v_le63 v
  have hprod : ddcLog2v v * 1233 ≤ 63 * 1233 :=
    Nat.mul_le_mul_right 1233 hle
  have hdiv : (ddcLog2v v * 1233) / 4096 ≤ ddcLog2v v * 1233 :=
    Nat.div_le_self _ _
  omega

private theorem ddcPowIdx_lt20 (v : Nat) : ddcBase v + 1 < 20 := by
  have h := ddcBase_le18 v
  omega

private theorem evalBin_bitOr_u64 (a b : Nat) :
    evalBin .bitOr (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a ||| b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_sub_u32 (a b : Nat) (hb : b ≤ a)
    (hsub : a - b < 2 ^ 32) :
    evalBin .sub (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a - b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hb, hsub]

private theorem evalBin_mul_u32 (a b : Nat) (h : a * b < 2 ^ 32) :
    evalBin .mul (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a * b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalBin_shr_u32 (a b : Nat) (hb : b < 32) :
    evalBin .shr (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a / 2 ^ b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hb]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalBin_ge_u64 (a b : Nat) :
    evalBin .ge (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalCast_ascribe_u7_u32 (n : Nat) (hn : n < 2 ^ 32) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 7 n)) =
      .ok (.scalar (.int false 32 n)) := by
  simp [evalCast, hn]

private theorem evalCast_intCast_u32_usize (n : Nat) (hn : n < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 32 n)) =
      .ok (.scalar (.int false 64 n)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hn]

private theorem pow10Values_length : pow10Values.length = 20 := by decide

private theorem pow10Values_lt : ∀ x ∈ pow10Values, x < 2 ^ 64 := by decide

private theorem pow10ToValList (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ 64) :
    TableVal.toValList? Ty.u64 (xs.map fun n => .scalar n) =
      some (xs.map fun n => .scalar (.int false 64 n)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x < 2 ^ 64 := h x (by simp)
      have hxs : ∀ y ∈ xs, y < 2 ^ 64 := fun y hy => h y (by simp [hy])
      have hhead : TableVal.toVal? Ty.u64 (.scalar x) =
          some (.scalar (.int false 64 x)) := by
        simp [TableVal.toVal?, SVal.ofIntAt?, hx]
      simp [List.map_cons, TableVal.toValList?, hhead, ih hxs]

private theorem pow10Value_toVal :
    pow10Value.toVal? (.array 20 Ty.u64) =
      some (.array Ty.u64
        (pow10Values.map fun n => Val.scalar (.int false 64 n))) := by
  unfold pow10Value
  simp [TableVal.toVal?, pow10Values_length,
    pow10ToValList pow10Values pow10Values_lt]

private theorem evalIndex_array_u64 (h : Heap) (elems : List Val) (i : Nat) :
    evalIndex h (.array Ty.u64 elems) (.scalar (.int false 64 i)) =
      match elems[i]? with
      | some v => .ok v
      | none => .error (.mem .outOfBounds) := by
  simp only [evalIndex, Val.asNat?]
  cases elems[i]? <;> rfl

private theorem evalIndex_pow10 (h : Heap) (i : Nat) (hi : i < 20) :
    evalIndex h
        (.array Ty.u64
          (pow10Values.map fun n => Val.scalar (.int false 64 n)))
        (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 (pow10Values.getD i 0))) := by
  rw [evalIndex_array_u64]
  have hlen : i < pow10Values.length := by
    rw [pow10Values_length]; exact hi
  rw [List.getElem?_map, List.getElem?_eq_getElem hlen]
  simp only [Option.map_some]
  have hget : pow10Values[i] = pow10Values.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    rfl
  rw [hget]

/-! ## Machine unfolding helpers -/

private theorem runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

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

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_assign (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_expr_tableConst (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : String)
    (d : TableDecl) (v : Val)
    (hfind : p.tables.find? (fun d => d.name == name) = some d)
    (hty : (d.ty == ty) = true)
    (hval : d.value.toVal? ty = some v) :
    runTask p o (fuel + 1) (.expr st (.tableConst s ty name)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [hfind, hty, hval]

private theorem runTask_expr_index_same (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (e i : Expr)
    (vbase vindex v : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok vbase st))
    (hi : runTask p o fuel (.expr st i) = .ev (.ok vindex st))
    (hindex : evalIndex st.heap vbase vindex = .ok v) :
    runTask p o (fuel + 1) (.expr st (.index s ty e i)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hi, hindex]

private theorem runTask_expr_clz_u64 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a : Expr) (n : Nat)
    (st1 : State)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.int false 64 n)) st1))
    (hn0 : n ≠ 0) (hnlt : n < 2 ^ 64) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s u7Ty .clz [a])) =
      .ev (.ok (.scalar (.int false 7 (clzNatAux n 64))) st1) := by
  have hle := clzNatAux_le n 64
  have hlt7 : clzNatAux n 64 < 2 ^ 7 := by omega
  have hof : Val.ofIntAt? (Ty.int false 7) (clzNatAux n 64) =
      some (.scalar (.int false 7 (clzNatAux n 64))) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt7]
  have hcond : (((7 : Nat) == Nat.log2 64 + 1) &&
      decide (0 < 64 ∧ 64 ≤ 64)) = true := by decide
  rw [runTask.eq_def]
  simp [u7Ty, Val.ty?, Val.asNat?, evalThen, TaskRes.asEval,
    ha, hn0, hnlt, hof]

private theorem clz_pos_or (v : Nat) : (v ||| 1) ≠ 0 := by
  intro h
  have hb : (v ||| 1).testBit 0 = true := by
    rw [Nat.testBit_or]
    simp
  rw [h] at hb
  have hb0 : (0 : Nat).testBit 0 = false := by decide
  rw [hb0] at hb
  simp at hb

private theorem clz_or_lt (v : Nat) (hv : v < 2 ^ 64) :
    (v ||| 1) < 2 ^ 64 := by
  exact Nat.or_lt_two_pow hv (by decide)

private theorem log2v_le63 (v : Nat) : ddcLog2v v ≤ 63 := ddcLog2v_le63 v

/-! ## Program denotation -/

theorem decimalDigitCount_program_wf : decimalDigitCountProgram.wf = true := by
  decide

/-- The body of `decimalDigitCount` evaluates, under any program whose `pow10`
table is the shipped table, to the model value and returns from the block with
the entry state's heap and next-allocation unchanged. -/
theorem decimalDigitCount_body_eval (p : Program) (v : Nat) (hv : v < 2 ^ 64)
    (hpow : p.tables.find? (fun d => d.name == "pow10") = some pow10Table) :
    ∃ st', runTask p ExternOracle.never 58
        (.stmt { initialState with
            env := Env.ofParams decimalDigitCountFunc.params
              [Val.scalar (.int false 64 v)],
            defers := [] }
          (Stmt.block decimalDigitCountFunc.span decimalDigitCountFunc.body)) =
        .ex (.returned
          (.scalar (.int false 64 (decimalDigitCountModel v))) st') ∧
      st'.heap = initialState.heap ∧ st'.nextAlloc = initialState.nextAlloc ∧
      st'.defers = [] := by
  let o := ExternOracle.never
  let f := decimalDigitCountFunc
  let arg : Val := .scalar (.int false 64 v)
  let c : Nat := clzNatAux (v ||| 1) 64
  let log2v : Nat := 63 - c
  let d0 : Nat := (log2v * 1233) / 4096
  let pow : Nat := pow10Values.getD (d0 + 1) 0
  have hlog2v_def : ddcLog2v v = log2v := rfl
  have hd0_def : ddcBase v = d0 := by
    unfold ddcBase; rw [hlog2v_def]
  have hpow_def : ddcPow v = pow := by
    unfold ddcPow; rw [hd0_def]
  have hmodel : decimalDigitCountModel v =
      if pow ≤ v then d0 + 2 else d0 + 1 := by
    unfold decimalDigitCountModel
    rw [hpow_def, hd0_def]
  let st0 : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let st1 : State :=
    { st0 with env := ⟨1, .scalar (.int false 32 log2v), .const⟩ :: st0.env }
  let d0Val : Val := .scalar (.int false 64 d0)
  let st2 : State :=
    { st1 with env := ⟨2, d0Val, .var⟩ :: st1.env }
  let stBumped : State :=
    { st2 with env := ⟨2, .scalar (.int false 64 (d0 + 1)), .var⟩ :: st1.env }
  have hlook0 : Env.lookup st0.env 0 = some ⟨0, arg, .const⟩ := by
    simp [st0, f, decimalDigitCountFunc, Env.ofParams, Env.lookup, arg]
  have hlook0_st1 :
      Env.lookup st1.env 0 = some ⟨0, arg, .const⟩ := by
    simp [st1, st0, f, decimalDigitCountFunc, Env.ofParams, Env.lookup, arg]
  have hlook0_st2 :
      Env.lookup st2.env 0 = some ⟨0, arg, .const⟩ := by
    simp [st2, st1, st0, f, decimalDigitCountFunc, Env.ofParams,
      Env.lookup, arg, d0Val]
  have hlook1_st1 :
      Env.lookup st1.env 1 =
        some ⟨1, .scalar (.int false 32 log2v), .const⟩ := by
    simp [st1, st0, f, decimalDigitCountFunc, Env.ofParams, Env.lookup, arg]
  have hlook2_st2 :
      Env.lookup st2.env 2 = some ⟨2, d0Val, .var⟩ := by
    simp [st2, st1, st0, f, decimalDigitCountFunc, Env.ofParams,
      Env.lookup, arg, d0Val]
  have hlook2_stBumped :
      Env.lookup stBumped.env 2 =
        some ⟨2, .scalar (.int false 64 (d0 + 1)), .var⟩ := by
    simp [stBumped, st2, st1, st0, f, decimalDigitCountFunc, Env.ofParams,
      Env.lookup, arg, d0Val]

  -- `v | 1`
  have hLocal0_52 : runTask p o 52 (.expr st0 ddcArgExpr) =
      .ev (.ok arg st0) :=
    runTask_expr_local p o 51 st0 ddcSpan 0 Ty.u64
      ⟨0, arg, .const⟩ hlook0
  have hLit1_52 : runTask p o 52
      (.expr st0 (.intLit ddcSpan Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st0) := by
    apply runTask_expr_intLit p o 51 st0 ddcSpan Ty.u64 1
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hOrRun : runTask p o 53 (.expr st0 ddcOrExpr) =
      .ev (.ok (.scalar (.int false 64 (v ||| 1))) st0) := by
    have h := runTask_expr_binop p o 52 st0 ddcSpan Ty.u64 .bitOr
      ddcArgExpr (.intLit ddcSpan Ty.u64 1)
      arg (.scalar (.int false 64 1))
      (.scalar (.int false 64 (v ||| 1)))
      hLocal0_52 hLit1_52 (evalBin_bitOr_u64 v 1)
    simpa [ddcOrExpr, ddcArgExpr, arg] using h

  have hPosOr : (v ||| 1) ≠ 0 := clz_pos_or v
  have hLtOr : (v ||| 1) < 2 ^ 64 := clz_or_lt v hv
  have hClzLt : c < 64 :=
    clzNatAux_lt_width_of_pos (v ||| 1) 64 (by omega) hLtOr
  have hcLe63 : c ≤ 63 := by omega
  have hcLt32 : c < 2 ^ 32 := by omega

  -- `@clz(v | 1)` and its ascribe to `u32`
  have hClzRun : runTask p o 54 (.expr st0 ddcClzRaw) =
      .ev (.ok (.scalar (.int false 7 c)) st0) := by
    have h := runTask_expr_clz_u64 p o 53 st0 ddcSpan ddcOrExpr
      (v ||| 1) st0 hOrRun hPosOr hLtOr
    simpa [ddcClzRaw, c] using h
  have hClzCastRun : runTask p o 55 (.expr st0 ddcClzExpr) =
      .ev (.ok (.scalar (.int false 32 c)) st0) := by
    have h := runTask_expr_cast p o 54 st0 ddcSpan .ascribe Ty.u32
      ddcClzRaw (.scalar (.int false 7 c)) st0
      (.scalar (.int false 32 c)) hClzRun
      (evalCast_ascribe_u7_u32 c hcLt32)
    simpa [ddcClzExpr] using h

  -- `const log2v: u32 = 63 - @clz(v | 1)`
  have hLit63_55 : runTask p o 55
      (.expr st0 (.intLit ddcSpan Ty.u32 63)) =
      .ev (.ok (.scalar (.int false 32 63)) st0) := by
    apply runTask_expr_intLit p o 54 st0 ddcSpan Ty.u32 63
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hLog2InitRun : runTask p o 56 (.expr st0 ddcLog2Init) =
      .ev (.ok (.scalar (.int false 32 log2v)) st0) := by
    have h := runTask_expr_binop p o 55 st0 ddcSpan Ty.u32 .sub
      (.intLit ddcSpan Ty.u32 63) ddcClzExpr
      (.scalar (.int false 32 63)) (.scalar (.int false 32 c))
      (.scalar (.int false 32 log2v))
      hLit63_55 hClzCastRun (evalBin_sub_u32 63 c hcLe63 (by omega))
    simpa [ddcLog2Init, log2v] using h

  -- `var d: usize = @intCast((log2v * 1233) >> 12)`
  have hLocal1_52 : runTask p o 52 (.expr st1 ddcLocal1) =
      .ev (.ok (.scalar (.int false 32 log2v)) st1) :=
    runTask_expr_local p o 51 st1 ddcSpan 1 Ty.u32
      ⟨1, .scalar (.int false 32 log2v), .const⟩ hlook1_st1
  have hLit1233_52 : runTask p o 52
      (.expr st1 (.intLit ddcSpan Ty.u32 1233)) =
      .ev (.ok (.scalar (.int false 32 1233)) st1) := by
    apply runTask_expr_intLit p o 51 st1 ddcSpan Ty.u32 1233
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hProdLt : log2v * 1233 < 2 ^ 32 := by
    have hle : log2v ≤ 63 := by unfold log2v; omega
    have hprod := Nat.mul_le_mul_right 1233 hle
    omega
  have hMulRun : runTask p o 53 (.expr st1 ddcMulExpr) =
      .ev (.ok (.scalar (.int false 32 (log2v * 1233))) st1) := by
    have h := runTask_expr_binop p o 52 st1 ddcSpan Ty.u32 .mul
      ddcLocal1 (.intLit ddcSpan Ty.u32 1233)
      (.scalar (.int false 32 log2v)) (.scalar (.int false 32 1233))
      (.scalar (.int false 32 (log2v * 1233)))
      hLocal1_52 hLit1233_52 (evalBin_mul_u32 log2v 1233 hProdLt)
    simpa [ddcMulExpr, ddcLocal1] using h
  have hLit12_53 : runTask p o 53
      (.expr st1 (.intLit ddcSpan Ty.u32 12)) =
      .ev (.ok (.scalar (.int false 32 12)) st1) := by
    apply runTask_expr_intLit p o 52 st1 ddcSpan Ty.u32 12
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hPow12 : (2 : Nat) ^ 12 = 4096 := by decide
  have hShrRun : runTask p o 54 (.expr st1 ddcShrExpr) =
      .ev (.ok (.scalar (.int false 32 d0)) st1) := by
    have h := runTask_expr_binop p o 53 st1 ddcSpan Ty.u32 .shr
      ddcMulExpr (.intLit ddcSpan Ty.u32 12)
      (.scalar (.int false 32 (log2v * 1233)))
      (.scalar (.int false 32 12))
      (.scalar (.int false 32 ((log2v * 1233) / 2 ^ 12)))
      hMulRun hLit12_53 (evalBin_shr_u32 (log2v * 1233) 12 (by decide))
    simpa [ddcShrExpr, d0, hPow12] using h
  have hDInitRun : runTask p o 55 (.expr st1 ddcDInit) =
      .ev (.ok d0Val st1) := by
    have hfits : d0 < 2 ^ 64 := by
      have := ddcBase_lt_two32 v
      rw [hd0_def] at this
      omega
    have h := runTask_expr_cast p o 54 st1 ddcSpan .intCast Ty.usize
      ddcShrExpr (.scalar (.int false 32 d0)) st1 d0Val hShrRun
      (evalCast_intCast_u32_usize d0 hfits)
    simpa [ddcDInit, d0Val] using h

  -- Condition and gate state
  have hLocal0_52_st2 : runTask p o 52 (.expr st2 ddcArgExpr) =
      .ev (.ok arg st2) :=
    runTask_expr_local p o 51 st2 ddcSpan 0 Ty.u64
      ⟨0, arg, .const⟩ hlook0_st2
  have hTableConst_51 : runTask p o 51 (.expr st2 ddcTableExpr) =
      .ev (.ok (.array Ty.u64
        (pow10Values.map fun n => Val.scalar (.int false 64 n))) st2) := by
    have hty : (pow10Table.ty == .array 20 Ty.u64) = true := by
      simp [pow10Table, ty_beq_self]
    have hval : pow10Table.value.toVal? (.array 20 Ty.u64) =
        some (.array Ty.u64
          (pow10Values.map fun n => Val.scalar (.int false 64 n))) := by
      simpa [pow10Table] using pow10Value_toVal
    have h := runTask_expr_tableConst p o 50 st2 ddcSpan
      (.array 20 Ty.u64) "pow10" pow10Table _ hpow hty hval
    simpa [ddcTableExpr] using h
  have hLocal2_50 : runTask p o 50 (.expr st2 ddcLocal2) =
      .ev (.ok d0Val st2) :=
    runTask_expr_local p o 49 st2 ddcSpan 2 Ty.u64
      ⟨2, d0Val, .var⟩ hlook2_st2
  have hLit1_50 : runTask p o 50
      (.expr st2 (.intLit ddcSpan Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st2) := by
    apply runTask_expr_intLit p o 49 st2 ddcSpan Ty.u64 1
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hd0PlusLt : d0 + 1 < 2 ^ 64 := by
    have h := ddcPowIdx_lt20 v
    rw [hd0_def] at h
    omega
  have hPowIdxRun : runTask p o 51 (.expr st2 ddcPowIdx) =
      .ev (.ok (.scalar (.int false 64 (d0 + 1))) st2) := by
    have h := runTask_expr_binop p o 50 st2 ddcSpan Ty.u64 .add
      ddcLocal2 (.intLit ddcSpan Ty.u64 1)
      d0Val (.scalar (.int false 64 1))
      (.scalar (.int false 64 (d0 + 1)))
      hLocal2_50 hLit1_50 (evalBin_add_u64 d0 1 hd0PlusLt)
    simpa [ddcPowIdx, ddcLocal2, d0Val] using h
  have hd0IdxBound : d0 + 1 < 20 := by
    have h := ddcPowIdx_lt20 v
    rw [hd0_def] at h
    exact h
  have hPowIndexEval : evalIndex st2.heap
      (.array Ty.u64
        (pow10Values.map fun n => Val.scalar (.int false 64 n)))
      (.scalar (.int false 64 (d0 + 1))) =
      .ok (.scalar (.int false 64 pow)) :=
    evalIndex_pow10 st2.heap (d0 + 1) hd0IdxBound
  have hPowExprRun : runTask p o 52 (.expr st2 ddcPowExpr) =
      .ev (.ok (.scalar (.int false 64 pow)) st2) := by
    have h := runTask_expr_index_same p o 51 st2 ddcSpan Ty.u64
      ddcTableExpr ddcPowIdx
      (.array Ty.u64
        (pow10Values.map fun n => Val.scalar (.int false 64 n)))
      (.scalar (.int false 64 (d0 + 1)))
      (.scalar (.int false 64 pow))
      hTableConst_51 hPowIdxRun hPowIndexEval
    simpa [ddcPowExpr, pow] using h
  have hCondRun : runTask p o 53 (.expr st2 ddcCond) =
      .ev (.ok (.scalar (.bool (decide (pow ≤ v)))) st2) := by
    have h := runTask_expr_binop p o 52 st2 ddcSpan .bool .ge
      ddcArgExpr ddcPowExpr arg (.scalar (.int false 64 pow))
      (.scalar (.bool (decide (pow ≤ v))))
      hLocal0_52_st2 hPowExprRun (evalBin_ge_u64 v pow)
    simpa [ddcCond, ddcArgExpr, arg] using h

  -- Branch statement fuel 53 and return statement fuel 54
  have hSkipRun : runTask p o 53 (.stmt st2 (.skip ddcSpan)) =
      .ex (.normal st2) :=
    runTask_stmt_skip p o 52 st2 ddcSpan

  -- Finish under the two condition outcomes.
  by_cases hpow : pow ≤ v
  · have hAssignRun : runTask p o 53 (.stmt st2 ddcBumpStmt) =
      .ex (.normal stBumped) := by
      have hAddLt : d0 + 1 < 2 ^ 64 := hd0PlusLt
      have hBumpRhsRun : runTask p o 51 (.expr st2 ddcBumpRhs) =
          .ev (.ok (.scalar (.int false 64 (d0 + 1))) st2) := by
        have h := runTask_expr_binop p o 50 st2 ddcSpan Ty.u64 .add
          ddcLocal2 (.intLit ddcSpan Ty.u64 1)
          d0Val (.scalar (.int false 64 1))
          (.scalar (.int false 64 (d0 + 1)))
          hLocal2_50 hLit1_50 (evalBin_add_u64 d0 1 hAddLt)
        simpa [ddcBumpRhs, ddcLocal2, d0Val] using h
      have hAssign : Env.assign? st2.env 2
          (.scalar (.int false 64 (d0 + 1))) = .ok stBumped.env := by
        simp [st2, stBumped, st1, d0Val, Env.assign?]
      have hAssignOnly : runTask p o 52
          (.stmt st2 (.assign ddcSpan 2 ddcBumpRhs)) =
          .ex (.normal stBumped) := by
        have h := runTask_stmt_assign p o 51 st2 ddcSpan 2 ddcBumpRhs
          (.scalar (.int false 64 (d0 + 1))) st2 stBumped.env
          hBumpRhsRun hAssign
        simpa [stBumped] using h
      have hSkipOnly : runTask p o 52
          (.stmt stBumped (.skip ddcSpan)) = .ex (.normal stBumped) :=
        runTask_stmt_skip p o 51 stBumped ddcSpan
      have h := runTask_stmt_seq p o 52 st2 ddcSpan
        (.assign ddcSpan 2 ddcBumpRhs) (.skip ddcSpan) stBumped
        (.ex (.normal stBumped)) hAssignOnly hSkipOnly
      simpa [ddcBumpStmt] using h
    have hCondTrue : runTask p o 53 (.expr st2 ddcCond) =
        .ev (.ok (.scalar (.bool true)) st2) := by
      simpa [hpow] using hCondRun
    have hIteRun : runTask p o 54 (.stmt st2 ddcIteStmt) =
        .ex (.normal stBumped) := by
      have h := runTask_stmt_ite_true p o 53 st2 ddcSpan ddcCond
        ddcBumpStmt (.skip ddcSpan) (.ex (.normal stBumped))
        hCondTrue hAssignRun
      simpa [ddcIteStmt] using h
    -- `return d + 1` on the bumped state
    have hLocal2_52b : runTask p o 52 (.expr stBumped ddcLocal2) =
        .ev (.ok (.scalar (.int false 64 (d0 + 1))) stBumped) :=
      runTask_expr_local p o 51 stBumped ddcSpan 2 Ty.u64
        ⟨2, .scalar (.int false 64 (d0 + 1)), .var⟩ hlook2_stBumped
    have hLit1_52b : runTask p o 52
        (.expr stBumped (.intLit ddcSpan Ty.u64 1)) =
        .ev (.ok (.scalar (.int false 64 1)) stBumped) := by
      apply runTask_expr_intLit p o 51 stBumped ddcSpan Ty.u64 1
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    have hAddLt2 : (d0 + 1) + 1 < 2 ^ 64 := by
      have h := ddcBase_le18 v
      rw [hd0_def] at h
      omega
    have hRetExprRun : runTask p o 53 (.expr stBumped ddcRetExpr) =
        .ev (.ok (.scalar (.int false 64 (d0 + 2))) stBumped) := by
      have h := runTask_expr_binop p o 52 stBumped ddcSpan Ty.u64 .add
        ddcLocal2 (.intLit ddcSpan Ty.u64 1)
        (.scalar (.int false 64 (d0 + 1)))
        (.scalar (.int false 64 1))
        (.scalar (.int false 64 ((d0 + 1) + 1)))
        hLocal2_52b hLit1_52b (evalBin_add_u64 (d0 + 1) 1 hAddLt2)
      simpa [ddcRetExpr, ddcLocal2, d0] using h
    have hRetStmtRun : runTask p o 54 (.stmt stBumped ddcRetStmt) =
        .ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped) := by
      have h := runTask_stmt_ret p o 53 stBumped ddcSpan ddcRetExpr
        (.scalar (.int false 64 (d0 + 2))) stBumped hRetExprRun
      simpa [ddcRetStmt] using h
    have hSeqRun : runTask p o 55 (.stmt st2 ddcSeqStmt) =
        .ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped) := by
      have h := runTask_stmt_seq p o 54 st2 ddcSpan
        ddcIteStmt ddcRetStmt stBumped
        (.ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped))
        hIteRun hRetStmtRun
      simpa [ddcSeqStmt] using h
    -- declarations, block, call
    have hDecl2 : runTask p o 56
        (.stmt st1
          (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt)) =
        .ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped) := by
      have h := runTask_stmt_decl p o 55 st1 ddcSpan .var 2 Ty.usize
        ddcDInit ddcSeqStmt d0Val st1
        (.ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped))
        hDInitRun
        (by
          have hst : { st1 with env := ⟨2, d0Val, .var⟩ :: st1.env } = st2 := rfl
          rw [hst]
          exact hSeqRun)
      simpa using h
    have hDecl1 : runTask p o 57
        (.stmt st0
          (.decl ddcSpan .const 1 Ty.u32 ddcLog2Init
            (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt))) =
        .ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped) := by
      have h := runTask_stmt_decl p o 56 st0 ddcSpan .const 1 Ty.u32
        ddcLog2Init
        (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt)
        (.scalar (.int false 32 log2v)) st0
        (.ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped))
        hLog2InitRun
        (by
          have hst : { st0 with
              env := ⟨1, .scalar (.int false 32 log2v), .const⟩ ::
                st0.env } = st1 := rfl
          rw [hst]
          exact hDecl2)
      simpa using h
    have hBody : runTask p o 57 (.stmt st0 f.body) =
        .ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped) := by
      simpa [f, decimalDigitCountFunc] using hDecl1
    have hBlock : runTask p o 58 (.stmt st0 (Stmt.block f.span f.body)) =
        .ex (.returned (.scalar (.int false 64 (d0 + 2)))
          { stBumped with defers := st0.defers }) := by
      have hb : runTask p o 57 (.stmt { st0 with defers := [] } f.body) =
          .ex (.returned (.scalar (.int false 64 (d0 + 2))) stBumped) := by
        have hst : { st0 with defers := [] } = st0 := rfl
        rw [hst]; exact hBody
      exact runTask_stmt_block_returned p o 56 st0 f.span f.body
        (.scalar (.int false 64 (d0 + 2))) stBumped hb rfl
    have hmodel' : decimalDigitCountModel v = d0 + 2 := by
      rw [hmodel]; simp [hpow]
    refine ⟨{ stBumped with defers := st0.defers }, ?_, ?_, ?_, ?_⟩
    · simpa [hmodel', f, decimalDigitCountFunc, st0, arg] using hBlock
    · simp [stBumped, st2, st1, st0, initialState]
    · simp [stBumped, st2, st1, st0, initialState]
    · simp [stBumped, st2, st1, st0, initialState]
  · have hCondFalse : runTask p o 53 (.expr st2 ddcCond) =
        .ev (.ok (.scalar (.bool false)) st2) := by
      have hnot : decide (pow ≤ v) = false := decide_eq_false hpow
      simpa [hnot] using hCondRun
    have hIteRun : runTask p o 54 (.stmt st2 ddcIteStmt) =
        .ex (.normal st2) := by
      have h := runTask_stmt_ite_false p o 53 st2 ddcSpan ddcCond
        ddcBumpStmt (.skip ddcSpan) (.ex (.normal st2))
        hCondFalse hSkipRun
      simpa [ddcIteStmt] using h
    have hLocal2_52 : runTask p o 52 (.expr st2 ddcLocal2) =
        .ev (.ok d0Val st2) :=
      runTask_expr_local p o 51 st2 ddcSpan 2 Ty.u64
        ⟨2, d0Val, .var⟩ hlook2_st2
    have hLit1_52 : runTask p o 52
        (.expr st2 (.intLit ddcSpan Ty.u64 1)) =
        .ev (.ok (.scalar (.int false 64 1)) st2) := by
      apply runTask_expr_intLit p o 51 st2 ddcSpan Ty.u64 1
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    have hRetExprRun : runTask p o 53 (.expr st2 ddcRetExpr) =
        .ev (.ok (.scalar (.int false 64 (d0 + 1))) st2) := by
      have h := runTask_expr_binop p o 52 st2 ddcSpan Ty.u64 .add
        ddcLocal2 (.intLit ddcSpan Ty.u64 1)
        d0Val (.scalar (.int false 64 1))
        (.scalar (.int false 64 (d0 + 1)))
        hLocal2_52 hLit1_52 (evalBin_add_u64 d0 1 hd0PlusLt)
      simpa [ddcRetExpr, ddcLocal2, d0Val] using h
    have hRetStmtRun : runTask p o 54 (.stmt st2 ddcRetStmt) =
        .ex (.returned (.scalar (.int false 64 (d0 + 1))) st2) := by
      have h := runTask_stmt_ret p o 53 st2 ddcSpan ddcRetExpr
        (.scalar (.int false 64 (d0 + 1))) st2 hRetExprRun
      simpa [ddcRetStmt] using h
    have hSeqRun : runTask p o 55 (.stmt st2 ddcSeqStmt) =
        .ex (.returned (.scalar (.int false 64 (d0 + 1))) st2) := by
      have h := runTask_stmt_seq p o 54 st2 ddcSpan
        ddcIteStmt ddcRetStmt st2
        (.ex (.returned (.scalar (.int false 64 (d0 + 1))) st2))
        hIteRun hRetStmtRun
      simpa [ddcSeqStmt] using h
    have hDecl2 : runTask p o 56
        (.stmt st1
          (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt)) =
        .ex (.returned (.scalar (.int false 64 (d0 + 1))) st2) := by
      have h := runTask_stmt_decl p o 55 st1 ddcSpan .var 2 Ty.usize
        ddcDInit ddcSeqStmt d0Val st1
        (.ex (.returned (.scalar (.int false 64 (d0 + 1))) st2))
        hDInitRun
        (by
          have hst : { st1 with env := ⟨2, d0Val, .var⟩ :: st1.env } = st2 := rfl
          rw [hst]
          exact hSeqRun)
      simpa using h
    have hDecl1 : runTask p o 57
        (.stmt st0
          (.decl ddcSpan .const 1 Ty.u32 ddcLog2Init
            (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt))) =
        .ex (.returned (.scalar (.int false 64 (d0 + 1))) st2) := by
      have h := runTask_stmt_decl p o 56 st0 ddcSpan .const 1 Ty.u32
        ddcLog2Init
        (.decl ddcSpan .var 2 Ty.usize ddcDInit ddcSeqStmt)
        (.scalar (.int false 32 log2v)) st0
        (.ex (.returned (.scalar (.int false 64 (d0 + 1))) st2))
        hLog2InitRun
        (by
          have hst : { st0 with
              env := ⟨1, .scalar (.int false 32 log2v), .const⟩ ::
                st0.env } = st1 := rfl
          rw [hst]
          exact hDecl2)
      simpa using h
    have hBody : runTask p o 57 (.stmt st0 f.body) =
        .ex (.returned (.scalar (.int false 64 (d0 + 1))) st2) := by
      simpa [f, decimalDigitCountFunc] using hDecl1
    have hBlock : runTask p o 58 (.stmt st0 (Stmt.block f.span f.body)) =
        .ex (.returned (.scalar (.int false 64 (d0 + 1)))
          { st2 with defers := st0.defers }) := by
      have hb : runTask p o 57 (.stmt { st0 with defers := [] } f.body) =
          .ex (.returned (.scalar (.int false 64 (d0 + 1))) st2) := by
        have hst : { st0 with defers := [] } = st0 := rfl
        rw [hst]; exact hBody
      exact runTask_stmt_block_returned p o 56 st0 f.span f.body
        (.scalar (.int false 64 (d0 + 1))) st2 hb rfl
    have hmodel' : decimalDigitCountModel v = d0 + 1 := by
      rw [hmodel]; simp [hpow]
    refine ⟨{ st2 with defers := st0.defers }, ?_, ?_, ?_, ?_⟩
    · simpa [hmodel', f, decimalDigitCountFunc, st0, arg] using hBlock
    · simp [st2, st1, st0, initialState]
    · simp [st2, st1, st0, initialState]
    · simp [st2, st1, st0, initialState]

theorem decimalDigitCount_program_denotation (v : Nat) (hv : v < 2 ^ 64) :
    runRaw decimalDigitCountProgram ExternOracle.never 59
      [Val.scalar (.int false 64 v)] =
    (.ok (.scalar (.int false 64 (decimalDigitCountModel v))) initialState :
      Zjson.Theory.ZigSubset.RunRes) := by
  let p := decimalDigitCountProgram
  let o := ExternOracle.never
  let f := decimalDigitCountFunc
  let arg : Val := .scalar (.int false 64 v)
  let result : Val := .scalar (.int false 64 (decimalDigitCountModel v))
  have hpow : p.tables.find? (fun d => d.name == "pow10") = some pow10Table := by
    simp [p, decimalDigitCountProgram, pow10Table]
  obtain ⟨st', hbody, hheap, hnext, hdef⟩ :=
    decimalDigitCount_body_eval p v hv hpow
  have hfunc : p.func? 0 = some f := by
    simp [p, decimalDigitCountProgram, f, decimalDigitCountFunc, Program.func?]
  have hty : result.hasTy f.ret = true := by
    simp [result, f, decimalDigitCountFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned p o 58 0 [arg] initialState f result st'
    hfunc rfl (by simpa [f, decimalDigitCountFunc, arg, result] using hbody) hty
  have hstate : { st' with env := initialState.env, defers := initialState.defers } =
      initialState := by
    cases st' with
    | mk env heap defers nextAlloc =>
        simp only at hheap hnext hdef
        simp [hheap, hnext, hdef]
  have hcall' : runTask p o 59 (.call 0 [arg] initialState) =
      .run (.ok result initialState) := by
    simpa [hstate] using hcall
  have hres : call p o 59 p.entry [arg] initialState =
      .ok result initialState := by
    change (runTask p o 59 (.call p.entry [arg] initialState)).asRun =
      .ok result initialState
    rw [show p.entry = 0 from rfl, hcall']
    rfl
  simpa [runRaw, p, o, result] using hres

/-! ## Concrete witnesses -/

theorem witness_decimalDigitCount_zero :
    decimalDigitCountModel 0 = 1 := by decide

theorem witness_decimalDigitCount_nine :
    decimalDigitCountModel 9 = 1 := by decide

theorem witness_decimalDigitCount_ten :
    decimalDigitCountModel 10 = 2 := by decide

theorem witness_decimalDigitCount_u64max :
    decimalDigitCountModel (2 ^ 64 - 1) = 20 := by decide

#print axioms decimalDigitCount_program_wf
#print axioms decimalDigitCount_body_eval
#print axioms decimalDigitCount_program_denotation
#print axioms decimalDigitCountModel_le20
#print axioms witness_decimalDigitCount_zero
#print axioms witness_decimalDigitCount_nine
#print axioms witness_decimalDigitCount_ten
#print axioms witness_decimalDigitCount_u64max

end Zjson.Theory.ZigSubset.SourceClosure
