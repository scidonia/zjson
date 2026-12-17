/-
Bitwise/shift evaluation and comptime-global resolution for the conservative
Z0 extension. The theorems here prove the unsigned same-width semantics, the
scalar global lookup contract, and the runTask unfolding lemmas used by the
encoded source-closure programs.
-/
import Zjson.Theory.ZigSubset.Semantics

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-- A bitwise AND of two values below `2 ^ w` is below `2 ^ w`. -/
theorem and_lt_two_pow (w a b : Nat) (ha : a < 2 ^ w)
    (hb : b < 2 ^ w) : (a &&& b) < 2 ^ w := by
  exact Nat.and_lt_two_pow a (y := b) (n := w) hb

/-- Transparent type equality is reflexive as a boolean comparison. -/
theorem ty_beq_self (t : Ty) : (t == t) = true := by
  change Ty.eq t t = true
  exact Ty.eq_refl t

/-- The unsigned same-width bitwise and shift operators: `&`, `|`, `^` agree
with the `Nat` operations, and `<<`/`>>` agree with their arithmetic forms
below the width and fault `.overflow` at or above it. -/
theorem evalBin_unsigned_bit_spec (w m n : Nat) (hw : 0 < w)
    (hm : m < 2 ^ w) (hn : n < 2 ^ w) :
  evalBin .bitAnd (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m &&& n))) ∧
  evalBin .bitOr  (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m ||| n))) ∧
  evalBin .bitXor (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m ^^^ n))) ∧
  (n < w → evalBin .shl (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w ((m * 2 ^ n) % (2 ^ w))))) ∧
  (n ≥ w → evalBin .shl (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .error .overflow) ∧
  (n < w → evalBin .shr (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m / 2 ^ n)))) ∧
  (n ≥ w → evalBin .shr (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .error .overflow) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalBin, Val.ty?, Val.asNat?]
  · simp [evalBin, Val.ty?, Val.asNat?]
  · simp [evalBin, Val.ty?, Val.asNat?]
  · intro hshl
    simp [evalBin, Val.ty?, Val.asNat?, hshl]
  · intro hshl
    have hnot : ¬ n < w := by omega
    simp [evalBin, Val.ty?, Val.asNat?, hnot]
  · intro hshr
    simp [evalBin, Val.ty?, Val.asNat?, hshr]
  · intro hshr
    have hnot : ¬ n < w := by omega
    simp [evalBin, Val.ty?, Val.asNat?, hnot]

/-- Unary bitwise complement on an unsigned integer in width `w`. -/
theorem evalUn_bitNot_spec (w m : Nat) (hw : 0 < w) (hm : m < 2 ^ w) :
  evalUn .bitNot (.scalar (.int false w m)) =
    .ok (.scalar (.int false w ((2 ^ w - 1) - m))) := by
  simp [evalUn, Val.ty?, Val.asNat?]

/-- Wrapping arithmetic on equal-width unsigned integers agrees with modular
arithmetic on naturals. -/
theorem evalBin_wrap_spec (w m n : Nat) (hw : 0 < w)
    (hm : m < 2 ^ w) (hn : n < 2 ^ w) :
  evalBin .addWrap (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w ((m + n) % 2 ^ w))) ∧
  evalBin .subWrap (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w ((m + 2 ^ w - n) % 2 ^ w))) ∧
  evalBin .mulWrap (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w ((m * n) % 2 ^ w))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmod : (m + n) % 2 ^ w < 2 ^ w :=
      Nat.mod_lt _ (Nat.two_pow_pos w)
    simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hmod]
  · have hmod : (m + 2 ^ w - n) % 2 ^ w < 2 ^ w :=
      Nat.mod_lt _ (Nat.two_pow_pos w)
    simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hmod]
  · have hmod : (m * n) % 2 ^ w < 2 ^ w :=
      Nat.mod_lt _ (Nat.two_pow_pos w)
    simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hmod]

/-- `ctzNatAux` never exceeds the fuel it is given. -/
theorem ctzNatAux_le (n fuel : Nat) : ctzNatAux n fuel ≤ fuel := by
  induction fuel generalizing n with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
      simp only [ctzNatAux]
      split
      · exact Nat.zero_le _
      · have h := ih (n / 2)
        omega

/-- The trailing-zero count of a positive number below `2 ^ k` is below `k`. -/
theorem ctzNatAux_lt_of_pos_width (n k : Nat) (hpos : 0 < n) (hlt : n < 2 ^ k) :
    ctzNatAux n k < k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      by_cases hodd : n % 2 = 1
      · simp [ctzNatAux, hodd]
      · have hn2pos : 0 < n / 2 := by
          have hmod := Nat.mod_two_eq_zero_or_one n
          have hdec := Nat.div_add_mod n 2
          rcases hmod with h0 | h1
          · omega
          · exact absurd h1 hodd
        have hn2lt : n / 2 < 2 ^ k := by
          have hdec := Nat.div_add_mod n 2
          have hmod := Nat.mod_two_eq_zero_or_one n
          rcases hmod with h0 | h1
          · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
              rw [Nat.pow_succ]
              omega
            rw [hpow] at hlt
            omega
          · exact absurd h1 hodd
        have hih := ih (n / 2) hn2pos hn2lt
        simp only [ctzNatAux, if_neg hodd]
        omega

/-- Unfolding lemma for a lazy `if` expression whose condition is true: only
the selected branch is evaluated. -/
theorem runTask_expr_ifE_true (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (cond thenE elseE : Expr)
    (st1 : State) (st2 : State) (v : Val)
    (hc : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hb : runTask p o fuel (.expr st1 thenE) = .ev (.ok v st2)) :
    runTask p o (fuel + 1) (.expr st (.ifE s ty cond thenE elseE)) =
      .ev (.ok v st2) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hc, Val.asBool?, hb]

/-- Unfolding lemma for a lazy `if` expression whose condition is false: only
the selected branch is evaluated. -/
theorem runTask_expr_ifE_false (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (cond thenE elseE : Expr)
    (st1 : State) (st2 : State) (v : Val)
    (hc : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st1))
    (hb : runTask p o fuel (.expr st1 elseE) = .ev (.ok v st2)) :
    runTask p o (fuel + 1) (.expr st (.ifE s ty cond thenE elseE)) =
      .ev (.ok v st2) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hc, Val.asBool?, hb]

/-- A declared scalar global resolves and evaluates to its payload. -/
theorem comptimeConst_eval_global (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : String)
    (g : GlobalDecl) (v : Val)
    (hfind : p.globals.find? (fun d => d.name == name) = some g)
    (hty : g.ty = ty)
    (hval : Val.ofIntAt? g.ty g.value = some v) :
  runTask p o (fuel + 1) (.expr st (.comptimeConst s ty name)) =
    .ev (.ok v st) := by
  subst hty
  have hself : (g.ty == g.ty) = true := by
    change Ty.eq g.ty g.ty = true
    exact Ty.eq_refl g.ty
  rw [runTask.eq_def]
  simp [hfind, hval, hself]

/-- Expression well-formedness exposes the resolved global declaration. -/
theorem Expr.wf_comptimeConst {p : Program} {ret : Ty} {Γ : LocalCtx}
    {fuel : Nat} {s : Span} {ty : Ty} {name : String}
    (hwf : Expr.wf p ret Γ (fuel + 1) (.comptimeConst s ty name) = true) :
    ∃ g, p.globals.find? (fun d => d.name == name) = some g ∧
      g.ty = ty ∧ g.wf = true := by
  unfold Expr.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  cases h : p.globals.find? (fun d => d.name == name) with
  | none => simp [h] at hwf
  | some g =>
      simp [h] at hwf
      refine ⟨g, rfl, ?_, ?_⟩
      · exact Ty.eq_sound hwf.2.1
      · exact hwf.2.2

theorem runTask_expr_local (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (x : LocalId) (ty : Ty) (b : Binding)
    (h : Env.lookup st.env x = some b) :
    runTask p o (fuel + 1) (.expr st (.local s x ty)) =
      .ev (.ok b.val st) := by
  rw [runTask.eq_def]
  simp [h]

theorem runTask_expr_intLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (n : Nat) (v : Val)
    (h : Val.ofIntAt? ty n = some v) :
    runTask p o (fuel + 1) (.expr st (.intLit s ty n)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [h]

private theorem val_asBool?_some (v : Val) (b : Bool)
    (h : v.asBool? = some b) : v = .scalar (.bool b) := by
  cases v with
  | scalar sv => cases sv <;> simp_all [Val.asBool?]
  | _ => simp [Val.asBool?] at h

theorem runTask_expr_binop (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (op : BinOp) (a b : Expr)
    (va vb r : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st))
    (hb : runTask p o fuel (.expr st b) = .ev (.ok vb st))
    (hr : evalBin op va vb = .ok r) :
    runTask p o (fuel + 1) (.expr st (.binop s ty op a b)) =
      .ev (.ok r st) := by
  cases op with
  | and =>
      cases hv : va.asBool? with
      | none => simp [evalBin, hv] at hr
      | some x =>
          cases hw : vb.asBool? with
          | none => simp [evalBin, hv, hw] at hr
          | some y =>
              have hva := val_asBool?_some va x hv
              have hvb := val_asBool?_some vb y hw
              simp only [evalBin, hv, hw, Except.ok.injEq] at hr
              subst hva
              subst hvb
              cases x with
              | false =>
                  have hr' : r = .scalar (.bool false) := by
                    simpa using hr.symm
                  rw [hr']
                  exact runTask_binop_and_false p o fuel st st s ty a b
                    (by simpa using ha)
              | true =>
                  have hr' : r = .scalar (.bool y) := by
                    simpa using hr.symm
                  rw [hr']
                  exact runTask_binop_and_true p o fuel st st st s ty a b y
                    (by simpa using ha) (by simpa using hb)
  | or =>
      cases hv : va.asBool? with
      | none => simp [evalBin, hv] at hr
      | some x =>
          cases hw : vb.asBool? with
          | none => simp [evalBin, hv, hw] at hr
          | some y =>
              have hva := val_asBool?_some va x hv
              have hvb := val_asBool?_some vb y hw
              simp only [evalBin, hv, hw, Except.ok.injEq] at hr
              subst hva
              subst hvb
              cases x with
              | true =>
                  have hr' : r = .scalar (.bool true) := by
                    simpa using hr.symm
                  rw [hr']
                  exact runTask_binop_or_true p o fuel st st s ty a b
                    (by simpa using ha)
              | false =>
                  have hr' : r = .scalar (.bool y) := by
                    simpa using hr.symm
                  rw [hr']
                  exact runTask_binop_or_false p o fuel st st st s ty a b y
                    (by simpa using ha) (by simpa using hb)
  | add =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | sub =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | addWrap =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | subWrap =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | mul =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | mulWrap =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | eq =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | ne =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | lt =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | le =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | gt =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | ge =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | bitAnd =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | bitOr =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | bitXor =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | shl =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]
  | shr =>
      rw [runTask.eq_def]
      simp [evalThen, TaskRes.asEval, ha, hb, hr]

theorem runTask_args_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) :
    runTask p o (fuel + 1) (.args st []) = .evArgs (.ok [] st) := by
  rw [runTask.eq_def]

theorem runTask_args_cons (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (rest : List Expr) (v : Val)
    (st1 : State) (vs : List Val) (st2 : State)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st1))
    (hr : runTask p o fuel (.args st1 rest) = .evArgs (.ok vs st2)) :
    runTask p o (fuel + 1) (.args st (e :: rest)) =
      .evArgs (.ok (v :: vs) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs, he, hr]

theorem runTask_expr_structLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (fields : List (String × Expr))
    (vs : List Val) (st' : State)
    (h : runTask p o fuel
        (.args st (fields.map (fun (_, e) => e))) = .evArgs (.ok vs st')) :
    runTask p o (fuel + 1) (.expr st (.structLit s ty fields)) =
      .ev (.ok (.strct ty
        ((fields.map (fun (n, _) => n)).zip vs)) st') := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, h]

theorem runTask_stmt_ret (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

theorem runTask_defers_nil_succ (p : Program) (o : ExternOracle) (F : Nat)
    (st : State) (onError : Bool) :
    runTask p o (F + 1) (.defers st onError []) = .defs (.ok st) := by
  rw [runTask.eq_def]

theorem runTask_stmt_block_returned (p : Program) (o : ExternOracle) (F : Nat)
    (st : State) (s : Span) (body : Stmt) (v : Val) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.returned v { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers,
    runTask_defers_nil_succ]

theorem runTask_call_returned (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (v : Val) (st' : State)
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

/-- Unfolding lemma for a `@splat` builtin expression: the argument is evaluated
at `fuel`, the singleton argument list adds one step, and the builtin expression
lands at `fuel + 2`. -/
theorem runTask_expr_splat (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (n : Nat) (elem : Ty) (a : Expr)
    (va : Val) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st1))
    (hty : va.hasTy elem = true) :
    runTask p o (fuel + 2)
        (.expr st (.builtin s (.vector n elem) .splat [a])) =
      .ev (.ok (.vector elem (List.replicate n va)) st1) := by
  cases fuel with
  | zero => simp [runTask] at ha
  | succ k =>
      have hr : runTask p o (k + 1) (.args st1 []) = .evArgs (.ok [] st1) :=
        runTask_args_nil p o k st1
      have hargs : runTask p o (k + 2) (.args st [a]) =
          .evArgs (.ok [va] st1) :=
        runTask_args_cons p o (k + 1) st a [] va st1 [] st1 ha hr
      rw [show (Nat.succ k + 2) = (k + 2) + 1 by omega, runTask.eq_def]
      simp [argsThen, TaskRes.asArgs, hargs, hty]

#print axioms and_lt_two_pow
#print axioms evalBin_unsigned_bit_spec
#print axioms evalUn_bitNot_spec
#print axioms evalBin_wrap_spec
#print axioms ctzNatAux_lt_of_pos_width
#print axioms comptimeConst_eval_global
#print axioms Expr.wf_comptimeConst
#print axioms ctzNatAux_le
#print axioms runTask_expr_ifE_true
#print axioms runTask_expr_ifE_false

end Zjson.Theory.ZigSubset.SourceClosure
