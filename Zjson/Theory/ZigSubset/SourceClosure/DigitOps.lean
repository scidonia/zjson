/-
Source-encoded digit-run and digit-value programs.

`digitRun` extracts the packed digit run from an eight-byte word and `digitValue`
decodes the run's numeric value.  Both source slices are pinned in `Encoded.lean`
and their Z0 programs are proved here to compute the corresponding model
functions on the admitted unsigned inputs.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 10000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-! ## Source models -/

def digitRunX (v : Nat) : Nat :=
  (v + 2 ^ 64 - 0x3030303030303030) % 2 ^ 64

def digitRunH (v : Nat) : Nat :=
  ((digitRunX v ||| ((digitRunX v + 0x0606060606060606) % 2 ^ 64))
    &&& 0xF0F0F0F0F0F0F0F0)

def digitRunLen (v : Nat) : Nat :=
  if digitRunH v = 0 then 8 else ctzNatAux (digitRunH v) 64 / 8

def digitValueKeep (len : Nat) : Nat :=
  if len = 8 then 2 ^ 64 - 1 else 2 ^ (8 * len) - 1

def digitValueShift (len : Nat) : Nat :=
  (8 * (8 - len)) % 64

def digitValueM (x len : Nat) : Nat :=
  ((x &&& digitValueKeep len) <<< digitValueShift len) % 2 ^ 64

def digitValueA (x len : Nat) : Nat :=
  (digitValueM x len * 10 + (digitValueM x len >>> 8)) % 2 ^ 64

def digitValueT (x len : Nat) : Nat :=
  let a := digitValueA x len
  ((((a &&& 0x000000FF000000FF) * 0x000F424000000064) % 2 ^ 64 +
     (((a >>> 16) &&& 0x000000FF000000FF) * 0x0000271000000001) % 2 ^ 64)
    % 2 ^ 64)

def digitValueModel (x len : Nat) : Nat :=
  digitValueT x len >>> 32

/-! ## Evaluation helpers -/

private abbrev s100 : Span := ⟨0, 100⟩

@[simp] private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl :
        (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true := by
      change Val.eq (Val.scalar (.int false w x))
        (Val.scalar (.int false w x)) = true
      exact Val.eq_refl _
    rw [hrefl]
    simp
  · have hne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse :
        (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hne
    rw [hfalse, decide_eq_false h]

@[simp] private theorem evalBin_eq_u (w a b : Nat) :
    evalBin .eq (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

private theorem evalBin_bitAnd_gen (w m n : Nat) :
    evalBin .bitAnd (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m &&& n))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_bitOr_gen (w m n : Nat) :
    evalBin .bitOr (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m ||| n))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_addWrap_64 (m n : Nat)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalBin .addWrap (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 ((m + n) % 2 ^ 64))) :=
  (evalBin_wrap_spec 64 m n (by decide) hm hn).1

private theorem evalBin_subWrap_64 (m n : Nat)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalBin .subWrap (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 ((m + 2 ^ 64 - n) % 2 ^ 64))) :=
  (evalBin_wrap_spec 64 m n (by decide) hm hn).2.1

private theorem evalBin_mulWrap_64 (m n : Nat)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalBin .mulWrap (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 ((m * n) % 2 ^ 64))) :=
  (evalBin_wrap_spec 64 m n (by decide) hm hn).2.2

private theorem evalBin_sub_u (w m n : Nat) (hm : m < 2 ^ w) (hle : n ≤ m) :
    evalBin .sub (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m - n))) := by
  have hlt : m - n < 2 ^ w := by omega
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hle, hlt]

private theorem evalBin_mul_u (w m n : Nat) (h : m * n < 2 ^ w) :
    evalBin .mul (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m * n))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalBin_shl_mixed (w w2 m n : Nat) (hn : n < w) :
    evalBin .shl (.scalar (.int false w m)) (.scalar (.int false w2 n)) =
      .ok (.scalar (.int false w ((m * 2 ^ n) % 2 ^ w))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hn]

private theorem evalBin_shr_mixed (w w2 m n : Nat) (hn : n < w) :
    evalBin .shr (.scalar (.int false w m)) (.scalar (.int false w2 n)) =
      .ok (.scalar (.int false w (m / 2 ^ n))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hn]

private theorem evalCast_ascribe_u64_u64 (n : Nat) (hn : n < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 n)) := by
  simp [evalCast, Ty.u64, hn]

private theorem evalCast_ascribe_u64_u6 (n : Nat) (hn : n < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 6 n)) =
      .ok (.scalar (.int false 64 n)) := by
  simp [evalCast, Ty.u64, hn]

private theorem evalCast_ascribe_u32_u6 (n : Nat) (hn : n < 2 ^ 6) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 6 n)) =
      .ok (.scalar (.int false 32 n)) := by
  have hn32 : n < 2 ^ 32 := by
    have h6 : (2 : Nat) ^ 6 = 64 := by decide
    have h32 : (64 : Nat) < 2 ^ 32 := by decide
    omega
  simp [evalCast, Ty.u32, hn32]

private theorem evalCast_ascribe_u6_u6 (n : Nat) (hn : n < 2 ^ 6) :
    evalCast .ascribe (.int false 6) (.scalar (.int false 6 n)) =
      .ok (.scalar (.int false 6 n)) := by
  simp [evalCast, hn]

private theorem evalCast_intCast_u6_u32 (x : Nat) (hx : x < 2 ^ 6) :
    evalCast .intCast (.int false 6) (.scalar (.int false 32 x)) =
      .ok (.scalar (.int false 6 x)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hx]

private theorem evalCast_intCast_u6_u64 (x : Nat) (hx : x < 2 ^ 6) :
    evalCast .intCast (.int false 6) (.scalar (.int false 64 x)) =
      .ok (.scalar (.int false 6 x)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hx]

private theorem ofIntAt_u64 (n : Nat) (hn : n < 2 ^ 64) :
    Val.ofIntAt? Ty.u64 n = some (.scalar (.int false 64 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64, hn]

private theorem ofIntAt_u6 (n : Nat) (hn : n < 2 ^ 6) :
    Val.ofIntAt? (.int false 6) n = some (.scalar (.int false 6 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, hn]

private theorem ofIntAt_u32 (n : Nat) (hn : n < 2 ^ 32) :
    Val.ofIntAt? Ty.u32 n = some (.scalar (.int false 32 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32, hn]

private theorem add_mod_mod_eq (a b M : Nat) (hb : b < M) :
    ((a % M) + b) % M = (a + b) % M := by
  rw [Nat.add_mod a b, Nat.mod_eq_of_lt hb]

/-! ## A small expression evaluator for pure Z0 expressions -/

private def exprDepthD : Expr → Nat
  | .unitLit _ => 1
  | .boolLit _ _ => 1
  | .intLit _ _ _ => 1
  | .local _ _ _ => 1
  | .binop _ _ _ a b => 1 + max (exprDepthD a) (exprDepthD b)
  | .unop _ _ _ a => 1 + exprDepthD a
  | .cast _ _ _ a => 1 + exprDepthD a
  | .ifE _ _ c a b =>
      1 + max (exprDepthD c) (max (exprDepthD a) (exprDepthD b))
  | _ => 1

private def evalDExpr (p : Program) (st : State) : Expr → Option (Val × State)
  | .unitLit _ => some (.scalar .unit, st)
  | .boolLit _ b => some (.scalar (.bool b), st)
  | .intLit _ t n => (Val.ofIntAt? t n).map fun v => (v, st)
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some (b.val, st)
      | none => none
  | .binop _ _ op a b =>
      match evalDExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalDExpr p st1 b with
          | none => none
          | some (vb, st2) =>
              match evalBin op va vb with
              | .ok v => some (v, st2)
              | .error _ => none
  | .unop _ _ op a =>
      match evalDExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalUn op va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .cast _ k t a =>
      match evalDExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalCast k t va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .ifE _ _ c a b =>
      match evalDExpr p st c with
      | none => none
      | some (vc, st1) =>
          match vc.asBool? with
          | some true => evalDExpr p st1 a
          | some false => evalDExpr p st1 b
          | none => none
  | _ => none

private def evalDExpr_state_aux (p : Program) (e : Expr) :
    ∀ (st : State) (v : Val) (st' : State),
      evalDExpr p st e = some (v, st') → st' = st :=
  match e with
  | .unitLit _ => by
      intro st v st' h
      simp only [evalDExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .boolLit _ _ => by
      intro st v st' h
      simp only [evalDExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .intLit _ t n => by
      intro st v st' h
      simp only [evalDExpr] at h
      cases hv : Val.ofIntAt? t n with
      | none => simp [hv] at h
      | some x =>
          simp only [hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .local _ x _ => by
      intro st v st' h
      simp only [evalDExpr] at h
      cases hl : Env.lookup st.env x with
      | none => simp [hl] at h
      | some b =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .binop _ _ op a b => by
      intro st v st' h
      simp only [evalDExpr] at h
      cases ha : evalDExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hb : evalDExpr p st1 b with
          | none => simp [hb] at h
          | some rb =>
              obtain ⟨vb, st2⟩ := rb
              simp only [hb] at h
              cases ho : evalBin op va vb with
              | error f => simp [ho] at h
              | ok v0 =>
                  simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalDExpr_state_aux p b st1 vb st2 hb).trans
                    (evalDExpr_state_aux p a st va st1 ha)
  | .unop _ _ op a => by
      intro st v st' h
      simp only [evalDExpr] at h
      cases ha : evalDExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hu : evalUn op va with
          | error f => simp [hu] at h
          | ok v0 =>
              simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalDExpr_state_aux p a st va st1 ha
  | .cast _ k t a => by
      intro st v st' h
      simp only [evalDExpr] at h
      cases ha : evalDExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hc : evalCast k t va with
          | error f => simp [hc] at h
          | ok v0 =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalDExpr_state_aux p a st va st1 ha
  | .ifE _ _ c a b => by
      intro st v st' h
      simp only [evalDExpr] at h
      cases hc : evalDExpr p st c with
      | none => simp [hc] at h
      | some rc =>
          obtain ⟨vc, st1⟩ := rc
          simp only [hc] at h
          cases hb : vc.asBool? with
          | none => simp [hb] at h
          | some bv =>
              cases bv with
              | true =>
                  simp only [hb] at h
                  cases ha : evalDExpr p st1 a with
                  | none => simp [ha] at h
                  | some ra =>
                      obtain ⟨va, st2⟩ := ra
                      simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨_, rfl⟩ := h
                      exact (evalDExpr_state_aux p a st1 va st2 ha).trans
                        (evalDExpr_state_aux p c st vc st1 hc)
              | false =>
                  simp only [hb] at h
                  cases hb' : evalDExpr p st1 b with
                  | none => simp [hb'] at h
                  | some rb =>
                      obtain ⟨vb, st2⟩ := rb
                      simp only [hb', Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨_, rfl⟩ := h
                      exact (evalDExpr_state_aux p b st1 vb st2 hb').trans
                        (evalDExpr_state_aux p c st vc st1 hc)
  | .f64Lit _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .strLit _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .errLit _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .nullLit _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .undefinedLit _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .index _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .len _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .subslice _ _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .field _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .unwrapOpt _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .orelseE _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .catchE _ _ _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .tryE _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .switchE _ _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .call _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .callExtern _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .callIndirect _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .builtin _ _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .typeRef _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .structLit _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .arrayLit _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .addrOf _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .deref _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .comptimeConst _ _ _ => by intro st v st' h; simp [evalDExpr] at h
  | .tableConst _ _ _ => by intro st v st' h; simp [evalDExpr] at h

private theorem evalDExpr_state (p : Program) (st st' : State) (e : Expr) (v : Val)
    (h : evalDExpr p st e = some (v, st')) : st' = st :=
  evalDExpr_state_aux p e st v st' h

private theorem evalDExpr_local (p : Program) (st : State) (x : LocalId) (ty : Ty)
    (b : Binding) (h : Env.lookup st.env x = some b) :
    evalDExpr p st (.local s100 x ty) = some (b.val, st) := by
  simp [evalDExpr, h]

private theorem evalDExpr_local_val (p : Program) (st : State) (x : LocalId) (ty : Ty)
    (v : Val) (h : Env.lookup st.env x = some ⟨x, v, .const⟩) :
    evalDExpr p st (.local s100 x ty) = some (v, st) := by
  simp [evalDExpr, h]

private theorem evalDExpr_intLit (p : Program) (st : State) (ty : Ty) (n : Nat)
    (v : Val) (h : Val.ofIntAt? ty n = some v) :
    evalDExpr p st (.intLit s100 ty n) = some (v, st) := by
  simp [evalDExpr, h]

private theorem evalDExpr_binop (p : Program) (st st1 st2 : State)
    (ty : Ty) (op : BinOp) (a b : Expr) (va vb v : Val)
    (ha : evalDExpr p st a = some (va, st1))
    (hb : evalDExpr p st1 b = some (vb, st2))
    (ho : evalBin op va vb = .ok v) :
    evalDExpr p st (.binop s100 ty op a b) = some (v, st2) := by
  simp [evalDExpr, ha, hb, ho]

private theorem evalDExpr_unop (p : Program) (st st1 : State)
    (ty : Ty) (op : UnOp) (a : Expr) (va v : Val)
    (ha : evalDExpr p st a = some (va, st1))
    (ho : evalUn op va = .ok v) :
    evalDExpr p st (.unop s100 ty op a) = some (v, st1) := by
  simp [evalDExpr, ha, ho]

private theorem evalDExpr_cast (p : Program) (st st1 : State)
    (k : CastKind) (ty : Ty) (a : Expr) (va v : Val)
    (ha : evalDExpr p st a = some (va, st1))
    (hc : evalCast k ty va = .ok v) :
    evalDExpr p st (.cast s100 k ty a) = some (v, st1) := by
  simp [evalDExpr, ha, hc]

private theorem evalDExpr_ifE_true (p : Program) (st st1 st2 : State)
    (ty : Ty) (c a b : Expr) (v : Val)
    (hc : evalDExpr p st c = some (.scalar (.bool true), st1))
    (hb : evalDExpr p st1 a = some (v, st2)) :
    evalDExpr p st (.ifE s100 ty c a b) = some (v, st2) := by
  simp [evalDExpr, hc, hb, Val.asBool?]

private theorem evalDExpr_ifE_false (p : Program) (st st1 st2 : State)
    (ty : Ty) (c a b : Expr) (v : Val)
    (hc : evalDExpr p st c = some (.scalar (.bool false), st1))
    (hb : evalDExpr p st1 b = some (v, st2)) :
    evalDExpr p st (.ifE s100 ty c a b) = some (v, st2) := by
  simp [evalDExpr, hc, hb, Val.asBool?]

private theorem runTask_expr_evalD (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val) (st' : State),
      exprDepthD e ≤ fuel →
      evalDExpr p st e = some (v, st') →
      runTask p o fuel (.expr st e) = .ev (.ok v st') := by
  intro fuel
  induction fuel with
  | zero =>
      intro e st v st' hd he
      have hpos : 0 < exprDepthD e := by
        cases e <;> simp [exprDepthD] <;> omega
      omega
  | succ F ih =>
      intro e st v st' hd he
      cases e with
      | unitLit s =>
          simp only [evalDExpr, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [runTask.eq_def]
      | boolLit s b =>
          simp only [evalDExpr, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [runTask.eq_def]
      | intLit s t n =>
          simp only [evalDExpr] at he
          cases hv : Val.ofIntAt? t n with
          | none => simp [hv] at he
          | some v0 =>
              simp only [hv, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
              simp [hv]
      | «local» s x t =>
          simp only [evalDExpr] at he
          cases hl : Env.lookup st.env x with
          | none => simp [hl] at he
          | some b =>
              simp only [hl, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
              simp [hl]
      | binop s ty op a b =>
          simp only [exprDepthD] at hd
          have hmax : max (exprDepthD a) (exprDepthD b) ≤ F := by omega
          have hda : exprDepthD a ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hdb : exprDepthD b ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          simp only [evalDExpr] at he
          cases ha : evalDExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              cases hb : evalDExpr p st1 b with
              | none => simp [ha, hb] at he
              | some rb =>
                  obtain ⟨vb, st2⟩ := rb
                  cases ho : evalBin op va vb with
                  | error f => simp [ha, hb, ho] at he
                  | ok v0 =>
                      simp only [ha, hb, ho, Option.some.injEq,
                        Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hst1 : st1 = st := evalDExpr_state p st st1 a va ha
                      have hst2 : st2 = st1 := evalDExpr_state p st1 st2 b vb hb
                      subst st1
                      subst st2
                      have hRa := ih a st va st hda ha
                      have hRb := ih b st vb st hdb hb
                      exact runTask_expr_binop p o F st s ty op a b va vb v0
                        hRa hRb ho
      | unop s ty op a =>
          simp only [exprDepthD] at hd
          have hda : exprDepthD a ≤ F := by omega
          simp only [evalDExpr] at he
          cases ha : evalDExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              cases ho : evalUn op va with
              | error f => simp [ha, ho] at he
              | ok v0 =>
                  simp only [ha, ho, Option.some.injEq,
                    Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  have hRa := ih a st va st1 hda ha
                  rw [runTask.eq_def]
                  simp [evalThen, TaskRes.asEval, hRa, ho]
      | cast s k ty a =>
          simp only [exprDepthD] at hd
          have hda : exprDepthD a ≤ F := by omega
          simp only [evalDExpr] at he
          cases ha : evalDExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              cases ho : evalCast k ty va with
              | error f => simp [ha, ho] at he
              | ok v0 =>
                  simp only [ha, ho, Option.some.injEq,
                    Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  have hRa := ih a st va st1 hda ha
                  rw [runTask.eq_def]
                  simp [evalThen, TaskRes.asEval, hRa, ho]
      | ifE s ty c a b =>
          simp only [exprDepthD] at hd
          have hmax :
              max (exprDepthD c) (max (exprDepthD a) (exprDepthD b)) ≤ F := by
            omega
          have hdc : exprDepthD c ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hdab : max (exprDepthD a) (exprDepthD b) ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          have hda : exprDepthD a ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hdab
          have hdb : exprDepthD b ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hdab
          simp only [evalDExpr] at he
          cases hc : evalDExpr p st c with
          | none => simp [hc] at he
          | some rc =>
              obtain ⟨vc, st1⟩ := rc
              cases hbool : vc.asBool? with
              | none => simp [hc, hbool] at he
              | some bv =>
                  cases bv with
                  | true =>
                      have he' : evalDExpr p st1 a = some (v, st') := by
                        simpa [hc, hbool] using he
                      have hRc := ih c st vc st1 hdc hc
                      have hRa := ih a st1 v st' hda he'
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRc, hbool, hRa]
                  | false =>
                      have he' : evalDExpr p st1 b = some (v, st') := by
                        simpa [hc, hbool] using he
                      have hRc := ih c st vc st1 hdc hc
                      have hRb := ih b st1 v st' hdb he'
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRc, hbool, hRb]
      | f64Lit s bits => simp [evalDExpr] at he
      | strLit s str => simp [evalDExpr] at he
      | errLit s t n => simp [evalDExpr] at he
      | nullLit s t => simp [evalDExpr] at he
      | undefinedLit s t => simp [evalDExpr] at he
      | index s ty a i => simp [evalDExpr] at he
      | len s a => simp [evalDExpr] at he
      | subslice s ty a lo hi => simp [evalDExpr] at he
      | field s ty a name => simp [evalDExpr] at he
      | unwrapOpt s ty a => simp [evalDExpr] at he
      | orelseE s ty a d => simp [evalDExpr] at he
      | catchE s ty errs a x d => simp [evalDExpr] at he
      | tryE s ty errs a => simp [evalDExpr] at he
      | switchE s ty scrut arms dflt => simp [evalDExpr] at he
      | call s fid ty args => simp [evalDExpr] at he
      | callExtern s fid ty args => simp [evalDExpr] at he
      | callIndirect s ty callee args => simp [evalDExpr] at he
      | builtin s ty b args => simp [evalDExpr] at he
      | typeRef s ref => simp [evalDExpr] at he
      | structLit s ty fields => simp [evalDExpr] at he
      | arrayLit s ty elems => simp [evalDExpr] at he
      | addrOf s ty a => simp [evalDExpr] at he
      | deref s ty a => simp [evalDExpr] at he
      | comptimeConst s ty name => simp [evalDExpr] at he
      | tableConst s ty name => simp [evalDExpr] at he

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

private theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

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

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (a : Expr) (va v : Val) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st1))
    (hc : evalCast k ty va = .ok v) :
    runTask p o (fuel + 1) (.expr st (.cast s k ty a)) =
      .ev (.ok v st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hc]

private theorem runTask_expr_ctz_u64 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a : Expr) (n : Nat)
    (st1 : State)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.int false 64 n)) st1))
    (hn0 : n ≠ 0) (hnlt : n < 2 ^ 64) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.u64 .ctz [a])) =
      .ev (.ok (.scalar (.int false 64 (ctzNatAux n 64))) st1) := by
  have hctzlt : ctzNatAux n 64 < 2 ^ 64 := by
    have h := ctzNatAux_le n 64
    omega
  have hof : Val.ofIntAt? (.int false 64) (ctzNatAux n 64) =
      some (.scalar (.int false 64 (ctzNatAux n 64))) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hctzlt]
  have hcond : ((64 : Nat) == 64) && decide (0 < 64 ∧ 64 ≤ 64) = true := by
    decide
  rw [runTask.eq_def]
  simp [Ty.u64, Val.ty?, Val.asNat?, evalThen, TaskRes.asEval,
    ha, hn0, hnlt, hof, hcond]

private theorem runTask_expr_structLit2 (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (s : Span) (ty : Ty) (n1 n2 : String)
    (e1 e2 : Expr) (v1 v2 : Val) (st1 st2 : State)
    (h1 : runTask p o (K + 2) (.expr st e1) = .ev (.ok v1 st1))
    (h2 : runTask p o (K + 1) (.expr st1 e2) = .ev (.ok v2 st2)) :
    runTask p o (K + 4)
        (.expr st (.structLit s ty [(n1, e1), (n2, e2)])) =
      .ev (.ok (.strct ty [(n1, v1), (n2, v2)]) st2) := by
  have hNil : runTask p o (K + 1) (.args st2 []) = .evArgs (.ok [] st2) :=
    runTask_args_nil p o K st2
  have hRest : runTask p o (K + 2) (.args st1 [e2]) =
      .evArgs (.ok [v2] st2) :=
    runTask_args_cons p o (K + 1) st1 e2 [] v2 st2 [] st2 h2 hNil
  have hAll : runTask p o (K + 3) (.args st [e1, e2]) =
      .evArgs (.ok [v1, v2] st2) :=
    runTask_args_cons p o (K + 2) st e1 [e2] v1 st1 [v2] st2 h1 hRest
  have hstruct := runTask_expr_structLit p o (K + 3) st s ty
    [(n1, e1), (n2, e2)] [v1, v2] st2 hAll
  simpa using hstruct

private theorem runRaw100_of_body (p : Program) (o : ExternOracle) (f : Func)
    (args : List Val) (v : Val) (st' : State)
    (hentry : p.entry = 0) (hfunc : p.func? 0 = some f)
    (hlen : args.length = f.params.length)
    (hstmt : runTask p o 98
        (.stmt { initialState with env := Env.ofParams f.params args, defers := [] } f.body) =
          .ex (.returned v st'))
    (hdefers : st'.defers = [])
    (hty : v.hasTy f.ret = true) :
    ∃ st, runRaw p o 100 args = .ok v st := by
  let stP : State :=
    { initialState with env := Env.ofParams f.params args, defers := [] }
  have hbody' : runTask p o 98
      (.stmt { stP with defers := [] } f.body) =
      .ex (.returned v st') := by
    simpa [stP] using hstmt
  have hblock : runTask p o 99
      (.stmt stP (Stmt.block f.span f.body)) =
      .ex (.returned v { st' with defers := stP.defers }) :=
    runTask_stmt_block_returned p o 97 stP f.span f.body v st' hbody' hdefers
  have hbodyState : runTask p o 99
      (.stmt { initialState with env := Env.ofParams f.params args, defers := [] } (Stmt.block f.span f.body)) =
      .ex (.returned v { st' with defers := stP.defers }) := by
    simpa [stP] using hblock
  have hcall := runTask_call_returned p o 99 0 args initialState f v
    { st' with defers := stP.defers } hfunc hlen hbodyState hty
  have hrun : runRaw p o 100 args =
      .ok v { { st' with defers := stP.defers } with env := initialState.env, defers := initialState.defers } := by
    simp only [runRaw, call, hentry]
    rw [hcall]
    rfl
  exact ⟨_, hrun⟩

/-! ## Encoded expression abbreviations -/

private def drXInit : Expr :=
  .binop s100 Ty.u64 .subWrap
    (.local s100 0 Ty.u64)
    (.intLit s100 Ty.u64 3472328296227680304)

private def drAddInit : Expr :=
  .binop s100 Ty.u64 .addWrap
    (.local s100 1 Ty.u64)
    (.intLit s100 Ty.u64 434041037028460038)

private def drOrInit : Expr :=
  .binop s100 Ty.u64 .bitOr
    (.local s100 1 Ty.u64)
    drAddInit

private def drHInit : Expr :=
  .binop s100 Ty.u64 .bitAnd
    drOrInit
    (.intLit s100 Ty.u64 17361641481138401520)

private def drCond : Expr :=
  .binop s100 .bool .eq
    (.local s100 2 Ty.u64)
    (.intLit s100 Ty.u64 0)

private def drRetEightExpr : Expr :=
  .structLit s100 digitRunTy
    [("x", .local s100 1 Ty.u64),
     ("len", .intLit s100 (.int false 6) 8)]

private def drRetEight : Stmt := .ret s100 drRetEightExpr

private def drCtzExpr : Expr :=
  .builtin s100 Ty.u64 .ctz [.local s100 2 Ty.u64]

private def drLenExpr : Expr :=
  .binop s100 Ty.u64 .shr
    drCtzExpr
    (.intLit s100 Ty.u64 3)

private def drRetCtzLen : Expr :=
  .cast s100 .intCast (.int false 6) drLenExpr

private def drRetCtzExpr : Expr :=
  .structLit s100 digitRunTy
    [("x", .local s100 1 Ty.u64),
     ("len", drRetCtzLen)]

private def drRetCtz : Stmt := .ret s100 drRetCtzExpr

private def drIte : Stmt :=
  .ite s100 drCond drRetEight (.skip s100)

private def drBody : Stmt :=
  .decl s100 .const 1 Ty.u64 drXInit
    (.decl s100 .const 2 Ty.u64 drHInit
      (.seq s100 drIte drRetCtz))

private theorem digitRunFunc_body : digitRunFunc.body = drBody := rfl

private abbrev dvU6 : Ty := .int false 6

private def dvLenLocal : Expr := .local s100 1 dvU6

private def dvLenAsU32 : Expr :=
  .cast s100 .ascribe Ty.u32 dvLenLocal

private def dvKeepCond : Expr :=
  .binop s100 .bool .eq
    (.local s100 1 dvU6)
    (.intLit s100 dvU6 8)

private def dvKeepThen : Expr :=
  .unop s100 Ty.u64 .bitNot
    (.cast s100 .ascribe Ty.u64
      (.intLit s100 Ty.u64 0))

private def dvKeepLenMul : Expr :=
  .binop s100 Ty.u32 .mul
    (.intLit s100 Ty.u32 8)
    dvLenAsU32

private def dvKeepLenToU6 : Expr :=
  .cast s100 .intCast dvU6 dvKeepLenMul

private def dvKeepLenCoerce : Expr :=
  .cast s100 .ascribe dvU6 dvKeepLenToU6

private def dvKeepOne : Expr :=
  .cast s100 .ascribe Ty.u64
    (.intLit s100 Ty.u64 1)

private def dvKeepShl : Expr :=
  .binop s100 Ty.u64 .shl
    dvKeepOne
    dvKeepLenCoerce

private def dvKeepElse : Expr :=
  .binop s100 Ty.u64 .sub
    dvKeepShl
    (.intLit s100 Ty.u64 1)

private def dvKeepInit : Expr :=
  .ifE s100 Ty.u64 dvKeepCond dvKeepThen dvKeepElse

private def dvShiftSub : Expr :=
  .binop s100 Ty.u32 .sub
    (.intLit s100 Ty.u32 8)
    dvLenAsU32

private def dvShiftMul : Expr :=
  .binop s100 Ty.u32 .mul
    (.intLit s100 Ty.u32 8)
    dvShiftSub

private def dvShiftAnd : Expr :=
  .binop s100 Ty.u32 .bitAnd
    dvShiftMul
    (.intLit s100 Ty.u32 63)

private def dvShiftInit : Expr :=
  .cast s100 .intCast dvU6 dvShiftAnd

private def dvKeepAnd : Expr :=
  .binop s100 Ty.u64 .bitAnd
    (.local s100 0 Ty.u64)
    (.local s100 2 Ty.u64)

private def dvShiftAsU64 : Expr :=
  .cast s100 .ascribe Ty.u64
    (.local s100 3 dvU6)

private def dvMInit : Expr :=
  .binop s100 Ty.u64 .shl
    dvKeepAnd
    dvShiftAsU64

private def dvAMul : Expr :=
  .binop s100 Ty.u64 .mulWrap
    (.local s100 4 Ty.u64)
    (.intLit s100 Ty.u64 10)

private def dvAShr : Expr :=
  .binop s100 Ty.u64 .shr
    (.local s100 4 Ty.u64)
    (.intLit s100 Ty.u64 8)

private def dvAInit : Expr :=
  .binop s100 Ty.u64 .addWrap
    dvAMul
    dvAShr

private def dvLaneInit : Expr :=
  .intLit s100 Ty.u64 1095216660735

private def dvTShr16 : Expr :=
  .binop s100 Ty.u64 .shr
    (.local s100 5 Ty.u64)
    (.intLit s100 Ty.u64 16)

private def dvTLaneLeft : Expr :=
  .binop s100 Ty.u64 .bitAnd
    (.local s100 5 Ty.u64)
    (.local s100 6 Ty.u64)

private def dvTLaneRight : Expr :=
  .binop s100 Ty.u64 .bitAnd
    dvTShr16
    (.local s100 6 Ty.u64)

private def dvTLeft : Expr :=
  .binop s100 Ty.u64 .mulWrap
    dvTLaneLeft
    (.intLit s100 Ty.u64 4294967296000100)

private def dvTRight : Expr :=
  .binop s100 Ty.u64 .mulWrap
    dvTLaneRight
    (.intLit s100 Ty.u64 42949672960001)

private def dvTInit : Expr :=
  .binop s100 Ty.u64 .addWrap
    dvTLeft
    dvTRight

private def dvRetExpr : Expr :=
  .binop s100 Ty.u64 .shr
    (.local s100 7 Ty.u64)
    (.intLit s100 Ty.u64 32)

private def dvBody : Stmt :=
  .decl s100 .const 2 Ty.u64 dvKeepInit
    (.decl s100 .const 3 dvU6 dvShiftInit
      (.decl s100 .const 4 Ty.u64 dvMInit
        (.decl s100 .const 5 Ty.u64 dvAInit
          (.decl s100 .const 6 Ty.u64 dvLaneInit
            (.decl s100 .const 7 Ty.u64 dvTInit
              (.ret s100 dvRetExpr))))))

private theorem digitValueFunc_body : digitValueFunc.body = dvBody := rfl

macro "expr_depth" : tactic =>
  `(tactic| simp [exprDepthD, drXInit, drAddInit, drOrInit, drHInit, drCond,
    drRetEightExpr, drCtzExpr, drLenExpr, drRetCtzLen, drRetCtzExpr,
    dvLenLocal, dvLenAsU32, dvKeepCond, dvKeepThen, dvKeepLenMul,
    dvKeepLenToU6, dvKeepLenCoerce, dvKeepOne, dvKeepShl, dvKeepElse,
    dvKeepInit, dvShiftSub, dvShiftMul, dvShiftAnd, dvShiftInit,
    dvKeepAnd, dvShiftAsU64, dvMInit, dvAMul, dvAShr, dvAInit,
    dvLaneInit, dvTShr16, dvTLaneLeft, dvTLaneRight, dvTLeft, dvTRight,
    dvTInit, dvRetExpr] <;> omega)

/-! ## digitRun denotation -/

theorem digitRun_program_wf : digitRunProgram.wf = true := by decide

theorem digitRun_program_denotation (v : Nat) (hv : v < 2 ^ 64) :
    ∃ out st,
      runRaw digitRunProgram ExternOracle.never 100
          [Val.scalar (.int false 64 v)] = .ok out st ∧
        out = .strct digitRunTy
          [("x", .scalar (.int false 64 (digitRunX v))),
           ("len", .scalar (.int false 6 (digitRunLen v)))] := by
  let p := digitRunProgram
  let f := digitRunFunc
  let o := ExternOracle.never
  let arg : Val := .scalar (.int false 64 v)
  let stP : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let xv : Val := .scalar (.int false 64 (digitRunX v))
  let st1 : State := { stP with env := ⟨1, xv, .const⟩ :: stP.env }
  let hval : Nat := digitRunH v
  let hvVal : Val := .scalar (.int false 64 hval)
  let st2 : State := { st1 with env := ⟨2, hvVal, .const⟩ :: st1.env }
  have hXval : digitRunX v < 2 ^ 64 := by
    unfold digitRunX
    exact Nat.mod_lt _ (by decide)
  have hHlt : hval < 2 ^ 64 := by
    have hxlt : digitRunX v < 2 ^ 64 := hXval
    have haddlt :
        (digitRunX v + 0x0606060606060606) % 2 ^ 64 < 2 ^ 64 :=
      Nat.mod_lt _ (by decide)
    have horlt :
        (digitRunX v ||| ((digitRunX v + 0x0606060606060606) % 2 ^ 64)) <
          2 ^ 64 :=
      Nat.or_lt_two_pow hxlt haddlt
    have hand := and_lt_two_pow 64
      (digitRunX v ||| ((digitRunX v + 0x0606060606060606) % 2 ^ 64))
      17361641481138401520 horlt
      (by decide : (17361641481138401520 : Nat) < 2 ^ 64)
    simpa [hval, digitRunH] using hand
  have hLookupParam : Env.lookup stP.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stP, f, digitRunFunc, digitRunProgram, Env.ofParams, Env.lookup]
  have hXRun : runTask p o 97 (.expr stP drXInit) = .ev (.ok xv stP) := by
    refine runTask_expr_evalD p o 97 drXInit stP xv stP ?_ ?_
    · expr_depth
    · have hloc : evalDExpr p stP (.local s100 0 Ty.u64) =
          some (arg, stP) :=
        evalDExpr_local p stP 0 Ty.u64 ⟨0, arg, .const⟩ hLookupParam
      have hlit : evalDExpr p stP
          (.intLit s100 Ty.u64 3472328296227680304) =
          some (.scalar (.int false 64 3472328296227680304), stP) :=
        evalDExpr_intLit p stP Ty.u64 3472328296227680304 _
          (ofIntAt_u64 _ (by decide))
      have hbin := evalDExpr_binop p stP stP stP Ty.u64 .subWrap
        (.local s100 0 Ty.u64)
        (.intLit s100 Ty.u64 3472328296227680304)
        arg (.scalar (.int false 64 3472328296227680304)) xv hloc hlit
        (by
          have h := evalBin_subWrap_64 v 3472328296227680304 hv (by decide)
          simpa [arg, xv, digitRunX] using h)
      simpa [drXInit] using hbin
  have hLookup1 : Env.lookup st1.env 1 = some ⟨1, xv, .const⟩ := by
    simp [st1, stP, f, digitRunFunc, digitRunProgram, Env.ofParams, Env.lookup]
  have hHRun : runTask p o 96 (.expr st1 drHInit) =
      .ev (.ok hvVal st1) := by
    refine runTask_expr_evalD p o 96 drHInit st1 hvVal st1 ?_ ?_
    · expr_depth
    · have hloc1 : evalDExpr p st1 (.local s100 1 Ty.u64) =
          some (xv, st1) :=
        evalDExpr_local p st1 1 Ty.u64 ⟨1, xv, .const⟩ hLookup1
      have hloc1b : evalDExpr p st1 (.local s100 1 Ty.u64) =
          some (xv, st1) :=
        evalDExpr_local p st1 1 Ty.u64 ⟨1, xv, .const⟩ hLookup1
      have hAddLit : evalDExpr p st1
          (.intLit s100 Ty.u64 434041037028460038) =
          some (.scalar (.int false 64 434041037028460038), st1) :=
        evalDExpr_intLit p st1 Ty.u64 434041037028460038 _
          (ofIntAt_u64 _ (by decide))
      let addVal : Val :=
        .scalar (.int false 64
          ((digitRunX v + 0x0606060606060606) % 2 ^ 64))
      have hAddEval : evalDExpr p st1 drAddInit = some (addVal, st1) := by
        have h := evalDExpr_binop p st1 st1 st1 Ty.u64 .addWrap
          (.local s100 1 Ty.u64)
          (.intLit s100 Ty.u64 434041037028460038)
          xv (.scalar (.int false 64 434041037028460038)) addVal
          hloc1 hAddLit
          (by
            have hb := evalBin_addWrap_64 (digitRunX v)
              434041037028460038 hXval (by decide)
            simpa [xv, addVal] using hb)
        simpa [drAddInit] using h
      let orVal : Val :=
        .scalar (.int false 64
          (digitRunX v |||
            ((digitRunX v + 0x0606060606060606) % 2 ^ 64)))
      have hOrEval : evalDExpr p st1 drOrInit = some (orVal, st1) := by
        have h := evalDExpr_binop p st1 st1 st1 Ty.u64 .bitOr
          (.local s100 1 Ty.u64) drAddInit xv addVal orVal
          hloc1b hAddEval
          (by
            have hb := evalBin_bitOr_gen 64
              (digitRunX v)
              ((digitRunX v + 0x0606060606060606) % 2 ^ 64)
            simpa [xv, addVal, orVal] using hb)
        simpa [drOrInit] using h
      have hMaskLit : evalDExpr p st1
          (.intLit s100 Ty.u64 17361641481138401520) =
          some (.scalar (.int false 64 17361641481138401520), st1) :=
        evalDExpr_intLit p st1 Ty.u64 17361641481138401520 _
          (ofIntAt_u64 _ (by decide))
      have hAnd := evalDExpr_binop p st1 st1 st1 Ty.u64 .bitAnd
        drOrInit
        (.intLit s100 Ty.u64 17361641481138401520)
        orVal (.scalar (.int false 64 17361641481138401520)) hvVal
        hOrEval hMaskLit
        (by
          have hb := evalBin_bitAnd_gen 64
            (digitRunX v |||
              ((digitRunX v + 0x0606060606060606) % 2 ^ 64))
            17361641481138401520
          simpa [hvVal, hval, digitRunH, orVal] using hb)
      simpa [drHInit] using hAnd
  have hLookup2 : Env.lookup st2.env 2 = some ⟨2, hvVal, .const⟩ := by
    simp [st2, st1, stP, f, digitRunFunc, digitRunProgram,
      Env.ofParams, Env.lookup]
  have hLookup1St2 : Env.lookup st2.env 1 = some ⟨1, xv, .const⟩ := by
    simp [st2, st1, stP, f, digitRunFunc, digitRunProgram,
      Env.ofParams, Env.lookup]
  have hCondRaw : evalDExpr p st2 drCond =
      some (.scalar (.bool (decide (hval = 0))), st2) := by
    have hloc2 : evalDExpr p st2 (.local s100 2 Ty.u64) =
        some (hvVal, st2) :=
      evalDExpr_local p st2 2 Ty.u64 ⟨2, hvVal, .const⟩ hLookup2
    have hlit0 : evalDExpr p st2 (.intLit s100 Ty.u64 0) =
        some (.scalar (.int false 64 0), st2) :=
      evalDExpr_intLit p st2 Ty.u64 0 _ (ofIntAt_u64 0 (by decide))
    have h := evalDExpr_binop p st2 st2 st2 .bool .eq
      (.local s100 2 Ty.u64) (.intLit s100 Ty.u64 0)
      hvVal (.scalar (.int false 64 0))
      (.scalar (.bool (decide (hval = 0)))) hloc2 hlit0
      (by
        have he := evalBin_eq_u 64 hval 0
        simpa [hvVal] using he)
    simpa [drCond] using h
  have hfbody : f.body = drBody := by
    simpa [f] using digitRunFunc_body
  by_cases hzero : hval = 0
  · let out : Val :=
      .strct digitRunTy
        [("x", xv), ("len", .scalar (.int false 6 8))]
    have hdec : decide (hval = 0) = true := decide_eq_true hzero
    have hCondEval : evalDExpr p st2 drCond =
        some (.scalar (.bool true), st2) := by
      simpa [hdec] using hCondRaw
    have hCondRun : runTask p o 94 (.expr st2 drCond) =
        .ev (.ok (.scalar (.bool true)) st2) := by
      refine runTask_expr_evalD p o 94 drCond st2
        (.scalar (.bool true)) st2 ?_ hCondEval
      expr_depth
    have hField1Eval : evalDExpr p st2 (.local s100 1 Ty.u64) =
        some (xv, st2) :=
      evalDExpr_local p st2 1 Ty.u64 ⟨1, xv, .const⟩ hLookup1St2
    have hField1Run : runTask p o 91 (.expr st2 (.local s100 1 Ty.u64)) =
        .ev (.ok xv st2) := by
      refine runTask_expr_evalD p o 91 (.local s100 1 Ty.u64) st2 xv st2 ?_ hField1Eval
      expr_depth
    have hField2Eval : evalDExpr p st2 (.intLit s100 (.int false 6) 8) =
        some (.scalar (.int false 6 8), st2) :=
      evalDExpr_intLit p st2 (.int false 6) 8 _
        (ofIntAt_u6 8 (by decide))
    have hField2Run : runTask p o 90 (.expr st2 (.intLit s100 (.int false 6) 8)) =
        .ev (.ok (.scalar (.int false 6 8)) st2) := by
      refine runTask_expr_evalD p o 90 (.intLit s100 (.int false 6) 8)
        st2 (.scalar (.int false 6 8)) st2 ?_ hField2Eval
      expr_depth
    have hRetEightExprRun : runTask p o 93 (.expr st2 drRetEightExpr) =
        .ev (.ok out st2) := by
      have h := runTask_expr_structLit2 p o 89 st2 s100 digitRunTy "x" "len"
        (.local s100 1 Ty.u64) (.intLit s100 (.int false 6) 8)
        xv (.scalar (.int false 6 8)) st2 st2 hField1Run hField2Run
      simpa [drRetEightExpr, out] using h
    have hRetEightRun : runTask p o 94 (.stmt st2 drRetEight) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_ret p o 93 st2 s100 drRetEightExpr out st2
        hRetEightExprRun
      simpa [drRetEight] using h
    have hIteRun : runTask p o 95 (.stmt st2 drIte) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_ite_true p o 94 st2 s100 drCond
        drRetEight (.skip s100) (.ex (.returned out st2))
        hCondRun hRetEightRun
      simpa [drIte] using h
    have hSeqRun : runTask p o 96 (.stmt st2 (.seq s100 drIte drRetCtz)) =
        .ex (.returned out st2) :=
      runTask_stmt_seq_returned p o 95 st2 s100 drIte drRetCtz out st2 hIteRun
    have hInnerRun : runTask p o 97 (.stmt st1
        (.decl s100 .const 2 Ty.u64 drHInit
          (.seq s100 drIte drRetCtz))) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_decl p o 96 st1 s100 .const 2 Ty.u64
        drHInit (.seq s100 drIte drRetCtz) hvVal st1
        (.ex (.returned out st2)) hHRun hSeqRun
      exact h
    have hTopRun : runTask p o 98 (.stmt stP drBody) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_decl p o 97 stP s100 .const 1 Ty.u64
        drXInit (.decl s100 .const 2 Ty.u64 drHInit
          (.seq s100 drIte drRetCtz)) xv stP
        (.ex (.returned out st2)) hXRun hInnerRun
      simpa [drBody] using h
    have hBody : runTask p o 98 (.stmt stP f.body) =
        .ex (.returned out st2) := by
      rw [hfbody]
      exact hTopRun
    have hDefers : st2.defers = [] := by simp [st2, st1, stP]
    have hTy : out.hasTy f.ret = true := by
      have hfret : f.ret = digitRunTy := rfl
      rw [hfret]
      simp [out, Val.hasTy, Val.ty?, ty_beq_self]
    obtain ⟨stOut, hrun⟩ := runRaw100_of_body p o f [arg] out st2
      rfl (by simp [p, f, digitRunProgram, digitRunFunc, Program.func?])
      (by simp [f, digitRunFunc]) hBody hDefers hTy
    refine ⟨out, stOut, hrun, ?_⟩
    have hlenEq : digitRunLen v = 8 := by
      have hcond : digitRunH v = 0 := by simpa [hval] using hzero
      unfold digitRunLen
      rw [if_pos hcond]
    simp [out, xv, hlenEq]
  · let out : Val :=
      .strct digitRunTy
        [("x", xv),
         ("len", .scalar (.int false 6
           (ctzNatAux hval 64 / 8)))]
    have hdec : decide (hval = 0) = false := decide_eq_false hzero
    have hCondEval : evalDExpr p st2 drCond =
        some (.scalar (.bool false), st2) := by
      simpa [hdec] using hCondRaw
    have hCondRun : runTask p o 94 (.expr st2 drCond) =
        .ev (.ok (.scalar (.bool false)) st2) := by
      refine runTask_expr_evalD p o 94 drCond st2
        (.scalar (.bool false)) st2 ?_ hCondEval
      expr_depth
    have hSkipRun : runTask p o 94 (.stmt st2 (.skip s100)) =
        .ex (.normal st2) :=
      runTask_stmt_skip p o 93 st2 s100
    have hIteRun : runTask p o 95 (.stmt st2 drIte) =
        .ex (.normal st2) := by
      have h := runTask_stmt_ite_false p o 94 st2 s100 drCond
        drRetEight (.skip s100) (.ex (.normal st2)) hCondRun hSkipRun
      simpa [drIte] using h
    have hCtzArgEval : evalDExpr p st2 (.local s100 2 Ty.u64) =
        some (hvVal, st2) :=
      evalDExpr_local p st2 2 Ty.u64 ⟨2, hvVal, .const⟩ hLookup2
    have hCtzArgRun : runTask p o 88 (.expr st2 (.local s100 2 Ty.u64)) =
        .ev (.ok (.scalar (.int false 64 hval)) st2) := by
      have h := runTask_expr_evalD p o 88 (.local s100 2 Ty.u64)
        st2 hvVal st2 (by expr_depth) hCtzArgEval
      simpa [hvVal] using h
    have hCtzRun : runTask p o 89 (.expr st2 drCtzExpr) =
        .ev (.ok (.scalar (.int false 64 (ctzNatAux hval 64))) st2) := by
      have h := runTask_expr_ctz_u64 p o 88 st2 s100
        (.local s100 2 Ty.u64) hval st2 hCtzArgRun hzero hHlt
      simpa [drCtzExpr] using h
    have hThreeEval : evalDExpr p st2 (.intLit s100 Ty.u64 3) =
        some (.scalar (.int false 64 3), st2) :=
      evalDExpr_intLit p st2 Ty.u64 3 _ (ofIntAt_u64 3 (by decide))
    have hThreeRun : runTask p o 89 (.expr st2 (.intLit s100 Ty.u64 3)) =
        .ev (.ok (.scalar (.int false 64 3)) st2) := by
      refine runTask_expr_evalD p o 89 (.intLit s100 Ty.u64 3)
        st2 (.scalar (.int false 64 3)) st2 ?_ hThreeEval
      expr_depth
    have hShrRun : runTask p o 90 (.expr st2 drLenExpr) =
        .ev (.ok (.scalar (.int false 64 (ctzNatAux hval 64 / 8))) st2) := by
      have h := runTask_expr_binop p o 89 st2 s100 Ty.u64 .shr
        drCtzExpr (.intLit s100 Ty.u64 3)
        (.scalar (.int false 64 (ctzNatAux hval 64)))
        (.scalar (.int false 64 3))
        (.scalar (.int false 64 (ctzNatAux hval 64 / 8)))
        hCtzRun hThreeRun
        (by
          have hb := evalBin_shr_mixed 64 64 (ctzNatAux hval 64) 3 (by decide)
          simpa using hb)
      simpa [drLenExpr] using h
    have hCtzLt : ctzNatAux hval 64 < 64 :=
      ctzNatAux_lt_of_pos_width hval 64 (by omega) hHlt
    have hLenLt6 : ctzNatAux hval 64 / 8 < 2 ^ 6 := by
      rw [show (2 : Nat) ^ 6 = 64 by decide]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hCastRun : runTask p o 91 (.expr st2 drRetCtzLen) =
        .ev (.ok (.scalar (.int false 6 (ctzNatAux hval 64 / 8))) st2) := by
      have h := runTask_expr_cast p o 90 st2 s100 .intCast (.int false 6)
        drLenExpr (.scalar (.int false 64 (ctzNatAux hval 64 / 8)))
        (.scalar (.int false 6 (ctzNatAux hval 64 / 8))) st2 hShrRun
        (evalCast_intCast_u6_u64 (ctzNatAux hval 64 / 8) hLenLt6)
      simpa [drRetCtzLen] using h
    have hField1Eval : evalDExpr p st2 (.local s100 1 Ty.u64) =
        some (xv, st2) :=
      evalDExpr_local p st2 1 Ty.u64 ⟨1, xv, .const⟩ hLookup1St2
    have hField1Run : runTask p o 92 (.expr st2 (.local s100 1 Ty.u64)) =
        .ev (.ok xv st2) := by
      refine runTask_expr_evalD p o 92 (.local s100 1 Ty.u64)
        st2 xv st2 ?_ hField1Eval
      expr_depth
    have hRetCtzExprRun : runTask p o 94 (.expr st2 drRetCtzExpr) =
        .ev (.ok out st2) := by
      have h := runTask_expr_structLit2 p o 90 st2 s100 digitRunTy "x" "len"
        (.local s100 1 Ty.u64) drRetCtzLen xv
        (.scalar (.int false 6 (ctzNatAux hval 64 / 8))) st2 st2
        hField1Run hCastRun
      simpa [drRetCtzExpr, out] using h
    have hRetCtzRun : runTask p o 95 (.stmt st2 drRetCtz) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_ret p o 94 st2 s100 drRetCtzExpr out st2
        hRetCtzExprRun
      simpa [drRetCtz] using h
    have hSeqRun : runTask p o 96 (.stmt st2 (.seq s100 drIte drRetCtz)) =
        .ex (.returned out st2) :=
      runTask_stmt_seq p o 95 st2 s100 drIte drRetCtz st2
        (.ex (.returned out st2)) hIteRun hRetCtzRun
    have hInnerRun : runTask p o 97 (.stmt st1
        (.decl s100 .const 2 Ty.u64 drHInit
          (.seq s100 drIte drRetCtz))) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_decl p o 96 st1 s100 .const 2 Ty.u64
        drHInit (.seq s100 drIte drRetCtz) hvVal st1
        (.ex (.returned out st2)) hHRun hSeqRun
      exact h
    have hTopRun : runTask p o 98 (.stmt stP drBody) =
        .ex (.returned out st2) := by
      have h := runTask_stmt_decl p o 97 stP s100 .const 1 Ty.u64
        drXInit (.decl s100 .const 2 Ty.u64 drHInit
          (.seq s100 drIte drRetCtz)) xv stP
        (.ex (.returned out st2)) hXRun hInnerRun
      simpa [drBody] using h
    have hBody : runTask p o 98 (.stmt stP f.body) =
        .ex (.returned out st2) := by
      rw [hfbody]
      exact hTopRun
    have hDefers : st2.defers = [] := by simp [st2, st1, stP]
    have hTy : out.hasTy f.ret = true := by
      have hfret : f.ret = digitRunTy := rfl
      rw [hfret]
      simp [out, Val.hasTy, Val.ty?, ty_beq_self]
    obtain ⟨stOut, hrun⟩ := runRaw100_of_body p o f [arg] out st2
      rfl (by simp [p, f, digitRunProgram, digitRunFunc, Program.func?])
      (by simp [f, digitRunFunc]) hBody hDefers hTy
    refine ⟨out, stOut, hrun, ?_⟩
    have hne : digitRunH v ≠ 0 := by
      intro hh
      exact hzero (by simpa [hval] using hh)
    have hlenEq : digitRunLen v = ctzNatAux hval 64 / 8 := by
      unfold digitRunLen
      rw [if_neg hne]
    simp [out, xv, hlenEq]

/-! ## digitValue denotation -/

theorem digitValue_program_wf : digitValueProgram.wf = true := by decide

theorem digitValue_program_denotation (x len : Nat)
    (hx : x < 2 ^ 64) (hlen : len ≤ 8) :
    ∃ out st,
      runRaw digitValueProgram ExternOracle.never 100
          [Val.scalar (.int false 64 x), Val.scalar (.int false 6 len)] =
        .ok out st ∧
        out = .scalar (.int false 64 (digitValueModel x len)) := by
  let p := digitValueProgram
  let f := digitValueFunc
  let o := ExternOracle.never
  let xArg : Val := .scalar (.int false 64 x)
  let lenArg : Val := .scalar (.int false 6 len)
  let stP : State :=
    { initialState with env := Env.ofParams f.params [xArg, lenArg], defers := [] }
  let keepVal : Val := .scalar (.int false 64 (digitValueKeep len))
  let st2 : State := { stP with env := ⟨2, keepVal, .const⟩ :: stP.env }
  let shiftVal : Val := .scalar (.int false 6 (digitValueShift len))
  let st3 : State := { st2 with env := ⟨3, shiftVal, .const⟩ :: st2.env }
  let mVal : Val := .scalar (.int false 64 (digitValueM x len))
  let st4 : State := { st3 with env := ⟨4, mVal, .const⟩ :: st3.env }
  let aVal : Val := .scalar (.int false 64 (digitValueA x len))
  let st5 : State := { st4 with env := ⟨5, aVal, .const⟩ :: st4.env }
  let laneVal : Val := .scalar (.int false 64 1095216660735)
  let st6 : State := { st5 with env := ⟨6, laneVal, .const⟩ :: st5.env }
  let tVal : Val := .scalar (.int false 64 (digitValueT x len))
  let st7 : State := { st6 with env := ⟨7, tVal, .const⟩ :: st6.env }
  let outVal : Val := .scalar (.int false 64 (digitValueModel x len))
  have hlen6 : len < 2 ^ 6 := by
    have hpow : (2 : Nat) ^ 6 = 64 := by decide
    omega
  have hKeepLt : digitValueKeep len < 2 ^ 64 := by
    unfold digitValueKeep
    by_cases h8 : len = 8
    · have hpos : 0 < 2 ^ 64 := Nat.two_pow_pos 64
      rw [if_pos h8]
      omega
    · have hlen7 : len ≤ 7 := by omega
      have hpowle : 2 ^ (8 * len) ≤ 2 ^ 56 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h56 : (2 : Nat) ^ 56 < 2 ^ 64 := by decide
      have hlt : 2 ^ (8 * len) < 2 ^ 64 := by omega
      have hpos : 0 < 2 ^ (8 * len) := Nat.two_pow_pos _
      rw [if_neg h8]
      omega
  have hShiftLt64 : digitValueShift len < 64 := by
    unfold digitValueShift
    exact Nat.mod_lt _ (by decide)
  have hShiftLt2p : digitValueShift len < 2 ^ 64 := by omega
  have hMLt : digitValueM x len < 2 ^ 64 := by
    unfold digitValueM
    exact Nat.mod_lt _ (by decide)
  have hALt : digitValueA x len < 2 ^ 64 := by
    unfold digitValueA
    exact Nat.mod_lt _ (by decide)
  have hLaneLt : (1095216660735 : Nat) < 2 ^ 64 := by decide
  have hKeepRun : runTask p o 97 (.expr stP dvKeepInit) =
      .ev (.ok keepVal stP) := by
    refine runTask_expr_evalD p o 97 dvKeepInit stP keepVal stP ?_ ?_
    · expr_depth
    ·
      have hLoc1 : evalDExpr p stP dvLenLocal = some (lenArg, stP) := by
        have h := evalDExpr_local_val p stP 1 dvU6 lenArg ?_
        · simpa [dvLenLocal] using h
        · simp [stP, f, digitValueFunc, digitValueProgram,
            Env.ofParams, Env.lookup]
      have hCondLit : evalDExpr p stP
          (.intLit s100 dvU6 8) =
          some (.scalar (.int false 6 8), stP) :=
        evalDExpr_intLit p stP dvU6 8 _
          (ofIntAt_u6 8 (by decide))
      have hCondRaw : evalDExpr p stP dvKeepCond =
          some (.scalar (.bool (decide (len = 8))), stP) := by
        have h := evalDExpr_binop p stP stP stP .bool .eq
          (.local s100 1 dvU6) (.intLit s100 dvU6 8)
          lenArg (.scalar (.int false 6 8))
          (.scalar (.bool (decide (len = 8)))) hLoc1 hCondLit
          (by
            have he := evalBin_eq_u 6 len 8
            simpa [lenArg] using he)
        simpa [dvKeepCond] using h
      by_cases h8 : len = 8
      · have hdec : decide (len = 8) = true := decide_eq_true h8
        have hCondEval : evalDExpr p stP dvKeepCond =
            some (.scalar (.bool true), stP) := by
          simpa [hdec] using hCondRaw
        have hZeroLit : evalDExpr p stP
            (.intLit s100 Ty.u64 0) =
            some (.scalar (.int false 64 0), stP) :=
          evalDExpr_intLit p stP Ty.u64 0 _ (ofIntAt_u64 0 (by decide))
        have hCastZero : evalDExpr p stP
            (.cast s100 .ascribe Ty.u64 (.intLit s100 Ty.u64 0)) =
            some (.scalar (.int false 64 0), stP) := by
          have h := evalDExpr_cast p stP stP .ascribe Ty.u64
            (.intLit s100 Ty.u64 0)
            (.scalar (.int false 64 0)) (.scalar (.int false 64 0))
            hZeroLit (evalCast_ascribe_u64_u64 0 (by decide))
          simpa using h
        have hThenEval : evalDExpr p stP dvKeepThen =
            some (keepVal, stP) := by
          have h := evalDExpr_unop p stP stP Ty.u64 .bitNot
            (.cast s100 .ascribe Ty.u64 (.intLit s100 Ty.u64 0))
            (.scalar (.int false 64 0))
            (.scalar (.int false 64 (2 ^ 64 - 1)))
            hCastZero
            (by
              have hu := evalUn_bitNot_spec 64 0 (by decide) (by decide)
              simpa using hu)
          have hkeep : digitValueKeep len = 2 ^ 64 - 1 := by
            unfold digitValueKeep
            rw [if_pos h8]
          simpa [dvKeepThen, keepVal, hkeep] using h
        have hIf := evalDExpr_ifE_true p stP stP stP Ty.u64
          dvKeepCond dvKeepThen dvKeepElse keepVal hCondEval hThenEval
        simpa [dvKeepInit] using hIf
      · have hdec : decide (len = 8) = false := decide_eq_false h8
        have hCondEval : evalDExpr p stP dvKeepCond =
            some (.scalar (.bool false), stP) := by
          simpa [hdec] using hCondRaw
        have hlen7 : len ≤ 7 := by omega
        have h8len32 : 8 * len < 2 ^ 32 := by
          have h64 : (64 : Nat) < 2 ^ 32 := by decide
          have hle : 8 * len ≤ 64 := by omega
          omega
        have h8len6 : 8 * len < 2 ^ 6 := by
          have hpow : (2 : Nat) ^ 6 = 64 := by decide
          omega
        have h8len64 : 8 * len < 64 := by omega
        have hLenAsU32 : evalDExpr p stP dvLenAsU32 =
            some (.scalar (.int false 32 len), stP) := by
          have h := evalDExpr_cast p stP stP .ascribe Ty.u32 dvLenLocal
            lenArg (.scalar (.int false 32 len)) hLoc1
            (evalCast_ascribe_u32_u6 len hlen6)
          simpa [dvLenAsU32, lenArg] using h
        have hEight32 : evalDExpr p stP
            (.intLit s100 Ty.u32 8) =
            some (.scalar (.int false 32 8), stP) :=
          evalDExpr_intLit p stP Ty.u32 8 _
            (ofIntAt_u32 8 (by decide))
        have hMul8 : evalDExpr p stP dvKeepLenMul =
            some (.scalar (.int false 32 (8 * len)), stP) := by
          have h := evalDExpr_binop p stP stP stP Ty.u32 .mul
            (.intLit s100 Ty.u32 8) dvLenAsU32
            (.scalar (.int false 32 8)) (.scalar (.int false 32 len))
            (.scalar (.int false 32 (8 * len))) hEight32 hLenAsU32
            (evalBin_mul_u 32 8 len h8len32)
          simpa [dvKeepLenMul] using h
        have hToU6 : evalDExpr p stP dvKeepLenToU6 =
            some (.scalar (.int false 6 (8 * len)), stP) := by
          have h := evalDExpr_cast p stP stP .intCast dvU6 dvKeepLenMul
            (.scalar (.int false 32 (8 * len)))
            (.scalar (.int false 6 (8 * len)))
            hMul8 (evalCast_intCast_u6_u32 (8 * len) h8len6)
          simpa [dvKeepLenToU6] using h
        have hCoerce : evalDExpr p stP dvKeepLenCoerce =
            some (.scalar (.int false 6 (8 * len)), stP) := by
          have h := evalDExpr_cast p stP stP .ascribe dvU6 dvKeepLenToU6
            (.scalar (.int false 6 (8 * len)))
            (.scalar (.int false 6 (8 * len)))
            hToU6 (evalCast_ascribe_u6_u6 (8 * len) h8len6)
          simpa [dvKeepLenCoerce] using h
        have hOneLit : evalDExpr p stP
            (.intLit s100 Ty.u64 1) =
            some (.scalar (.int false 64 1), stP) :=
          evalDExpr_intLit p stP Ty.u64 1 _ (ofIntAt_u64 1 (by decide))
        have hOneCast : evalDExpr p stP dvKeepOne =
            some (.scalar (.int false 64 1), stP) := by
          have h := evalDExpr_cast p stP stP .ascribe Ty.u64
            (.intLit s100 Ty.u64 1)
            (.scalar (.int false 64 1)) (.scalar (.int false 64 1))
            hOneLit (evalCast_ascribe_u64_u64 1 (by decide))
          simpa [dvKeepOne] using h
        have hShlEval0 : evalDExpr p stP dvKeepShl =
            some (.scalar (.int false 64
              ((1 * 2 ^ (8 * len)) % 2 ^ 64)), stP) := by
          have h := evalDExpr_binop p stP stP stP Ty.u64 .shl
            dvKeepOne dvKeepLenCoerce
            (.scalar (.int false 64 1))
            (.scalar (.int false 6 (8 * len)))
            (.scalar (.int false 64
              ((1 * 2 ^ (8 * len)) % 2 ^ 64)))
            hOneCast hCoerce
            (evalBin_shl_mixed 64 6 1 (8 * len) h8len64)
          simpa [dvKeepShl] using h
        have hPowLt : 2 ^ (8 * len) < 2 ^ 64 := by
          have hle : 8 * len ≤ 56 := by omega
          have hpowle : 2 ^ (8 * len) ≤ 2 ^ 56 :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hle
          have h56 : (2 : Nat) ^ 56 < 2 ^ 64 := by decide
          omega
        have hShlVal : ((1 * 2 ^ (8 * len)) % 2 ^ 64) = 2 ^ (8 * len) := by
          simp only [Nat.one_mul]
          exact Nat.mod_eq_of_lt hPowLt
        have hShlEval : evalDExpr p stP dvKeepShl =
            some (.scalar (.int false 64 (2 ^ (8 * len))), stP) := by
          rw [hShlVal] at hShlEval0
          exact hShlEval0
        have hOneLit64 : evalDExpr p stP
            (.intLit s100 Ty.u64 1) =
            some (.scalar (.int false 64 1), stP) :=
          evalDExpr_intLit p stP Ty.u64 1 _ (ofIntAt_u64 1 (by decide))
        have hSubVal : 1 ≤ 2 ^ (8 * len) := by
          have hpos : 0 < 2 ^ (8 * len) := Nat.two_pow_pos _
          omega
        have hElseEval : evalDExpr p stP dvKeepElse =
            some (.scalar (.int false 64 (2 ^ (8 * len) - 1)), stP) := by
          have hsub := evalBin_sub_u 64 (2 ^ (8 * len)) 1 hPowLt hSubVal
          have h := evalDExpr_binop p stP stP stP Ty.u64 .sub
            dvKeepShl (.intLit s100 Ty.u64 1)
            (.scalar (.int false 64 (2 ^ (8 * len))))
            (.scalar (.int false 64 1))
            (.scalar (.int false 64 (2 ^ (8 * len) - 1)))
            hShlEval hOneLit64 hsub
          simpa [dvKeepElse] using h
        have hElseVal : evalDExpr p stP dvKeepElse =
            some (keepVal, stP) := by
          have hkeep : digitValueKeep len = 2 ^ (8 * len) - 1 := by
            unfold digitValueKeep
            rw [if_neg h8]
          simpa [keepVal, hkeep] using hElseEval
        have hIf := evalDExpr_ifE_false p stP stP stP Ty.u64
          dvKeepCond dvKeepThen dvKeepElse keepVal hCondEval hElseVal
        simpa [dvKeepInit] using hIf
  have hShiftRun : runTask p o 96 (.expr st2 dvShiftInit) =
      .ev (.ok shiftVal st2) := by
    refine runTask_expr_evalD p o 96 dvShiftInit st2 shiftVal st2 ?_ ?_
    · expr_depth
    ·
      have hLoc1 : evalDExpr p st2 dvLenLocal = some (lenArg, st2) := by
        have h := evalDExpr_local_val p st2 1 dvU6 lenArg ?_
        · simpa [dvLenLocal] using h
        · simp [st2, stP, f, digitValueFunc, digitValueProgram,
            Env.ofParams, Env.lookup]
      have hLenAsU32 : evalDExpr p st2 dvLenAsU32 =
          some (.scalar (.int false 32 len), st2) := by
        have h := evalDExpr_cast p st2 st2 .ascribe Ty.u32 dvLenLocal
          lenArg (.scalar (.int false 32 len)) hLoc1
          (evalCast_ascribe_u32_u6 len hlen6)
        simpa [dvLenAsU32, lenArg] using h
      have hEight32 : evalDExpr p st2
          (.intLit s100 Ty.u32 8) =
          some (.scalar (.int false 32 8), st2) :=
        evalDExpr_intLit p st2 Ty.u32 8 _
          (ofIntAt_u32 8 (by decide))
      have hEightLt32 : (8 : Nat) < 2 ^ 32 := by decide
      have hSubEval : evalDExpr p st2 dvShiftSub =
          some (.scalar (.int false 32 (8 - len)), st2) := by
        have h := evalDExpr_binop p st2 st2 st2 Ty.u32 .sub
          (.intLit s100 Ty.u32 8) dvLenAsU32
          (.scalar (.int false 32 8)) (.scalar (.int false 32 len))
          (.scalar (.int false 32 (8 - len))) hEight32 hLenAsU32
          (evalBin_sub_u 32 8 len hEightLt32 hlen)
        simpa [dvShiftSub] using h
      have hMulEval : evalDExpr p st2 dvShiftMul =
          some (.scalar (.int false 32 (8 * (8 - len))), st2) := by
        have hprod : 8 * (8 - len) < 2 ^ 32 := by
          have hle : 8 * (8 - len) ≤ 64 := by
            have hsub : 8 - len ≤ 8 := by omega
            omega
          have h64 : (64 : Nat) < 2 ^ 32 := by decide
          omega
        have h := evalDExpr_binop p st2 st2 st2 Ty.u32 .mul
          (.intLit s100 Ty.u32 8) dvShiftSub
          (.scalar (.int false 32 8))
          (.scalar (.int false 32 (8 - len)))
          (.scalar (.int false 32 (8 * (8 - len)))) hEight32 hSubEval
          (evalBin_mul_u 32 8 (8 - len) hprod)
        simpa [dvShiftMul] using h
      have hAndLit : evalDExpr p st2
          (.intLit s100 Ty.u32 63) =
          some (.scalar (.int false 32 63), st2) :=
        evalDExpr_intLit p st2 Ty.u32 63 _
          (ofIntAt_u32 63 (by decide))
      have hAndVal : ((8 * (8 - len)) &&& 63) = digitValueShift len := by
        unfold digitValueShift
        rw [show (63 : Nat) = 2 ^ 6 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod,
          show (2 : Nat) ^ 6 = 64 by decide]
      have hAndEval : evalDExpr p st2 dvShiftAnd =
          some (.scalar (.int false 32 (digitValueShift len)), st2) := by
        have h := evalDExpr_binop p st2 st2 st2 Ty.u32 .bitAnd
          dvShiftMul (.intLit s100 Ty.u32 63)
          (.scalar (.int false 32 (8 * (8 - len))))
          (.scalar (.int false 32 63))
          (.scalar (.int false 32 (digitValueShift len)))
          hMulEval hAndLit
          (by
            have hb := evalBin_bitAnd_gen 32
              (8 * (8 - len)) 63
            simpa [hAndVal] using hb)
        simpa [dvShiftAnd] using h
      have hShiftLt6 : digitValueShift len < 2 ^ 6 := by
        unfold digitValueShift
        rw [show (2 : Nat) ^ 6 = 64 by decide]
        exact Nat.mod_lt _ (by decide)
      have hCast := evalDExpr_cast p st2 st2 .intCast dvU6 dvShiftAnd
        (.scalar (.int false 32 (digitValueShift len)))
        (.scalar (.int false 6 (digitValueShift len)))
        hAndEval (evalCast_intCast_u6_u32 (digitValueShift len) hShiftLt6)
      have h := hCast
      simpa [dvShiftInit, shiftVal] using h
  have hMRun : runTask p o 95 (.expr st3 dvMInit) =
      .ev (.ok mVal st3) := by
    refine runTask_expr_evalD p o 95 dvMInit st3 mVal st3 ?_ ?_
    · expr_depth
    · have hLoc0 : evalDExpr p st3 (.local s100 0 Ty.u64) =
          some (xArg, st3) := by
        apply evalDExpr_local_val
        simp [st3, st2, stP, f, digitValueFunc, digitValueProgram,
          Env.ofParams, Env.lookup]
      have hLoc2 : evalDExpr p st3 (.local s100 2 Ty.u64) =
          some (keepVal, st3) := by
        apply evalDExpr_local_val
        simp [st3, st2, stP, f, digitValueFunc, digitValueProgram,
          Env.ofParams, Env.lookup]
      have hAndEval : evalDExpr p st3 dvKeepAnd =
          some (.scalar (.int false 64
            (x &&& digitValueKeep len)), st3) := by
        have h := evalDExpr_binop p st3 st3 st3 Ty.u64 .bitAnd
          (.local s100 0 Ty.u64) (.local s100 2 Ty.u64)
          xArg keepVal
          (.scalar (.int false 64 (x &&& digitValueKeep len)))
          hLoc0 hLoc2
          (by
            have hb := evalBin_bitAnd_gen 64 x (digitValueKeep len)
            simpa [xArg, keepVal] using hb)
        simpa [dvKeepAnd] using h
      have hLoc3 : evalDExpr p st3 (.local s100 3 dvU6) =
          some (shiftVal, st3) := by
        apply evalDExpr_local_val
        simp [st3, st2, stP, f, digitValueFunc, digitValueProgram,
          Env.ofParams, Env.lookup]
      have hCastShift : evalDExpr p st3 dvShiftAsU64 =
          some (.scalar (.int false 64 (digitValueShift len)), st3) := by
        have h := evalDExpr_cast p st3 st3 .ascribe Ty.u64
          (.local s100 3 dvU6) shiftVal
          (.scalar (.int false 64 (digitValueShift len))) hLoc3
          (evalCast_ascribe_u64_u6 (digitValueShift len) hShiftLt2p)
        simpa [dvShiftAsU64, shiftVal] using h
      have hShl := evalDExpr_binop p st3 st3 st3 Ty.u64 .shl
        dvKeepAnd dvShiftAsU64
        (.scalar (.int false 64 (x &&& digitValueKeep len)))
        (.scalar (.int false 64 (digitValueShift len)))
        mVal hAndEval hCastShift
        (by
          have hb := evalBin_shl_mixed 64 64
            (x &&& digitValueKeep len) (digitValueShift len) hShiftLt64
          simpa [mVal, digitValueM, Nat.shiftLeft_eq] using hb)
      simpa [dvMInit] using hShl
  have hARun : runTask p o 94 (.expr st4 dvAInit) =
      .ev (.ok aVal st4) := by
    refine runTask_expr_evalD p o 94 dvAInit st4 aVal st4 ?_ ?_
    · expr_depth
    · have hLoc4 : evalDExpr p st4 (.local s100 4 Ty.u64) =
          some (mVal, st4) := by
        apply evalDExpr_local_val
        simp [st4, st3, st2, stP, f, digitValueFunc, digitValueProgram,
          Env.ofParams, Env.lookup]
      have hTenLit : evalDExpr p st4
          (.intLit s100 Ty.u64 10) =
          some (.scalar (.int false 64 10), st4) :=
        evalDExpr_intLit p st4 Ty.u64 10 _
          (ofIntAt_u64 10 (by decide))
      have hMulEval : evalDExpr p st4 dvAMul =
          some (.scalar (.int false 64
            ((digitValueM x len * 10) % 2 ^ 64)), st4) := by
        have h := evalDExpr_binop p st4 st4 st4 Ty.u64 .mulWrap
          (.local s100 4 Ty.u64) (.intLit s100 Ty.u64 10)
          mVal (.scalar (.int false 64 10))
          (.scalar (.int false 64
            ((digitValueM x len * 10) % 2 ^ 64)))
          hLoc4 hTenLit
          (by
            have hb := evalBin_mulWrap_64 (digitValueM x len) 10 hMLt (by decide)
            simpa [mVal] using hb)
        simpa [dvAMul] using h
      have hEightLit : evalDExpr p st4
          (.intLit s100 Ty.u64 8) =
          some (.scalar (.int false 64 8), st4) :=
        evalDExpr_intLit p st4 Ty.u64 8 _
          (ofIntAt_u64 8 (by decide))
      have hShrEval : evalDExpr p st4 dvAShr =
          some (.scalar (.int false 64
            (digitValueM x len / 2 ^ 8)), st4) := by
        have h := evalDExpr_binop p st4 st4 st4 Ty.u64 .shr
          (.local s100 4 Ty.u64) (.intLit s100 Ty.u64 8)
          mVal (.scalar (.int false 64 8))
          (.scalar (.int false 64 (digitValueM x len / 2 ^ 8)))
          hLoc4 hEightLit
          (by
            have hb := evalBin_shr_mixed 64 64 (digitValueM x len) 8 (by decide)
            simpa [mVal] using hb)
        simpa [dvAShr] using h
      have hLeftLt :
          (digitValueM x len * 10) % 2 ^ 64 < 2 ^ 64 :=
        Nat.mod_lt _ (by decide)
      have hRightLt : digitValueM x len / 2 ^ 8 < 2 ^ 64 := by
        have hle : digitValueM x len / 2 ^ 8 ≤ digitValueM x len :=
          Nat.div_le_self _ _
        omega
      have hEq : (((digitValueM x len * 10) % 2 ^ 64) +
          (digitValueM x len / 2 ^ 8)) % 2 ^ 64 =
          digitValueA x len := by
        unfold digitValueA
        rw [Nat.shiftRight_eq_div_pow]
        exact add_mod_mod_eq (digitValueM x len * 10)
          (digitValueM x len / 2 ^ 8) (2 ^ 64) hRightLt
      have hAdd := evalDExpr_binop p st4 st4 st4 Ty.u64 .addWrap
        dvAMul dvAShr
        (.scalar (.int false 64 ((digitValueM x len * 10) % 2 ^ 64)))
        (.scalar (.int false 64 (digitValueM x len / 2 ^ 8)))
        aVal hMulEval hShrEval
        (by
          have hb := evalBin_addWrap_64
            ((digitValueM x len * 10) % 2 ^ 64)
            (digitValueM x len / 2 ^ 8) hLeftLt hRightLt
          simpa [aVal, hEq] using hb)
      simpa [dvAInit] using hAdd
  have hLaneRun : runTask p o 93 (.expr st5 dvLaneInit) =
      .ev (.ok laneVal st5) := by
    refine runTask_expr_evalD p o 93 dvLaneInit st5 laneVal st5 ?_ ?_
    · expr_depth
    · have hLit : evalDExpr p st5
        (.intLit s100 Ty.u64 1095216660735) =
        some (.scalar (.int false 64 1095216660735), st5) :=
        evalDExpr_intLit p st5 Ty.u64 1095216660735 _
          (ofIntAt_u64 _ (by decide))
      simpa [dvLaneInit, laneVal] using hLit
  have hTRun : runTask p o 92 (.expr st6 dvTInit) =
      .ev (.ok tVal st6) := by
    refine runTask_expr_evalD p o 92 dvTInit st6 tVal st6 ?_ ?_
    · expr_depth
    · have hLoc5 : evalDExpr p st6 (.local s100 5 Ty.u64) =
          some (aVal, st6) := by
        apply evalDExpr_local_val
        simp [st6, st5, st4, st3, st2, stP, f, digitValueFunc,
          digitValueProgram, Env.ofParams, Env.lookup]
      have hLoc5 : evalDExpr p st6 (.local s100 5 Ty.u64) =
          some (aVal, st6) := by
        apply evalDExpr_local_val
        simp [st6, st5, st4, st3, st2, stP, f, digitValueFunc,
          digitValueProgram, Env.ofParams, Env.lookup]
      have hLoc6 : evalDExpr p st6 (.local s100 6 Ty.u64) =
          some (laneVal, st6) := by
        apply evalDExpr_local_val
        simp [st6, st5, st4, st3, st2, stP, f, digitValueFunc,
          digitValueProgram, Env.ofParams, Env.lookup]
      have hTLaneLeft : evalDExpr p st6 dvTLaneLeft =
          some (.scalar (.int false 64
            (digitValueA x len &&& 1095216660735)), st6) := by
        have h := evalDExpr_binop p st6 st6 st6 Ty.u64 .bitAnd
          (.local s100 5 Ty.u64) (.local s100 6 Ty.u64)
          aVal laneVal
          (.scalar (.int false 64
            (digitValueA x len &&& 1095216660735))) hLoc5 hLoc6
          (by
            have hb := evalBin_bitAnd_gen 64
              (digitValueA x len) 1095216660735
            simpa [aVal, laneVal] using hb)
        simpa [dvTLaneLeft] using h
      have hLeftAndLt :
          (digitValueA x len &&& 1095216660735) < 2 ^ 64 :=
        and_lt_two_pow 64 (digitValueA x len) 1095216660735 hALt hLaneLt
      have hC1Lit : evalDExpr p st6
          (.intLit s100 Ty.u64 4294967296000100) =
          some (.scalar (.int false 64 4294967296000100), st6) :=
        evalDExpr_intLit p st6 Ty.u64 4294967296000100 _
          (ofIntAt_u64 _ (by decide))
      have hTLeft : evalDExpr p st6 dvTLeft =
          some (.scalar (.int false 64
            (((digitValueA x len &&& 1095216660735) *
              4294967296000100) % 2 ^ 64)), st6) := by
        have h := evalDExpr_binop p st6 st6 st6 Ty.u64 .mulWrap
          dvTLaneLeft (.intLit s100 Ty.u64 4294967296000100)
          (.scalar (.int false 64
            (digitValueA x len &&& 1095216660735)))
          (.scalar (.int false 64 4294967296000100))
          (.scalar (.int false 64
            (((digitValueA x len &&& 1095216660735) *
              4294967296000100) % 2 ^ 64)))
          hTLaneLeft hC1Lit
          (evalBin_mulWrap_64
            (digitValueA x len &&& 1095216660735)
            4294967296000100 hLeftAndLt (by decide))
        simpa [dvTLeft] using h
      have hShr16Lit : evalDExpr p st6
          (.intLit s100 Ty.u64 16) =
          some (.scalar (.int false 64 16), st6) :=
        evalDExpr_intLit p st6 Ty.u64 16 _
          (ofIntAt_u64 16 (by decide))
      have hTShr16 : evalDExpr p st6 dvTShr16 =
          some (.scalar (.int false 64
            (digitValueA x len / 2 ^ 16)), st6) := by
        have h := evalDExpr_binop p st6 st6 st6 Ty.u64 .shr
          (.local s100 5 Ty.u64) (.intLit s100 Ty.u64 16)
          aVal (.scalar (.int false 64 16))
          (.scalar (.int false 64 (digitValueA x len / 2 ^ 16)))
          hLoc5 hShr16Lit
          (by
            have hb := evalBin_shr_mixed 64 64
              (digitValueA x len) 16 (by decide)
            simpa [aVal] using hb)
        simpa [dvTShr16] using h
      have hTLaneRight : evalDExpr p st6 dvTLaneRight =
          some (.scalar (.int false 64
            ((digitValueA x len / 2 ^ 16) &&& 1095216660735)), st6) := by
        have h := evalDExpr_binop p st6 st6 st6 Ty.u64 .bitAnd
          dvTShr16 (.local s100 6 Ty.u64)
          (.scalar (.int false 64 (digitValueA x len / 2 ^ 16)))
          laneVal
          (.scalar (.int false 64
            ((digitValueA x len / 2 ^ 16) &&& 1095216660735)))
          hTShr16 hLoc6
          (by
            have hb := evalBin_bitAnd_gen 64
              (digitValueA x len / 2 ^ 16) 1095216660735
            simpa [laneVal] using hb)
        simpa [dvTLaneRight] using h
      have hShrLt : digitValueA x len / 2 ^ 16 < 2 ^ 64 := by
        have hle : digitValueA x len / 2 ^ 16 ≤ digitValueA x len :=
          Nat.div_le_self _ _
        omega
      have hRightAndLt :
          ((digitValueA x len / 2 ^ 16) &&& 1095216660735) < 2 ^ 64 :=
        and_lt_two_pow 64 (digitValueA x len / 2 ^ 16) 1095216660735
          hShrLt hLaneLt
      have hC2Lit : evalDExpr p st6
          (.intLit s100 Ty.u64 42949672960001) =
          some (.scalar (.int false 64 42949672960001), st6) :=
        evalDExpr_intLit p st6 Ty.u64 42949672960001 _
          (ofIntAt_u64 _ (by decide))
      have hTRight : evalDExpr p st6 dvTRight =
          some (.scalar (.int false 64
            ((((digitValueA x len / 2 ^ 16) &&& 1095216660735) *
              42949672960001) % 2 ^ 64)), st6) := by
        have h := evalDExpr_binop p st6 st6 st6 Ty.u64 .mulWrap
          dvTLaneRight (.intLit s100 Ty.u64 42949672960001)
          (.scalar (.int false 64
            ((digitValueA x len / 2 ^ 16) &&& 1095216660735)))
          (.scalar (.int false 64 42949672960001))
          (.scalar (.int false 64
            ((((digitValueA x len / 2 ^ 16) &&& 1095216660735) *
              42949672960001) % 2 ^ 64)))
          hTLaneRight hC2Lit
          (evalBin_mulWrap_64
            ((digitValueA x len / 2 ^ 16) &&& 1095216660735)
            42949672960001 hRightAndLt (by decide))
        simpa [dvTRight] using h
      have hLeftProdLt :
          (((digitValueA x len &&& 1095216660735) *
            4294967296000100) % 2 ^ 64) < 2 ^ 64 :=
        Nat.mod_lt _ (by decide)
      have hRightProdLt :
          ((((digitValueA x len / 2 ^ 16) &&& 1095216660735) *
            42949672960001) % 2 ^ 64) < 2 ^ 64 :=
        Nat.mod_lt _ (by decide)
      have hAdd := evalDExpr_binop p st6 st6 st6 Ty.u64 .addWrap
        dvTLeft dvTRight
        (.scalar (.int false 64
          (((digitValueA x len &&& 1095216660735) *
            4294967296000100) % 2 ^ 64)))
        (.scalar (.int false 64
          ((((digitValueA x len / 2 ^ 16) &&& 1095216660735) *
            42949672960001) % 2 ^ 64)))
        tVal hTLeft hTRight
        (by
          have hb := evalBin_addWrap_64
            (((digitValueA x len &&& 1095216660735) *
              4294967296000100) % 2 ^ 64)
            ((((digitValueA x len / 2 ^ 16) &&& 1095216660735) *
              42949672960001) % 2 ^ 64)
            hLeftProdLt hRightProdLt
          simpa [tVal, digitValueT, Nat.shiftRight_eq_div_pow] using hb)
      simpa [dvTInit] using hAdd
  have hRetRun : runTask p o 91 (.expr st7 dvRetExpr) =
      .ev (.ok outVal st7) := by
    refine runTask_expr_evalD p o 91 dvRetExpr st7 outVal st7 ?_ ?_
    · expr_depth
    · have hLoc7 : evalDExpr p st7 (.local s100 7 Ty.u64) =
          some (tVal, st7) := by
        apply evalDExpr_local_val
        simp [st7, st6, st5, st4, st3, st2, stP, f, digitValueFunc,
          digitValueProgram, Env.ofParams, Env.lookup]
      have hLit32 : evalDExpr p st7
          (.intLit s100 Ty.u64 32) =
          some (.scalar (.int false 64 32), st7) :=
        evalDExpr_intLit p st7 Ty.u64 32 _
          (ofIntAt_u64 32 (by decide))
      have hShr := evalDExpr_binop p st7 st7 st7 Ty.u64 .shr
        (.local s100 7 Ty.u64) (.intLit s100 Ty.u64 32)
        tVal (.scalar (.int false 64 32))
        outVal hLoc7 hLit32
        (by
          have hb := evalBin_shr_mixed 64 64 (digitValueT x len) 32 (by decide)
          simpa [tVal, outVal, digitValueModel, Nat.shiftRight_eq_div_pow] using hb)
      simpa [dvRetExpr] using hShr
  have hRetRun9 : runTask p o 92 (.stmt st7 (.ret s100 dvRetExpr)) =
      .ex (.returned outVal st7) :=
    runTask_stmt_ret p o 91 st7 s100 dvRetExpr outVal st7 hRetRun
  have hDecl7Run : runTask p o 93 (.stmt st6
      (.decl s100 .const 7 Ty.u64 dvTInit (.ret s100 dvRetExpr))) =
      .ex (.returned outVal st7) := by
    have h := runTask_stmt_decl p o 92 st6 s100 .const 7 Ty.u64
      dvTInit (.ret s100 dvRetExpr) tVal st6
      (.ex (.returned outVal st7)) hTRun hRetRun9
    exact h
  have hDecl6Run : runTask p o 94 (.stmt st5
      (.decl s100 .const 6 Ty.u64 dvLaneInit
        (.decl s100 .const 7 Ty.u64 dvTInit (.ret s100 dvRetExpr)))) =
      .ex (.returned outVal st7) :=
    runTask_stmt_decl p o 93 st5 s100 .const 6 Ty.u64
      dvLaneInit
      (.decl s100 .const 7 Ty.u64 dvTInit (.ret s100 dvRetExpr))
      laneVal st5 (.ex (.returned outVal st7)) hLaneRun
      (by
        have hst6 : { st5 with env := ⟨6, laneVal, .const⟩ :: st5.env } =
            st6 := rfl
        rw [hst6]
        exact hDecl7Run)
  have hDecl5Run : runTask p o 95 (.stmt st4
      (.decl s100 .const 5 Ty.u64 dvAInit
        (.decl s100 .const 6 Ty.u64 dvLaneInit
          (.decl s100 .const 7 Ty.u64 dvTInit
            (.ret s100 dvRetExpr))))) =
      .ex (.returned outVal st7) :=
    runTask_stmt_decl p o 94 st4 s100 .const 5 Ty.u64
      dvAInit
      (.decl s100 .const 6 Ty.u64 dvLaneInit
        (.decl s100 .const 7 Ty.u64 dvTInit (.ret s100 dvRetExpr)))
      aVal st4 (.ex (.returned outVal st7)) hARun
      (by
        have hst5 : { st4 with env := ⟨5, aVal, .const⟩ :: st4.env } =
            st5 := rfl
        rw [hst5]
        exact hDecl6Run)
  have hDecl4Run : runTask p o 96 (.stmt st3
      (.decl s100 .const 4 Ty.u64 dvMInit
        (.decl s100 .const 5 Ty.u64 dvAInit
          (.decl s100 .const 6 Ty.u64 dvLaneInit
            (.decl s100 .const 7 Ty.u64 dvTInit
              (.ret s100 dvRetExpr)))))) =
      .ex (.returned outVal st7) :=
    runTask_stmt_decl p o 95 st3 s100 .const 4 Ty.u64
      dvMInit
      (.decl s100 .const 5 Ty.u64 dvAInit
        (.decl s100 .const 6 Ty.u64 dvLaneInit
          (.decl s100 .const 7 Ty.u64 dvTInit (.ret s100 dvRetExpr))))
      mVal st3 (.ex (.returned outVal st7)) hMRun
      (by
        have hst4 : { st3 with env := ⟨4, mVal, .const⟩ :: st3.env } =
            st4 := rfl
        rw [hst4]
        exact hDecl5Run)
  have hDecl3Run : runTask p o 97 (.stmt st2
      (.decl s100 .const 3 dvU6 dvShiftInit
        (.decl s100 .const 4 Ty.u64 dvMInit
          (.decl s100 .const 5 Ty.u64 dvAInit
            (.decl s100 .const 6 Ty.u64 dvLaneInit
              (.decl s100 .const 7 Ty.u64 dvTInit
                (.ret s100 dvRetExpr))))))) =
      .ex (.returned outVal st7) :=
    runTask_stmt_decl p o 96 st2 s100 .const 3 dvU6
      dvShiftInit
      (.decl s100 .const 4 Ty.u64 dvMInit
        (.decl s100 .const 5 Ty.u64 dvAInit
          (.decl s100 .const 6 Ty.u64 dvLaneInit
            (.decl s100 .const 7 Ty.u64 dvTInit (.ret s100 dvRetExpr)))))
      shiftVal st2 (.ex (.returned outVal st7)) hShiftRun
      (by
        have hst3 : { st2 with env := ⟨3, shiftVal, .const⟩ :: st2.env } =
            st3 := rfl
        rw [hst3]
        exact hDecl4Run)
  have hTopRun : runTask p o 98 (.stmt stP dvBody) =
      .ex (.returned outVal st7) :=
    runTask_stmt_decl p o 97 stP s100 .const 2 Ty.u64
      dvKeepInit
      (.decl s100 .const 3 dvU6 dvShiftInit
        (.decl s100 .const 4 Ty.u64 dvMInit
          (.decl s100 .const 5 Ty.u64 dvAInit
            (.decl s100 .const 6 Ty.u64 dvLaneInit
              (.decl s100 .const 7 Ty.u64 dvTInit
                (.ret s100 dvRetExpr))))))
      keepVal stP (.ex (.returned outVal st7)) hKeepRun
      (by
        have hst2 : { stP with env := ⟨2, keepVal, .const⟩ :: stP.env } =
            st2 := rfl
        rw [hst2]
        exact hDecl3Run)
  have hfbody : f.body = dvBody := by
    simpa [f] using digitValueFunc_body
  have hBody : runTask p o 98 (.stmt stP f.body) =
      .ex (.returned outVal st7) := by
    rw [hfbody]
    exact hTopRun
  have hDefers : st7.defers = [] := by
    simp [st7, st6, st5, st4, st3, st2, stP]
  have hTy : outVal.hasTy f.ret = true := by
    have hfret : f.ret = Ty.u64 := rfl
    rw [hfret]
    simp [outVal, Val.hasTy, Val.ty?, ty_beq_self]
  obtain ⟨stOut, hrun⟩ := runRaw100_of_body p o f [xArg, lenArg] outVal st7
    rfl (by simp [p, f, digitValueProgram, digitValueFunc, Program.func?])
    (by simp [f, digitValueFunc]) hBody hDefers hTy
  exact ⟨outVal, stOut, hrun, rfl⟩

/-! ## Witnesses -/

theorem witness_digitRun_all_digits :
    digitRunX 0x3030303030303030 = 0 ∧
      digitRunLen 0x3030303030303030 = 8 := by decide

theorem witness_digitRun_nondigit :
    digitRunX 0x3A30303030303030 = 0x0A00000000000000 ∧
      digitRunLen 0x3A30303030303030 = 7 := by decide

theorem witness_digitValue_zero :
    digitValueModel 0 1 = 0 := by decide

theorem witness_digitValue_one :
    digitValueModel 1 1 = 1 := by decide

theorem witness_digitValue_len8 :
    digitValueModel 1 8 = 10000000 := by decide

end Zjson.Theory.ZigSubset.SourceClosure
