/-
The Z0 program for the shipped parser predicate
`isNoncharacter` (`python/src/zigolean_fused_ext.zig:102-104`). The predicate
tests the noncharacter range `0xFDD0..0xFDEF` and the low-sixteen-bit mask
`cp & 0xFFFE == 0xFFFE`. `Encoded.lean` checks that parsing the exact source
slice with the repository parser and encoding its AST yields this program;
source text and the recorded line range are checked in `SourceClosure.Checks`,
and the recorded digest is verified out of band. The equivalence with
`LeanLLVM.JSON.IsNoncharacter` is a proved theorem, not an assumption.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import LeanLLVM.JSON.Bytes

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-- Exact source text of `isNoncharacter`
(`python/src/zigolean_fused_ext.zig:102-104`). -/
def isNoncharacterSourceText : String :=
  "fn isNoncharacter(cp: u32) bool {\n" ++
  "    return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;\n" ++
  "}\n"

/-- A source span used by the transcribed nodes. -/
private def srcSpan (a b : Nat) : Span := ⟨a, b⟩

private abbrev s100 : Span := srcSpan 0 100

/-- `isNoncharacter(cp: u32) bool` transcribed to Z0. -/
def isNoncharacterFunc : Func :=
  let s := srcSpan 0 100
  { span := s
    id := 0
    params := [⟨srcSpan 0 8, 0, Ty.u32⟩]
    ret := .bool
    body :=
      .ret s
        (.binop s .bool .or
          (.binop s .bool .and
            (.binop s .bool .ge
              (.local s 0 Ty.u32)
              (.intLit s Ty.u32 0xFDD0))
            (.binop s .bool .le
              (.local s 0 Ty.u32)
              (.intLit s Ty.u32 0xFDEF)))
          (.binop s .bool .eq
            (.binop s Ty.u32 .bitAnd
              (.local s 0 Ty.u32)
              (.intLit s Ty.u32 0xFFFE))
            (.intLit s Ty.u32 0xFFFE))) }

/-- The complete Z0 program for `isNoncharacter`. -/
def isNoncharacterProgram : Program :=
  { funcs := [isNoncharacterFunc]
    externs := []
    asserts := []
    entry := 0
    layout := []
    globals := [] }

private theorem mask_bit_fffe (i : Nat) (hi0 : i ≠ 0) (hi : i < 16) :
    (0xFFFE : Nat).testBit i = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hdiv : (0xFFFE : Nat) / 2 = 0x7FFF := by decide
  have hpow : (0x7FFF : Nat) = 2 ^ 15 - 1 := by decide
  rw [Nat.testBit_succ, hdiv, hpow, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

private theorem mask_bit_ffff (i : Nat) (hi : i < 16) :
    (0xFFFF : Nat).testBit i = true := by
  have hpow : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
  rw [hpow, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem low16_and_fffe (r : Nat) (hr : r < 2 ^ 16) :
    (r &&& 0xFFFE = 0xFFFE) ↔ (r = 0xFFFE ∨ r = 0xFFFF) := by
  constructor
  · intro h
    by_cases p0 : r.testBit 0 = true
    · right
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases h0 : i = 0
      · subst h0; simpa using p0
      · by_cases hi : i < 16
        · have hmask := mask_bit_fffe i h0 hi
          have hreq := congrArg (fun x => x.testBit i) h
          simp only [Nat.testBit_and, hmask, Bool.and_true] at hreq
          rw [hreq, mask_bit_ffff i hi]
        · have hrf : r.testBit i = false := by
            apply Nat.testBit_lt_two_pow
            calc r < 2 ^ 16 := hr
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
          have htf : (0xFFFF : Nat).testBit i = false := by
            apply Nat.testBit_lt_two_pow
            calc (0xFFFF : Nat) < 2 ^ 16 := by decide
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
          rw [hrf, htf]
    · left
      have pf : r.testBit 0 = false := by
        cases hh : r.testBit 0 <;> simp_all
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases h0 : i = 0
      · subst h0
        have hmask : (0xFFFE : Nat).testBit 0 = false := by decide
        rw [pf, hmask]
      · by_cases hi : i < 16
        · have hmask := mask_bit_fffe i h0 hi
          have hreq := congrArg (fun x => x.testBit i) h
          simp only [Nat.testBit_and, hmask, Bool.and_true] at hreq
          rw [hreq, hmask]
        · have hrf : r.testBit i = false := by
            apply Nat.testBit_lt_two_pow
            calc r < 2 ^ 16 := hr
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
          have htf : (0xFFFE : Nat).testBit i = false := by
            apply Nat.testBit_lt_two_pow
            calc (0xFFFE : Nat) < 2 ^ 16 := by decide
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
          rw [hrf, htf]
  · intro h
    rcases h with h | h <;> subst h <;> decide

/-- The low-sixteen-bit mask `n &&& 0xFFFE == 0xFFFE` selects exactly the two
remainders `0xFFFE` and `0xFFFF` modulo `0x10000`. -/
theorem and_fffe_eq_iff (n : Nat) :
    (n &&& 0xFFFE = 0xFFFE) ↔
      (n % 0x10000 = 0xFFFE ∨ n % 0x10000 = 0xFFFF) := by
  have h1 : (n &&& 0xFFFE) < 2 ^ 16 := by
    have h := Nat.and_lt_two_pow n (y := 0xFFFE) (n := 16) (by decide)
    simpa using h
  have h2 : (n &&& 0xFFFE) % 2 ^ 16 = (n % 2 ^ 16) &&& 0xFFFE := by
    have h := Nat.and_mod_two_pow (a := n) (b := 0xFFFE) (n := 16)
    simpa using h
  have h3 : n &&& 0xFFFE = (n % 2 ^ 16) &&& 0xFFFE := by
    have hlt := Nat.mod_eq_of_lt h1
    rw [← hlt, h2]
  have h4 : (0x10000 : Nat) = 2 ^ 16 := by decide
  rw [h4, h3, low16_and_fffe (n % 2 ^ 16) (Nat.mod_lt _ (by decide : 0 < 2 ^ 16))]

/-- The transcribed boolean expression over `Bool` is the Lean model
predicate `LeanLLVM.JSON.IsNoncharacter`. -/
theorem isNoncharacter_bridge (n : Nat) :
    LeanLLVM.JSON.IsNoncharacter n =
      ((decide (0xFDD0 ≤ n) && decide (n ≤ 0xFDEF)) ||
        decide (n &&& 0xFFFE = 0xFFFE)) := by
  unfold LeanLLVM.JSON.IsNoncharacter
  have hdec : decide (n &&& 0xFFFE = 0xFFFE) =
      (decide (n % 0x10000 = 0xFFFE) || decide (n % 0x10000 = 0xFFFF)) := by
    by_cases h : n &&& 0xFFFE = 0xFFFE
    · have h' : n % 0x10000 = 0xFFFE ∨ n % 0x10000 = 0xFFFF :=
        (and_fffe_eq_iff n).mp h
      rw [decide_eq_true h]
      rcases h' with h1 | h2
      · rw [decide_eq_true h1]
        simp
      · rw [decide_eq_true h2]
        simp
    · have hne : ¬ (n % 0x10000 = 0xFFFE ∨ n % 0x10000 = 0xFFFF) :=
        fun hh => h ((and_fffe_eq_iff n).mpr hh)
      have hne1 : ¬ (n % 0x10000 = 0xFFFE) := fun hh => hne (Or.inl hh)
      have hne2 : ¬ (n % 0x10000 = 0xFFFF) := fun hh => hne (Or.inr hh)
      rw [decide_eq_false h, decide_eq_false hne1, decide_eq_false hne2]
      rfl
  rw [hdec]
  simp [Bool.or_assoc]

/-- The transcribed parser predicate program is admitted by `Program.wf`. -/
theorem isNoncharacter_program_wf :
    isNoncharacterProgram.wf = true := by
  decide

private theorem ofIntAt_u32 (n : Nat) (hn : n < 2 ^ 32) :
    Val.ofIntAt? Ty.u32 n = some (.scalar (.int false 32 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, hn]

private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true := by
      change Val.eq (Val.scalar (.int false w x))
        (Val.scalar (.int false w x)) = true
      exact Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem evalBin_ge_u32 (a b : Nat) :
    evalBin .ge (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_le_u32 (a b : Nat) :
    evalBin .le (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (a ≤ b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_and_bool (a b : Bool) :
    evalBin .and (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a && b))) := by
  simp [evalBin, Val.asBool?]

private theorem evalBin_or_bool (a b : Bool) :
    evalBin .or (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a || b))) := by
  simp [evalBin, Val.asBool?]

private theorem evalBin_bitAnd_u32 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_eq_u32 (a b : Nat) :
    evalBin .eq (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

/-- The transcribed parser predicate program denotes
`LeanLLVM.JSON.IsNoncharacter` for every `u32` code point. -/
theorem isNoncharacter_program_denotation (cp : Nat) (hcp : cp < 2 ^ 32) :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 cp)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter cp)) := by
  let p : Program := isNoncharacterProgram
  let o : ExternOracle := ExternOracle.never
  let vcp : Val := .scalar (.int false 32 cp)
  let penv : Env := Env.ofParams isNoncharacterFunc.params [vcp]
  let stP : State := { initialState with env := penv, defers := [] }
  have hlookup : Env.lookup stP.env 0 = some ⟨0, vcp, .const⟩ := by
    simp [stP, penv, isNoncharacterFunc, Env.ofParams, Env.lookup]
  let eLocal : Expr := .local s100 0 Ty.u32
  let eFDD0 : Expr := .intLit s100 Ty.u32 0xFDD0
  let eFDEF : Expr := .intLit s100 Ty.u32 0xFDEF
  let eFFFE : Expr := .intLit s100 Ty.u32 0xFFFE
  let eGe : Expr := .binop s100 .bool .ge eLocal eFDD0
  let eLe : Expr := .binop s100 .bool .le eLocal eFDEF
  let eAnd : Expr := .binop s100 .bool .and eGe eLe
  let eBitAnd : Expr := .binop s100 Ty.u32 .bitAnd eLocal eFFFE
  let eEq : Expr := .binop s100 .bool .eq eBitAnd eFFFE
  let eOr : Expr := .binop s100 .bool .or eAnd eEq
  have hbodyExpr : isNoncharacterFunc.body = .ret s100 eOr := rfl
  let vFDD0 : Val := .scalar (.int false 32 0xFDD0)
  let vFDEF : Val := .scalar (.int false 32 0xFDEF)
  let vFFFE : Val := .scalar (.int false 32 0xFFFE)
  let vGe : Val := .scalar (.bool (decide (0xFDD0 ≤ cp)))
  let vLe : Val := .scalar (.bool (decide (cp ≤ 0xFDEF)))
  let vAnd : Val :=
    .scalar (.bool (decide (0xFDD0 ≤ cp) && decide (cp ≤ 0xFDEF)))
  let vBits : Val := .scalar (.int false 32 (cp &&& 0xFFFE))
  let vEq : Val := .scalar (.bool (decide (cp &&& 0xFFFE = 0xFFFE)))
  let vOut : Val :=
    .scalar (.bool ((decide (0xFDD0 ≤ cp) && decide (cp ≤ 0xFDEF)) ||
      decide (cp &&& 0xFFFE = 0xFFFE)))
  have hFDD0val : Val.ofIntAt? Ty.u32 0xFDD0 = some vFDD0 :=
    ofIntAt_u32 0xFDD0 (by decide)
  have hFDEFval : Val.ofIntAt? Ty.u32 0xFDEF = some vFDEF :=
    ofIntAt_u32 0xFDEF (by decide)
  have hFFFEval : Val.ofIntAt? Ty.u32 0xFFFE = some vFFFE :=
    ofIntAt_u32 0xFFFE (by decide)
  have hLocal26 : runTask p o 26 (.expr stP eLocal) = .ev (.ok vcp stP) :=
    runTask_expr_local p o 25 stP s100 0 Ty.u32 ⟨0, vcp, .const⟩ hlookup
  have hFDD0_26 : runTask p o 26 (.expr stP eFDD0) = .ev (.ok vFDD0 stP) :=
    runTask_expr_intLit p o 25 stP s100 Ty.u32 0xFDD0 vFDD0 hFDD0val
  have hFDEF_26 : runTask p o 26 (.expr stP eFDEF) = .ev (.ok vFDEF stP) :=
    runTask_expr_intLit p o 25 stP s100 Ty.u32 0xFDEF vFDEF hFDEFval
  have hFFFE_26 : runTask p o 26 (.expr stP eFFFE) = .ev (.ok vFFFE stP) :=
    runTask_expr_intLit p o 25 stP s100 Ty.u32 0xFFFE vFFFE hFFFEval
  have hFFFE_27 : runTask p o 27 (.expr stP eFFFE) = .ev (.ok vFFFE stP) :=
    runTask_expr_intLit p o 26 stP s100 Ty.u32 0xFFFE vFFFE hFFFEval
  have hGe27 : runTask p o 27 (.expr stP eGe) = .ev (.ok vGe stP) :=
    runTask_expr_binop p o 26 stP s100 .bool .ge eLocal eFDD0
      vcp vFDD0 vGe hLocal26 hFDD0_26 (evalBin_ge_u32 cp 0xFDD0)
  have hLe27 : runTask p o 27 (.expr stP eLe) = .ev (.ok vLe stP) :=
    runTask_expr_binop p o 26 stP s100 .bool .le eLocal eFDEF
      vcp vFDEF vLe hLocal26 hFDEF_26 (evalBin_le_u32 cp 0xFDEF)
  have hAnd28 : runTask p o 28 (.expr stP eAnd) = .ev (.ok vAnd stP) :=
    runTask_expr_binop p o 27 stP s100 .bool .and eGe eLe
      vGe vLe vAnd hGe27 hLe27 (evalBin_and_bool _ _)
  have hBitAnd27 : runTask p o 27 (.expr stP eBitAnd) =
      .ev (.ok vBits stP) :=
    runTask_expr_binop p o 26 stP s100 Ty.u32 .bitAnd eLocal eFFFE
      vcp vFFFE vBits hLocal26 hFFFE_26 (evalBin_bitAnd_u32 cp 0xFFFE)
  have hEq28 : runTask p o 28 (.expr stP eEq) = .ev (.ok vEq stP) :=
    runTask_expr_binop p o 27 stP s100 .bool .eq eBitAnd eFFFE
      vBits vFFFE vEq hBitAnd27 hFFFE_27 (evalBin_eq_u32 _ _)
  have hOr29 : runTask p o 29 (.expr stP eOr) = .ev (.ok vOut stP) :=
    runTask_expr_binop p o 28 stP s100 .bool .or eAnd eEq
      vAnd vEq vOut hAnd28 hEq28 (evalBin_or_bool _ _)
  have hRet30 : runTask p o 30
      (.stmt stP (.ret s100 eOr)) = .ex (.returned vOut stP) := by
    exact runTask_stmt_ret p o 29 stP s100 eOr vOut stP hOr29
  have hBlock31 : runTask p o 31
      (.stmt stP (Stmt.block isNoncharacterFunc.span isNoncharacterFunc.body))
      = .ex (.returned vOut stP) := by
    have hb : runTask p o 30
        (.stmt { stP with defers := [] } isNoncharacterFunc.body)
        = .ex (.returned vOut stP) := by
      rw [hbodyExpr]
      exact hRet30
    have hd : stP.defers = [] := rfl
    have hres := runTask_stmt_block_returned p o 29 stP
      isNoncharacterFunc.span isNoncharacterFunc.body vOut stP hb hd
    simpa [stP] using hres
  have hCall32 : runTask p o 32 (.call 0 [vcp] initialState) =
      .run (.ok vOut
        { stP with env := initialState.env, defers := initialState.defers }) := by
    have hfunc : p.func? 0 = some isNoncharacterFunc := by
      simp [p, isNoncharacterProgram, isNoncharacterFunc, Program.func?]
    have hlen : [vcp].length = isNoncharacterFunc.params.length := by
      simp [isNoncharacterFunc]
    have hty : vOut.hasTy isNoncharacterFunc.ret = true := by
      simp [vOut, Val.hasTy, Val.ty?, isNoncharacterFunc, ty_beq_self]
    exact runTask_call_returned p o 31 0 [vcp] initialState
      isNoncharacterFunc vOut stP hfunc hlen (by simpa [stP] using hBlock31) hty
  have hrun : runRaw isNoncharacterProgram ExternOracle.never 32 [vcp] =
      .ok vOut
        { stP with env := initialState.env, defers := initialState.defers } := by
    have hentry : isNoncharacterProgram.entry = 0 := rfl
    have hCall32' : runTask isNoncharacterProgram ExternOracle.never 32
        (.call 0 [vcp] initialState) =
        .run (.ok vOut
          { stP with env := initialState.env, defers := initialState.defers }) := by
      simpa [p, o] using hCall32
    simp only [runRaw, call, hentry]
    rw [hCall32']
    rfl
  refine ⟨vOut,
    { stP with env := initialState.env, defers := initialState.defers }, ?_, ?_⟩
  · exact hrun
  · simp [vOut]
    rw [← isNoncharacter_bridge cp]

end Zjson.Theory.ZigSubset.SourceClosure
