/-
Source denotation of the shipped `sink.rejectOf` slice
(`python/src/zigolean_sink.zig:226-246`): the switch expression maps the walk
reason bit pattern to the `Reject` constructor number, with the six globals
from `sink:78-82` and `sink:86-102` and `else => reject_none`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-- Source-level result of `rejectOf(r: c_int) u64`, where `r` is the 32-bit
bit pattern of the `c_int` argument. All switch constants are positive 1..16;
a negative `c_int` pattern (>= 2^31) matches no arm and takes `else`. -/
def rejectOfModel (r : Nat) : Nat :=
  if r = 16 then 9
  else if 1 ≤ r ∧ r ≤ 8 then r
  else if 9 ≤ r ∧ r ≤ 15 then r + 1
  else 0

private abbrev sp : Span := ⟨0, 100⟩

private theorem pat_intExact_matches (r n : Nat) :
    Pat.matches (.intExact n) (Val.scalar (.int true 32 r)) = decide (r = n) := by
  simp [Pat.matches, Val.asNat?]

private theorem decide_false_of_not (p : Prop) [Decidable p] (h : ¬ p) :
    decide p = false := by
  cases hb : decide p with
  | false => rfl
  | true => exact absurd (of_decide_eq_true hb) h

private theorem runTask_u64_intLit (fuel : Nat) (st : State) (s : Span) (k : Nat)
    (hk : k < 2 ^ 64) :
    runTask rejectOfProgram ExternOracle.never (fuel + 1)
      (.expr st (.intLit s Ty.u64 k)) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
  exact runTask_expr_intLit rejectOfProgram ExternOracle.never fuel st s Ty.u64 k
    (.scalar (.int false 64 k))
    (by simp [Val.ofIntAt?, SVal.ofIntAt?, hk])

private theorem runTask_u64_global (fuel : Nat) (st : State) (s : Span)
    (name : String) (val : Nat)
    (hfind : rejectOfProgram.globals.find? (fun d => d.name == name) =
      some ⟨name, Ty.u64, val⟩)
    (hval : val < 2 ^ 64) :
    runTask rejectOfProgram ExternOracle.never (fuel + 1)
      (.expr st (.comptimeConst s Ty.u64 name)) =
      .ev (.ok (.scalar (.int false 64 val)) st) := by
  exact comptimeConst_eval_global rejectOfProgram ExternOracle.never fuel st s
    Ty.u64 name ⟨name, Ty.u64, val⟩ (.scalar (.int false 64 val))
    hfind rfl (by simp [Val.ofIntAt?, SVal.ofIntAt?, hval])

private theorem runTask_expr_switchE (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (scrut : Expr)
    (arms : List (Pat × Expr)) (dflt : Option Expr)
    (v : Val) (st1 : State)
    (hs : runTask p o fuel (.expr st scrut) = .ev (.ok v st1)) :
    runTask p o (fuel + 1)
        (.expr st (.switchE s ty scrut arms dflt)) =
      match firstArm arms v with
      | some body => runTask p o fuel (.expr st1 body)
      | none =>
          match dflt with
          | some body => runTask p o fuel (.expr st1 body)
          | none => .ev (.fault .noMatch) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hs]
  rfl

private theorem rejectOf_selected_eval (r : Nat) (hr : r < 2 ^ 32) (st : State) :
    (match firstArm rejectOfArms (Val.scalar (.int true 32 r)) with
     | some b => runTask rejectOfProgram ExternOracle.never 60 (.expr st b)
     | none => runTask rejectOfProgram ExternOracle.never 60
         (.expr st rejectOfDflt)) =
      .ev (.ok (.scalar (.int false 64 (rejectOfModel r))) st) := by
  by_cases h0 : r = 0
  · subst r
    have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 0)) = none := rfl
    rw [hsel]
    have hm : rejectOfModel 0 = 0 := by decide
    rw [hm]
    exact runTask_u64_global 59 st sp "reject_none" 0
      (by simp [rejectOfProgram, rejectOfGlobals]) (by decide)
  · by_cases h1 : r = 1
    · subst r
      have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 1)) =
          some (.intLit sp Ty.u64 1) := rfl
      rw [hsel]
      have hm : rejectOfModel 1 = 1 := by decide
      rw [hm]
      exact runTask_u64_intLit 59 st sp 1 (by decide)
    · by_cases h2 : r = 2
      · subst r
        have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 2)) =
            some (.comptimeConst sp Ty.u64 "reject_unexpected_byte") := rfl
        rw [hsel]
        have hm : rejectOfModel 2 = 2 := by decide
        rw [hm]
        exact runTask_u64_global 59 st sp "reject_unexpected_byte" 2
          (by simp [rejectOfProgram, rejectOfGlobals]) (by decide)
      · by_cases h3 : r = 3
        · subst r
          have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 3)) =
              some (.comptimeConst sp Ty.u64 "reject_bad_literal") := rfl
          rw [hsel]
          have hm : rejectOfModel 3 = 3 := by decide
          rw [hm]
          exact runTask_u64_global 59 st sp "reject_bad_literal" 3
            (by simp [rejectOfProgram, rejectOfGlobals]) (by decide)
        · by_cases h4 : r = 4
          · subst r
            have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 4)) =
                some (.intLit sp Ty.u64 4) := rfl
            rw [hsel]
            have hm : rejectOfModel 4 = 4 := by decide
            rw [hm]
            exact runTask_u64_intLit 59 st sp 4 (by decide)
          · by_cases h5 : r = 5
            · subst r
              have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 5)) =
                  some (.intLit sp Ty.u64 5) := rfl
              rw [hsel]
              have hm : rejectOfModel 5 = 5 := by decide
              rw [hm]
              exact runTask_u64_intLit 59 st sp 5 (by decide)
            · by_cases h6 : r = 6
              · subst r
                have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 6)) =
                    some (.intLit sp Ty.u64 6) := rfl
                rw [hsel]
                have hm : rejectOfModel 6 = 6 := by decide
                rw [hm]
                exact runTask_u64_intLit 59 st sp 6 (by decide)
              · by_cases h7 : r = 7
                · subst r
                  have hsel : firstArm rejectOfArms (Val.scalar (.int true 32 7)) =
                      some (.intLit sp Ty.u64 7) := rfl
                  rw [hsel]
                  have hm : rejectOfModel 7 = 7 := by decide
                  rw [hm]
                  exact runTask_u64_intLit 59 st sp 7 (by decide)
                · by_cases h8 : r = 8
                  · subst r
                    have hsel : firstArm rejectOfArms
                        (Val.scalar (.int true 32 8)) =
                        some (.intLit sp Ty.u64 8) := rfl
                    rw [hsel]
                    have hm : rejectOfModel 8 = 8 := by decide
                    rw [hm]
                    exact runTask_u64_intLit 59 st sp 8 (by decide)
                  · by_cases h9 : r = 9
                    · subst r
                      have hsel : firstArm rejectOfArms
                          (Val.scalar (.int true 32 9)) =
                          some (.intLit sp Ty.u64 10) := rfl
                      rw [hsel]
                      have hm : rejectOfModel 9 = 10 := by decide
                      rw [hm]
                      exact runTask_u64_intLit 59 st sp 10 (by decide)
                    · by_cases h10 : r = 10
                      · subst r
                        have hsel : firstArm rejectOfArms
                            (Val.scalar (.int true 32 10)) =
                            some (.intLit sp Ty.u64 11) := rfl
                        rw [hsel]
                        have hm : rejectOfModel 10 = 11 := by decide
                        rw [hm]
                        exact runTask_u64_intLit 59 st sp 11 (by decide)
                      · by_cases h11 : r = 11
                        · subst r
                          have hsel : firstArm rejectOfArms
                              (Val.scalar (.int true 32 11)) =
                              some (.intLit sp Ty.u64 12) := rfl
                          rw [hsel]
                          have hm : rejectOfModel 11 = 12 := by decide
                          rw [hm]
                          exact runTask_u64_intLit 59 st sp 12 (by decide)
                        · by_cases h12 : r = 12
                          · subst r
                            have hsel : firstArm rejectOfArms
                                (Val.scalar (.int true 32 12)) =
                                some (.intLit sp Ty.u64 13) := rfl
                            rw [hsel]
                            have hm : rejectOfModel 12 = 13 := by decide
                            rw [hm]
                            exact runTask_u64_intLit 59 st sp 13 (by decide)
                          · by_cases h13 : r = 13
                            · subst r
                              have hsel : firstArm rejectOfArms
                                  (Val.scalar (.int true 32 13)) =
                                  some (.intLit sp Ty.u64 14) := rfl
                              rw [hsel]
                              have hm : rejectOfModel 13 = 14 := by decide
                              rw [hm]
                              exact runTask_u64_intLit 59 st sp 14 (by decide)
                            · by_cases h14 : r = 14
                              · subst r
                                have hsel : firstArm rejectOfArms
                                    (Val.scalar (.int true 32 14)) =
                                    some (.intLit sp Ty.u64 15) := rfl
                                rw [hsel]
                                have hm : rejectOfModel 14 = 15 := by decide
                                rw [hm]
                                exact runTask_u64_intLit 59 st sp 15 (by decide)
                              · by_cases h15 : r = 15
                                · subst r
                                  have hsel : firstArm rejectOfArms
                                      (Val.scalar (.int true 32 15)) =
                                      some (.comptimeConst sp Ty.u64
                                        "reject_byte_order_mark") := rfl
                                  rw [hsel]
                                  have hm : rejectOfModel 15 = 16 := by decide
                                  rw [hm]
                                  exact runTask_u64_global 59 st sp
                                    "reject_byte_order_mark" 16
                                    (by simp [rejectOfProgram, rejectOfGlobals])
                                    (by decide)
                                · by_cases h16 : r = 16
                                  · subst r
                                    have hsel : firstArm rejectOfArms
                                        (Val.scalar (.int true 32 16)) =
                                        some (.comptimeConst sp Ty.u64
                                          "reject_noncharacter") := rfl
                                    rw [hsel]
                                    have hm : rejectOfModel 16 = 9 := by decide
                                    rw [hm]
                                    exact runTask_u64_global 59 st sp
                                      "reject_noncharacter" 9
                                      (by simp [rejectOfProgram, rejectOfGlobals])
                                      (by decide)
                                  · have d1 : decide (r = 1) = false :=
                                      decide_false_of_not _ h1
                                    have d2 : decide (r = 2) = false :=
                                      decide_false_of_not _ h2
                                    have d3 : decide (r = 3) = false :=
                                      decide_false_of_not _ h3
                                    have d4 : decide (r = 4) = false :=
                                      decide_false_of_not _ h4
                                    have d5 : decide (r = 5) = false :=
                                      decide_false_of_not _ h5
                                    have d6 : decide (r = 6) = false :=
                                      decide_false_of_not _ h6
                                    have d7 : decide (r = 7) = false :=
                                      decide_false_of_not _ h7
                                    have d8 : decide (r = 8) = false :=
                                      decide_false_of_not _ h8
                                    have d9 : decide (r = 9) = false :=
                                      decide_false_of_not _ h9
                                    have d10 : decide (r = 10) = false :=
                                      decide_false_of_not _ h10
                                    have d11 : decide (r = 11) = false :=
                                      decide_false_of_not _ h11
                                    have d12 : decide (r = 12) = false :=
                                      decide_false_of_not _ h12
                                    have d13 : decide (r = 13) = false :=
                                      decide_false_of_not _ h13
                                    have d14 : decide (r = 14) = false :=
                                      decide_false_of_not _ h14
                                    have d15 : decide (r = 15) = false :=
                                      decide_false_of_not _ h15
                                    have d16 : decide (r = 16) = false :=
                                      decide_false_of_not _ h16
                                    have hsel : firstArm rejectOfArms
                                        (Val.scalar (.int true 32 r)) = none := by
                                      simp [firstArm, rejectOfArms,
                                        pat_intExact_matches,
                                        d1, d2, d3, d4, d5, d6, d7, d8,
                                        d16, d9, d10, d11, d12, d13, d14, d15]
                                    rw [hsel]
                                    have hr17 : 17 ≤ r := by omega
                                    have hm : rejectOfModel r = 0 := by
                                      unfold rejectOfModel
                                      have hne16 : r ≠ 16 := h16
                                      have hlow : ¬ (1 ≤ r ∧ r ≤ 8) := by omega
                                      have hmid : ¬ (9 ≤ r ∧ r ≤ 15) := by omega
                                      simp [hne16, hlow, hmid]
                                    rw [hm]
                                    exact runTask_u64_global 59 st sp
                                      "reject_none" 0
                                      (by simp [rejectOfProgram, rejectOfGlobals])
                                      (by decide)

theorem rejectOf_program_wf :
    rejectOfProgram.wf = true := by
  decide

theorem rejectOf_program_denotation (r : Nat) (hr : r < 2 ^ 32) :
    ∃ v st, runRaw rejectOfProgram ExternOracle.never 64
        [Val.scalar (.int true 32 r)] = .ok v st ∧
      v = .scalar (.int false 64 (rejectOfModel r)) := by
  let arg : Val := .scalar (.int true 32 r)
  let stP : State :=
    { initialState with env := Env.ofParams rejectOfFunc.params [arg], defers := [] }
  let v : Val := .scalar (.int false 64 (rejectOfModel r))
  let sw : Expr :=
    .switchE sp Ty.u64 (.local sp 0 Ty.cInt)
      rejectOfArms (some rejectOfDflt)
  have hlookup : Env.lookup stP.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stP, arg, Env.ofParams, Env.lookup, rejectOfFunc]
  have hLocal := runTask_expr_local rejectOfProgram ExternOracle.never 59
    stP sp 0 Ty.cInt ⟨0, arg, .const⟩ hlookup
  have hSwitch := runTask_expr_switchE rejectOfProgram ExternOracle.never 60
    stP sp Ty.u64 (.local sp 0 Ty.cInt)
    rejectOfArms (some rejectOfDflt) arg stP hLocal
  have hSwitchEval : runTask rejectOfProgram ExternOracle.never 61
      (.expr stP sw) = .ev (.ok v stP) := by
    change runTask rejectOfProgram ExternOracle.never 61
      (.expr stP (.switchE sp Ty.u64 (.local sp 0 Ty.cInt)
        rejectOfArms (some rejectOfDflt))) = .ev (.ok v stP)
    rw [hSwitch]
    exact rejectOf_selected_eval r hr stP
  have hRet := runTask_stmt_ret rejectOfProgram ExternOracle.never 61
    stP sp sw v stP hSwitchEval
  have hBody : runTask rejectOfProgram ExternOracle.never 62
      (.stmt stP rejectOfFunc.body) = .ex (.returned v stP) := by
    change runTask rejectOfProgram ExternOracle.never 62
      (.stmt stP (.ret sp sw)) = .ex (.returned v stP)
    exact hRet
  have hBody' : runTask rejectOfProgram ExternOracle.never 62
      (.stmt { stP with defers := [] } rejectOfFunc.body) =
      .ex (.returned v stP) := by
    have hdef : stP.defers = [] := rfl
    simpa [hdef] using hBody
  have hBlock : runTask rejectOfProgram ExternOracle.never 63
      (.stmt stP (Stmt.block rejectOfFunc.span rejectOfFunc.body)) =
      .ex (.returned v stP) := by
    apply runTask_stmt_block_returned rejectOfProgram ExternOracle.never 61
      stP rejectOfFunc.span rejectOfFunc.body v stP
    · exact hBody'
    · rfl
  have hFunc : rejectOfProgram.func? 0 = some rejectOfFunc := by
    simp [rejectOfProgram, rejectOfFunc, Program.func?]
  have hLen : ([arg] : List Val).length = rejectOfFunc.params.length := rfl
  have hTy : v.hasTy rejectOfFunc.ret = true := by
    simp [v, rejectOfFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hCall := runTask_call_returned rejectOfProgram ExternOracle.never 63 0
    [arg] initialState rejectOfFunc v stP hFunc hLen
    (by simpa [stP] using hBlock) hTy
  have hrun : runRaw rejectOfProgram ExternOracle.never 64 [arg] =
      .ok v { stP with env := initialState.env, defers := initialState.defers } := by
    change (runTask rejectOfProgram ExternOracle.never 64
      (.call 0 [arg] initialState)).asRun =
      .ok v { stP with env := initialState.env, defers := initialState.defers }
    rw [hCall]
    rfl
  exact ⟨v, { stP with env := initialState.env, defers := initialState.defers }, hrun, rfl⟩

theorem witness_rejectOf_16 : rejectOfModel 16 = 9 := by
  decide

theorem witness_rejectOf_9 : rejectOfModel 9 = 10 := by
  decide

theorem witness_rejectOf_2 : rejectOfModel 2 = 2 := by
  decide

theorem witness_rejectOf_negative : rejectOfModel (2 ^ 32 - 1) = 0 := by
  decide

theorem witness_rejectOf_program_16 :
    ∃ v st, runRaw rejectOfProgram ExternOracle.never 64
        [Val.scalar (.int true 32 16)] = .ok v st ∧
      v = .scalar (.int false 64 9) := by
  obtain ⟨v, st, hrun, hv⟩ := rejectOf_program_denotation 16 (by decide)
  refine ⟨v, st, hrun, ?_⟩
  simpa [hv, witness_rejectOf_16]

end Zjson.Theory.ZigSubset.SourceClosure
