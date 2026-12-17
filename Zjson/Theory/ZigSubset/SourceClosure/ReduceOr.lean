/-
Unsigned lane-wise OR reduction: the `@reduce(.Or, …)` builtin result stays in
range at its element width, and the builtin evaluates by reducing the evaluated
vector argument's lanes.
-/
import Zjson.Theory.ZigSubset.Semantics

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

theorem vectorOrNat_lt (w : Nat) (xs : List Val) (m : Nat)
    (h : vectorOrNat w xs = some m) : m < 2 ^ w := by
  induction xs generalizing m with
  | nil =>
      have h0 : (0 : Nat) = m := Option.some.inj (by simpa [vectorOrNat] using h)
      rw [← h0]
      exact Nat.two_pow_pos w
  | cons x xs ih =>
      cases x with
      | scalar sv =>
          cases sv with
          | int signed w' n =>
              cases signed with
              | false =>
                  simp only [vectorOrNat] at h
                  by_cases hc : w' = w ∧ n < 2 ^ w
                  · rw [if_pos hc] at h
                    cases hrest : vectorOrNat w xs with
                    | none => simp [hrest] at h
                    | some m' =>
                        rw [hrest] at h
                        have hm : n ||| m' = m := Option.some.inj h
                        rw [← hm]
                        exact Nat.or_lt_two_pow hc.2 (ih m' hrest)
                  · rw [if_neg hc] at h
                    simp at h
              | true => simp [vectorOrNat] at h
          | unit => simp [vectorOrNat] at h
          | bool _ => simp [vectorOrNat] at h
          | f64 _ => simp [vectorOrNat] at h
      | slice _ _ => simp [vectorOrNat] at h
      | manyPtr _ _ => simp [vectorOrNat] at h
      | singlePtr _ _ => simp [vectorOrNat] at h
      | opt _ _ => simp [vectorOrNat] at h
      | array _ _ => simp [vectorOrNat] at h
      | vector _ _ => simp [vectorOrNat] at h
      | err _ _ => simp [vectorOrNat] at h
      | ok _ _ => simp [vectorOrNat] at h
      | enum _ _ _ => simp [vectorOrNat] at h
      | strct _ _ => simp [vectorOrNat] at h
      | fnPtr _ _ => simp [vectorOrNat] at h

theorem runTask_expr_reduceOr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (w : Nat) (e : Expr)
    (xs : List Val) (m : Nat)
    (he : runTask p o fuel (.expr st e) =
      .ev (.ok (.vector (.int false w) xs) st'))
    (hm : vectorOrNat w xs = some m) :
    runTask p o (fuel + 1)
      (.expr st (.builtin s (.int false w) .reduceOr [e])) =
      .ev (.ok (.scalar (.int false w m)) st') := by
  have hbeq : (Ty.int false w == Ty.int false w) = true := by
    change Ty.eq (Ty.int false w) (Ty.int false w) = true
    exact Ty.eq_refl _
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hbeq, hm]

theorem witness_vectorOrNat_u8 :
    vectorOrNat 8
      [Val.scalar (.int false 8 0x0F),
       Val.scalar (.int false 8 0xF0),
       Val.scalar (.int false 8 0x80)] = some 0xFF := by
  decide

end Zjson.Theory.ZigSubset.SourceClosure
