/-
# The tiny builder's accepted-value grammar

`ModelFused.tinyAccept` succeeds only on a bounded set of values: raw
(non-escaped) strict strings, exact short numbers, literals, and containers
whose leaves are accepted the same way.  This module records that accepted-value
grammar as an inductive relation (`TinyValueAt` and its container companions)
and proves that a successful `ModelFused.tinyValue` computes a derivation.  The
relation is independent of the model's fuel, so later source-level proofs can
induct on the accepted grammar directly.
-/
import Zjson.ParserProof.ModelFused.TinyLaws
import Zjson.ParserProof.ModelFused.Utf8Bridge

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-- A number-start byte for the tiny builder: a minus sign or a decimal digit. -/
def TinyNumberStart (bs : Bytes) (i : Nat) : Prop :=
  bs[i]? = some 0x2D ∨
    ∃ b : UInt8, bs[i]? = some b ∧ isDigit b = true

mutual
/-- The tiny builder's accepted value at `i`, ending at `j`.  The leaf
constructors carry the exact model scan results (including the no-escape and
exactness restrictions), and the container constructors carry the accepted
element/member grammar. -/
inductive TinyValueAt (bs : Bytes) : Nat → Value → Nat → Prop where
  | literal {i v j} :
      tinyLiteral bs i = some (v, j) → TinyValueAt bs i v j
  | string {i cs j} :
      bs[i]? = some 0x22 →
      tinyString bs i = some (.string cs, j) →
        TinyValueAt bs i (.string cs) j
  | number {i lex j} :
      TinyNumberStart bs i →
      tinyNumber bs i = some (.number lex, j) →
        TinyValueAt bs i (.number lex) j
  | array {i vs k} :
      bs[i]? = some 0x5B →
      TinyArrBodyAt bs (i + 1) vs k →
        TinyValueAt bs i (.array vs) k
  | object {i ms k} :
      bs[i]? = some 0x7B →
      TinyObjBodyAt bs (i + 1) ms k →
        TinyValueAt bs i (.object ms) k

/-- The accepted array body, from just after the opening bracket to just after
the closing bracket. -/
inductive TinyArrBodyAt (bs : Bytes) : Nat → List Value → Nat → Prop where
  | empty {i} :
      bs[skipFrom bs i]? = some 0x5D →
        TinyArrBodyAt bs i [] (skipFrom bs i + 1)
  | elems {i vs k} :
      TinyElemsAt bs (skipFrom bs i) vs k →
        TinyArrBodyAt bs i vs (k + 1)

/-- The accepted array elements, ending at the closing bracket index `k`. -/
inductive TinyElemsAt (bs : Bytes) : Nat → List Value → Nat → Prop where
  | last {i v j} :
      TinyValueAt bs i v j →
      bs[skipFrom bs j]? = some 0x5D →
        TinyElemsAt bs i [v] (skipFrom bs j)
  | cons {i v j vs k} :
      TinyValueAt bs i v j →
      bs[skipFrom bs j]? = some 0x2C →
      TinyElemsAt bs (skipFrom bs (skipFrom bs j + 1)) vs k →
        TinyElemsAt bs i (v :: vs) k

/-- The accepted object body, from just after the opening brace to just after
the closing brace. -/
inductive TinyObjBodyAt (bs : Bytes) : Nat →
    List (List Nat × Value) → Nat → Prop where
  | empty {i} :
      bs[skipFrom bs i]? = some 0x7D →
        TinyObjBodyAt bs i [] (skipFrom bs i + 1)
  | members {i ms k} :
      TinyMembersAt bs (skipFrom bs i) ms k →
        TinyObjBodyAt bs i ms (k + 1)

/-- The accepted object members, ending at the closing brace index `k`. -/
inductive TinyMembersAt (bs : Bytes) : Nat →
    List (List Nat × Value) → Nat → Prop where
  | last {i cs nk v nv} :
      bs[i]? = some 0x22 →
      tinyString bs i = some (.string cs, nk) →
      bs[skipFrom bs nk]? = some 0x3A →
      TinyValueAt bs (skipFrom bs (skipFrom bs nk + 1)) v nv →
      bs[skipFrom bs nv]? = some 0x7D →
        TinyMembersAt bs i [(cs, v)] (skipFrom bs nv)
  | cons {i cs nk v nv ms k} :
      bs[i]? = some 0x22 →
      tinyString bs i = some (.string cs, nk) →
      bs[skipFrom bs nk]? = some 0x3A →
      TinyValueAt bs (skipFrom bs (skipFrom bs nk + 1)) v nv →
      bs[skipFrom bs nv]? = some 0x2C →
      TinyMembersAt bs (skipFrom bs (skipFrom bs nv + 1)) ms k →
        TinyMembersAt bs i ((cs, v) :: ms) k
end

/-! ## From the model recursion to the accepted grammar -/

theorem tinyValue_accepted (bs : Bytes) :
    ∀ fuel : Nat,
      (∀ (i : Nat) (v : Value) (j : Nat),
        tinyValue bs i fuel = some (v, j) → TinyValueAt bs i v j) ∧
      (∀ (i : Nat) (v : Value) (k : Nat),
        tinyArray bs i fuel = some (v, k) →
          ∃ vs : List Value, v = .array vs ∧ TinyArrBodyAt bs i vs k) ∧
      (∀ (i : Nat) (acc : List Value) (val : Value) (k : Nat),
        tinyElems bs i fuel acc = some (val, k) →
          ∃ vs : List Value, val = .array (acc.reverse ++ vs) ∧
            ∃ close, k = close + 1 ∧ TinyElemsAt bs i vs close) ∧
      (∀ (i : Nat) (v : Value) (k : Nat),
        tinyObject bs i fuel = some (v, k) →
          ∃ ms : List (List Nat × Value), v = .object ms ∧
            TinyObjBodyAt bs i ms k) ∧
      (∀ (i : Nat) (acc : List (List Nat × Value)) (val : Value) (k : Nat),
        tinyMembers bs i fuel acc = some (val, k) →
          ∃ ms : List (List Nat × Value), val = .object (acc.reverse ++ ms) ∧
            ∃ close, k = close + 1 ∧ TinyMembersAt bs i ms close) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i v j h; simp [tinyValue] at h
      · intro i v k h; simp [tinyArray] at h
      · intro i acc val k h; simp [tinyElems] at h
      · intro i v k h; simp [tinyObject] at h
      · intro i acc val k h; simp [tinyMembers] at h
  | succ f ih =>
      obtain ⟨ihv, iha, ihe, iho, ihm⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i v j h
        simp only [tinyValue] at h
        split at h
        case h_1 => simp at h
        case h_2 =>
          rename_i hb
          obtain ⟨ms, hv, hbody⟩ := iho (i + 1) v j h
          subst hv
          exact TinyValueAt.object hb hbody
        case h_3 =>
          rename_i hb
          obtain ⟨vs, hv, hbody⟩ := iha (i + 1) v j h
          subst hv
          exact TinyValueAt.array hb hbody
        case h_4 =>
          rename_i hb
          obtain ⟨cs, hv, _⟩ := tinyString_sound hb h
          subst hv
          exact TinyValueAt.string hb h
        case h_5 =>
          rename_i hb
          obtain ⟨lex, hv, _⟩ := tinyNumber_sound h
          subst hv
          exact TinyValueAt.number (Or.inl hb) h
        case h_6 =>
          rename_i _ b _ _ _ _ hb
          by_cases hdig : isDigit b = true
          · simp [hdig] at h
            obtain ⟨lex, hv, _⟩ := tinyNumber_sound h
            subst hv
            exact TinyValueAt.number (Or.inr ⟨b, hb, hdig⟩) h
          · simp [hdig] at h
            by_cases hlit : (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E)
            · simp [hlit] at h
              exact TinyValueAt.literal h
            · simp [hlit] at h
      · intro i v k h
        simp only [tinyArray] at h
        cases hj : bs[skipFrom bs i]? with
        | none =>
            rw [hj] at h
            simp at h
            cases he : tinyElems bs (skipFrom bs i) f [] with
            | none => rw [he] at h; simp at h
            | some p =>
                obtain ⟨val, kk⟩ := p
                rw [he] at h
                simp at h
                obtain ⟨hv_eq, hk_eq⟩ := h
                subst hv_eq
                subst hk_eq
                obtain ⟨vs, hv, close, hk, hgt⟩ := ihe (skipFrom bs i) [] val kk he
                subst hv
                refine ⟨vs, rfl, ?_⟩
                rw [hk]
                exact TinyArrBodyAt.elems hgt
        | some c =>
            rw [hj] at h
            by_cases h5d : c = 0x5D
            · subst c
              simp at h
              obtain ⟨hv_eq, hk_eq⟩ := h
              subst hv_eq
              subst hk_eq
              exact ⟨[], rfl, TinyArrBodyAt.empty hj⟩
            · simp [h5d] at h
              cases he : tinyElems bs (skipFrom bs i) f [] with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨val, kk⟩ := p
                  rw [he] at h
                  simp at h
                  obtain ⟨hv_eq, hk_eq⟩ := h
                  subst hv_eq
                  subst hk_eq
                  obtain ⟨vs, hv, close, hk, hgt⟩ := ihe (skipFrom bs i) [] val kk he
                  subst hv
                  refine ⟨vs, rfl, ?_⟩
                  rw [hk]
                  exact TinyArrBodyAt.elems hgt
      · intro i acc val k h
        simp only [tinyElems] at h
        cases hv : tinyValue bs i f with
        | none => simp [hv] at h
        | some p =>
            obtain ⟨v, next⟩ := p
            simp only [hv] at h
            cases hj : bs[skipFrom bs next]? with
            | none => simp [hj] at h
            | some c =>
                rw [hj] at h
                by_cases h5d : c = 0x5D
                · subst c
                  simp at h
                  obtain ⟨hv1, hv2⟩ := h
                  subst hv1
                  subst hv2
                  refine ⟨[v], ?_, skipFrom bs next, rfl, ?_⟩
                  · simp [List.append_assoc]
                  · exact TinyElemsAt.last (ihv i v next hv) hj
                · simp [h5d] at h
                  by_cases h2c : c = 0x2C
                  · subst c
                    simp at h
                    cases hr : tinyElems bs (skipFrom bs (skipFrom bs next + 1)) f
                        (v :: acc) with
                    | none => rw [hr] at h; simp at h
                    | some p =>
                        obtain ⟨val', kk⟩ := p
                        rw [hr] at h
                        simp at h
                        obtain ⟨hv1, hv2⟩ := h
                        subst hv1
                        subst hv2
                        obtain ⟨vs, hval, close, hk, hgt⟩ :=
                          ihe (skipFrom bs (skipFrom bs next + 1)) (v :: acc) val' kk hr
                        subst hval
                        refine ⟨v :: vs, ?_, close, hk, ?_⟩
                        · simp [List.reverse_cons, List.append_assoc]
                        · exact TinyElemsAt.cons (ihv i v next hv) hj hgt
                  · simp_all
      · intro i v k h
        simp only [tinyObject] at h
        cases hj : bs[skipFrom bs i]? with
        | none =>
            rw [hj] at h
            simp at h
            cases hm : tinyMembers bs (skipFrom bs i) f [] with
            | none => rw [hm] at h; simp at h
            | some p =>
                obtain ⟨val, kk⟩ := p
                rw [hm] at h
                simp at h
                obtain ⟨hv_eq, hk_eq⟩ := h
                subst hv_eq
                subst hk_eq
                obtain ⟨ms, hv, close, hk, hgt⟩ := ihm (skipFrom bs i) [] val kk hm
                subst hv
                refine ⟨ms, rfl, ?_⟩
                rw [hk]
                exact TinyObjBodyAt.members hgt
        | some c =>
            rw [hj] at h
            by_cases h7d : c = 0x7D
            · subst c
              simp at h
              obtain ⟨hv_eq, hk_eq⟩ := h
              subst hv_eq
              subst hk_eq
              exact ⟨[], rfl, TinyObjBodyAt.empty hj⟩
            · simp [h7d] at h
              cases hm : tinyMembers bs (skipFrom bs i) f [] with
              | none => rw [hm] at h; simp at h
              | some p =>
                  obtain ⟨val, kk⟩ := p
                  rw [hm] at h
                  simp at h
                  obtain ⟨hv_eq, hk_eq⟩ := h
                  subst hv_eq
                  subst hk_eq
                  obtain ⟨ms, hv, close, hk, hgt⟩ := ihm (skipFrom bs i) [] val kk hm
                  subst hv
                  refine ⟨ms, rfl, ?_⟩
                  rw [hk]
                  exact TinyObjBodyAt.members hgt
      · intro i acc val k h
        simp only [tinyMembers] at h
        cases hb : bs[i]? with
        | none => simp [hb] at h
        | some c =>
            rw [hb] at h
            by_cases h22 : c = 0x22
            · subst c
              simp at h
              cases hs : tinyString bs i with
              | none => rw [hs] at h; simp at h
              | some p =>
                  obtain ⟨vv, nk⟩ := p
                  rw [hs] at h
                  obtain ⟨cs, hv, _, _⟩ := tinyString_sound hb hs
                  subst hv
                  simp at h
                  cases hcol : bs[skipFrom bs nk]? with
                  | none => simp [hcol] at h
                  | some cc =>
                      rw [hcol] at h
                      by_cases h3a : cc = 0x3A
                      · subst cc
                        simp at h
                        cases hv' : tinyValue bs (skipFrom bs (skipFrom bs nk + 1)) f with
                        | none => rw [hv'] at h; simp at h
                        | some pv =>
                            obtain ⟨v, nv⟩ := pv
                            rw [hv'] at h
                            simp at h
                            split at h
                            case h_1 =>
                              rename_i hmclose
                              simp only [Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨hv1, hv2⟩ := h
                              subst hv1
                              subst hv2
                              refine ⟨[(cs, v)], ?_, skipFrom bs nv, rfl, ?_⟩
                              · simp [List.append_assoc]
                              · exact TinyMembersAt.last hb hs hcol
                                  (ihv _ v nv hv') hmclose
                            case h_2 =>
                              rename_i hmcomma
                              cases hr : tinyMembers bs
                                  (skipFrom bs (skipFrom bs nv + 1)) f
                                  ((cs, v) :: acc) with
                              | none => rw [hr] at h; simp at h
                              | some pr =>
                                  obtain ⟨val', kk⟩ := pr
                                  rw [hr] at h
                                  simp at h
                                  obtain ⟨hv1, hv2⟩ := h
                                  subst hv1
                                  subst hv2
                                  obtain ⟨ms, hval, close, hk, hgt⟩ :=
                                    ihm (skipFrom bs (skipFrom bs nv + 1))
                                      ((cs, v) :: acc) val' kk hr
                                  subst hval
                                  refine ⟨(cs, v) :: ms, ?_, close, hk, ?_⟩
                                  · simp [List.reverse_cons, List.append_assoc]
                                  · exact TinyMembersAt.cons hb hs hcol
                                      (ihv _ v nv hv') hmcomma hgt
                            case h_3 =>
                              simp at h
                      · simp [h3a] at h
            · simp [h22] at h

/-- An accepted value begins strictly inside the document. -/
theorem TinyValueAt.lt_length {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : TinyValueAt bs i v j) : i < bs.length := by
  cases h with
  | literal hlit =>
      unfold tinyLiteral at hlit
      cases hb : bs[i]? with
      | none => rw [hb] at hlit; simp at hlit
      | some c =>
          rw [hb] at hlit
          exact (ByteString.getElem?_eq_some_iff.mp hb).1
  | string hq _ =>
      exact (ByteString.getElem?_eq_some_iff.mp hq).1
  | number hn _ =>
      rcases hn with hb | ⟨b, hb, _⟩
      · exact (ByteString.getElem?_eq_some_iff.mp hb).1
      · exact (ByteString.getElem?_eq_some_iff.mp hb).1
  | array hl _ =>
      exact (ByteString.getElem?_eq_some_iff.mp hl).1
  | object hl _ =>
      exact (ByteString.getElem?_eq_some_iff.mp hl).1

/-- A successful `ModelFused.tinyAccept` is a bounded nonempty document. -/
theorem tinyAccept_bounds {bs : Bytes} {v : Value}
    (h : tinyAccept bs = some v) : 0 < bs.length ∧ bs.length ≤ tinyBound := by
  unfold tinyAccept at h
  by_cases hb : (0 < bs.length ∧ bs.length ≤ tinyBound)
  · exact hb
  · rw [if_neg hb] at h
    simp at h

/-- A successful `ModelFused.tinyAccept` yields an accepted-value derivation
from its starting cursor to the end of the document. -/
theorem tinyAccept_accepted {bs : Bytes} {v : Value}
    (h : tinyAccept bs = some v) :
    ∃ i j : Nat, skipFrom bs 0 = i ∧ TinyValueAt bs i v j ∧
      skipFrom bs j = bs.length := by
  unfold tinyAccept at h
  by_cases hb : (0 < bs.length ∧ bs.length ≤ tinyBound)
  · rw [if_pos hb] at h
    dsimp only at h
    let i := skipFrom bs 0
    have hi : skipFrom bs 0 = i := rfl
    rw [hi] at h
    cases hv : tinyValue bs i (docFuel bs) with
    | none => simp [hv] at h
    | some p =>
        obtain ⟨val, j⟩ := p
        simp only [hv] at h
        by_cases hs : skipFrom bs j = bs.length
        · rw [if_pos hs] at h
          simp only [Option.some.injEq] at h
          subst val
          exact ⟨i, j, hi, (tinyValue_accepted bs (docFuel bs)).1 i v j hv, hs⟩
        · rw [if_neg hs] at h
          simp at h
  · rw [if_neg hb] at h
    simp at h

end Zjson.ParserProof.ModelFused
