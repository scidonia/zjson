/-
# Reference literal reductions

At a covered first byte the reference value parser is exactly the literal branch:
it returns the keyword token on the prefix test and the `badLiteral` failure
otherwise. With the length and BOM branches refused, `parseBytes` is its
trailing-data/token-capacity decision on that record, and on a covered document
it accepts with the keyword token or rejects with the keyword's `badLiteral`.
-/
import Zjson.ParserProof.Reference.Gap
import LeanLLVM.JSON.Parse

namespace Zjson.ParserProof.Reference

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Core

/-! ## The BOM branch -/

/-- A covered first byte is not a byte-order mark, so the reference's BOM branch
is not taken. -/
theorem hasBOMB_false_of_lit_head {bs : Bytes} {c : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (h : bs[0]? = some (UInt8.ofNat c)) : HasBOMB bs = false := by
  rcases hc with rfl | rfl | rfl <;> simp [HasBOMB, ByteAtB, h]

/-! ## The value parser at a literal -/

/-! ## The value parser at an arbitrary index -/

/-- At a `t` byte at index `i`, the reference value parser returns the `true`
token exactly on the prefix test, and the `badLiteral` failure otherwise. -/
private theorem parseValue_true_at {bs : Bytes} {i : Nat} (depth : Nat)
    (h0 : bs[i]? = some 0x74) :
    (HasPrefixB bs i (literalBytes 0x74) = true ∧
      ∃ p : Parsed i, parseValue bs i depth = .done p ∧
        p.tokens = [Token.bool true ⟨i, i + 4⟩] ∧ p.next = i + 4) ∨
    (HasPrefixB bs i (literalBytes 0x74) = false ∧
      parseValue bs i depth =
        .fail (.invalid (.badLiteral i (literalBytes 0x74)))) := by
  have hlit : literalBytes 0x74 = ByteString.literal [0x74, 0x72, 0x75, 0x65] := by
    simp [literalBytes]
  by_cases hpre : HasPrefixB bs i (literalBytes 0x74) = true
  · left
    refine ⟨hpre, ?_⟩
    have hpre' : HasPrefixB bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = true := by
      rwa [hlit] at hpre
    rw [parseValue.eq_1]
    split
    all_goals
      first
      | (exfalso; rename_i heq; rw [h0] at heq; cases heq; done)
      | (exfalso; rename_i heq; rw [h0] at heq; exact absurd (Option.some.inj heq) (by decide))
      | (exfalso; rename_i heq; rw [h0] at heq; have hb := Option.some.inj heq; simp_all; done)
      | skip
    rw [parseLiteral.eq_2, hpre']
    exact ⟨_, rfl, rfl, rfl⟩
  · right
    have hfalse : HasPrefixB bs i (literalBytes 0x74) = false := by
      cases hp : HasPrefixB bs i (literalBytes 0x74) with
      | false => rfl
      | true => exact absurd hp hpre
    refine ⟨hfalse, ?_⟩
    have hpre' : HasPrefixB bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = false := by
      rwa [hlit] at hfalse
    rw [parseValue.eq_1]
    split
    all_goals
      first
      | (exfalso; rename_i heq; rw [h0] at heq; cases heq; done)
      | (exfalso; rename_i heq; rw [h0] at heq; exact absurd (Option.some.inj heq) (by decide))
      | (exfalso; rename_i heq; rw [h0] at heq; have hb := Option.some.inj heq; simp_all; done)
      | skip
    rw [parseLiteral.eq_2, hpre']
    simp [hlit]

/-- The same disjunction at an `f` byte at index `i`, with the `false` token and
span `i + 5`. -/
private theorem parseValue_false_at {bs : Bytes} {i : Nat} (depth : Nat)
    (h0 : bs[i]? = some 0x66) :
    (HasPrefixB bs i (literalBytes 0x66) = true ∧
      ∃ p : Parsed i, parseValue bs i depth = .done p ∧
        p.tokens = [Token.bool false ⟨i, i + 5⟩] ∧ p.next = i + 5) ∨
    (HasPrefixB bs i (literalBytes 0x66) = false ∧
      parseValue bs i depth =
        .fail (.invalid (.badLiteral i (literalBytes 0x66)))) := by
  have hlit : literalBytes 0x66 = ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65] := by
    simp [literalBytes]
  by_cases hpre : HasPrefixB bs i (literalBytes 0x66) = true
  · left
    refine ⟨hpre, ?_⟩
    have hpre' : HasPrefixB bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = true := by
      rwa [hlit] at hpre
    rw [parseValue.eq_1]
    split
    all_goals
      first
      | (exfalso; rename_i heq; rw [h0] at heq; cases heq; done)
      | (exfalso; rename_i heq; rw [h0] at heq; exact absurd (Option.some.inj heq) (by decide))
      | (exfalso; rename_i heq; rw [h0] at heq; have hb := Option.some.inj heq; simp_all; done)
      | skip
    rw [parseLiteral.eq_3, hpre']
    exact ⟨_, rfl, rfl, rfl⟩
  · right
    have hfalse : HasPrefixB bs i (literalBytes 0x66) = false := by
      cases hp : HasPrefixB bs i (literalBytes 0x66) with
      | false => rfl
      | true => exact absurd hp hpre
    refine ⟨hfalse, ?_⟩
    have hpre' : HasPrefixB bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = false := by
      rwa [hlit] at hfalse
    rw [parseValue.eq_1]
    split
    all_goals
      first
      | (exfalso; rename_i heq; rw [h0] at heq; cases heq; done)
      | (exfalso; rename_i heq; rw [h0] at heq; exact absurd (Option.some.inj heq) (by decide))
      | (exfalso; rename_i heq; rw [h0] at heq; have hb := Option.some.inj heq; simp_all; done)
      | skip
    rw [parseLiteral.eq_3, hpre']
    simp [hlit]

/-- The same disjunction at an `n` byte at index `i`, with the `null` token and
span `i + 4`. -/
private theorem parseValue_null_at {bs : Bytes} {i : Nat} (depth : Nat)
    (h0 : bs[i]? = some 0x6E) :
    (HasPrefixB bs i (literalBytes 0x6E) = true ∧
      ∃ p : Parsed i, parseValue bs i depth = .done p ∧
        p.tokens = [Token.null ⟨i, i + 4⟩] ∧ p.next = i + 4) ∨
    (HasPrefixB bs i (literalBytes 0x6E) = false ∧
      parseValue bs i depth =
        .fail (.invalid (.badLiteral i (literalBytes 0x6E)))) := by
  have hlit : literalBytes 0x6E = ByteString.literal [0x6E, 0x75, 0x6C, 0x6C] := by
    simp [literalBytes]
  by_cases hpre : HasPrefixB bs i (literalBytes 0x6E) = true
  · left
    refine ⟨hpre, ?_⟩
    have hpre' : HasPrefixB bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = true := by
      rwa [hlit] at hpre
    rw [parseValue.eq_1]
    split
    all_goals
      first
      | (exfalso; rename_i heq; rw [h0] at heq; cases heq; done)
      | (exfalso; rename_i heq; rw [h0] at heq; exact absurd (Option.some.inj heq) (by decide))
      | (exfalso; rename_i heq; rw [h0] at heq; have hb := Option.some.inj heq; simp_all; done)
      | skip
    rw [parseLiteral.eq_1, hpre']
    exact ⟨_, rfl, rfl, rfl⟩
  · right
    have hfalse : HasPrefixB bs i (literalBytes 0x6E) = false := by
      cases hp : HasPrefixB bs i (literalBytes 0x6E) with
      | false => rfl
      | true => exact absurd hp hpre
    refine ⟨hfalse, ?_⟩
    have hpre' : HasPrefixB bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) = false := by
      rwa [hlit] at hfalse
    rw [parseValue.eq_1]
    split
    all_goals
      first
      | (exfalso; rename_i heq; rw [h0] at heq; cases heq; done)
      | (exfalso; rename_i heq; rw [h0] at heq; exact absurd (Option.some.inj heq) (by decide))
      | (exfalso; rename_i heq; rw [h0] at heq; have hb := Option.some.inj heq; simp_all; done)
      | skip
    rw [parseLiteral.eq_1, hpre']
    simp [hlit]

/-! ## The value parser at the document start -/

/-- At a `t` first byte the reference value parser returns the `true` token
exactly on the prefix test, and the `badLiteral` failure otherwise. -/
theorem parseValue_true {bs : Bytes} (depth : Nat) (h0 : bs[0]? = some 0x74) :
    (HasPrefixB bs 0 (literalBytes 0x74) = true ∧
      ∃ p, parseValue bs 0 depth = .done p ∧
        p.tokens = [Token.bool true ⟨0, 4⟩] ∧ p.next = 4) ∨
    (HasPrefixB bs 0 (literalBytes 0x74) = false ∧
      parseValue bs 0 depth =
        .fail (.invalid (.badLiteral 0 (literalBytes 0x74)))) := by
  simpa using parseValue_true_at (i := 0) depth h0

/-- The same disjunction at an `f` first byte, with the `false` token and span
5. -/
theorem parseValue_false {bs : Bytes} (depth : Nat) (h0 : bs[0]? = some 0x66) :
    (HasPrefixB bs 0 (literalBytes 0x66) = true ∧
      ∃ p, parseValue bs 0 depth = .done p ∧
        p.tokens = [Token.bool false ⟨0, 5⟩] ∧ p.next = 5) ∨
    (HasPrefixB bs 0 (literalBytes 0x66) = false ∧
      parseValue bs 0 depth =
        .fail (.invalid (.badLiteral 0 (literalBytes 0x66)))) := by
  simpa using parseValue_false_at (i := 0) depth h0

/-- The same disjunction at an `n` first byte, with the `null` token and span
4. -/
theorem parseValue_null {bs : Bytes} (depth : Nat) (h0 : bs[0]? = some 0x6E) :
    (HasPrefixB bs 0 (literalBytes 0x6E) = true ∧
      ∃ p, parseValue bs 0 depth = .done p ∧
        p.tokens = [Token.null ⟨0, 4⟩] ∧ p.next = 4) ∨
    (HasPrefixB bs 0 (literalBytes 0x6E) = false ∧
      parseValue bs 0 depth =
        .fail (.invalid (.badLiteral 0 (literalBytes 0x6E)))) := by
  simpa using parseValue_null_at (i := 0) depth h0

/-! ## The whole-document reduction -/

/-- The whitespace skip never moves backwards. -/
private theorem skipFrom_ge (bs : Bytes) (i : Nat) : i ≤ skipFrom bs i := by
  rw [skipFrom_def]
  omega

/-- With the length and BOM branches refused, `parseBytes` is exactly its
trailing/token-capacity decision on the parsed record. -/
theorem parseBytes_of_done (bs : Bytes) (p : Parsed (skipFrom bs 0))
    (hval : parseValue bs (skipFrom bs 0) Limits.default.maxDepth = .done p)
    (hlen : ¬ bs.length > Limits.default.maxInput)
    (hbom : HasBOMB bs = false) :
    parseBytes Limits.default bs =
      (if skipFrom bs p.next < bs.length then
        .error (.invalid (.trailingData (skipFrom bs p.next)))
       else if p.tokens.length ≤ Limits.default.maxTokens then .ok ⟨bs, p.tokens⟩
       else .error .outOfCapacity) := by
  unfold parseBytes
  rw [if_neg hlen]
  rw [if_neg (by simp [hbom])]
  rw [hval]

/-- With the length and BOM branches refused, a failing value parse is
`parseBytes`'s error unchanged. -/
theorem parseBytes_of_fail (bs : Bytes) (e : ParseError)
    (hval : parseValue bs (skipFrom bs 0) Limits.default.maxDepth = .fail e)
    (hlen : ¬ bs.length > Limits.default.maxInput)
    (hbom : HasBOMB bs = false) :
    parseBytes Limits.default bs = .error e := by
  unfold parseBytes
  rw [if_neg hlen]
  rw [if_neg (by simp [hbom])]
  rw [hval]

/-- On a covered document whose prefix test holds, `parseBytes` returns the
keyword token over the same input. -/
theorem parseBytes_lit_ok {bs : Bytes} {c : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hb : bs[0]? = some (UInt8.ofNat c))
    (hlen : bs.length ≤ literalLenOf c)
    (hpre : HasPrefixB bs 0 (literalBytes c) = true) :
    parseBytes Limits.default bs = .ok ⟨bs, [literalToken c]⟩ := by
  rcases hc with rfl | rfl | rfl
  · have hskip : skipFrom bs 0 = 0 := skipFrom_zero_of_notWs hb (by decide)
    have hbom : HasBOMB bs = false := hasBOMB_false_of_lit_head (Or.inl rfl) hb
    have hlen4 : literalLenOf 0x74 = 4 := by decide
    have hlenMax : ¬ bs.length > Limits.default.maxInput := by
      have h' := hlen
      rw [hlen4] at h'
      exact Nat.not_lt.mpr (Nat.le_trans h' (by decide))
    have hb' : bs[skipFrom bs 0]? = some (UInt8.ofNat 0x74) := by rw [hskip]; exact hb
    rcases parseValue_true_at (i := skipFrom bs 0) Limits.default.maxDepth hb' with
      ⟨_, p, hdone, htoks, hnext⟩ | ⟨hf, _⟩
    · rw [parseBytes_of_done bs p hdone hlenMax hbom]
      rw [hnext, htoks, hskip]
      have hskipge : ¬ skipFrom bs 4 < bs.length := by
        have := skipFrom_ge bs 4
        omega
      rw [if_neg hskipge]
      rw [if_pos (by simp [Limits.default])]
      rfl
    · rw [hskip] at hf
      rw [hf] at hpre
      cases hpre
  · have hskip : skipFrom bs 0 = 0 := skipFrom_zero_of_notWs hb (by decide)
    have hbom : HasBOMB bs = false := hasBOMB_false_of_lit_head (Or.inr (Or.inl rfl)) hb
    have hlen5 : literalLenOf 0x66 = 5 := by decide
    have hlenMax : ¬ bs.length > Limits.default.maxInput := by
      have h' := hlen
      rw [hlen5] at h'
      exact Nat.not_lt.mpr (Nat.le_trans h' (by decide))
    have hb' : bs[skipFrom bs 0]? = some (UInt8.ofNat 0x66) := by rw [hskip]; exact hb
    rcases parseValue_false_at (i := skipFrom bs 0) Limits.default.maxDepth hb' with
      ⟨_, p, hdone, htoks, hnext⟩ | ⟨hf, _⟩
    · rw [parseBytes_of_done bs p hdone hlenMax hbom]
      rw [hnext, htoks, hskip]
      have hskipge : ¬ skipFrom bs 5 < bs.length := by
        have := skipFrom_ge bs 5
        omega
      rw [if_neg hskipge]
      rw [if_pos (by simp [Limits.default])]
      rfl
    · rw [hskip] at hf
      rw [hf] at hpre
      cases hpre
  · have hskip : skipFrom bs 0 = 0 := skipFrom_zero_of_notWs hb (by decide)
    have hbom : HasBOMB bs = false := hasBOMB_false_of_lit_head (Or.inr (Or.inr rfl)) hb
    have hlen4 : literalLenOf 0x6E = 4 := by decide
    have hlenMax : ¬ bs.length > Limits.default.maxInput := by
      have h' := hlen
      rw [hlen4] at h'
      exact Nat.not_lt.mpr (Nat.le_trans h' (by decide))
    have hb' : bs[skipFrom bs 0]? = some (UInt8.ofNat 0x6E) := by rw [hskip]; exact hb
    rcases parseValue_null_at (i := skipFrom bs 0) Limits.default.maxDepth hb' with
      ⟨_, p, hdone, htoks, hnext⟩ | ⟨hf, _⟩
    · rw [parseBytes_of_done bs p hdone hlenMax hbom]
      rw [hnext, htoks, hskip]
      have hskipge : ¬ skipFrom bs 4 < bs.length := by
        have := skipFrom_ge bs 4
        omega
      rw [if_neg hskipge]
      rw [if_pos (by simp [Limits.default])]
      rfl
    · rw [hskip] at hf
      rw [hf] at hpre
      cases hpre

/-- On a covered document whose prefix test fails, `parseBytes` returns the
`badLiteral` error at the keyword's own byte string. -/
theorem parseBytes_lit_error {bs : Bytes} {c : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hb : bs[0]? = some (UInt8.ofNat c))
    (hlen : bs.length ≤ literalLenOf c)
    (hpre : HasPrefixB bs 0 (literalBytes c) = false) :
    parseBytes Limits.default bs =
      .error (.invalid (.badLiteral 0 (literalBytes c))) := by
  rcases hc with rfl | rfl | rfl
  · have hskip : skipFrom bs 0 = 0 := skipFrom_zero_of_notWs hb (by decide)
    have hbom : HasBOMB bs = false := hasBOMB_false_of_lit_head (Or.inl rfl) hb
    have hlen4 : literalLenOf 0x74 = 4 := by decide
    have hlenMax : ¬ bs.length > Limits.default.maxInput := by
      have h' := hlen
      rw [hlen4] at h'
      exact Nat.not_lt.mpr (Nat.le_trans h' (by decide))
    have hb' : bs[skipFrom bs 0]? = some (UInt8.ofNat 0x74) := by rw [hskip]; exact hb
    rcases parseValue_true_at (i := skipFrom bs 0) Limits.default.maxDepth hb' with
      ⟨hp, _⟩ | ⟨_, hfail⟩
    · rw [hskip] at hp; rw [hp] at hpre; cases hpre
    · rw [parseBytes_of_fail bs _ hfail hlenMax hbom]
      rw [hskip]
  · have hskip : skipFrom bs 0 = 0 := skipFrom_zero_of_notWs hb (by decide)
    have hbom : HasBOMB bs = false := hasBOMB_false_of_lit_head (Or.inr (Or.inl rfl)) hb
    have hlen5 : literalLenOf 0x66 = 5 := by decide
    have hlenMax : ¬ bs.length > Limits.default.maxInput := by
      have h' := hlen
      rw [hlen5] at h'
      exact Nat.not_lt.mpr (Nat.le_trans h' (by decide))
    have hb' : bs[skipFrom bs 0]? = some (UInt8.ofNat 0x66) := by rw [hskip]; exact hb
    rcases parseValue_false_at (i := skipFrom bs 0) Limits.default.maxDepth hb' with
      ⟨hp, _⟩ | ⟨_, hfail⟩
    · rw [hskip] at hp; rw [hp] at hpre; cases hpre
    · rw [parseBytes_of_fail bs _ hfail hlenMax hbom]
      rw [hskip]
  · have hskip : skipFrom bs 0 = 0 := skipFrom_zero_of_notWs hb (by decide)
    have hbom : HasBOMB bs = false := hasBOMB_false_of_lit_head (Or.inr (Or.inr rfl)) hb
    have hlen4 : literalLenOf 0x6E = 4 := by decide
    have hlenMax : ¬ bs.length > Limits.default.maxInput := by
      have h' := hlen
      rw [hlen4] at h'
      exact Nat.not_lt.mpr (Nat.le_trans h' (by decide))
    have hb' : bs[skipFrom bs 0]? = some (UInt8.ofNat 0x6E) := by rw [hskip]; exact hb
    rcases parseValue_null_at (i := skipFrom bs 0) Limits.default.maxDepth hb' with
      ⟨hp, _⟩ | ⟨_, hfail⟩
    · rw [hskip] at hp; rw [hp] at hpre; cases hpre
    · rw [parseBytes_of_fail bs _ hfail hlenMax hbom]
      rw [hskip]

#print axioms hasBOMB_false_of_lit_head
#print axioms parseValue_true
#print axioms parseValue_false
#print axioms parseValue_null
#print axioms parseBytes_of_done
#print axioms parseBytes_of_fail
#print axioms parseBytes_lit_ok
#print axioms parseBytes_lit_error

end Zjson.ParserProof.Reference
