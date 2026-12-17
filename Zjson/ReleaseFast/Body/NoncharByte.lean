/-
# The modeled `tw_has_nonchar_byte` and its skip soundness

The pinned helper (`kernel/json/tape_bodyscan.h`) tests 32-byte blocks for
`0xB7`/`0xBF` and then a scalar tail. `twNoncharScan` is that structure over a
logical byte list and `twHasNoncharByte` is the modeled helper. Its
specification says the Boolean result means exactly "some byte is `0xB7` or
`0xBF`", with both the block test and the scalar tail exercised.

The scan lemma is the companion fact: on a UTF-8-valid body with no candidate
byte, `tw_body_scan` enters no noncharacter branch and returns its incoming
flag. Equivalently, a raw encoded noncharacter in a valid UTF-8 body entails a
candidate byte.
-/
import Zjson.ParserProof.StringBytes.Composition
import Zjson.ParserProof.StringBytes.PolicyScan
import Zjson.ParserProof.StringBytes.Utf8Units
import Zjson.ParserProof.StringBody.Domains

set_option autoImplicit false
-- The scan induction elaborates at this depth; a larger limit makes the
-- arithmetic tactics explore the large induction context instead of closing it.
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

namespace Zjson.ReleaseFast.Body

open LeanLLVM.JSON
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes

/-! ## The helper model -/

/-- The candidate byte test: `0xB7` or `0xBF`. -/
def twNoncharByte (b : Nat) : Bool := b == 0xB7 || b == 0xBF

/-- The pinned helper's 32-byte block plus scalar tail, over a list. -/
def twNoncharScan (p : List Nat) : Bool :=
  match p with
  | [] => false
  | b :: t =>
      if 32 ≤ (b :: t).length then
        (((b :: t).take 32).any twNoncharByte) || twNoncharScan ((b :: t).drop 32)
      else
        twNoncharByte b || twNoncharScan t
termination_by p.length
decreasing_by
  all_goals
    simp only [List.length_drop, List.length_cons]
    omega

/-- The modeled `tw_has_nonchar_byte`. -/
def twHasNoncharByte (p : List Nat) : Bool := twNoncharScan p

/-- The block/tail helper is membership of a candidate byte in the list. -/
theorem twHasNoncharByte_eq_any (p : List Nat) :
    twHasNoncharByte p = p.any twNoncharByte := by
  have key : ∀ n, ∀ p : List Nat, p.length = n →
      twNoncharScan p = p.any twNoncharByte := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hp
      cases p with
      | nil => simp [twNoncharScan]
      | cons b t =>
        unfold twNoncharScan
        by_cases h32 : 32 ≤ (b :: t).length
        · rw [if_pos h32]
          have hdrop : ((b :: t).drop 32).length < n := by
            simp only [List.length_cons, List.length_drop] at hp ⊢
            omega
          rw [ih _ hdrop _ rfl, ← List.any_append, List.take_append_drop]
        · rw [if_neg h32]
          have ht : t.length < n := by
            simp only [List.length_cons] at hp; omega
          rw [ih _ ht _ rfl]
          rfl
  simpa [twHasNoncharByte] using key p.length p rfl

/-! ## The helper's specification -/

/-- The candidate test is true exactly on the two candidate bytes. -/
theorem twNoncharByte_eq_true_iff {b : Nat} :
    twNoncharByte b = true ↔ b = 0xB7 ∨ b = 0xBF := by
  simp [twNoncharByte, Bool.or_eq_true]

/-- The helper is true exactly when some byte is a candidate. -/
theorem twHasNoncharByte_eq_true_iff (p : List Nat) :
    twHasNoncharByte p = true ↔ ∃ b, b ∈ p ∧ (b = 0xB7 ∨ b = 0xBF) := by
  rw [twHasNoncharByte_eq_any, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, twNoncharByte_eq_true_iff.mp h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, twNoncharByte_eq_true_iff.mpr h⟩

/-- The helper is false exactly when no byte is a candidate. -/
theorem twHasNoncharByte_eq_false_iff (p : List Nat) :
    twHasNoncharByte p = false ↔ ∀ b, b ∈ p → b ≠ 0xB7 ∧ b ≠ 0xBF := by
  constructor
  · intro h b hb
    constructor
    · intro hb7
      have htrue : twHasNoncharByte p = true := by
        rw [twHasNoncharByte_eq_true_iff]
        exact ⟨b, hb, Or.inl hb7⟩
      rw [h] at htrue
      exact Bool.noConfusion htrue
    · intro hbBF
      have htrue : twHasNoncharByte p = true := by
        rw [twHasNoncharByte_eq_true_iff]
        exact ⟨b, hb, Or.inr hbBF⟩
      rw [h] at htrue
      exact Bool.noConfusion htrue
  · intro h
    cases hp : twHasNoncharByte p with
    | false => rfl
    | true =>
        obtain ⟨b, hb, hb'⟩ := (twHasNoncharByte_eq_true_iff p).mp hp
        rcases hb' with rfl | rfl
        · exact absurd rfl (h 0xB7 hb).1
        · exact absurd rfl (h 0xBF hb).2

/-- An all-ASCII list carries no candidate byte. -/
theorem twHasNoncharByte_eq_false_of_all_lt {p : List Nat}
    (h : ∀ b ∈ p, b < 0x80) : twHasNoncharByte p = false := by
  rw [twHasNoncharByte_eq_false_iff]
  intro b hb
  have hb80 : b < 0x80 := h b hb
  omega

/-- A body slice of a document with no candidate byte carries none either. -/
theorem twHasNoncharByte_eq_false_of_bodyList {doc : List Nat} {q c : Nat}
    (h : twHasNoncharByte doc = false) :
    twHasNoncharByte (bodyList doc q c) = false := by
  rw [twHasNoncharByte_eq_false_iff] at h ⊢
  intro b hb
  exact h b (List.mem_of_mem_drop (l := doc) (List.mem_of_mem_take hb))

/-! ## Arithmetic: a valid non-ASCII unit with no candidate is not a
noncharacter -/

/-- `IsNoncharacter` is false when the low 16 bits are not a noncharacter
pattern. -/
private theorem IsNoncharacter_eq_false_of {n r : Nat}
    (hmod : n % 0x10000 = r)
    (hrange : ¬ (0xFDD0 ≤ n ∧ n ≤ 0xFDEF))
    (h2 : r ≠ 0xFFFE) (h3 : r ≠ 0xFFFF) :
    IsNoncharacter n = false := by
  unfold IsNoncharacter
  have hboth : (decide (0xFDD0 ≤ n) && decide (n ≤ 0xFDEF)) = false := by
    by_cases hP : 0xFDD0 ≤ n
    · by_cases hQ : n ≤ 0xFDEF
      · exact absurd ⟨hP, hQ⟩ hrange
      · rw [decide_eq_false hQ]; simp
    · rw [decide_eq_false hP]; simp
  rw [hboth]
  have h2' : decide (r = 0xFFFE) = false := decide_eq_false h2
  have h3' : decide (r = 0xFFFF) = false := decide_eq_false h3
  rw [hmod, h2', h3']
  rfl

/-- Code points below `0xFDD0` are not noncharacters. -/
private theorem IsNoncharacter_eq_false_of_lt {n : Nat} (h : n < 0xFDD0) :
    IsNoncharacter n = false := by
  apply IsNoncharacter_eq_false_of (r := n)
  · exact Nat.mod_eq_of_lt (by omega)
  · omega
  · omega
  · omega

/-- A three-byte unit with continuation bytes at most `0xBF` and the first
continuation not a candidate is not a noncharacter. -/
private theorem cp3_nonchar_false {a b1 b2 : Nat} (ha0 : 0xE0 ≤ a) (ha1 : a ≤ 0xEF)
    (h1a : 0x80 ≤ b1) (h1b : b1 ≤ 0xBF)
    (h2a : 0x80 ≤ b2) (h2b : b2 ≤ 0xBF)
    (hb1 : b1 ≠ 0xB7 ∧ b1 ≠ 0xBF) (hb2 : b2 ≠ 0xB7 ∧ b2 ≠ 0xBF) :
    IsNoncharacter (cp3 a b1 b2) = false := by
  apply IsNoncharacter_eq_false_of (r := cp3 a b1 b2)
  · exact Nat.mod_eq_of_lt (by unfold cp3; omega)
  · unfold cp3; omega
  · unfold cp3; omega
  · unfold cp3; omega

/-- The `0xE0` three-byte branch's code point is below `0xFDD0`. -/
private theorem cp3_e0_lt {b1 b2 : Nat} (h1 : b1 ≤ 0xBF) (h2 : b2 ≤ 0xBF) :
    (b1 - 0x80) * 0x40 + (b2 - 0x80) < 0xFDD0 := by omega

/-- The `0xE1..0xEC` three-byte branch's code point is below `0xFDD0`. -/
private theorem cp3_e1ec_lt {a b1 b2 : Nat} (ha : a ≤ 0xEC)
    (h1 : b1 ≤ 0xBF) (h2 : b2 ≤ 0xBF) :
    (a - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) < 0xFDD0 := by omega

/-- The `0xED` three-byte branch's code point is below `0xFDD0`. -/
private theorem cp3_ed_lt {b1 b2 : Nat} (h1 : b1 ≤ 0x9F) (h2 : b2 ≤ 0xBF) :
    0xD000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) < 0xFDD0 := by omega

/- The low 16 bits of a four-byte unit. -/
set_option maxRecDepth 1000000 in
private theorem cp4_mod {a b1 b2 b3 : Nat}
    (h1a : 0x80 ≤ b1) (h1b : b1 ≤ 0xBF)
    (h2a : 0x80 ≤ b2) (h2b : b2 ≤ 0xBF)
    (h3a : 0x80 ≤ b3) (h3b : b3 ≤ 0xBF) :
    cp4 a b1 b2 b3 % 0x10000 =
      ((b1 - 0x80) % 16) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80) := by
  unfold cp4
  have h4 : (a - 0xF0) * 0x40000 = ((a - 0xF0) * 4) * 0x10000 := by
    rw [show (0x40000 : Nat) = 4 * 0x10000 by decide, Nat.mul_assoc]
  rw [h4]
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm (((a - 0xF0) * 4) * 0x10000)
    ((b1 - 0x80) * 0x1000 + ((b2 - 0x80) * 0x40 + (b3 - 0x80)))]
  rw [Nat.add_mul_mod_self_right]
  rw [Nat.add_mod]
  rw [Nat.mul_mod_mul_right (z := 0x1000) (x := (b1 - 0x80)) (y := 16)]
  have hYlt : (b2 - 0x80) * 0x40 + (b3 - 0x80) < 0x10000 := by omega
  rw [Nat.mod_eq_of_lt hYlt]
  have hSumLt : ((b1 - 0x80) % 16) * 0x1000 + ((b2 - 0x80) * 0x40 + (b3 - 0x80)) < 0x10000 := by
    have h1 : (b1 - 0x80) % 16 < 16 := Nat.mod_lt _ (by decide)
    omega
  rw [Nat.mod_eq_of_lt hSumLt]
  omega

/-- A four-byte unit above `0xFDEF` whose second continuation is not a
candidate is not a noncharacter. -/
private theorem cp4_nonchar_false {a b1 b2 b3 : Nat} (hbig : 0xFDEF < cp4 a b1 b2 b3)
    (h1a : 0x80 ≤ b1) (h1b : b1 ≤ 0xBF)
    (h2a : 0x80 ≤ b2) (h2b : b2 ≤ 0xBF)
    (h3a : 0x80 ≤ b3) (h3b : b3 ≤ 0xBF)
    (hb2 : b2 ≠ 0xB7 ∧ b2 ≠ 0xBF) :
    IsNoncharacter (cp4 a b1 b2 b3) = false := by
  apply IsNoncharacter_eq_false_of
    (r := ((b1 - 0x80) % 16) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80))
  · exact cp4_mod h1a h1b h2a h2b h3a h3b
  · omega
  · omega
  · omega

/-- The `0xF0` four-byte branch's code point is above `0xFDEF`. -/
private theorem cp4_f0_gt {b1 b2 b3 : Nat} (h1 : 0x90 ≤ b1) :
    0xFDEF < cp4 0xF0 b1 b2 b3 := by
  unfold cp4; omega

/-- The `0xF1..0xF3` four-byte branch's code point is above `0xFDEF`. -/
private theorem cp4_f1f3_gt {a b1 b2 b3 : Nat} (h1 : 0xF1 ≤ a) :
    0xFDEF < cp4 a b1 b2 b3 := by
  unfold cp4; omega

/-- The `0xF4` four-byte branch's code point is above `0xFDEF`. -/
private theorem cp4_f4_gt {b1 b2 b3 : Nat} :
    0xFDEF < cp4 0xF4 b1 b2 b3 := by
  unfold cp4; omega

/-! ## The hard scan lemma -/

private theorem twScanFrom_nonchar_eq_found_aux :
    ∀ (body : List Nat) (base : Nat) (found : Bool) (nc : Nat),
      utf8Ok body = true →
      (∀ b ∈ body, b ≠ 0xB7 ∧ b ≠ 0xBF) →
      (twScanFrom body base found nc).nonchar = found := by
  have key : ∀ n, ∀ body : List Nat, body.length = n →
      ∀ base found nc, utf8Ok body = true →
        (∀ b ∈ body, b ≠ 0xB7 ∧ b ≠ 0xBF) →
        (twScanFrom body base found nc).nonchar = found := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro body hbody base found nc h hne
      cases body with
      | nil => simp [twScanFrom_nil]
      | cons a rest =>
        by_cases ha : a < 0x80
        · have h' : utf8Ok rest = true := by
            rw [utf8Ok_cons_ascii ha] at h
            exact h
          rw [twScanFrom_skip (b := a) (t := rest) (base := base)
            (found := found) (nc := nc) (by omega)]
          have hlt : rest.length < n := by
            simp only [List.length_cons] at hbody; omega
          exact ih rest.length hlt rest rfl (base + 1) found nc h'
            (fun b hb => hne b (List.mem_cons_of_mem a hb))
        · have h50 : ¬ a < 0x80 := ha
          rw [utf8Ok.eq_def] at h
          dsimp only at h
          rw [if_neg h50] at h
          cases hu : rawUnit a rest with
          | bad => rw [hu] at h; exact absurd h (by simp)
          | ok cp w =>
            rw [hu] at h
            have hrestlt : rest.length < n := by
              simp only [List.length_cons] at hbody; omega
            have hw := rawUnit_ok_width h50 hu
            have hw' : w = 2 ∨ w = 3 ∨ w = 4 := by omega
            rcases hw' with rfl | rfl | rfl
            · rw [twScanFrom_valid_two h50 hu]
              have h' : utf8Ok (rest.drop 1) = true := by simpa using h
              have hdrop : (rest.drop 1).length < n := by
                rw [List.length_drop]; omega
              exact ih (rest.drop 1).length hdrop (rest.drop 1) rfl (base + 2) found nc h'
                (fun b hb => hne b (by
                  have hm := List.mem_of_mem_drop (l := rest) (i := 1) hb
                  exact List.mem_cons_of_mem a hm))
            · have h' : utf8Ok (rest.drop 2) = true := by simpa using h
              have hdrop : (rest.drop 2).length < n := by
                rw [List.length_drop]; omega
              rcases rawUnit_ok_three_shape h50 hu with
                ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
                ⟨hB1, hB2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
                ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
                ⟨hB1, hB2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩
              · rw [twScanFrom_skip (b := 0xE0) (t := b1 :: b2 :: rest2) (by omega),
                  twScanFrom_skip (b := b1) (t := b2 :: rest2) (by omega),
                  twScanFrom_skip (b := b2) (t := rest2) (by omega)]
                have h'2 : utf8Ok rest2 = true := by simpa using h'
                have hd : rest2.length < n := by simpa using hdrop
                exact ih rest2.length hd rest2 rfl (base + 3) found nc h'2
                  (fun b hb => hne b (by simp [hb]))
              · rw [twScanFrom_skip (b := a) (t := b1 :: b2 :: rest2) (by omega),
                  twScanFrom_skip (b := b1) (t := b2 :: rest2) (by omega),
                  twScanFrom_skip (b := b2) (t := rest2) (by omega)]
                have h'2 : utf8Ok rest2 = true := by simpa using h'
                have hd : rest2.length < n := by simpa using hdrop
                exact ih rest2.length hd rest2 rfl (base + 3) found nc h'2
                  (fun b hb => hne b (by simp [hb]))
              · have hns : ¬ (0xA0 ≤ b1 ∧ b1 ≤ 0xBF) := by omega
                rw [twScanFrom_ed_nosur (b1 := b1) (t := b2 :: rest2) hns]
                simp only [List.drop]
                have h'2 : utf8Ok rest2 = true := by simpa using h'
                have hd : rest2.length < n := by simpa using hdrop
                exact ih rest2.length hd rest2 rfl (base + 3) found nc h'2
                  (fun b hb => hne b (by simp [hb]))
              · have hnc : IsNoncharacter (cp3 a b1 b2) = false :=
                  cp3_nonchar_false (by omega) (by omega) h1a h1b h2a h2b
                    (hne b1 (by simp)) (hne b2 (by simp))
                rw [twScanFrom_three (b0 := a) (b1 := b1) (b2 := b2) (t := rest2)
                  (by omega) (by omega) (by omega)]
                rw [if_neg (by simpa using hnc)]
                have h'2 : utf8Ok rest2 = true := by simpa using h'
                have hd : rest2.length < n := by simpa using hdrop
                exact ih rest2.length hd rest2 rfl (base + 3) found nc h'2
                  (fun b hb => hne b (by simp [hb]))
            · have h' : utf8Ok (rest.drop 3) = true := by simpa using h
              have hdrop : (rest.drop 3).length < n := by
                rw [List.length_drop]; omega
              obtain ⟨-, hsur, -⟩ := rawUnit_ok_cp_bounds h50 hu
              rcases rawUnit_ok_four_shape h50 hu with
                ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
                ⟨hB1, hB2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
                ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
              · have hns : ¬ IsSurrogateCp (cp4 0xF0 b1 b2 b3) := by
                  rw [show cp4 0xF0 b1 b2 b3 = cp by unfold cp4; omega]; exact hsur
                have hnc : IsNoncharacter (cp4 0xF0 b1 b2 b3) = false :=
                  cp4_nonchar_false (a := 0xF0) (cp4_f0_gt h1a)
                    (by omega) h1b h2a h2b h3a h3b (hne b2 (by simp))
                rw [twScanFrom_four (b0 := 0xF0) (b1 := b1) (b2 := b2) (b3 := b3)
                  (t := rest3) (by omega) (by omega) (by omega) (by omega)]
                rw [if_neg (by simpa using hns), if_neg (by simpa using hnc)]
                have h'3 : utf8Ok rest3 = true := by simpa using h'
                have hd : rest3.length < n := by simpa using hdrop
                exact ih rest3.length hd rest3 rfl (base + 4) found nc h'3
                  (fun b hb => hne b (by simp [hb]))
              · have hns : ¬ IsSurrogateCp (cp4 a b1 b2 b3) := by
                  rw [show cp4 a b1 b2 b3 = cp by unfold cp4; omega]; exact hsur
                have hnc : IsNoncharacter (cp4 a b1 b2 b3) = false :=
                  cp4_nonchar_false (a := a) (cp4_f1f3_gt hB1)
                    h1a h1b h2a h2b h3a h3b (hne b2 (by simp))
                rw [twScanFrom_four (b0 := a) (b1 := b1) (b2 := b2) (b3 := b3)
                  (t := rest3) (by omega) (by omega) (by omega) (by omega)]
                rw [if_neg (by simpa using hns), if_neg (by simpa using hnc)]
                have h'3 : utf8Ok rest3 = true := by simpa using h'
                have hd : rest3.length < n := by simpa using hdrop
                exact ih rest3.length hd rest3 rfl (base + 4) found nc h'3
                  (fun b hb => hne b (by simp [hb]))
              · have hns : ¬ IsSurrogateCp (cp4 0xF4 b1 b2 b3) := by
                  rw [show cp4 0xF4 b1 b2 b3 = cp by unfold cp4; omega]; exact hsur
                have hnc : IsNoncharacter (cp4 0xF4 b1 b2 b3) = false :=
                  cp4_nonchar_false (a := 0xF4) cp4_f4_gt
                    h1a (by omega) h2a h2b h3a h3b (hne b2 (by simp))
                rw [twScanFrom_four (b0 := 0xF4) (b1 := b1) (b2 := b2) (b3 := b3)
                  (t := rest3) (by omega) (by omega) (by omega) (by omega)]
                rw [if_neg (by simpa using hns), if_neg (by simpa using hnc)]
                have h'3 : utf8Ok rest3 = true := by simpa using h'
                have hd : rest3.length < n := by simpa using hdrop
                exact ih rest3.length hd rest3 rfl (base + 4) found nc h'3
                  (fun b hb => hne b (by simp [hb]))
  intro body base found nc h hne
  exact key body.length body rfl base found nc h hne

/-- On a UTF-8-valid body with no `0xB7`/`0xBF` byte the policy scan returns
its incoming noncharacter flag. -/
theorem twScanFrom_nonchar_of_utf8Ok_of_noCandidate
    (body : List Nat) (base : Nat) (found : Bool) (nc : Nat)
    (hutf : utf8Ok body = true)
    (hnc : ∀ b ∈ body, b ≠ 0xB7 ∧ b ≠ 0xBF) :
    (twScanFrom body base found nc).nonchar = found :=
  twScanFrom_nonchar_eq_found_aux body base found nc hutf hnc

/-- On a UTF-8-valid body with no candidate byte the body scan's noncharacter
flag is clear. -/
theorem twBodyScan_nonchar_false_of_utf8Ok_of_noCandidate
    (body : List Nat)
    (hutf : utf8Ok body = true)
    (hnc : twHasNoncharByte body = false) :
    (twBodyScan body).nonchar = false := by
  have hne : ∀ b ∈ body, b ≠ 0xB7 ∧ b ≠ 0xBF :=
    (twHasNoncharByte_eq_false_iff body).mp hnc
  simpa [twBodyScan] using
    twScanFrom_nonchar_of_utf8Ok_of_noCandidate body 0 false 0 hutf hne

#print axioms twNoncharByte
#print axioms twNoncharScan
#print axioms twHasNoncharByte
#print axioms twHasNoncharByte_eq_any
#print axioms twNoncharByte_eq_true_iff
#print axioms twHasNoncharByte_eq_true_iff
#print axioms twHasNoncharByte_eq_false_iff
#print axioms twHasNoncharByte_eq_false_of_all_lt
#print axioms twHasNoncharByte_eq_false_of_bodyList
#print axioms twScanFrom_nonchar_of_utf8Ok_of_noCandidate
#print axioms twBodyScan_nonchar_false_of_utf8Ok_of_noCandidate

end Zjson.ReleaseFast.Body
