/-
# The policy scan on a UTF-8-valid body

`tw_body_scan` is not a UTF-8 validator: it steps one byte at a time below `ED`,
consumes three bytes on the three-byte rows, and four on the four-byte rows, and
flags a surrogate on the raw `ED A0..BF` shape or on a four-byte code point in
the surrogate range. A body the staging UTF-8 gate accepts has no such unit, so
its surrogate flag is clear.
-/
import Zjson.ParserProof.StringBytes.Composition
import Zjson.ParserProof.StringBytes.PolicyScan
import Zjson.ParserProof.StringBytes.Utf8Units

set_option autoImplicit false

namespace Zjson.ReleaseFast.Body

open LeanLLVM.JSON
open Zjson.ParserProof.StringBytes

/-- A UTF-8-valid body carries no surrogate unit, so the policy scan's
surrogate flag is clear. The statement is generalized over the scan state
because a noncharacter found earlier changes `found`/`nc` but not the surrogate
decision. -/
theorem twScanFrom_surrogate_false_of_utf8Ok :
    ∀ (body : List Nat) (base : Nat) (found : Bool) (nc : Nat),
      utf8Ok body = true → (twScanFrom body base found nc).surrogate = false := by
  have key : ∀ n, ∀ body : List Nat, body.length = n →
      ∀ base found nc, utf8Ok body = true →
        (twScanFrom body base found nc).surrogate = false := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro body hbody base found nc h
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
        · have h50 : ¬ a < 0x80 := ha
          rw [utf8Ok.eq_def] at h
          dsimp only at h
          rw [if_neg h50] at h
          cases hu : rawUnit a rest with
          | bad => rw [hu] at h; exact absurd h (by simp)
          | ok cp w =>
            rw [hu] at h
            have hw := rawUnit_ok_width h50 hu
            have hw' : w = 2 ∨ w = 3 ∨ w = 4 := by omega
            have hlt : rest.length < n := by
              simp only [List.length_cons] at hbody; omega
            rcases hw' with rfl | rfl | rfl
            · -- width 2: a two-byte unit is always skipped
              rw [twScanFrom_valid_two h50 hu]
              have h' : utf8Ok (rest.drop 1) = true := by simpa using h
              have hdrop : (rest.drop 1).length < n := by
                rw [List.length_drop]; omega
              exact ih (rest.drop 1).length hdrop (rest.drop 1) rfl (base + 2) found nc (by simpa using h')
            · -- width 3
              have h' : utf8Ok (rest.drop 2) = true := by simpa using h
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
                exact ih (rest2.length) (by simpa using hdrop) rest2 rfl (base + 3) found nc (by simpa using h')
              · rw [twScanFrom_skip (b := a) (t := b1 :: b2 :: rest2) (by omega),
                  twScanFrom_skip (b := b1) (t := b2 :: rest2) (by omega),
                  twScanFrom_skip (b := b2) (t := rest2) (by omega)]
                exact ih (rest2.length) (by simpa using hdrop) rest2 rfl (base + 3) found nc (by simpa using h')
              · have h1 : ¬ (0xA0 ≤ b1 ∧ b1 ≤ 0xBF) := by omega
                rw [twScanFrom_ed_nosur (b1 := b1) (t := b2 :: rest2) h1]
                simp only [List.drop]
                exact ih (rest2.length) (by simpa using hdrop) rest2 rfl (base + 3) found nc (by simpa using h')
              · have hle : 0xED ≤ a := by omega
                have hne : a ≠ 0xED := by omega
                have hltF : a < 0xF0 := by omega
                rw [twScanFrom_three (b0 := a) (b1 := b1) (b2 := b2) (t := rest2)
                  hle hne hltF]
                by_cases hnc : IsNoncharacter (cp3 a b1 b2) = true
                · rw [if_pos hnc]
                  by_cases hf : found = true
                  · rw [if_pos hf]
                    exact ih rest2.length (by simpa using hdrop) rest2 rfl (base + 3) found nc (by simpa using h')
                  · rw [if_neg hf]
                    exact ih rest2.length (by simpa using hdrop) rest2 rfl (base + 3) true base (by simpa using h')
                · rw [if_neg (by simpa using hnc)]
                  exact ih rest2.length (by simpa using hdrop) rest2 rfl (base + 3) found nc (by simpa using h')
            · -- width 4
              obtain ⟨-, hsur, -⟩ := rawUnit_ok_cp_bounds h50 hu
              have h' : utf8Ok (rest.drop 3) = true := by simpa using h
              have hdrop : (rest.drop 3).length < n := by
                rw [List.length_drop]; omega
              rcases rawUnit_ok_four_shape h50 hu with
                ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
                ⟨hB1, hB2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
                ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
              · have hcp4 : cp4 0xF0 b1 b2 b3 = cp := by unfold cp4; omega
                have hns : ¬ IsSurrogateCp (cp4 0xF0 b1 b2 b3) := by rw [hcp4]; exact hsur
                rw [twScanFrom_four (b0 := 0xF0) (b1 := b1) (b2 := b2) (b3 := b3)
                  (t := rest3) (by omega) (by omega) (by omega) (by omega), if_neg hns]
                by_cases hnc : IsNoncharacter (cp4 0xF0 b1 b2 b3) = true
                · rw [if_pos hnc]
                  by_cases hf : found = true
                  · rw [if_pos hf]
                    exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) found nc (by simpa using h')
                  · rw [if_neg hf]
                    exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) true base (by simpa using h')
                · rw [if_neg (by simpa using hnc)]
                  exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) found nc (by simpa using h')
              · have hcp4 : cp4 a b1 b2 b3 = cp := by unfold cp4; omega
                have hns : ¬ IsSurrogateCp (cp4 a b1 b2 b3) := by rw [hcp4]; exact hsur
                rw [twScanFrom_four (b0 := a) (b1 := b1) (b2 := b2) (b3 := b3)
                  (t := rest3) (by omega) (by omega) (by omega) (by omega), if_neg hns]
                by_cases hnc : IsNoncharacter (cp4 a b1 b2 b3) = true
                · rw [if_pos hnc]
                  by_cases hf : found = true
                  · rw [if_pos hf]
                    exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) found nc (by simpa using h')
                  · rw [if_neg hf]
                    exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) true base (by simpa using h')
                · rw [if_neg (by simpa using hnc)]
                  exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) found nc (by simpa using h')
              · have hcp4 : cp4 0xF4 b1 b2 b3 = cp := by unfold cp4; omega
                have hns : ¬ IsSurrogateCp (cp4 0xF4 b1 b2 b3) := by rw [hcp4]; exact hsur
                rw [twScanFrom_four (b0 := 0xF4) (b1 := b1) (b2 := b2) (b3 := b3)
                  (t := rest3) (by omega) (by omega) (by omega) (by omega), if_neg hns]
                by_cases hnc : IsNoncharacter (cp4 0xF4 b1 b2 b3) = true
                · rw [if_pos hnc]
                  by_cases hf : found = true
                  · rw [if_pos hf]
                    exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) found nc (by simpa using h')
                  · rw [if_neg hf]
                    exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) true base (by simpa using h')
                · rw [if_neg (by simpa using hnc)]
                  exact ih rest3.length (by simpa using hdrop) rest3 rfl (base + 4) found nc (by simpa using h')
  intro body base found nc h
  exact key body.length body rfl base found nc h

/-- The policy scan's surrogate flag is clear on a UTF-8-valid body. -/
theorem twBodyScan_surrogate_false_of_utf8Ok {body : List Nat}
    (h : utf8Ok body = true) : (twBodyScan body).surrogate = false := by
  simpa [twBodyScan] using
    twScanFrom_surrogate_false_of_utf8Ok body 0 false 0 h

end Zjson.ReleaseFast.Body
