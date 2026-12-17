/-
# The walk's three-policy composition

On bodies whose bytes are below `256`, the raw decision accepts exactly when the
escape/control validator accepts, the byte stream is valid UTF-8, and the
`tw_body_scan` policy model finds neither a noncharacter nor a surrogate. This
is the precise statement that the pinned walk's escape validation, UTF-8
decoding, and policy scan compose to the raw decision. It is an acceptance
equivalence, not a commutation of the three scans in sequence.
-/
import Zjson.ParserProof.StringBytes.PolicyScan
import Zjson.ParserProof.StringBytes.RawVerdict

namespace Zjson.ParserProof.StringBytes

open LeanLLVM.JSON
open Zjson.ParserProof.StringBody

set_option maxRecDepth 1000000

/-- The byte stream is valid UTF-8: every unit decodes, stepping by its width. -/
def utf8Ok : List Nat → Bool
  | [] => true
  | b :: rest =>
      if b < 0x80 then utf8Ok rest
      else match rawUnit b rest with
        | .ok _ w => utf8Ok (rest.drop (w - 1))
        | .bad => false
termination_by body => body.length
decreasing_by
  all_goals
    try rw [List.length_drop]
    simp only [List.length_cons] at *
    omega

/-! ## UTF-8 stepping lemmas -/

@[simp] theorem utf8Ok_nil : utf8Ok [] = true := by
  unfold utf8Ok
  rfl

theorem utf8Ok_cons_ascii {b : Nat} {rest : List Nat} (h : b < 0x80) :
    utf8Ok (b :: rest) = utf8Ok rest := by
  conv => lhs; rw [utf8Ok.eq_def]
  simp [h]

theorem utf8Ok_esc2 {e : Nat} {rest : List Nat} (he : e < 0x80) :
    utf8Ok (0x5C :: e :: rest) = utf8Ok rest := by
  rw [utf8Ok_cons_ascii (by omega : (0x5C : Nat) < 0x80),
    utf8Ok_cons_ascii he]

theorem utf8Ok_esc6 {h0 h1 h2 h3 : Nat} {rest : List Nat}
    (h0' : h0 < 0x80) (h1' : h1 < 0x80) (h2' : h2 < 0x80) (h3' : h3 < 0x80) :
    utf8Ok (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest) = utf8Ok rest := by
  rw [utf8Ok_cons_ascii (by omega : (0x5C : Nat) < 0x80),
    utf8Ok_cons_ascii (by omega : (0x75 : Nat) < 0x80),
    utf8Ok_cons_ascii h0', utf8Ok_cons_ascii h1',
    utf8Ok_cons_ascii h2', utf8Ok_cons_ascii h3']

theorem utf8Ok_esc12 {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest : List Nat}
    (h0' : h0 < 0x80) (h1' : h1 < 0x80) (h2' : h2 < 0x80) (h3' : h3 < 0x80)
    (l0' : l0 < 0x80) (l1' : l1 < 0x80) (l2' : l2 < 0x80) (l3' : l3 < 0x80) :
    utf8Ok (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
      0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest) = utf8Ok rest := by
  rw [utf8Ok_cons_ascii (by omega : (0x5C : Nat) < 0x80),
    utf8Ok_cons_ascii (by omega : (0x75 : Nat) < 0x80),
    utf8Ok_cons_ascii h0', utf8Ok_cons_ascii h1',
    utf8Ok_cons_ascii h2', utf8Ok_cons_ascii h3',
    utf8Ok_cons_ascii (by omega : (0x5C : Nat) < 0x80),
    utf8Ok_cons_ascii (by omega : (0x75 : Nat) < 0x80),
    utf8Ok_cons_ascii l0', utf8Ok_cons_ascii l1',
    utf8Ok_cons_ascii l2', utf8Ok_cons_ascii l3']

/-- An accepting raw unit steps `utf8Ok` to the unit's suffix. -/
theorem utf8Ok_utf8 {b cp w : Nat} {rest : List Nat} (hb : ¬ b < 0x80)
    (hu : rawUnit b rest = .ok cp w) :
    utf8Ok (b :: rest) = utf8Ok (rest.drop (w - 1)) := by
  conv => lhs; rw [utf8Ok.eq_def]
  simp [hb, hu]

/-- A refused raw unit makes `utf8Ok` false. -/
theorem utf8Ok_bad {b : Nat} {rest : List Nat} (hb : ¬ b < 0x80)
    (hu : rawUnit b rest = .bad) : utf8Ok (b :: rest) = false := by
  conv => lhs; rw [utf8Ok.eq_def]
  simp [hb, hu]

/-! ## ASCII-prefix facts -/

/-- A hex digit is below `0x80`. -/
theorem hexVal_lt_80 {b x : Nat} (h : hexVal b = some x) : b < 0x80 := by
  unfold hexVal at h
  by_cases h1 : 0x30 ≤ b ∧ b ≤ 0x39
  · omega
  · rw [if_neg h1] at h
    by_cases h2 : 0x41 ≤ b ∧ b ≤ 0x46
    · omega
    · rw [if_neg h2] at h
      by_cases h3 : 0x61 ≤ b ∧ b ≤ 0x66
      · omega
      · rw [if_neg h3] at h
        simp at h

/-- Every digit of an accepted four-digit hex window is below `0x80`. -/
theorem hex4Nat_digits_lt {h0 h1 h2 h3 c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c) :
    h0 < 0x80 ∧ h1 < 0x80 ∧ h2 < 0x80 ∧ h3 < 0x80 := by
  cases e0 : hexVal h0 with
  | none => simp [hex4Nat, e0] at hx
  | some x0 =>
    cases e1 : hexVal h1 with
    | none => simp [hex4Nat, e0, e1] at hx
    | some x1 =>
      cases e2 : hexVal h2 with
      | none => simp [hex4Nat, e0, e1, e2] at hx
      | some x2 =>
        cases e3 : hexVal h3 with
        | none => simp [hex4Nat, e0, e1, e2, e3] at hx
        | some x3 =>
          exact ⟨hexVal_lt_80 e0, hexVal_lt_80 e1, hexVal_lt_80 e2, hexVal_lt_80 e3⟩

/-- A simple-escape byte is below `0x80`. -/
theorem isEscByte_lt {e : Nat} (h : isEscByte e = true) : e < 0x80 := by
  unfold isEscByte at h
  simp at h
  omega

/-! ## Raw acceptance implies UTF-8 validity -/

theorem utf8Ok_of_rawVerdictFrom_none {body : List Nat} {p : Nat}
    (h : rawVerdictFrom body p = none) : utf8Ok body = true := by
  have key : ∀ n, ∀ body : List Nat, body.length = n → ∀ p,
      rawVerdictFrom body p = none → utf8Ok body = true := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro body hlen p h
      cases body with
      | nil => exact utf8Ok_nil
      | cons b rest =>
        by_cases hlt : b < 0x20
        · rw [rawVerdictFrom_control b rest p hlt] at h
          simp at h
        · by_cases hbs : b = 0x5C
          · subst hbs
            cases rest with
            | nil =>
                unfold rawVerdictFrom at h
                simp at h
            | cons e rest1 =>
              by_cases hes : isEscByte e = true
              · rw [rawVerdictFrom_simple e rest1 p hes] at h
                rw [utf8Ok_esc2 (isEscByte_lt hes)]
                have hlt1 : rest1.length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                exact ih rest1.length hlt1 rest1 rfl (p + 2) h
              · have hesf : isEscByte e = false := by cases h : isEscByte e <;> simp_all
                by_cases heu : e = 0x75
                · subst heu
                  cases rest1 with
                  | nil =>
                      unfold rawVerdictFrom at h
                      simp [isEscByte] at h
                  | cons h0 r1 =>
                    cases r1 with
                    | nil =>
                        unfold rawVerdictFrom at h
                        simp [isEscByte] at h
                    | cons h1 r2 =>
                      cases r2 with
                      | nil =>
                          unfold rawVerdictFrom at h
                          simp [isEscByte] at h
                      | cons h2 r3 =>
                        cases r3 with
                        | nil =>
                            unfold rawVerdictFrom at h
                            simp [isEscByte] at h
                        | cons h3 rest2 =>
                          cases hx : hex4Nat h0 h1 h2 h3 with
                          | none =>
                              rw [rawVerdictFrom_uchar_badHex hx] at h
                              simp at h
                          | some c =>
                            by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                            · by_cases hpair : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                              · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hpair
                                cases hy : hex4Nat l0 l1 l2 l3 with
                                | none =>
                                    rw [rawVerdictFrom_pair_badHex hx hhi hy] at h
                                    simp at h
                                | some lo =>
                                  by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                  · by_cases hnc : IsNoncharacter
                                        (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                    · rw [rawVerdictFrom_pair_noncharacter hx hhi hy hlo hnc] at h
                                      simp at h
                                    · have hnc' : IsNoncharacter
                                          (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = false := by
                                        cases hh : IsNoncharacter
                                          (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) <;> simp_all
                                      rw [rawVerdictFrom_pair hx hhi hy hlo hnc'] at h
                                      rw [utf8Ok_esc12 (hex4Nat_digits_lt hx).1
                                        (hex4Nat_digits_lt hx).2.1 (hex4Nat_digits_lt hx).2.2.1
                                        (hex4Nat_digits_lt hx).2.2.2 (hex4Nat_digits_lt hy).1
                                        (hex4Nat_digits_lt hy).2.1 (hex4Nat_digits_lt hy).2.2.1
                                        (hex4Nat_digits_lt hy).2.2.2]
                                      have hlt3 : rest3.length < n := by
                                        simp only [List.length_cons] at hlen ⊢; omega
                                      exact ih rest3.length hlt3 rest3 rfl (p + 12) h
                                  · rw [rawVerdictFrom_pair_badLow hx hhi hy hlo] at h
                                    simp at h
                              · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                  rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                  fun l0 l1 l2 l3 rest3 heq => hpair ⟨l0, l1, l2, l3, rest3, heq⟩
                                rw [rawVerdictFrom_pair_fail hx hhi hfail] at h
                                simp at h
                            · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                              · rw [rawVerdictFrom_uchar_low hx hhi hlo] at h
                                simp at h
                              · by_cases hnc : IsNoncharacter c = true
                                · rw [rawVerdictFrom_noncharacter hx hhi hlo hnc] at h
                                  simp at h
                                · have hnc' : IsNoncharacter c = false := by
                                    cases hh : IsNoncharacter c <;> simp_all
                                  rw [rawVerdictFrom_uchar hx hhi hlo hnc'] at h
                                  rw [utf8Ok_esc6 (hex4Nat_digits_lt hx).1
                                    (hex4Nat_digits_lt hx).2.1 (hex4Nat_digits_lt hx).2.2.1
                                    (hex4Nat_digits_lt hx).2.2.2]
                                  have hlt2 : rest2.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  exact ih rest2.length hlt2 rest2 rfl (p + 6) h
                · rw [rawVerdictFrom_escape_bad e rest1 p hesf heu] at h
                  simp at h
          · by_cases h80 : b < 0x80
            · rw [rawVerdictFrom_ascii b rest p (by omega) hbs h80] at h
              rw [utf8Ok_cons_ascii h80]
              have hltrest : rest.length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              exact ih rest.length hltrest rest rfl (p + 1) h
            · cases hu : rawUnit b rest with
              | bad =>
                  rw [rawVerdictFrom_badUTF8 h80 hu] at h
                  simp at h
              | ok cp w =>
                  by_cases hnc : IsNoncharacter cp = true
                  · rw [rawVerdictFrom_utf8_noncharacter h80 hu hnc] at h
                    simp at h
                  · have hnc' : IsNoncharacter cp = false := by
                      cases hh : IsNoncharacter cp <;> simp_all
                    rw [rawVerdictFrom_utf8_ok h80 hu hnc'] at h
                    rw [utf8Ok_utf8 h80 hu]
                    have hw := rawUnit_ok_width h80 hu
                    have hdrop : (rest.drop (w - 1)).length < n := by
                      simp only [List.length_cons] at hlen
                      rw [List.length_drop]
                      omega
                    exact ih (rest.drop (w - 1)).length hdrop (rest.drop (w - 1)) rfl
                      (p + w) h
  exact key body.length body rfl p h

/-! ## Raw acceptance leaves the policy scan clean -/

theorem twBodyScan_clean_of_rawVerdictFrom_none {body : List Nat} {p : Nat}
    (h : rawVerdictFrom body p = none) :
    (twBodyScan body).nonchar = false ∧ (twBodyScan body).surrogate = false := by
  have key : ∀ n, ∀ body : List Nat, body.length = n → ∀ p (base : Nat) (found : Bool) (nc : Nat),
      rawVerdictFrom body p = none → found = false →
      (twScanFrom body base found nc).nonchar = false ∧
      (twScanFrom body base found nc).surrogate = false := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro body hlen p base found nc h hfnd
      cases body with
      | nil => subst hfnd; simp [twScanFrom_nil]
      | cons b rest =>
        by_cases hlt : b < 0x20
        · rw [rawVerdictFrom_control b rest p hlt] at h
          simp at h
        · by_cases hbs : b = 0x5C
          · subst hbs
            cases rest with
            | nil =>
                unfold rawVerdictFrom at h
                simp at h
            | cons e rest1 =>
              by_cases hes : isEscByte e = true
              · rw [rawVerdictFrom_simple e rest1 p hes] at h
                rw [twScanFrom_esc2 (by have := isEscByte_lt hes; omega)]
                have hlt1 : rest1.length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                exact ih rest1.length hlt1 rest1 rfl (p + 2) (base + 2) found nc h hfnd
              · have hesf : isEscByte e = false := by cases h : isEscByte e <;> simp_all
                by_cases heu : e = 0x75
                · subst heu
                  cases rest1 with
                  | nil =>
                      unfold rawVerdictFrom at h
                      simp [isEscByte] at h
                  | cons h0 r1 =>
                    cases r1 with
                    | nil =>
                        unfold rawVerdictFrom at h
                        simp [isEscByte] at h
                    | cons h1 r2 =>
                      cases r2 with
                      | nil =>
                          unfold rawVerdictFrom at h
                          simp [isEscByte] at h
                      | cons h2 r3 =>
                        cases r3 with
                        | nil =>
                            unfold rawVerdictFrom at h
                            simp [isEscByte] at h
                        | cons h3 rest2 =>
                          cases hx : hex4Nat h0 h1 h2 h3 with
                          | none =>
                              rw [rawVerdictFrom_uchar_badHex hx] at h
                              simp at h
                          | some c =>
                            by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                            · by_cases hpair : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                              · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hpair
                                cases hy : hex4Nat l0 l1 l2 l3 with
                                | none =>
                                    rw [rawVerdictFrom_pair_badHex hx hhi hy] at h
                                    simp at h
                                | some lo =>
                                  by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                  · by_cases hnc : IsNoncharacter
                                        (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                    · rw [rawVerdictFrom_pair_noncharacter hx hhi hy hlo hnc] at h
                                      simp at h
                                    · have hnc' : IsNoncharacter
                                          (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = false := by
                                        cases hh : IsNoncharacter
                                          (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) <;> simp_all
                                      rw [rawVerdictFrom_pair hx hhi hy hlo hnc'] at h
                                      rw [twScanFrom_esc12
                                        (by have := (hex4Nat_digits_lt hx).1; omega)
                                        (by have := (hex4Nat_digits_lt hx).2.1; omega)
                                        (by have := (hex4Nat_digits_lt hx).2.2.1; omega)
                                        (by have := (hex4Nat_digits_lt hx).2.2.2; omega)
                                        (by have := (hex4Nat_digits_lt hy).1; omega)
                                        (by have := (hex4Nat_digits_lt hy).2.1; omega)
                                        (by have := (hex4Nat_digits_lt hy).2.2.1; omega)
                                        (by have := (hex4Nat_digits_lt hy).2.2.2; omega)]
                                      have hlt3 : rest3.length < n := by
                                        simp only [List.length_cons] at hlen ⊢; omega
                                      exact ih rest3.length hlt3 rest3 rfl (p + 12) (base + 12)
                                        found nc h hfnd
                                  · rw [rawVerdictFrom_pair_badLow hx hhi hy hlo] at h
                                    simp at h
                              · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                  rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                  fun l0 l1 l2 l3 rest3 heq => hpair ⟨l0, l1, l2, l3, rest3, heq⟩
                                rw [rawVerdictFrom_pair_fail hx hhi hfail] at h
                                simp at h
                            · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                              · rw [rawVerdictFrom_uchar_low hx hhi hlo] at h
                                simp at h
                              · by_cases hnc : IsNoncharacter c = true
                                · rw [rawVerdictFrom_noncharacter hx hhi hlo hnc] at h
                                  simp at h
                                · have hnc' : IsNoncharacter c = false := by
                                    cases hh : IsNoncharacter c <;> simp_all
                                  rw [rawVerdictFrom_uchar hx hhi hlo hnc'] at h
                                  rw [twScanFrom_esc6
                                    (by have := (hex4Nat_digits_lt hx).1; omega)
                                    (by have := (hex4Nat_digits_lt hx).2.1; omega)
                                    (by have := (hex4Nat_digits_lt hx).2.2.1; omega)
                                    (by have := (hex4Nat_digits_lt hx).2.2.2; omega)]
                                  have hlt2 : rest2.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  exact ih rest2.length hlt2 rest2 rfl (p + 6) (base + 6)
                                    found nc h hfnd
                · rw [rawVerdictFrom_escape_bad e rest1 p hesf heu] at h
                  simp at h
          · by_cases h80 : b < 0x80
            · rw [rawVerdictFrom_ascii b rest p (by omega) hbs h80] at h
              rw [twScanFrom_skip (b := b) (t := rest) (by omega)]
              have hltrest : rest.length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              exact ih rest.length hltrest rest rfl (p + 1) (base + 1) found nc h hfnd
            · cases hu : rawUnit b rest with
              | bad =>
                  rw [rawVerdictFrom_badUTF8 h80 hu] at h
                  simp at h
              | ok cp w =>
                  by_cases hnc : IsNoncharacter cp = true
                  · rw [rawVerdictFrom_utf8_noncharacter h80 hu hnc] at h
                    simp at h
                  · have hnc' : IsNoncharacter cp = false := by
                      cases hh : IsNoncharacter cp <;> simp_all
                    rw [rawVerdictFrom_utf8_ok h80 hu hnc'] at h
                    have hw := rawUnit_ok_width h80 hu
                    have hdrop : (rest.drop (w - 1)).length < n := by
                      simp only [List.length_cons] at hlen
                      rw [List.length_drop]
                      omega
                    by_cases h3 : w < 3
                    · have hw2 : w = 2 := by omega
                      subst hw2
                      rw [twScanFrom_valid_two h80 hu]
                      exact ih (rest.drop 1).length (by
                          simp only [List.length_cons] at hlen
                          rw [List.length_drop]; omega)
                        (rest.drop 1) rfl (p + 2) (base + 2) found nc
                        (by simpa using h) hfnd
                    · by_cases h4 : w < 4
                      · have hw3 : w = 3 := by omega
                        subst hw3
                        rw [twScanFrom_valid_three h80 hu hnc']
                        exact ih (rest.drop 2).length (by
                            simp only [List.length_cons] at hlen
                            rw [List.length_drop]; omega)
                          (rest.drop 2) rfl (p + 3) (base + 3) found nc
                          (by simpa using h) hfnd
                      · have hw4 : w = 4 := by omega
                        subst hw4
                        rw [twScanFrom_valid_four h80 hu hnc']
                        exact ih (rest.drop 3).length (by
                            simp only [List.length_cons] at hlen
                            rw [List.length_drop]; omega)
                          (rest.drop 3) rfl (p + 4) (base + 4) found nc
                          (by simpa using h) hfnd
  simpa [twBodyScan] using key body.length body rfl p 0 false 0 h rfl

/-! ## The composition contract -/

theorem rawVerdictFrom_none_iff_components :
    ∀ (body : List Nat) (p : Nat),
      (∀ j, j < body.length → body.getD j 0 < 256) →
      (rawVerdictFrom body p = none ↔
        bodyVerdictFrom body p = none ∧
        utf8Ok body = true ∧
        (twBodyScan body).nonchar = false ∧
        (twBodyScan body).surrogate = false) := by
  intro body p hbytes
  constructor
  · intro hraw
    exact ⟨bodyVerdictFrom_none_of_rawVerdictFrom_none body p hraw,
      utf8Ok_of_rawVerdictFrom_none hraw,
      (twBodyScan_clean_of_rawVerdictFrom_none hraw).1,
      (twBodyScan_clean_of_rawVerdictFrom_none hraw).2⟩
  · rintro ⟨hbody, hutf, hnc, hsur⟩
    have advance : ∀ (k : Nat) (l : List Nat) (p : Nat),
        (∀ j, j < k → ¬ l.getD j 0 < 0x20 ∧ l.getD j 0 ≠ 0x5C) →
        bodyVerdictFrom l p = bodyVerdictFrom (l.drop k) (p + k) := by
      intro k
      induction k with
      | zero =>
          intro l p _
          simp
      | succ k ihk =>
          intro l p h
          cases l with
          | nil => simp [bodyVerdictFrom]
          | cons a l' =>
              have h0 := h 0 (by omega)
              rw [bodyVerdictFrom_ascii a l' p h0.1 h0.2, List.drop_succ_cons]
              have h' : ∀ j, j < k → ¬ l'.getD j 0 < 0x20 ∧ l'.getD j 0 ≠ 0x5C := by
                intro j hj
                have := h (j + 1) (by omega)
                simpa using this
              rw [ihk l' (p + 1) h']
              congr 1
              omega
    have key : ∀ n, ∀ body : List Nat, body.length = n →
        ∀ p (base : Nat) (found : Bool) (nc : Nat),
        bodyVerdictFrom body p = none →
        utf8Ok body = true →
        (twScanFrom body base found nc).nonchar = false →
        (twScanFrom body base found nc).surrogate = false →
        rawVerdictFrom body p = none := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro body hlen p base found nc hbody hutf hnc hsur
        cases body with
        | nil => rw [rawVerdictFrom_nil]
        | cons b rest =>
          by_cases hlt : b < 0x20
          · rw [bodyVerdictFrom_control b rest p hlt] at hbody
            simp at hbody
          · by_cases hbs : b = 0x5C
            · subst hbs
              cases rest with
              | nil =>
                  unfold bodyVerdictFrom at hbody
                  simp at hbody
              | cons e rest1 =>
                by_cases hes : isEscByte e = true
                · rw [bodyVerdictFrom_simple e rest1 p hes] at hbody
                  rw [rawVerdictFrom_simple e rest1 p hes]
                  rw [utf8Ok_esc2 (isEscByte_lt hes)] at hutf
                  rw [twScanFrom_esc2 (by have := isEscByte_lt hes; omega)] at hnc hsur
                  have hlt1 : rest1.length < n := by
                    simp only [List.length_cons] at hlen ⊢; omega
                  exact ih rest1.length hlt1 rest1 rfl (p + 2) (base + 2) found nc
                    hbody hutf hnc hsur
                · have hesf : isEscByte e = false := by cases h : isEscByte e <;> simp_all
                  by_cases heu : e = 0x75
                  · subst heu
                    cases rest1 with
                    | nil =>
                        unfold bodyVerdictFrom at hbody
                        simp [isEscByte] at hbody
                    | cons h0 r1 =>
                      cases r1 with
                      | nil =>
                          unfold bodyVerdictFrom at hbody
                          simp [isEscByte] at hbody
                      | cons h1 r2 =>
                        cases r2 with
                        | nil =>
                            unfold bodyVerdictFrom at hbody
                            simp [isEscByte] at hbody
                        | cons h2 r3 =>
                          cases r3 with
                          | nil =>
                              unfold bodyVerdictFrom at hbody
                              simp [isEscByte] at hbody
                          | cons h3 rest2 =>
                            cases hx : hex4Nat h0 h1 h2 h3 with
                            | none =>
                                rw [bodyVerdictFrom_uchar_badHex hx] at hbody
                                simp at hbody
                            | some c =>
                              by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                              · by_cases hpair : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                  rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                                · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hpair
                                  cases hy : hex4Nat l0 l1 l2 l3 with
                                  | none =>
                                      rw [bodyVerdictFrom_pair_badHex hx hhi hy] at hbody
                                      simp at hbody
                                  | some lo =>
                                    by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                    · by_cases hnc2 : IsNoncharacter
                                          (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                      · rw [bodyVerdictFrom_pair_noncharacter hx hhi hy hlo hnc2] at hbody
                                        simp at hbody
                                      · have hnc' : IsNoncharacter
                                            (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = false := by
                                          cases hh : IsNoncharacter
                                            (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) <;> simp_all
                                        rw [bodyVerdictFrom_pair hx hhi hy hlo hnc'] at hbody
                                        rw [rawVerdictFrom_pair hx hhi hy hlo hnc']
                                        rw [utf8Ok_esc12 (hex4Nat_digits_lt hx).1
                                          (hex4Nat_digits_lt hx).2.1 (hex4Nat_digits_lt hx).2.2.1
                                          (hex4Nat_digits_lt hx).2.2.2 (hex4Nat_digits_lt hy).1
                                          (hex4Nat_digits_lt hy).2.1 (hex4Nat_digits_lt hy).2.2.1
                                          (hex4Nat_digits_lt hy).2.2.2] at hutf
                                        rw [twScanFrom_esc12
                                          (by have := (hex4Nat_digits_lt hx).1; omega)
                                          (by have := (hex4Nat_digits_lt hx).2.1; omega)
                                          (by have := (hex4Nat_digits_lt hx).2.2.1; omega)
                                          (by have := (hex4Nat_digits_lt hx).2.2.2; omega)
                                          (by have := (hex4Nat_digits_lt hy).1; omega)
                                          (by have := (hex4Nat_digits_lt hy).2.1; omega)
                                          (by have := (hex4Nat_digits_lt hy).2.2.1; omega)
                                          (by have := (hex4Nat_digits_lt hy).2.2.2; omega)] at hnc hsur
                                        have hlt3 : rest3.length < n := by
                                          simp only [List.length_cons] at hlen ⊢; omega
                                        exact ih rest3.length hlt3 rest3 rfl (p + 12) (base + 12)
                                          found nc hbody hutf hnc hsur
                                    · rw [bodyVerdictFrom_pair_badLow hx hhi hy hlo] at hbody
                                      simp at hbody
                                · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                    rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                    fun l0 l1 l2 l3 rest3 heq => hpair ⟨l0, l1, l2, l3, rest3, heq⟩
                                  rw [bodyVerdictFrom_pair_fail hx hhi hfail] at hbody
                                  simp at hbody
                              · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                                · rw [bodyVerdictFrom_uchar_low hx hhi hlo] at hbody
                                  simp at hbody
                                · by_cases hnc2 : IsNoncharacter c = true
                                  · rw [bodyVerdictFrom_noncharacter hx hhi hlo hnc2] at hbody
                                    simp at hbody
                                  · have hnc' : IsNoncharacter c = false := by
                                      cases hh : IsNoncharacter c <;> simp_all
                                    rw [bodyVerdictFrom_uchar hx hhi hlo hnc'] at hbody
                                    rw [rawVerdictFrom_uchar hx hhi hlo hnc']
                                    rw [utf8Ok_esc6 (hex4Nat_digits_lt hx).1
                                      (hex4Nat_digits_lt hx).2.1 (hex4Nat_digits_lt hx).2.2.1
                                      (hex4Nat_digits_lt hx).2.2.2] at hutf
                                    rw [twScanFrom_esc6
                                      (by have := (hex4Nat_digits_lt hx).1; omega)
                                      (by have := (hex4Nat_digits_lt hx).2.1; omega)
                                      (by have := (hex4Nat_digits_lt hx).2.2.1; omega)
                                      (by have := (hex4Nat_digits_lt hx).2.2.2; omega)] at hnc hsur
                                    have hlt2 : rest2.length < n := by
                                      simp only [List.length_cons] at hlen ⊢; omega
                                    exact ih rest2.length hlt2 rest2 rfl (p + 6) (base + 6)
                                      found nc hbody hutf hnc hsur
                  · rw [bodyVerdictFrom_escape_bad e rest1 p hesf heu] at hbody
                    simp at hbody
            · by_cases h80 : b < 0x80
              · rw [bodyVerdictFrom_ascii b rest p (by omega) hbs] at hbody
                rw [rawVerdictFrom_ascii b rest p (by omega) hbs h80]
                rw [utf8Ok_cons_ascii h80] at hutf
                rw [twScanFrom_skip (b := b) (t := rest) (by omega)] at hnc hsur
                have hltrest : rest.length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                exact ih rest.length hltrest rest rfl (p + 1) (base + 1) found nc
                  hbody hutf hnc hsur
              · -- b at or above 0x80: utf8Ok supplies an accepting unit
                have hu : ∃ cp w, rawUnit b rest = .ok cp w := by
                  cases hr : rawUnit b rest with
                  | bad =>
                      exfalso
                      have hfalse : utf8Ok (b :: rest) = false := utf8Ok_bad h80 hr
                      rw [hfalse] at hutf
                      exact absurd hutf (by simp)
                  | ok cp w => exact ⟨cp, w, rfl⟩
                obtain ⟨cp, w, hu⟩ := hu
                have hutf' : utf8Ok (rest.drop (w - 1)) = true := by
                  have := hutf
                  rw [utf8Ok_utf8 h80 hu] at this
                  exact this
                have hb_ord : ¬ b < 0x20 ∧ b ≠ 0x5C := ⟨by omega, hbs⟩
                rw [bodyVerdictFrom_ascii b rest p hb_ord.1 hb_ord.2] at hbody
                have hord := rawUnit_ok_bytes_ordinary h80 hu
                have hrest_ord : ∀ j, j < w - 1 →
                    ¬ rest.getD j 0 < 0x20 ∧ rest.getD j 0 ≠ 0x5C := by
                  intro j hj
                  have htake : (rest.take (w - 1)).getD j 0 = rest.getD j 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_take, if_pos hj]
                  have hh := hord (j + 1) (by omega)
                  rw [List.getD_cons_succ, htake] at hh
                  exact ⟨by omega, hh.2⟩
                have hadv := advance (w - 1) rest (p + 1) hrest_ord
                rw [hadv] at hbody
                have hw := rawUnit_ok_width h80 hu
                by_cases h3 : w < 3
                · have hw2 : w = 2 := by omega
                  subst hw2
                  have hcnc : IsNoncharacter cp = false := by
                    have hshape := rawUnit_ok_two_shape h80 hu
                    obtain ⟨b1, rest1, -, hb1, hb2, h1a, h1b, hcp⟩ := hshape
                    apply isNoncharacter_false_of_lt
                    rw [hcp]; omega
                  rw [rawVerdictFrom_utf8_ok h80 hu hcnc]
                  rw [twScanFrom_valid_two h80 hu] at hnc hsur
                  have hbody'' : bodyVerdictFrom (rest.drop 1) (p + 2) = none := by
                    have := hbody
                    rw [show 2 - 1 = 1 from rfl] at this
                    rw [show p + 1 + 1 = p + 2 by omega] at this
                    exact this
                  have hutf'' : utf8Ok (rest.drop 1) = true := by
                    simpa using hutf'
                  have hlt' : (rest.drop 1).length < n := by
                    simp only [List.length_cons] at hlen
                    rw [List.length_drop]; omega
                  exact ih (rest.drop 1).length hlt' (rest.drop 1) rfl (p + 2) (base + 2)
                    found nc hbody'' hutf'' hnc hsur
                · by_cases h4 : w < 4
                  · have hw3 : w = 3 := by omega
                    subst hw3
                    have hcnc : IsNoncharacter cp = false := by
                      by_cases hx : IsNoncharacter cp = true
                      · have htrue := twScanFrom_valid_three_noncharacter_true (base := base) (found := found) (nc := nc) h80 hu hx
                        rw [htrue] at hnc
                        exact absurd hnc (by simp)
                      · cases hh : IsNoncharacter cp <;> simp_all
                    rw [rawVerdictFrom_utf8_ok h80 hu hcnc]
                    rw [twScanFrom_valid_three h80 hu hcnc] at hnc hsur
                    have hbody'' : bodyVerdictFrom (rest.drop 2) (p + 3) = none := by
                      have := hbody
                      rw [show 3 - 1 = 2 from rfl] at this
                      rw [show p + 1 + 2 = p + 3 by omega] at this
                      exact this
                    have hutf'' : utf8Ok (rest.drop 2) = true := by
                      simpa using hutf'
                    have hlt' : (rest.drop 2).length < n := by
                      simp only [List.length_cons] at hlen
                      rw [List.length_drop]; omega
                    exact ih (rest.drop 2).length hlt' (rest.drop 2) rfl (p + 3) (base + 3)
                      found nc hbody'' hutf'' hnc hsur
                  · have hw4 : w = 4 := by omega
                    subst hw4
                    have hcnc : IsNoncharacter cp = false := by
                      by_cases hx : IsNoncharacter cp = true
                      · have htrue := twScanFrom_valid_four_noncharacter_true (base := base) (found := found) (nc := nc) h80 hu hx
                        rw [htrue] at hnc
                        exact absurd hnc (by simp)
                      · cases hh : IsNoncharacter cp <;> simp_all
                    rw [rawVerdictFrom_utf8_ok h80 hu hcnc]
                    rw [twScanFrom_valid_four h80 hu hcnc] at hnc hsur
                    have hbody'' : bodyVerdictFrom (rest.drop 3) (p + 4) = none := by
                      have := hbody
                      rw [show 4 - 1 = 3 from rfl] at this
                      rw [show p + 1 + 3 = p + 4 by omega] at this
                      exact this
                    have hutf'' : utf8Ok (rest.drop 3) = true := by
                      simpa using hutf'
                    have hlt' : (rest.drop 3).length < n := by
                      simp only [List.length_cons] at hlen
                      rw [List.length_drop]; omega
                    exact ih (rest.drop 3).length hlt' (rest.drop 3) rfl (p + 4) (base + 4)
                      found nc hbody'' hutf'' hnc hsur
    exact key body.length body rfl p 0 false 0 hbody hutf
      (by simpa [twBodyScan] using hnc) (by simpa [twBodyScan] using hsur)

/-! ## Witnesses -/

example : bodyVerdictFrom [0xE2, 0x82, 0xAC] 0 = none ∧
    utf8Ok [0xE2, 0x82, 0xAC] = true ∧
    (twBodyScan [0xE2, 0x82, 0xAC]).nonchar = false ∧
    (twBodyScan [0xE2, 0x82, 0xAC]).surrogate = false ∧
    rawVerdictFrom [0xE2, 0x82, 0xAC] 0 = none := by
  have hscan : twBodyScan [0xE2, 0x82, 0xAC] =
      ⟨false, false, 0, 18446744073709551615⟩ := by
    unfold twBodyScan
    rw [twScanFrom_skip (b := 0xE2) (t := [0x82, 0xAC]) (by decide),
      twScanFrom_skip (b := 0x82) (t := [0xAC]) (by decide),
      twScanFrom_skip (b := 0xAC) (t := []) (by decide)]
    simp [twScanFrom_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bodyVerdictFrom_ascii 0xE2 [0x82, 0xAC] 0 (by decide) (by decide),
      bodyVerdictFrom_ascii 0x82 [0xAC] 1 (by decide) (by decide),
      bodyVerdictFrom_ascii 0xAC [] 2 (by decide) (by decide)]
    rfl
  · rw [utf8Ok_utf8 (b := 0xE2) (cp := 0x20AC) (w := 3) (rest := [0x82, 0xAC])
      (by decide) (by decide)]
    simp
  · rw [hscan]
  · rw [hscan]
  · rw [rawVerdictFrom_utf8_ok (b := 0xE2) (cp := 0x20AC) (w := 3)
      (rest := [0x82, 0xAC]) (p := 0) (by decide) (by decide) (by decide)]
    simp

example : rawVerdictFrom [0xEF, 0xBF, 0xBE] 0 = some (.noncharacter, 0) ∧
    bodyVerdictFrom [0xEF, 0xBF, 0xBE] 0 = none ∧
    utf8Ok [0xEF, 0xBF, 0xBE] = true ∧
    (twBodyScan [0xEF, 0xBF, 0xBE]).nonchar = true := by
  have hscan : twBodyScan [0xEF, 0xBF, 0xBE] =
      ⟨true, false, 0, 18446744073709551615⟩ := by
    change twScanFrom [0xEF, 0xBF, 0xBE] 0 false 0 =
      ⟨true, false, 0, 18446744073709551615⟩
    rw [twScanFrom_three (b0 := 0xEF) (b1 := 0xBF) (b2 := 0xBE) (t := [])
      (by decide) (by decide) (by decide)]
    rw [if_pos (by decide : IsNoncharacter (cp3 0xEF 0xBF 0xBE) = true)]
    rw [if_neg (by decide : ¬ ((false : Bool) = true))]
    simp [twScanFrom_nil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (cp := 0xFFFE) (w := 3)
      (rest := [0xBF, 0xBE]) (p := 0) (by decide) (by decide) (by decide)]
  · rw [bodyVerdictFrom_ascii 0xEF [0xBF, 0xBE] 0 (by decide) (by decide),
      bodyVerdictFrom_ascii 0xBF [0xBE] 1 (by decide) (by decide),
      bodyVerdictFrom_ascii 0xBE [] 2 (by decide) (by decide)]
    rfl
  · rw [utf8Ok_utf8 (b := 0xEF) (cp := 0xFFFE) (w := 3) (rest := [0xBF, 0xBE])
      (by decide) (by decide)]
    simp
  · rw [hscan]

example : rawVerdictFrom [0xED, 0xA0, 0x80] 0 = some (.badUTF8, 0) ∧
    utf8Ok [0xED, 0xA0, 0x80] = false := by
  have hbad : rawUnit 0xED [0xA0, 0x80] = .bad := by decide
  refine ⟨?_, ?_⟩
  · rw [rawVerdictFrom_badUTF8 (b := 0xED) (rest := [0xA0, 0x80]) (p := 0)
      (by decide) (by decide)]
  · have hfalse : utf8Ok (0xED :: [0xA0, 0x80]) = false := by
      simp [utf8Ok, show ¬ ((0xED : Nat) < 0x80) by omega, hbad]
    rw [hfalse]

example : rawVerdictFrom [0x5C, 0x71] 0 = some (.badEscape, 0) ∧
    bodyVerdictFrom [0x5C, 0x71] 0 = some (.badEscape, 0) := by
  have hes : isEscByte 0x71 = false := by decide
  refine ⟨?_, ?_⟩
  · rw [rawVerdictFrom_escape_bad 0x71 [] 0 hes (by decide)]
  · rw [bodyVerdictFrom_escape_bad 0x71 [] 0 hes (by decide)]

#print axioms utf8Ok_cons_ascii
#print axioms utf8Ok_esc2
#print axioms utf8Ok_esc6
#print axioms utf8Ok_esc12
#print axioms utf8Ok_utf8
#print axioms utf8Ok_nil
#print axioms utf8Ok_bad
#print axioms hexVal_lt_80
#print axioms hex4Nat_digits_lt
#print axioms isEscByte_lt
#print axioms utf8Ok_of_rawVerdictFrom_none
#print axioms twBodyScan_clean_of_rawVerdictFrom_none
#print axioms rawVerdictFrom_none_iff_components

end Zjson.ParserProof.StringBytes
