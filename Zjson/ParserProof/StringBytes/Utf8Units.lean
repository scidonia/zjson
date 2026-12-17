/-
# RFC 3629 unit decoder

The reference scanner's raw branch (`LeanLLVM.JSON.scanCharsFrom_utf8_*`),
transcribed as a total decision on the lead byte and the following body bytes.
`rawUnit` returns the code point and the unit's width, or `.bad` when the unit
is not valid UTF-8 — including a unit truncated by the body's end, where the
scanner's `.ended`/`.badUTF8` distinction is diagnostic rather than part of the
verdict.

The equations below are the contract: each returning branch names the scanner's
own code-point formula, so the raw decision's acceptance can be related to the
pinned scanner reduction lemmas without re-proving the arithmetic.
-/
import LeanLLVM.JSON.Bytes

namespace Zjson.ParserProof.StringBytes

/-- A decoded RFC 3629 unit: a code point and its byte width, or `bad`. -/
inductive RawUnit where
  | ok (cp width : Nat)
  | bad
deriving Repr, DecidableEq

/-- Decode the RFC 3629 unit whose lead byte is `b` and whose following body
bytes are `rest`. `bad` also covers a unit truncated by the body's end. -/
def rawUnit (b : Nat) (rest : List Nat) : RawUnit :=
  if b < 0x80 then .ok b 1
  else if 0xC2 ≤ b ∧ b ≤ 0xDF then
    match rest with
    | b1 :: _ => if 0x80 ≤ b1 ∧ b1 ≤ 0xBF then
        .ok ((b - 0xC0) * 0x40 + (b1 - 0x80)) 2 else .bad
    | [] => .bad
  else if b = 0xE0 then
    match rest with
    | b1 :: b2 :: _ => if 0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
        .ok ((b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 else .bad
    | _ => .bad
  else if 0xE1 ≤ b ∧ b ≤ 0xEC then
    match rest with
    | b1 :: b2 :: _ => if 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
        .ok ((b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 else .bad
    | _ => .bad
  else if b = 0xED then
    match rest with
    | b1 :: b2 :: _ => if 0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
        .ok (0xD000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 else .bad
    | _ => .bad
  else if 0xEE ≤ b ∧ b ≤ 0xEF then
    match rest with
    | b1 :: b2 :: _ => if 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
        .ok ((b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 else .bad
    | _ => .bad
  else if b = 0xF0 then
    match rest with
    | b1 :: b2 :: b3 :: _ =>
        if 0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧ b3 ≤ 0xBF then
          .ok ((b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)) 4 else .bad
    | _ => .bad
  else if 0xF1 ≤ b ∧ b ≤ 0xF3 then
    match rest with
    | b1 :: b2 :: b3 :: _ =>
        if 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧ b3 ≤ 0xBF then
          .ok ((b - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 +
            (b2 - 0x80) * 0x40 + (b3 - 0x80)) 4 else .bad
    | _ => .bad
  else if b = 0xF4 then
    match rest with
    | b1 :: b2 :: b3 :: _ =>
        if 0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧ b3 ≤ 0xBF then
          .ok (0x100000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)) 4
        else .bad
    | _ => .bad
  else .bad

/-! ## Accepting equations -/

theorem rawUnit_two {b b1 : Nat} {rest : List Nat}
    (hb : 0xC2 ≤ b ∧ b ≤ 0xDF) (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) :
    rawUnit b (b1 :: rest) = .ok ((b - 0xC0) * 0x40 + (b1 - 0x80)) 2 := by
  simp [rawUnit, show ¬ b < 0x80 by omega, hb, h1]

theorem rawUnit_e0 {b1 b2 : Nat} {rest : List Nat}
    (h1 : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    rawUnit 0xE0 (b1 :: b2 :: rest) =
      .ok ((b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 := by
  simp [rawUnit, h1, h2]

theorem rawUnit_e1ec {b b1 b2 : Nat} {rest : List Nat}
    (hb : 0xE1 ≤ b ∧ b ≤ 0xEC)
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    rawUnit b (b1 :: b2 :: rest) =
      .ok ((b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 := by
  simp [rawUnit, show ¬ b < 0x80 by omega, show ¬ (0xC2 ≤ b ∧ b ≤ 0xDF) by omega,
    show b ≠ 0xE0 by omega, hb, h1, h2]

theorem rawUnit_ed {b1 b2 : Nat} {rest : List Nat}
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0x9F) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    rawUnit 0xED (b1 :: b2 :: rest) =
      .ok (0xD000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 := by
  simp [rawUnit, h1, h2]

theorem rawUnit_eeef {b b1 b2 : Nat} {rest : List Nat}
    (hb : 0xEE ≤ b ∧ b ≤ 0xEF)
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    rawUnit b (b1 :: b2 :: rest) =
      .ok ((b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) 3 := by
  simp [rawUnit, show ¬ b < 0x80 by omega, show ¬ (0xC2 ≤ b ∧ b ≤ 0xDF) by omega,
    show b ≠ 0xE0 by omega, show ¬ (0xE1 ≤ b ∧ b ≤ 0xEC) by omega,
    show b ≠ 0xED by omega, hb, h1, h2]

theorem rawUnit_f0 {b1 b2 b3 : Nat} {rest : List Nat}
    (h1 : 0x90 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF) :
    rawUnit 0xF0 (b1 :: b2 :: b3 :: rest) =
      .ok ((b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)) 4 := by
  simp [rawUnit, h1, h2, h3]

theorem rawUnit_f1f3 {b b1 b2 b3 : Nat} {rest : List Nat}
    (hb : 0xF1 ≤ b ∧ b ≤ 0xF3)
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF) :
    rawUnit b (b1 :: b2 :: b3 :: rest) =
      .ok ((b - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 +
        (b2 - 0x80) * 0x40 + (b3 - 0x80)) 4 := by
  simp [rawUnit, show ¬ b < 0x80 by omega, show ¬ (0xC2 ≤ b ∧ b ≤ 0xDF) by omega,
    show b ≠ 0xE0 by omega, show ¬ (0xE1 ≤ b ∧ b ≤ 0xEC) by omega,
    show b ≠ 0xED by omega, show ¬ (0xEE ≤ b ∧ b ≤ 0xEF) by omega,
    show b ≠ 0xF0 by omega, hb, h1, h2, h3]

theorem rawUnit_f4 {b1 b2 b3 : Nat} {rest : List Nat}
    (h1 : 0x80 ≤ b1 ∧ b1 ≤ 0x8F) (h2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF) :
    rawUnit 0xF4 (b1 :: b2 :: b3 :: rest) =
      .ok (0x100000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)) 4 := by
  simp [rawUnit, h1, h2, h3]

/-! ## Shape facts of an accepting unit -/

/-- Every accepting result of a non-ASCII lead is one of the RFC 3629 branches:
its width, byte ranges and code point are exactly that branch's. -/
theorem rawUnit_ok_cases {b : Nat} {rest : List Nat} {cp w : Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) :
    (∃ b1 rest1, rest = b1 :: rest1 ∧ 0xC2 ≤ b ∧ b ≤ 0xDF ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ cp = (b - 0xC0) * 0x40 + (b1 - 0x80) ∧ w = 2) ∨
    (∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧ b = 0xE0 ∧
      0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = (b1 - 0x80) * 0x40 + (b2 - 0x80) ∧ w = 3) ∨
    (∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧ 0xE1 ≤ b ∧ b ≤ 0xEC ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = (b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) ∧ w = 3) ∨
    (∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧ b = 0xED ∧
      0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = 0xD000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) ∧ w = 3) ∨
    (∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧ 0xEE ≤ b ∧ b ≤ 0xEF ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = (b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80) ∧ w = 3) ∨
    (∃ b1 b2 b3 rest3, rest = b1 :: b2 :: b3 :: rest3 ∧ b = 0xF0 ∧
      0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧
      cp = (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80) ∧ w = 4) ∨
    (∃ b1 b2 b3 rest3, rest = b1 :: b2 :: b3 :: rest3 ∧ 0xF1 ≤ b ∧ b ≤ 0xF3 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧
      cp = (b - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 +
        (b2 - 0x80) * 0x40 + (b3 - 0x80) ∧ w = 4) ∨
    (∃ b1 b2 b3 rest3, rest = b1 :: b2 :: b3 :: rest3 ∧ b = 0xF4 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧
      cp = 0x100000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80) ∧ w = 4) := by
  by_cases hA : 0xC2 ≤ b ∧ b ≤ 0xDF
  · cases rest with
    | nil => simp [rawUnit, hb, hA] at h
    | cons b1 rest1 =>
      by_cases h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF
      · have hu := rawUnit_two (b := b) (b1 := b1) (rest := rest1) hA h1
        rw [hu] at h
        injection h with hcp hw
        exact Or.inl ⟨b1, rest1, rfl, hA.1, hA.2, h1.1, h1.2, hcp.symm, hw.symm⟩
      · simp [rawUnit, hb, hA, h1] at h
  · by_cases hE0 : b = 0xE0
    · subst hE0
      cases rest with
      | nil => simp [rawUnit] at h
      | cons b1 rest1 =>
        cases rest1 with
        | nil => simp [rawUnit] at h
        | cons b2 rest2 =>
          by_cases h1 : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
          · obtain ⟨h1a, h1b, h2a, h2b⟩ := h1
            have hu := rawUnit_e0 (b1 := b1) (b2 := b2) (rest := rest2)
              ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
            rw [hu] at h
            injection h with hcp hw
            exact Or.inr (Or.inl ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b,
              hcp.symm, hw.symm⟩)
          · simp [rawUnit, h1] at h
    · by_cases hB : 0xE1 ≤ b ∧ b ≤ 0xEC
      · cases rest with
        | nil => simp [rawUnit, hb, hA, hE0, hB] at h
        | cons b1 rest1 =>
          cases rest1 with
          | nil => simp [rawUnit, hb, hA, hE0, hB] at h
          | cons b2 rest2 =>
            by_cases h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
            · obtain ⟨h1a, h1b, h2a, h2b⟩ := h1
              have hu := rawUnit_e1ec (b := b) (b1 := b1) (b2 := b2) (rest := rest2)
                hB ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
              rw [hu] at h
              injection h with hcp hw
              exact Or.inr (Or.inr (Or.inl ⟨b1, b2, rest2, rfl, hB.1, hB.2, h1a, h1b,
                h2a, h2b, hcp.symm, hw.symm⟩))
            · simp [rawUnit, hb, hA, hE0, hB, h1] at h
      · by_cases hED : b = 0xED
        · subst hED
          cases rest with
          | nil => simp [rawUnit] at h
          | cons b1 rest1 =>
            cases rest1 with
            | nil => simp [rawUnit] at h
            | cons b2 rest2 =>
              by_cases h1 : 0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · obtain ⟨h1a, h1b, h2a, h2b⟩ := h1
                have hu := rawUnit_ed (b1 := b1) (b2 := b2) (rest := rest2)
                  ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
                rw [hu] at h
                injection h with hcp hw
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b1, b2, rest2, rfl, rfl, h1a, h1b,
                  h2a, h2b, hcp.symm, hw.symm⟩)))
              · simp [rawUnit, h1] at h
        · by_cases hC : 0xEE ≤ b ∧ b ≤ 0xEF
          · cases rest with
            | nil => simp [rawUnit, hb, hA, hE0, hB, hED, hC] at h
            | cons b1 rest1 =>
              cases rest1 with
              | nil => simp [rawUnit, hb, hA, hE0, hB, hED, hC] at h
              | cons b2 rest2 =>
                by_cases h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
                · obtain ⟨h1a, h1b, h2a, h2b⟩ := h1
                  have hu := rawUnit_eeef (b := b) (b1 := b1) (b2 := b2) (rest := rest2)
                    hC ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
                  rw [hu] at h
                  injection h with hcp hw
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b1, b2, rest2, rfl,
                    hC.1, hC.2, h1a, h1b, h2a, h2b, hcp.symm, hw.symm⟩))))
                · simp [rawUnit, hb, hA, hE0, hB, hED, hC, h1] at h
          · by_cases hF0 : b = 0xF0
            · subst hF0
              cases rest with
              | nil => simp [rawUnit] at h
              | cons b1 rest1 =>
                cases rest1 with
                | nil => simp [rawUnit] at h
                | cons b2 rest2 =>
                  cases rest2 with
                  | nil => simp [rawUnit] at h
                  | cons b3 rest3 =>
                    by_cases h1 : 0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                        0x80 ≤ b3 ∧ b3 ≤ 0xBF
                    · obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩ := h1
                      have hu := rawUnit_f0 (b1 := b1) (b2 := b2) (b3 := b3)
                        (rest := rest3) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
                      rw [hu] at h
                      injection h with hcp hw
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b1, b2, b3,
                        rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp.symm,
                        hw.symm⟩)))))
                    · simp [rawUnit, h1] at h
            · by_cases hF1 : 0xF1 ≤ b ∧ b ≤ 0xF3
              · cases rest with
                | nil => simp [rawUnit, hb, hA, hE0, hB, hED, hC, hF0, hF1] at h
                | cons b1 rest1 =>
                  cases rest1 with
                  | nil => simp [rawUnit, hb, hA, hE0, hB, hED, hC, hF0, hF1] at h
                  | cons b2 rest2 =>
                    cases rest2 with
                    | nil => simp [rawUnit, hb, hA, hE0, hB, hED, hC, hF0, hF1] at h
                    | cons b3 rest3 =>
                      by_cases h1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                          0x80 ≤ b3 ∧ b3 ≤ 0xBF
                      · obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩ := h1
                        have hu := rawUnit_f1f3 (b := b) (b1 := b1) (b2 := b2)
                          (b3 := b3) (rest := rest3) hF1 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
                          ⟨h3a, h3b⟩
                        rw [hu] at h
                        injection h with hcp hw
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨b1, b2, b3, rest3, rfl, hF1.1, hF1.2, h1a, h1b, h2a, h2b,
                            h3a, h3b, hcp.symm, hw.symm⟩))))))
                      · simp [rawUnit, hb, hA, hE0, hB, hED, hC, hF0, hF1, h1] at h
              · by_cases hF4 : b = 0xF4
                · subst hF4
                  cases rest with
                  | nil => simp [rawUnit] at h
                  | cons b1 rest1 =>
                    cases rest1 with
                    | nil => simp [rawUnit] at h
                    | cons b2 rest2 =>
                      cases rest2 with
                      | nil => simp [rawUnit] at h
                      | cons b3 rest3 =>
                        by_cases h1 : 0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                            0x80 ≤ b3 ∧ b3 ≤ 0xBF
                        · obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩ := h1
                          have hu := rawUnit_f4 (b1 := b1) (b2 := b2) (b3 := b3)
                            (rest := rest3) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
                          rw [hu] at h
                          injection h with hcp hw
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b,
                              hcp.symm, hw.symm⟩))))))
                        · simp [rawUnit, h1] at h
                · simp [rawUnit, hb, hA, hE0, hB, hED, hC, hF0, hF1, hF4] at h

/-- Every accepting result of a non-ASCII lead has a width in `2..4`, a lead at
least `0xC2`, continuation bytes in `0x80..0xBF`, and a code point that is a
valid non-surrogate scalar. -/
private theorem rawUnit_ok_spec {b : Nat} {rest : List Nat} {cp w : Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) :
    2 ≤ w ∧ w ≤ 4 ∧ 0xC2 ≤ b ∧
    (∀ j, j < w - 1 → 0x80 ≤ rest.getD j 0 ∧ rest.getD j 0 ≤ 0xBF) ∧
    0x80 ≤ cp ∧ cp ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by
  rcases rawUnit_ok_cases hb h with
    ⟨b1, rest1, rfl, hb1, hb2, h1a, h1b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, hb1, hb2, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, hb1, hb2, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, hb1, hb2, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩
  · subst w
    refine ⟨by omega, by omega, hb1, ?_, by omega, by omega, by omega⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getD_cons_zero]
    exact ⟨by omega, by omega⟩
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 2 => omega
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 2 => omega
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 2 => omega
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 2 => omega
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 2 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 3 => omega
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 2 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 3 => omega
  · subst w
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro j hj
    match j with
    | 0 =>
      simp only [List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | 2 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by omega, by omega⟩
    | k + 3 => omega

theorem rawUnit_ok_width {b cp w : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) : 2 ≤ w ∧ w ≤ 4 :=
  ⟨(rawUnit_ok_spec hb h).1, (rawUnit_ok_spec hb h).2.1⟩

theorem rawUnit_ok_lead {b cp w : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) : 0xC2 ≤ b :=
  (rawUnit_ok_spec hb h).2.2.1

theorem rawUnit_ok_continuations {b cp w : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) :
    ∀ j, j < w - 1 → 0x80 ≤ rest.getD j 0 ∧ rest.getD j 0 ≤ 0xBF :=
  (rawUnit_ok_spec hb h).2.2.2.1

theorem rawUnit_ok_cp_bounds {b cp w : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) :
    cp ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) ∧ ¬ cp < 0x80 := by
  obtain ⟨-, -, -, -, h80, hmax, hsur⟩ := rawUnit_ok_spec hb h
  exact ⟨hmax, hsur, by omega⟩

/-- The unit's own bytes — lead plus continuations — are ordinary for the
validator: each is at least `0x80` and none is the backslash. -/
theorem rawUnit_ok_bytes_ordinary {b cp w : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (h : rawUnit b rest = .ok cp w) :
    ∀ j, j < w → 0x80 ≤ (b :: rest.take (w - 1)).getD j 0 ∧
      (b :: rest.take (w - 1)).getD j 0 ≠ 0x5C := by
  obtain ⟨hw2, hw4, hlead, hcont, -⟩ := rawUnit_ok_spec hb h
  intro j hj
  cases j with
  | zero =>
      simp only [List.getD_cons_zero]
      omega
  | succ k =>
      have hk : k < w - 1 := by omega
      have htake : (rest.take (w - 1)).getD k 0 = rest.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          if_pos hk]
      rw [List.getD_cons_succ, htake]
      obtain ⟨hlo, hhi⟩ := hcont k hk
      exact ⟨hlo, by omega⟩

/-- A width-2 accepting unit has the two-byte RFC 3629 shape. -/
theorem rawUnit_ok_two_shape {b cp : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 2) :
    ∃ b1 rest1, rest = b1 :: rest1 ∧ 0xC2 ≤ b ∧ b ≤ 0xDF ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ cp = (b - 0xC0) * 0x40 + (b1 - 0x80) := by
  rcases rawUnit_ok_cases hb hu with
    ⟨b1, rest1, rfl, hA1, hA2, h1a, h1b, hcp, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩
  · exact ⟨b1, rest1, rfl, hA1, hA2, h1a, h1b, hcp⟩
  all_goals omega

/-- A width-3 accepting unit has one of the four three-byte branches. -/
theorem rawUnit_ok_three_shape {b cp : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 3) :
    (b = 0xE0 ∧ ∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧
      0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = (b1 - 0x80) * 0x40 + (b2 - 0x80)) ∨
    (0xE1 ≤ b ∧ b ≤ 0xEC ∧ ∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = (b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) ∨
    (b = 0xED ∧ ∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = 0xD000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) ∨
    (0xEE ≤ b ∧ b ≤ 0xEF ∧ ∃ b1 b2 rest2, rest = b1 :: b2 :: rest2 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      cp = (b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)) := by
  rcases rawUnit_ok_cases hb hu with
    ⟨_, _, _, _, _, _, _, _, hw⟩ |
    ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, hB1, hB2, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, hB1, hB2, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩
  · omega
  · exact Or.inl ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩
  · exact Or.inr (Or.inl ⟨hB1, hB2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hB1, hB2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩))
  all_goals omega

/-- A width-4 accepting unit has one of the three four-byte branches. -/
theorem rawUnit_ok_four_shape {b cp : Nat} {rest : List Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 4) :
    (b = 0xF0 ∧ ∃ b1 b2 b3 rest3, rest = b1 :: b2 :: b3 :: rest3 ∧
      0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧
      cp = (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)) ∨
    (0xF1 ≤ b ∧ b ≤ 0xF3 ∧ ∃ b1 b2 b3 rest3, rest = b1 :: b2 :: b3 :: rest3 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧
      cp = (b - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 +
        (b2 - 0x80) * 0x40 + (b3 - 0x80)) ∨
    (b = 0xF4 ∧ ∃ b1 b2 b3 rest3, rest = b1 :: b2 :: b3 :: rest3 ∧
      0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧
      cp = 0x100000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80)) := by
  rcases rawUnit_ok_cases hb hu with
    ⟨_, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, hB1, hB2, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩
  all_goals first
    | omega
    | exact Or.inl ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
    | exact Or.inr (Or.inl ⟨hB1, hB2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b,
        h3a, h3b, hcp⟩)
    | exact Or.inr (Or.inr ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b,
        h3a, h3b, hcp⟩)

/-! ## Witnesses -/

example : rawUnit 0xC3 [0xA9] = .ok 0xE9 2 := by decide
example : rawUnit 0xE2 [0x82, 0xAC] = .ok 0x20AC 3 := by decide
example : rawUnit 0xF0 [0x9F, 0x98, 0x80] = .ok 0x1F600 4 := by decide
example : rawUnit 0xED [0xA0, 0x80] = .bad := by decide
example : rawUnit 0x80 [] = .bad := by decide
example : rawUnit 0xF0 [0x8F, 0xBF, 0xBE] = .bad := by decide

#print axioms rawUnit_two
#print axioms rawUnit_e0
#print axioms rawUnit_e1ec
#print axioms rawUnit_ed
#print axioms rawUnit_eeef
#print axioms rawUnit_f0
#print axioms rawUnit_f1f3
#print axioms rawUnit_f4
#print axioms rawUnit_ok_width
#print axioms rawUnit_ok_lead
#print axioms rawUnit_ok_continuations
#print axioms rawUnit_ok_cp_bounds
#print axioms rawUnit_ok_two_shape
#print axioms rawUnit_ok_three_shape
#print axioms rawUnit_ok_four_shape
#print axioms rawUnit_ok_bytes_ordinary

end Zjson.ParserProof.StringBytes
