/-
# Composed raw-body decision

The walk's raw-body decision over the full byte domain: the pinned
escape/control validator's rules, one RFC 3629 unit for each byte at or above
`0x80`, and the noncharacter refusal on the decoded code point. A raw surrogate
is `.badUTF8` — the reference scanner's refusal class — never
`.unpairedSurrogate`, because RFC 3629 cannot encode a surrogate.

On ASCII bodies the decision is T13's `bodyVerdictFrom` with the reason mapped
through `RawReject.ofBody`; `rawVerdictFrom_eq_of_ascii` proves that, so the raw
decision extends the T13 domain rather than redefining it.
-/
import Zjson.ParserProof.StringBytes.Utf8Units
import Zjson.ParserProof.StringBody.Verdict

namespace Zjson.ParserProof.StringBytes

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.StringBody

/-- The refusal reasons of the raw-body decision. `badUTF8` is the reference's
refusal class for an invalid raw unit; it maps publicly to `badEscape`. -/
inductive RawReject where
  | badEscape
  | unpairedSurrogate
  | controlCharacter
  | noncharacter
  | badUTF8
deriving Repr, DecidableEq

/-- The load reason a raw-body refusal reports. -/
def RawReject.toLoadsReason : RawReject → LoadsReason
  | .badEscape => .badEscape
  | .unpairedSurrogate => .unpairedSurrogate
  | .controlCharacter => .controlCharacter
  | .noncharacter => .noncharacter
  | .badUTF8 => .badEscape

/-- The validator's refusal reason as a raw-domain reason. -/
def RawReject.ofBody : BodyReject → RawReject
  | .badEscape => .badEscape
  | .unpairedSurrogate => .unpairedSurrogate
  | .controlCharacter => .controlCharacter
  | .noncharacter => .noncharacter

/-- The composed raw-body decision: control and escape rules are the pinned
validator's (`bodyVerdictFrom`), a byte at or above `0x80` is one RFC 3629
unit, and a decoded noncharacter is refused. -/
def rawVerdictFrom : List Nat → Nat → Option (RawReject × Nat)
  | [], _ => none
  | b :: rest, pos =>
      if b < 0x20 then some (.controlCharacter, pos)
      else if b = 0x5C then
        match rest with
        | [] => some (.badEscape, pos)
        | e :: rest1 =>
            if isEscByte e then rawVerdictFrom rest1 (pos + 2)
            else if e = 0x75 then
              match rest1 with
              | h0 :: h1 :: h2 :: h3 :: rest2 =>
                  match hex4Nat h0 h1 h2 h3 with
                  | none => some (.badEscape, pos)
                  | some c =>
                      if 0xD800 ≤ c ∧ c ≤ 0xDBFF then
                        match rest2 with
                        | 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 =>
                            match hex4Nat l0 l1 l2 l3 with
                            | some lo =>
                                if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then
                                  let cp := 0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)
                                  if IsNoncharacter cp then some (.noncharacter, pos)
                                  else rawVerdictFrom rest3 (pos + 12)
                                else some (.unpairedSurrogate, pos)
                            | none => some (.unpairedSurrogate, pos)
                        | _ => some (.unpairedSurrogate, pos)
                      else if 0xDC00 ≤ c ∧ c ≤ 0xDFFF then some (.unpairedSurrogate, pos)
                      else if IsNoncharacter c then some (.noncharacter, pos)
                      else rawVerdictFrom rest2 (pos + 6)
              | _ => some (.badEscape, pos)
            else some (.badEscape, pos)
      else if b < 0x80 then rawVerdictFrom rest (pos + 1)
      else match rawUnit b rest with
        | .ok cp w =>
            if IsNoncharacter cp then some (.noncharacter, pos)
            else rawVerdictFrom (rest.drop (w - 1)) (pos + w)
        | .bad => some (.badUTF8, pos)
termination_by body _ => body.length
decreasing_by
  all_goals
    simp_wf
    try rw [List.length_drop]
    try omega

/-- The raw decision on a span. -/
def rawVerdict (doc : List Nat) (quote close : Nat) : Option (RawReject × Nat) :=
  rawVerdictFrom (bodyList doc quote close) (quote + 1)

/-- Map the validator's verdict into the raw reason vocabulary. -/
def mapReject : Option (BodyReject × Nat) → Option (RawReject × Nat) :=
  Option.map (fun p => (RawReject.ofBody p.1, p.2))

@[simp] theorem ofBody_badEscape : RawReject.ofBody .badEscape = .badEscape := rfl
@[simp] theorem ofBody_unpairedSurrogate :
    RawReject.ofBody .unpairedSurrogate = .unpairedSurrogate := rfl
@[simp] theorem ofBody_controlCharacter :
    RawReject.ofBody .controlCharacter = .controlCharacter := rfl
@[simp] theorem ofBody_noncharacter : RawReject.ofBody .noncharacter = .noncharacter := rfl
@[simp] theorem isEscByte_75 : isEscByte 0x75 = false := by decide

@[simp] theorem rawVerdictFrom_nil (p : Nat) : rawVerdictFrom [] p = none := by
  unfold rawVerdictFrom
  rfl

@[simp] theorem mapReject_none : mapReject none = none := rfl
@[simp] theorem mapReject_some (r : BodyReject) (o : Nat) :
    mapReject (some (r, o)) = some (RawReject.ofBody r, o) := rfl

/-! ## Reduction equations -/

/-- A control byte refuses at its own position. -/
theorem rawVerdictFrom_control (b : Nat) (rest : List Nat) (pos : Nat)
    (hb : b < 0x20) :
    rawVerdictFrom (b :: rest) pos = some (.controlCharacter, pos) := by
  unfold rawVerdictFrom
  simp [hb]

/-- Any other byte advances one. -/
theorem rawVerdictFrom_ascii (b : Nat) (rest : List Nat) (pos : Nat)
    (hge : ¬ b < 0x20) (hne : b ≠ 0x5C) (h80 : b < 0x80) :
    rawVerdictFrom (b :: rest) pos = rawVerdictFrom rest (pos + 1) := by
  generalize hR : rawVerdictFrom rest (pos + 1) = R
  unfold rawVerdictFrom
  simp [hge, hne, h80]
  exact hR

/-- A simple escape advances two. -/
theorem rawVerdictFrom_simple (e : Nat) (rest1 : List Nat) (pos : Nat)
    (he : isEscByte e = true) :
    rawVerdictFrom (0x5C :: e :: rest1) pos = rawVerdictFrom rest1 (pos + 2) := by
  generalize hR : rawVerdictFrom rest1 (pos + 2) = R
  unfold rawVerdictFrom
  simp [he]
  exact hR

/-- A non-simple, non-`u` escape byte is a bad escape at the backslash. -/
theorem rawVerdictFrom_escape_bad (e : Nat) (rest1 : List Nat) (pos : Nat)
    (he : isEscByte e = false) (hu : e ≠ 0x75) :
    rawVerdictFrom (0x5C :: e :: rest1) pos = some (.badEscape, pos) := by
  unfold rawVerdictFrom
  simp [he, hu]

/-- A `\u` escape whose page is an allowed scalar advances six. -/
theorem rawVerdictFrom_uchar {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {pos c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnon : IsNoncharacter c = false) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      rawVerdictFrom rest2 (pos + 6) := by
  generalize hR : rawVerdictFrom rest2 (pos + 6) = R
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hlo, hnon]
  exact hR

/-- A `\u` escape with a bad hex digit is a bad escape at the backslash. -/
theorem rawVerdictFrom_uchar_badHex {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {pos : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = none) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      some (.badEscape, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx]

/-- A lone low surrogate refuses at the backslash. -/
theorem rawVerdictFrom_uchar_low {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {pos c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      some (.unpairedSurrogate, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hlo]

/-- A `\u` escape whose window does not fit the span is a bad escape. -/
theorem rawVerdictFrom_uchar_ended (l : List Nat) (pos : Nat) (hl : l.length < 4) :
    rawVerdictFrom (0x5C :: 0x75 :: l) pos = some (.badEscape, pos) := by
  cases l with
  | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody]
  | cons a l1 =>
      cases l1 with
      | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody]
      | cons b l2 =>
          cases l2 with
          | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody]
          | cons c l3 =>
              cases l3 with
              | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody]
              | cons d l4 => exact absurd hl (by simp only [List.length_cons]; omega)

/-- A joined surrogate pair whose code point is allowed advances twelve. -/
theorem rawVerdictFrom_pair {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {pos hi lo : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnon : IsNoncharacter (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) = false) :
    rawVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      rawVerdictFrom rest3 (pos + 12) := by
  generalize hR : rawVerdictFrom rest3 (pos + 12) = R
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hy, hlo, hnon]
  exact hR

/-- A joined surrogate pair whose code point is a noncharacter refuses. -/
theorem rawVerdictFrom_pair_noncharacter {h0 h1 h2 h3 l0 l1 l2 l3 : Nat}
    {rest3 : List Nat} {pos hi lo : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnon : IsNoncharacter (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) = true) :
    rawVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      some (.noncharacter, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hy, hlo, hnon]

/-- A joined window with bad low hex refuses as an unpaired surrogate. -/
theorem rawVerdictFrom_pair_badHex {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {pos hi : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = none) :
    rawVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      some (.unpairedSurrogate, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hy]

/-- A joined window whose low value is not a low surrogate refuses as an
unpaired surrogate. -/
theorem rawVerdictFrom_pair_badLow {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {pos hi lo : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : ¬ (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)) :
    rawVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      some (.unpairedSurrogate, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hy, hlo]

/-- A high surrogate without a following escape refuses as an unpaired
surrogate. -/
theorem rawVerdictFrom_pair_noEscape {h0 h1 h2 h3 : Nat} {pos hi : Nat}
    (z0 : Nat) (zs : List Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hz : z0 ≠ 0x5C) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: z0 :: zs) pos =
      some (.unpairedSurrogate, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hz]

/-- A high surrogate followed by `\` but not `u` refuses as an unpaired
surrogate. -/
theorem rawVerdictFrom_pair_noU {h0 h1 h2 h3 : Nat} {pos hi : Nat}
    (z1 : Nat) (zs : List Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hz : z1 ≠ 0x75) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: 0x5C :: z1 :: zs) pos =
      some (.unpairedSurrogate, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hz]

/-- A joined window that does not fit the span refuses as an unpaired
surrogate. -/
theorem rawVerdictFrom_pair_ended (h0 h1 h2 h3 : Nat) (l : List Nat) (pos hi : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hl : l.length < 4) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: 0x5C :: 0x75 :: l) pos =
      some (.unpairedSurrogate, pos) := by
  cases l with
  | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody, isEscByte, hx, hhi]
  | cons a l1 =>
      cases l1 with
      | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody, isEscByte, hx, hhi]
      | cons b l2 =>
          cases l2 with
          | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody, isEscByte, hx, hhi]
          | cons c l3 =>
              cases l3 with
              | nil => unfold rawVerdictFrom; simp [isEscByte, RawReject.ofBody, isEscByte, hx, hhi]
              | cons d l4 => exact absurd hl (by simp only [List.length_cons]; omega)

/-- An allowed non-surrogate scalar that is a noncharacter refuses at the
backslash. -/
theorem rawVerdictFrom_noncharacter {h0 h1 h2 h3 : Nat} {rest2 : List Nat}
    {pos c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnon : IsNoncharacter c = true) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      some (.noncharacter, pos) := by
  unfold rawVerdictFrom
  simp [isEscByte, hx, hhi, hlo, hnon]


/-- An accepting raw unit advances to the unit's suffix. -/
theorem rawVerdictFrom_utf8_ok {b cp w : Nat} {rest : List Nat} {p : Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp w)
    (hnc : IsNoncharacter cp = false) :
    rawVerdictFrom (b :: rest) p = rawVerdictFrom (rest.drop (w - 1)) (p + w) := by
  have h20 : ¬ b < 0x20 := by omega
  have h5C : b ≠ 0x5C := by omega
  conv =>
    lhs
    unfold rawVerdictFrom
  simp [h20, h5C, hb, hu, hnc]

/-- An accepting raw unit whose code point is a noncharacter refuses. -/
theorem rawVerdictFrom_utf8_noncharacter {b cp w : Nat} {rest : List Nat} {p : Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp w)
    (hnc : IsNoncharacter cp = true) :
    rawVerdictFrom (b :: rest) p = some (.noncharacter, p) := by
  have h20 : ¬ b < 0x20 := by omega
  have h5C : b ≠ 0x5C := by omega
  unfold rawVerdictFrom
  simp [h20, h5C, hb, hu, hnc]

/-- A refused raw unit reports `badUTF8` at its position. -/
theorem rawVerdictFrom_badUTF8 {b : Nat} {rest : List Nat} {p : Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .bad) :
    rawVerdictFrom (b :: rest) p = some (.badUTF8, p) := by
  have h20 : ¬ b < 0x20 := by omega
  have h5C : b ≠ 0x5C := by omega
  unfold rawVerdictFrom
  unfold rawVerdictFrom
  simp [h20, h5C, hb, hu]

/-- A high-surrogate window that does not have the pair shape is a lone
surrogate. -/
theorem rawVerdictFrom_pair_fail {h0 h1 h2 h3 hi : Nat} {rest2 : List Nat}
    {p : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hfail : ∀ l0 l1 l2 l3 rest3,
      rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) :
    rawVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) p =
      some (.unpairedSurrogate, p) := by
  cases rest2 with
  | nil => simp [rawVerdictFrom, isEscByte, hx, hhi]
  | cons z0 r1 => cases r1 with
    | nil => simp [rawVerdictFrom, isEscByte, hx, hhi]
    | cons z1 r2 => cases r2 with
      | nil => simp [rawVerdictFrom, isEscByte, hx, hhi]
      | cons z2 r3 => cases r3 with
        | nil => simp [rawVerdictFrom, isEscByte, hx, hhi]
        | cons z3 r4 => cases r4 with
          | nil => simp [rawVerdictFrom, isEscByte, hx, hhi]
          | cons z4 r5 => cases r5 with
            | nil => simp [rawVerdictFrom, isEscByte, hx, hhi]
            | cons z5 r6 =>
                by_cases hz0 : z0 = 0x5C
                · subst hz0
                  by_cases hz1 : z1 = 0x75
                  · subst hz1
                    exact absurd rfl (hfail z2 z3 z4 z5 r6)
                  · simp [rawVerdictFrom, isEscByte, hx, hhi, hz1]
                · simp [rawVerdictFrom, isEscByte, hx, hhi, hz0]

/-- On an ASCII body the raw decision is the validator's decision with the
reason mapped through `RawReject.ofBody`. -/
theorem rawVerdictFrom_eq_of_ascii :
    ∀ (body : List Nat) (p : Nat),
      (∀ j, j < body.length → body.getD j 0 < 0x80) →
      rawVerdictFrom body p = mapReject (bodyVerdictFrom body p) := by
  have key : ∀ n, ∀ body : List Nat, body.length = n → ∀ p,
      (∀ j, j < body.length → body.getD j 0 < 0x80) →
      rawVerdictFrom body p = mapReject (bodyVerdictFrom body p) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro body hlen p hascii
      cases body with
      | nil =>
          unfold rawVerdictFrom bodyVerdictFrom
          rfl
      | cons b rest =>
        by_cases hlt : b < 0x20
        · rw [rawVerdictFrom_control b rest p hlt,
            bodyVerdictFrom_control b rest p hlt]
          rfl
        · by_cases hbs : b = 0x5C
          · subst hbs
            cases rest with
            | nil =>
                unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject]
            | cons e rest1 =>
              by_cases hes : isEscByte e = true
              · rw [rawVerdictFrom_simple e rest1 p hes,
                  bodyVerdictFrom_simple e rest1 p hes]
                have hrest1 : ∀ j, j < rest1.length → rest1.getD j 0 < 0x80 := by
                  intro j hj
                  have := hascii (j + 2) (by simp only [List.length_cons]; omega)
                  simpa using this
                have hlt1 : rest1.length < n := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                rw [ih rest1.length hlt1 rest1 rfl (p + 2) hrest1]
              · by_cases heu : e = 0x75
                · subst heu
                  cases rest1 with
                  | nil =>
                      unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject]
                  | cons h0 r1 =>
                    cases r1 with
                    | nil =>
                        unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject]
                    | cons h1 r2 =>
                      cases r2 with
                      | nil =>
                          unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject]
                      | cons h2 r3 =>
                        cases r3 with
                        | nil =>
                            unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject]
                        | cons h3 rest2 =>
                          cases hx : hex4Nat h0 h1 h2 h3 with
                          | none =>
                              unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject, RawReject.ofBody, isEscByte, hx]
                          | some c =>
                            by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                            · by_cases hpair : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                              · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hpair
                                cases hy : hex4Nat l0 l1 l2 l3 with
                                | none =>
                                    unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject, RawReject.ofBody, isEscByte,
                                      hx, hhi, hy]
                                | some lo =>
                                  by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                  · by_cases hnc : IsNoncharacter
                                        (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                    · unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject, RawReject.ofBody, isEscByte,
                                        hx, hhi, hy, hlo, hnc]
                                    · rw [rawVerdictFrom_pair hx hhi hy hlo (by simpa using hnc),
                                        bodyVerdictFrom_pair hx hhi hy hlo (by simpa using hnc)]
                                      have hrest3 : ∀ j, j < rest3.length →
                                          rest3.getD j 0 < 0x80 := by
                                        intro j hj
                                        have := hascii (j + 12)
                                          (by simp only [List.length_cons]; omega)
                                        simpa using this
                                      have hlt3 : rest3.length < n := by
                                        simp only [List.length_cons] at hlen ⊢
                                        omega
                                      rw [ih rest3.length hlt3 rest3 rfl (p + 12) hrest3]
                                  · unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject, RawReject.ofBody, isEscByte,
                                      hx, hhi, hy, hlo]
                              · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                  rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                  fun l0 l1 l2 l3 rest3 heq => hpair ⟨l0, l1, l2, l3, rest3, heq⟩
                                rw [rawVerdictFrom_pair_fail hx hhi hfail,
                                  bodyVerdictFrom_pair_fail hx hhi hfail]
                                rfl
                            · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                              · unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject, RawReject.ofBody, isEscByte,
                                  hx, hhi, hlo]
                              · by_cases hnc : IsNoncharacter c = true
                                · unfold rawVerdictFrom bodyVerdictFrom; simp [mapReject, RawReject.ofBody, isEscByte,
                                    hx, hhi, hlo, hnc]
                                · rw [rawVerdictFrom_uchar hx hhi hlo (by simpa using hnc),
                                    bodyVerdictFrom_uchar hx hhi hlo (by simpa using hnc)]
                                  have hrest2 : ∀ j, j < rest2.length →
                                      rest2.getD j 0 < 0x80 := by
                                    intro j hj
                                    have := hascii (j + 6)
                                      (by simp only [List.length_cons]; omega)
                                    simpa using this
                                  have hlt2 : rest2.length < n := by
                                    simp only [List.length_cons] at hlen ⊢
                                    omega
                                  rw [ih rest2.length hlt2 rest2 rfl (p + 6) hrest2]
                · rw [rawVerdictFrom_escape_bad e rest1 p (by simpa using hes) heu,
                    bodyVerdictFrom_escape_bad e rest1 p (by simpa using hes) heu]
                  rfl
          · have hb80 : b < 0x80 := by
              have := hascii 0 (by simp only [List.length_cons]; omega)
              simpa using this
            have hrest : ∀ j, j < rest.length → rest.getD j 0 < 0x80 := by
              intro j hj
              have := hascii (j + 1) (by simp only [List.length_cons]; omega)
              simpa using this
            have hltrest : rest.length < n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            rw [rawVerdictFrom_ascii b rest p hlt hbs hb80,
              bodyVerdictFrom_ascii b rest p hlt hbs,
              ih rest.length hltrest rest rfl (p + 1) hrest]
  intro body p h
  exact key body.length body rfl p h

/-- The validator accepts whenever the raw decision accepts. -/
theorem bodyVerdictFrom_none_of_rawVerdictFrom_none :
    ∀ (body : List Nat) (p : Nat),
      rawVerdictFrom body p = none → bodyVerdictFrom body p = none := by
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
  have key : ∀ n, ∀ body : List Nat, body.length = n → ∀ p,
      rawVerdictFrom body p = none → bodyVerdictFrom body p = none := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro body hlen p h
      cases body with
      | nil => rfl
      | cons b rest =>
        by_cases hlt : b < 0x20
        · rw [rawVerdictFrom_control b rest p hlt] at h
          exact absurd h (by simp)
        · by_cases hbs : b = 0x5C
          · subst hbs
            cases rest with
            | nil =>
                unfold rawVerdictFrom at h
                simp at h
            | cons e rest1 =>
              by_cases hes : isEscByte e = true
              · rw [rawVerdictFrom_simple e rest1 p hes] at h
                rw [bodyVerdictFrom_simple e rest1 p hes]
                have hlt1 : rest1.length < n := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                exact ih rest1.length hlt1 rest1 rfl (p + 2) h
              · by_cases heu : e = 0x75
                · subst heu
                  cases rest1 with
                  | nil => unfold rawVerdictFrom at h; simp [isEscByte] at h
                  | cons h0 r1 =>
                    cases r1 with
                    | nil => unfold rawVerdictFrom at h; simp [isEscByte] at h
                    | cons h1 r2 =>
                      cases r2 with
                      | nil => unfold rawVerdictFrom at h; simp [isEscByte] at h
                      | cons h2 r3 =>
                        cases r3 with
                        | nil => unfold rawVerdictFrom at h; simp [isEscByte] at h
                        | cons h3 rest2 =>
                          cases hx : hex4Nat h0 h1 h2 h3 with
                          | none => unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hx] at h
                          | some c =>
                            by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                            · by_cases hpair : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                              · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hpair
                                cases hy : hex4Nat l0 l1 l2 l3 with
                                | none => unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hx, hhi, hy] at h
                                | some lo =>
                                  by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                  · by_cases hnc : IsNoncharacter
                                        (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                    · unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hx, hhi, hy, hlo, hnc] at h
                                    · rw [rawVerdictFrom_pair hx hhi hy hlo (by simpa using hnc)] at h
                                      rw [bodyVerdictFrom_pair hx hhi hy hlo (by simpa using hnc)]
                                      have hlt3 : rest3.length < n := by
                                        simp only [List.length_cons] at hlen ⊢
                                        omega
                                      exact ih rest3.length hlt3 rest3 rfl (p + 12) h
                                  · unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hx, hhi, hy, hlo] at h
                              · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                  rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                  fun l0 l1 l2 l3 rest3 heq => hpair ⟨l0, l1, l2, l3, rest3, heq⟩
                                rw [rawVerdictFrom_pair_fail hx hhi hfail] at h
                                exact absurd h (by simp)
                            · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                              · unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hx, hhi, hlo] at h
                              · by_cases hnc : IsNoncharacter c = true
                                · unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hx, hhi, hlo, hnc] at h
                                · rw [rawVerdictFrom_uchar hx hhi hlo (by simpa using hnc)] at h
                                  rw [bodyVerdictFrom_uchar hx hhi hlo (by simpa using hnc)]
                                  have hlt2 : rest2.length < n := by
                                    simp only [List.length_cons] at hlen ⊢
                                    omega
                                  exact ih rest2.length hlt2 rest2 rfl (p + 6) h
                · rw [rawVerdictFrom_escape_bad e rest1 p (by simpa using hes) heu] at h
                  exact absurd h (by simp)
          · by_cases h80 : b < 0x80
            · rw [rawVerdictFrom_ascii b rest p hlt hbs h80] at h
              rw [bodyVerdictFrom_ascii b rest p hlt hbs]
              have hltrest : rest.length < n := by
                simp only [List.length_cons] at hlen ⊢
                omega
              exact ih rest.length hltrest rest rfl (p + 1) h
            · cases hu : rawUnit b rest with
              | bad =>
                  unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hlt, hbs, h80, hu] at h
              | ok cp w =>
                  have hnc : IsNoncharacter cp = false := by
                    by_cases hx : IsNoncharacter cp = true
                    · unfold rawVerdictFrom at h; simp [isEscByte, RawReject.ofBody, hlt, hbs, h80, hu, hx] at h
                    · simpa using hx
                  have hrec : rawVerdictFrom (rest.drop (w - 1)) (p + w) = none := by
                    have h1 := rawVerdictFrom_utf8_ok (p := p) h80 hu hnc
                    rw [h1] at h
                    exact h
                  have hstep : bodyVerdictFrom (b :: rest) p =
                      bodyVerdictFrom (rest.drop (w - 1)) (p + w) := by
                    have hb8 : ¬ b < 0x80 := h80
                    obtain ⟨hw2, hw4⟩ := rawUnit_ok_width hb8 hu
                    have hord := rawUnit_ok_bytes_ordinary hb8 hu
                    have hb_ord : ¬ b < 0x20 ∧ b ≠ 0x5C :=
                      ⟨by omega, by omega⟩
                    rw [bodyVerdictFrom_ascii b rest p hb_ord.1 hb_ord.2]
                    have hrest_ord : ∀ j, j < w - 1 →
                        ¬ rest.getD j 0 < 0x20 ∧ rest.getD j 0 ≠ 0x5C := by
                      intro j hj
                      have htake : (rest.take (w - 1)).getD j 0 = rest.getD j 0 := by
                        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                          List.getElem?_take, if_pos hj]
                      have hh := hord (j + 1) (by omega)
                      rw [List.getD_cons_succ, htake] at hh
                      exact ⟨by omega, hh.2⟩
                    have := advance (w - 1) rest (p + 1) hrest_ord
                    rw [this]
                    congr 1
                    omega
                  rw [hstep]
                  have hdrop : (rest.drop (w - 1)).length < n := by
                    rw [List.length_drop]
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  exact ih (rest.drop (w - 1)).length hdrop (rest.drop (w - 1)) rfl
                    (p + w) hrec
  intro body p h
  exact key body.length body rfl p h

/-- On an ASCII body the raw decision is T13's decision with the reason
mapped; the span form uses `bodyList`'s ASCII bound. -/
theorem rawVerdict_eq_of_spanOk {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) :
    rawVerdict doc quote close = mapReject (bodyVerdict doc quote close) := by
  obtain ⟨-, -, hclosen, hlen, -, hascii⟩ := h
  have hblen : (bodyList doc quote close).length = close - (quote + 1) := by
    unfold bodyList
    rw [List.length_take, List.length_drop]
    omega
  unfold rawVerdict bodyVerdict
  apply rawVerdictFrom_eq_of_ascii
  intro j hj
  have hj' : j < close - (quote + 1) := by rw [← hblen]; exact hj
  rw [bodyList_getD hj']
  exact hascii j hj'

/-- On a `SpanOk` span the raw decision accepts exactly when T13's does. -/
theorem rawVerdict_none_iff_bodyVerdict_none_of_spanOk
    {doc : List Nat} {n quote close : Nat} (h : SpanOk doc n quote close) :
    (rawVerdict doc quote close = none ↔ bodyVerdict doc quote close = none) := by
  rw [rawVerdict_eq_of_spanOk h]
  cases bodyVerdict doc quote close <;> simp [mapReject]

/-! ## Witnesses -/

example : rawVerdict [0x22, 0xC3, 0xA9, 0x22] 0 3 = none := by
  show rawVerdictFrom [0xC3, 0xA9] 1 = none
  rw [rawVerdictFrom_utf8_ok (b := 0xC3) (rest := [0xA9]) (p := 1)
    (cp := 0xE9) (w := 2) (by decide) (by decide) (by decide)]
  simp

example : rawVerdict [0x22, 0xE2, 0x82, 0xAC, 0x22] 0 4 = none := by
  show rawVerdictFrom [0xE2, 0x82, 0xAC] 1 = none
  rw [rawVerdictFrom_utf8_ok (b := 0xE2) (rest := [0x82, 0xAC]) (p := 1)
    (cp := 0x20AC) (w := 3) (by decide) (by decide) (by decide)]
  simp

example : rawVerdict [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 0 5 = none := by
  show rawVerdictFrom [0xF0, 0x9F, 0x98, 0x80] 1 = none
  rw [rawVerdictFrom_utf8_ok (b := 0xF0) (rest := [0x9F, 0x98, 0x80]) (p := 1)
    (cp := 0x1F600) (w := 4) (by decide) (by decide) (by decide)]
  simp

example : rawVerdict [0x22, 0x80, 0x22] 0 2 = some (.badUTF8, 1) := by
  show rawVerdictFrom [0x80] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0x80) (rest := []) (p := 1)
    (by decide) (by decide)]

example : rawVerdict [0x22, 0xC3, 0x28, 0x22] 0 3 = some (.badUTF8, 1) := by
  show rawVerdictFrom [0xC3, 0x28] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0xC3) (rest := [0x28]) (p := 1)
    (by decide) (by decide)]

example : rawVerdict [0x22, 0xED, 0xA0, 0x80, 0x22] 0 4 = some (.badUTF8, 1) := by
  show rawVerdictFrom [0xED, 0xA0, 0x80] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0xED) (rest := [0xA0, 0x80]) (p := 1)
    (by decide) (by decide)]

example : rawVerdict [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 = some (.noncharacter, 1) := by
  show rawVerdictFrom [0xEF, 0xBF, 0xBE] 1 = some (.noncharacter, 1)
  rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (rest := [0xBF, 0xBE]) (p := 1)
    (cp := 0xFFFE) (w := 3) (by decide) (by decide) (by decide)]

example : rawVerdict [0x22, 0xEF, 0xB7, 0x90, 0x22] 0 4 = some (.noncharacter, 1) := by
  show rawVerdictFrom [0xEF, 0xB7, 0x90] 1 = some (.noncharacter, 1)
  rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (rest := [0xB7, 0x90]) (p := 1)
    (cp := 0xFDD0) (w := 3) (by decide) (by decide) (by decide)]

example : rawVerdict [0x22, 0x61, 0x62, 0x63, 0x22] 0 4 = none := by
  show rawVerdictFrom [0x61, 0x62, 0x63] 1 = none
  rw [rawVerdictFrom_ascii 0x61 [0x62, 0x63] 1 (by decide) (by decide) (by decide),
    rawVerdictFrom_ascii 0x62 [0x63] 2 (by decide) (by decide) (by decide),
    rawVerdictFrom_ascii 0x63 [] 3 (by decide) (by decide) (by decide)]
  simp

example : rawVerdict [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x45, 0x22] 0 7 =
    some (.noncharacter, 1) := by
  show rawVerdictFrom [0x5C, 0x75, 0x46, 0x46, 0x46, 0x45] 1 =
    some (.noncharacter, 1)
  rw [rawVerdictFrom_noncharacter (h0 := 0x46) (h1 := 0x46) (h2 := 0x46) (h3 := 0x45)
    (rest2 := []) (pos := 1) (c := 0xFFFE) (by decide) (by decide) (by decide)
    (by decide)]

example : rawVerdict [0x22, 0x61, 0x01, 0x62, 0x22] 0 4 =
    some (.controlCharacter, 2) := by
  show rawVerdictFrom [0x61, 0x01, 0x62] 1 = some (.controlCharacter, 2)
  rw [rawVerdictFrom_ascii 0x61 [0x01, 0x62] 1 (by decide) (by decide) (by decide),
    rawVerdictFrom_control 0x01 [0x62] 2 (by decide)]

example : rawVerdict [0x22, 0x61, 0x5C, 0x71, 0x22] 0 4 =
    some (.badEscape, 2) := by
  show rawVerdictFrom [0x61, 0x5C, 0x71] 1 = some (.badEscape, 2)
  rw [rawVerdictFrom_ascii 0x61 [0x5C, 0x71] 1 (by decide) (by decide) (by decide),
    rawVerdictFrom_escape_bad 0x71 [] 2 (by decide) (by decide)]

#print axioms rawVerdictFrom_control
#print axioms rawVerdictFrom_ascii
#print axioms rawVerdictFrom_simple
#print axioms rawVerdictFrom_escape_bad
#print axioms rawVerdictFrom_uchar
#print axioms rawVerdictFrom_uchar_badHex
#print axioms rawVerdictFrom_uchar_low
#print axioms rawVerdictFrom_uchar_ended
#print axioms rawVerdictFrom_pair
#print axioms rawVerdictFrom_pair_noncharacter
#print axioms rawVerdictFrom_pair_badHex
#print axioms rawVerdictFrom_pair_badLow
#print axioms rawVerdictFrom_pair_fail
#print axioms rawVerdictFrom_pair_noEscape
#print axioms rawVerdictFrom_pair_noU
#print axioms rawVerdictFrom_pair_ended
#print axioms rawVerdictFrom_noncharacter
#print axioms rawVerdictFrom_utf8_ok
#print axioms rawVerdictFrom_utf8_noncharacter
#print axioms rawVerdictFrom_badUTF8
#print axioms rawVerdictFrom_eq_of_ascii
#print axioms bodyVerdictFrom_none_of_rawVerdictFrom_none
#print axioms rawVerdict_eq_of_spanOk
#print axioms rawVerdict_none_iff_bodyVerdict_none_of_spanOk

end Zjson.ParserProof.StringBytes
