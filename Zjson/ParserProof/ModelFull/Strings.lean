/-
# Full walk model: string bodies

The body verdict and the string body machine. `bodyVerdict` scans the body bytes
`quote + 1 .. close - 1` and returns the first body reason with its absolute
document offset, or `none` for a valid body. A joined surrogate pair advances
twelve bytes (the two `\u` escapes and their four hex digits each). The verdict
classes are the pinned validator's (`c_helpers.c:143-228`):
control byte under `0x20`, bad escape at the backslash, unpaired surrogate,
noncharacter, and the ordinary-byte and simple-escape advances. The pinned
validator walks an escape-position list and the expander writes `scratch`; this
model is the source-scan replacement, so the byte-list skip and the expander are
not modelled (see the admitted coverage in the module report).

`stringCoreFull` is the pinned `stringValueAt` shape (`walk.zig:488-492`): a
closing position at or past the logical length is `unexpectedEnd` at the opening
position, a valid body emits one `TAG_STRING` record over `[p, close + 1)`, and
an invalid body writes the verdict reason at its offset. Every tape write goes
through `pushWord`; a failed push is the abort branch.
-/
import Zjson.ParserProof.ModelFull.Numbers

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The body verdict -/

/-- The hex digit value of one byte, or `none`. -/
def hexVal (c : Nat) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c - 0x41 + 10)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c - 0x61 + 10)
  else none

/-- Four hex digits at `pos .. pos + 3`, most significant first, or `none`. -/
def hex4 (doc : List Nat) (pos : Nat) : Option Nat :=
  match hexVal (doc.getD pos 0) with
  | none => none
  | some a =>
    match hexVal (doc.getD (pos + 1) 0) with
    | none => none
    | some b =>
      match hexVal (doc.getD (pos + 2) 0) with
      | none => none
      | some c =>
        match hexVal (doc.getD (pos + 3) 0) with
        | none => none
        | some d => some (a * 0x1000 + b * 0x100 + c * 0x10 + d)

/-- The pinned noncharacter class: `FDD0 .. FDEF`, or a low 16 bits of `FFFE` or
`FFFF`. -/
def isNonchar (cp : Nat) : Bool :=
  decide ((0xFDD0 ≤ cp ∧ cp ≤ 0xFDEF) ∨ cp % 0x10000 = 0xFFFE ∨
    cp % 0x10000 = 0xFFFF)

/-- The pinned simple escapes after a backslash: `" \ / b f n r t`. -/
def simpleEscape (c : Nat) : Bool :=
  decide (c = 0x22 ∨ c = 0x5C ∨ c = 0x2F ∨ c = 0x62 ∨ c = 0x66 ∨ c = 0x6E ∨
    c = 0x72 ∨ c = 0x74)

/-- The body scan from `pos` with the iteration budget `fuel`. Each iteration
advances at least one byte, so `close - (quote + 1)` iterations reach the body's
end; a joined surrogate pair consumes twelve bytes in one iteration. -/
def bodyScan (doc : List Nat) (close : Nat) : Nat → Nat → Option (LoadsReason × Nat)
  | 0, _ => none
  | fuel + 1, pos =>
      if close ≤ pos then none
      else
        let b := doc.getD pos 0
        if b < 0x20 then some (.controlCharacter, pos)
        else if b = 0x5C then
          if close ≤ pos + 1 then some (.badEscape, pos)
          else
            let e := doc.getD (pos + 1) 0
            if simpleEscape e then bodyScan doc close fuel (pos + 2)
            else if e = 0x75 then
              if close < pos + 6 then some (.badEscape, pos)
              else
                match hex4 doc (pos + 2) with
                | none => some (.badEscape, pos)
                | some cp =>
                    if 0xD800 ≤ cp ∧ cp ≤ 0xDBFF then
                      if pos + 12 ≤ close ∧ doc.getD (pos + 6) 0 = 0x5C ∧
                          doc.getD (pos + 7) 0 = 0x75 then
                        match hex4 doc (pos + 8) with
                        | some lo =>
                            if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then
                              if isNonchar (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00))
                              then some (.noncharacter, pos)
                              else bodyScan doc close fuel (pos + 12)
                            else some (.unpairedSurrogate, pos)
                        | none => some (.unpairedSurrogate, pos)
                      else some (.unpairedSurrogate, pos)
                    else if 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF then some (.unpairedSurrogate, pos)
                    else if isNonchar cp then some (.noncharacter, pos)
                    else bodyScan doc close fuel (pos + 6)
            else some (.badEscape, pos)
        else bodyScan doc close fuel (pos + 1)

/-- The first body reason and its absolute offset, or `none` for a valid body. A
raw `0x22` inside the span is an ordinary body byte: the caller supplied the
span, and the pinned validator does not special-case it. -/
def bodyVerdict (doc : List Nat) (quote close : Nat) : Option (LoadsReason × Nat) :=
  if close ≤ quote + 1 then none
  else bodyScan doc close (close - (quote + 1)) (quote + 1)

/-! ## The string body machine -/

/-- The pinned string body: an unterminated close, a valid body's single
`TAG_STRING` push, or the verdict reason. -/
def stringCoreFull (base : PhaseInput) (p close k : Nat) (s : PhaseState) : FullOut :=
  if close < base.n then
    match bodyVerdict s.doc p close with
    | some x => invOut s k x.1 x.2
    | none =>
        if (pushWord s (packedWord TAG_STRING p (close + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_STRING p (close + 1))).1 k
        else abortOut s k (p + 1) (p + 1)
  else invOut s k .unexpectedEnd p

def walkBodyFull (i : BodyInput) (s : PhaseState) : FullOut :=
  stringCoreFull i.base i.quote i.close 0 s

def stringValueAtFull (i : StringInput) (s : PhaseState) : FullOut :=
  stringCoreFull i.base i.p i.close 0 s

/-! ## Branch equations -/

theorem stringCore_of_invalidBody {base : PhaseInput} {p close k : Nat}
    {s : PhaseState} {reason : LoadsReason} {off : Nat}
    (hc : close < base.n) (hb : bodyVerdict s.doc p close = some (reason, off)) :
    stringCoreFull base p close k s = invOut s k reason off := by
  simp [stringCoreFull, hc, hb]

theorem stringCore_of_okBody {base : PhaseInput} {p close k : Nat} {s : PhaseState}
    (hc : close < base.n) (hb : bodyVerdict s.doc p close = none)
    (hp : (pushWord s (packedWord TAG_STRING p (close + 1))).2 = true) :
    stringCoreFull base p close k s =
      okOut (pushWord s (packedWord TAG_STRING p (close + 1))).1 k := by
  simp [stringCoreFull, hc, hb, hp]

theorem stringCore_of_abortBody {base : PhaseInput} {p close k : Nat} {s : PhaseState}
    (hc : close < base.n) (hb : bodyVerdict s.doc p close = none)
    (hp : (pushWord s (packedWord TAG_STRING p (close + 1))).2 = false) :
    stringCoreFull base p close k s = abortOut s k (p + 1) (p + 1) := by
  simp [stringCoreFull, hc, hb, hp]

/-! ## Shape and outcome lemmas -/

theorem stringCore_shape (base : PhaseInput) (p close k : Nat) (s : PhaseState) :
    Shape base.n s (stringCoreFull base p close k s) := by
  simp only [stringCoreFull]
  by_cases hc : close < base.n
  · rw [if_pos hc]
    cases hb : bodyVerdict s.doc p close with
    | none =>
        by_cases hp : (pushWord s (packedWord TAG_STRING p (close + 1))).2 = true
        · rw [if_pos hp]
          exact Shape.of_ok (pushWord_step_true' hp)
        · rw [if_neg hp]
          exact Shape.of_abort (step_refl s)
    | some x =>
        exact Shape.of_invalid (step_refl s)
  · rw [if_neg hc]
    exact Shape.of_invalid (step_refl s)

/-- A close at or past the logical length is `unexpectedEnd` at the opening
position, with the scratch untouched. -/
theorem stringCore_unterminated (base : PhaseInput) (p close k : Nat) (s : PhaseState)
    (h : base.n ≤ close) :
    (stringCoreFull base p close k s).res = .invalid ∧
    (stringCoreFull base p close k s).state.error =
      some ⟨.invalid, .unexpectedEnd, p⟩ ∧
    (stringCoreFull base p close k s).state.scratch = s.scratch := by
  have hc : ¬ close < base.n := Nat.not_lt.mpr h
  simp [stringCoreFull, hc, invOut]

theorem stringCore_ok (base : PhaseInput) (p close k : Nat) (s : PhaseState)
    (h : (stringCoreFull base p close k s).res = .ok) :
    close < base.n ∧
      AcceptPushBody s (stringCoreFull base p close k s).state TAG_STRING p (close + 1) := by
  by_cases hc : close < base.n
  · cases hb : bodyVerdict s.doc p close with
    | none =>
        cases hp : (pushWord s (packedWord TAG_STRING p (close + 1))).2 with
        | true =>
            refine ⟨hc, ?_⟩
            rw [stringCore_of_okBody hc hb hp]
            exact pushWord_acceptPushBody' hp
        | false =>
            have he := stringCore_of_abortBody (k := k) hc hb hp
            rw [he] at h
            exact absurd h (by simp [abortOut])
    | some x =>
        have he := stringCore_of_invalidBody (k := k) hc hb
        rw [he] at h
        exact absurd h (by simp [invOut])
  · have hu := stringCore_unterminated base p close k s (Nat.le_of_not_gt hc)
    rw [hu.1] at h
    exact absurd h (by simp)

/-! ## Witnesses -/

private def strState (doc : List Nat) (capacity : Nat) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0, capacity := capacity,
    anyHi := false, error := none, refusal := none }

private def strBase5 : PhaseInput :=
  { n := 5, ep := [0, 4] ++ List.replicate 11 5, xp := [0], nxp := 1, depthLimit := 520 }

private def strBase4 : PhaseInput :=
  { n := 4, ep := [0, 4] ++ List.replicate 10 4, xp := [0], nxp := 1, depthLimit := 520 }

private def strBase14 : PhaseInput :=
  { n := 14, ep := [0, 13] ++ List.replicate 20 14, xp := [0], nxp := 1, depthLimit := 520 }

private def strBase8 : PhaseInput :=
  { n := 8, ep := [0, 7] ++ List.replicate 14 8, xp := [0], nxp := 1, depthLimit := 520 }

/-- `"abc"` accepts with the span covering both quotes. -/
theorem walkBody_witness_valid :
    (stringCoreFull strBase5 0 4 0 (strState [0x22, 0x61, 0x62, 0x63, 0x22] 4)).res = .ok ∧
    (stringCoreFull strBase5 0 4 0 (strState [0x22, 0x61, 0x62, 0x63, 0x22] 4)).state.tape =
      [packedWord TAG_STRING 0 5] ∧
    (stringCoreFull strBase5 0 4 0 (strState [0x22, 0x61, 0x62, 0x63, 0x22] 4)).state.error =
      none := by
  decide

/-- A joined surrogate pair advances the body scan twelve bytes. -/
theorem walkBody_witness_joined_surrogate :
    (stringCoreFull strBase14 0 13 0
      (strState [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
        0x5C, 0x75, 0x44, 0x45, 0x30, 0x30, 0x22] 4)).res = .ok ∧
    (stringCoreFull strBase14 0 13 0
      (strState [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
        0x5C, 0x75, 0x44, 0x45, 0x30, 0x30, 0x22] 4)).state.tape =
      [packedWord TAG_STRING 0 14] := by
  decide

/-- An unknown escape is named at the backslash. -/
theorem walkBody_witness_bad_escape :
    (stringCoreFull strBase5 0 4 0 (strState [0x22, 0x61, 0x5C, 0x71, 0x22] 4)).res =
      .invalid ∧
    (stringCoreFull strBase5 0 4 0 (strState [0x22, 0x61, 0x5C, 0x71, 0x22] 4)).state.error =
      some ⟨.invalid, .badEscape, 2⟩ ∧
    (stringCoreFull strBase5 0 4 0 (strState [0x22, 0x61, 0x5C, 0x71, 0x22] 4)).state.tape =
      [] := by
  decide

/-- A control byte is named at its own position. -/
theorem walkBody_witness_control :
    (stringCoreFull strBase4 0 3 0 (strState [0x22, 0x61, 0x01, 0x22] 4)).res =
      .invalid ∧
    (stringCoreFull strBase4 0 3 0 (strState [0x22, 0x61, 0x01, 0x22] 4)).state.error =
      some ⟨.invalid, .controlCharacter, 2⟩ := by
  decide

/-- A close at the logical length is `unexpectedEnd` at the opening quote. -/
theorem walkBody_witness_unterminated :
    (stringCoreFull strBase4 0 4 0 (strState [0x22, 0x61, 0x62, 0x63] 4)).res =
      .invalid ∧
    (stringCoreFull strBase4 0 4 0 (strState [0x22, 0x61, 0x62, 0x63] 4)).state.error =
      some ⟨.invalid, .unexpectedEnd, 0⟩ ∧
    (stringCoreFull strBase4 0 4 0 (strState [0x22, 0x61, 0x62, 0x63] 4)).state.tape =
      [] := by
  decide

/-- A high surrogate with no low partner is unpaired. -/
theorem walkBody_witness_unpaired :
    (stringCoreFull strBase8 0 7 0
      (strState [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22] 4)).res = .invalid ∧
    (stringCoreFull strBase8 0 7 0
      (strState [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22] 4)).state.error =
      some ⟨.invalid, .unpairedSurrogate, 1⟩ := by
  decide

/-- A `FDD0 .. FDEF` code point is a noncharacter. -/
theorem walkBody_witness_noncharacter :
    (stringCoreFull strBase8 0 7 0
      (strState [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22] 4)).res = .invalid ∧
    (stringCoreFull strBase8 0 7 0
      (strState [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22] 4)).state.error =
      some ⟨.invalid, .noncharacter, 1⟩ := by
  decide

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.stringCore_of_invalidBody
#print axioms Zjson.ParserProof.ModelFull.stringCore_of_okBody
#print axioms Zjson.ParserProof.ModelFull.stringCore_of_abortBody
#print axioms Zjson.ParserProof.ModelFull.stringCore_shape
#print axioms Zjson.ParserProof.ModelFull.stringCore_ok
#print axioms Zjson.ParserProof.ModelFull.stringCore_unterminated
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_valid
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_joined_surrogate
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_bad_escape
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_control
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_unterminated
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_unpaired
#print axioms Zjson.ParserProof.ModelFull.walkBody_witness_noncharacter
