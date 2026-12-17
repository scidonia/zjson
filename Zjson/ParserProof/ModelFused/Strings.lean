/-
# The string leaf

The closing-quote scan (`Bytes.findClose`), the escape decoder and the one string
constructor.  The decoder mirrors `parseString`: a short escape consumes its
escaped byte, `\u` consumes four hex digits with the source's digit-by-digit
end-of-document order, a high surrogate requires its low escape, and raw
noncharacters are checked after an escape error has had its chance.

`decodeEscapedFrom` is fuel-recursive rather than list-structural because a
`\u` lookahead reads past the body's closing quote; the fuel is `close - i`, and
every iteration consumes at least one byte.
-/
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- The value of one hex digit byte. -/
def hexDigit (b : UInt8) : Option Nat :=
  if (0x30 ≤ b ∧ b ≤ 0x39) then some (b.toNat - 0x30)
  else if (0x41 ≤ b ∧ b ≤ 0x46) then some (b.toNat - 0x37)
  else if (0x61 ≤ b ∧ b ≤ 0x66) then some (b.toNat - 0x57)
  else none

/-- Four hex digits at `idx..idx+4`, reading the document at an index.  The
result is the code point and the index after the four digits. -/
def hex4At (bs : Bytes) (q qpos : Nat) : Nat → Nat → Nat → Step (Nat × Nat)
  | 0, cp, _ => .done (cp, qpos + 6)
  | k + 1, cp, idx =>
      match bs[idx]? with
      | some b =>
          match hexDigit b with
          | some v => hex4At bs q qpos k (cp * 16 + v) (idx + 1)
          | none => .bad ⟨.badEscape, qpos⟩
      | none => .bad ⟨.unexpectedEnd, q⟩

/-- The low-surrogate digits at `idx..idx+4`.  Their failures are the
unpaired-surrogate verdict, not a bad escape. -/
def hex4LowAt (bs : Bytes) (q qpos : Nat) : Nat → Nat → Nat → Step (Nat × Nat)
  | 0, lo, _ => .done (lo, qpos + 12)
  | k + 1, lo, idx =>
      match bs[idx]? with
      | some b =>
          match hexDigit b with
          | some v => hex4LowAt bs q qpos k (lo * 16 + v) (idx + 1)
          | none => .bad ⟨.unpairedSurrogate, qpos⟩
      | none => .bad ⟨.unexpectedEnd, q⟩

/-- One escape at `qpos` (the backslash), with `e` the byte after it.  The result
is the decoded code point and the index after the escape. -/
def escapeAt (bs : Bytes) (q qpos : Nat) (e : UInt8) : Step (Nat × Nat) :=
  match EscVal e with
  | some c => .done (c, qpos + 2)
  | none =>
      if e = 0x75 then
        match hex4At bs q qpos 4 0 (qpos + 2) with
        | .done (cp, next) =>
            if (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) then
              if 0xDC00 ≤ cp then .bad ⟨.unpairedSurrogate, qpos⟩
              else
                match bs[next]? with
                | none => .bad ⟨.unexpectedEnd, q⟩
                | some b1 =>
                    if b1 ≠ 0x5C then .bad ⟨.unpairedSurrogate, qpos⟩
                    else
                      match bs[(next + 1)]? with
                      | none => .bad ⟨.unexpectedEnd, q⟩
                      | some b2 =>
                          if b2 ≠ 0x75 then .bad ⟨.unpairedSurrogate, qpos⟩
                          else
                            match hex4LowAt bs q qpos 4 0 (next + 2) with
                            | .done (lo, next2) =>
                                if (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) then
                                  let cp' := 0x10000 + (cp - 0xD800) * 0x400 +
                                    (lo - 0xDC00)
                                  if IsNoncharacter cp' then
                                    .bad ⟨.noncharacter, qpos⟩
                                  else .done (cp', next2)
                                else .bad ⟨.unpairedSurrogate, qpos⟩
                            | .bad r => .bad r
                            | .depth o => .depth o
                            | .exhausted => .exhausted
            else if IsNoncharacter cp then .bad ⟨.noncharacter, qpos⟩
            else .done (cp, next)
        | .bad r => .bad r
        | .depth o => .depth o
        | .exhausted => .exhausted
      else .bad ⟨.badEscape, qpos⟩

/-- The escape decoder over `bs[bodyStart..close)`.  The fuel is the body's byte
count; every step consumes at least one byte. -/
def decodeEscapedFrom (bs : Bytes) (q close i fuel : Nat) : Step (List Nat) :=
  match fuel with
  | 0 => if i ≥ close then .done [] else .bad ⟨.unexpectedEnd, q⟩
  | fuel + 1 =>
      if i ≥ close then .done []
      else
        match bs[i]? with
        | none => .bad ⟨.unexpectedEnd, q⟩
        | some c =>
            if c < 0x20 then .bad ⟨.controlCharacter, i⟩
            else if c = 0x5C then
              match bs[(i + 1)]? with
              | none => .bad ⟨.unexpectedEnd, q⟩
              | some e =>
                  match escapeAt bs q i e with
                  | .done (cp, next) =>
                      Step.map (fun cs => cp :: cs)
                        (decodeEscapedFrom bs q close next fuel)
                  | .bad r => .bad r
                  | .depth o => .depth o
                  | .exhausted => .exhausted
            else if c < 0x80 then
              Step.map (fun cs => c.toNat :: cs)
                (decodeEscapedFrom bs q close (i + 1) fuel)
            else
              match utf8Step bs i close with
              | some (cp, k) => Step.map (fun cs => cp :: cs)
                  (decodeEscapedFrom bs q close (i + k) fuel)
              | none => .bad ⟨.badUtf8, bs.length⟩

/-- The escape decoder of a body whose closing quote is `close`, with the raw
noncharacter policy checked once the escapes validate. -/
def decodeEscaped (bs : Bytes) (q bodyStart close : Nat) : Step (List Nat) :=
  match decodeEscapedFrom bs q close bodyStart (close - bodyStart) with
  | .done cs =>
      match bodyNonchar bs bodyStart close with
      | some k => .bad ⟨.noncharacter, k⟩
      | none => .done cs
  | .bad r => .bad r
  | .depth o => .depth o
  | .exhausted => .exhausted

/-- Whether the body has a byte that the escape decoder must handle: a backslash
or a control byte.  The first unescaped quote is the body's close and is not in
the body. -/
def hasSpecialFrom : List UInt8 → Bool
  | [] => false
  | b :: t => b == 0x5C || decide (b < 0x20) || hasSpecialFrom t

def hasSpecial (bs : Bytes) (lo hi : Nat) : Bool :=
  hasSpecialFrom ((bs.drop lo).take (hi - lo)).toList

/-- The result of `findCloseFrom` is at or after its starting index. -/
theorem findCloseFrom_ge : ∀ (l : List UInt8) (k r : Nat),
    findCloseFrom l k = some r → k ≤ r
  | [], k, r, h => by simp [findCloseFrom] at h
  | b :: [], k, r, h => by
      unfold findCloseFrom at h
      by_cases hq : b = 0x22
      · simp [hq] at h
        omega
      · by_cases hbs : b = 0x5C
        · simp [findCloseFrom, hq, hbs] at h
        · simp [findCloseFrom, hq, hbs] at h
  | b :: x :: rest1, k, r, h => by
      unfold findCloseFrom at h
      by_cases hq : b = 0x22
      · simp [hq] at h
        omega
      · by_cases hbs : b = 0x5C
        · simp [hq, hbs] at h
          have h' : findCloseFrom rest1 (k + 2) = some r := by simpa using h
          exact Nat.le_trans (by omega) (findCloseFrom_ge rest1 (k + 2) r h')
        · simp [hq, hbs] at h
          have h' : findCloseFrom (x :: rest1) (k + 1) = some r := by simpa using h
          exact Nat.le_trans (by omega)
            (findCloseFrom_ge (x :: rest1) (k + 1) r h')
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    omega

/-- One string at `q` (the opening quote). -/
def stringAt (bs : Bytes) (q : Nat) : Step (Parsed q) :=
  match hclose : findClose bs q with
  | none => .bad ⟨.unexpectedEnd, q⟩
  | some close =>
      let bodyStart := q + 1
      if hasSpecial bs bodyStart close then
        match decodeEscaped bs q bodyStart close with
        | .done cs => .done ⟨.string cs, close + 1, by
            have hge : q + 1 ≤ close :=
              findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close (by
                simpa [findClose] using hclose)
            omega⟩
        | .bad r => .bad r
        | .depth o => .depth o
        | .exhausted => .exhausted
      else
        match decodeBody bs bodyStart close with
        | none => .bad ⟨.badUtf8, bs.length⟩
        | some cs =>
            match bodyNonchar bs bodyStart close with
            | some k => .bad ⟨.noncharacter, k⟩
            | none => .done ⟨.string cs, close + 1, by
                have hge : q + 1 ≤ close :=
                  findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close (by
                    simpa [findClose] using hclose)
                omega⟩

end Zjson.ParserProof.ModelFused
