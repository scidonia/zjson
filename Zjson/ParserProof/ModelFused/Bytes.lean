/-
# Byte-level scans of the fused parser

The fused token-run table, the strict one-character UTF-8 step, the closing-quote
scan, the body decoder, and the body policy scan.  These are the byte-level
functions the parser and the string leaf share; every one is computable.

`bodyNonchar` is an adapter over `StringBytes.twBodyScan`, the existing model of
the same `llzig_body_scan` extern, so the policy scan has one model rather than
two.
-/
import Zjson.ParserProof.ModelFused.Defs
import Zjson.ParserProof.StringBytes.PolicyScan

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open Zjson.ParserProof.StringBytes

/-- The fused token table: whitespace, the six structural bytes, and the quote.
A scalar run ends at any of these. -/
def isRunEnd (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D ||
    b == 0x7B || b == 0x7D || b == 0x5B || b == 0x5D || b == 0x2C || b == 0x3A ||
    b == 0x22

/-- A decimal digit byte, `%x30-39`. -/
def isDigit (b : UInt8) : Bool := decide (0x30 ≤ b) && decide (b ≤ 0x39)

/-- One strict RFC 3629 sequence at `bs[i..]` that does not cross `stop`, as the
code point and the number of bytes consumed.  Overlongs, surrogates, values past
U+10FFFF, stray continuations and sequences crossing `stop` all give `none`. -/
def utf8Step (bs : Bytes) (i stop : Nat) : Option (Nat × Nat) :=
  if _hi : i < stop then
    match bs[i]? with
    | none => none
    | some c =>
        if c < 0x80 then some (c.toNat, 1)
        else if (0xC2 ≤ c ∧ c ≤ 0xDF) then
          match bs[(i + 1)]? with
          | some b1 =>
              if (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ i + 2 ≤ stop) then
                some (((c.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)), 2)
              else none
          | none => none
        else if c = 0xE0 then
          match bs[(i + 1)]?, bs[(i + 2)]? with
          | some b1, some b2 =>
              if (0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  i + 3 ≤ stop) then
                some (((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)), 3)
              else none
          | _, _ => none
        else if (0xE1 ≤ c ∧ c ≤ 0xEC) then
          match bs[(i + 1)]?, bs[(i + 2)]? with
          | some b1, some b2 =>
              if (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  i + 3 ≤ stop) then
                some (((c.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80)), 3)
              else none
          | _, _ => none
        else if c = 0xED then
          match bs[(i + 1)]?, bs[(i + 2)]? with
          | some b1, some b2 =>
              if (0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  i + 3 ≤ stop) then
                some ((0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)), 3)
              else none
          | _, _ => none
        else if (0xEE ≤ c ∧ c ≤ 0xEF) then
          match bs[(i + 1)]?, bs[(i + 2)]? with
          | some b1, some b2 =>
              if (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  i + 3 ≤ stop) then
                some (((c.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80)), 3)
              else none
          | _, _ => none
        else if c = 0xF0 then
          match bs[(i + 1)]?, bs[(i + 2)]?, bs[(i + 3)]? with
          | some b1, some b2, some b3 =>
              if (0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ stop) then
                some (((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80)), 4)
              else none
          | _, _, _ => none
        else if (0xF1 ≤ c ∧ c ≤ 0xF3) then
          match bs[(i + 1)]?, bs[(i + 2)]?, bs[(i + 3)]? with
          | some b1, some b2, some b3 =>
              if (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ stop) then
                some (((c.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                  (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)), 4)
              else none
          | _, _, _ => none
        else if c = 0xF4 then
          match bs[(i + 1)]?, bs[(i + 2)]?, bs[(i + 3)]? with
          | some b1, some b2, some b3 =>
              if (0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ stop) then
                some ((0x100000 + (b1.toNat - 0x80) * 0x1000 +
                  (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)), 4)
              else none
          | _, _, _ => none
        else none
  else none

/-- Strict UTF-8 over `bs[i..]`, bounded by `fuel`.  Each successful step
consumes at least one byte, so the document's length is enough fuel. -/
def strictUtf8From (bs : Bytes) (i fuel : Nat) : Bool :=
  match fuel with
  | 0 => decide (i ≥ bs.length)
  | fuel + 1 =>
      if i ≥ bs.length then true
      else
        match utf8Step bs i bs.length with
        | some (_, k) => strictUtf8From bs (i + k) fuel
        | none => false

/-- Strict UTF-8 over the whole document, as the decision behind the
whole-document recheck. -/
def strictUtf8 (bs : Bytes) : Bool := strictUtf8From bs 0 bs.length

/-- The closing quote scan over a suffix: the first `"` not escaped by a
preceding backslash.  A backslash escapes exactly the next byte. -/
def findCloseFrom : List UInt8 → Nat → Option Nat
  | [], _ => none
  | b :: rest, k =>
      if b = 0x22 then some k
      else if b = 0x5C then
        match rest with
        | [] => none
        | _ :: rest1 => findCloseFrom rest1 (k + 2)
      else findCloseFrom rest (k + 1)

/-- The closing quote of the body starting at `q + 1`; `none` if the document
ends first. -/
def findClose (bs : Bytes) (q : Nat) : Option Nat :=
  findCloseFrom (bs.drop (q + 1)).toList (q + 1)


/-- The code-point reading of a byte string, one strict character at a time.
This is the deterministic reading the string contract talks about. -/
inductive Utf8Reads : Bytes → List Nat → Prop where
  | nil : Utf8Reads ByteString.empty []
  | cons {b rest : Bytes} {c : Nat} {cs : List Nat} :
      Utf8Char b c rest → Utf8Reads rest cs → Utf8Reads b (c :: cs)

/-- `decodeBodyFrom` reads `bs[i..to)` as strict UTF-8, bounded by `fuel`. -/
def decodeBodyFrom (bs : Bytes) (to fuel i : Nat) : Option (List Nat) :=
  match fuel with
  | 0 => if i ≥ to then some [] else none
  | fuel + 1 =>
      if i ≥ to then some []
      else
        match utf8Step bs i to with
        | some (c, k) => (decodeBodyFrom bs to fuel (i + k)).map (fun cs => c :: cs)
        | none => none

/-- The body `bs[lo..to)` as strict UTF-8 code points; `none` if invalid. -/
def decodeBody (bs : Bytes) (lo to : Nat) : Option (List Nat) :=
  decodeBodyFrom bs to (to - lo) lo

/-- The first raw noncharacter's absolute byte offset in `bs[lo..to)`, by the
`llzig_body_scan` walk.  The walk advances by the lead byte's length and does
not validate; its model is `StringBytes.twBodyScan`. -/
def bodyNonchar (bs : Bytes) (lo to : Nat) : Option Nat :=
  let scan : TwScan :=
    twBodyScan (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat)
  if scan.nonchar then some (lo + scan.nc) else none

end Zjson.ParserProof.ModelFused
