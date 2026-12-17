import LeanLLVM.JSON.Bytes
import LeanLLVM.JSON.ByteString
import LeanLLVM.JSON.Spec
import Zjson.JsonCodec.Value

set_option autoImplicit false

namespace Zjson.JsonCodec

open LeanLLVM.JSON
open ByteString

/-! ### Canonical string escaping

A string is written as a quote, its code points, and a quote.  An ASCII printable
code point (`0x20 .. 0x7E`) is raw except `"` and `\`; the five short escapes are
`\b \f \n \r \t`; every other code point is `\uXXXX` with lowercase hex, and a
code point above `0xFFFF` is a surrogate pair of two such escapes.
`escapeChar` is total: a code point above `0x10FFFF` still yields bytes, but
`Encodable` excludes it. -/

/-- One lowercase hexadecimal digit. -/
def hexDigit (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (0x30 + n) else UInt8.ofNat (0x61 + (n - 10))

/-- `\uXXXX`: a backslash, `u`, and four lowercase hex digits, most significant
first. -/
def uEscape (c : Nat) : Bytes :=
  literal [0x5C, 0x75,
    hexDigit (c / 0x1000 % 0x10), hexDigit (c / 0x100 % 0x10),
    hexDigit (c / 0x10 % 0x10), hexDigit (c % 0x10)]

/-- One code point's canonical bytes. -/
def escapeChar (c : Nat) : Bytes :=
  if c = 0x22 then literal [0x5C, 0x22]
  else if c = 0x5C then literal [0x5C, 0x5C]
  else if c = 0x08 then literal [0x5C, 0x62]
  else if c = 0x0C then literal [0x5C, 0x66]
  else if c = 0x0A then literal [0x5C, 0x6E]
  else if c = 0x0D then literal [0x5C, 0x72]
  else if c = 0x09 then literal [0x5C, 0x74]
  else if 0x20 ≤ c ∧ c ≤ 0x7E then literal [UInt8.ofNat c]
  else if c ≤ 0xFFFF then uEscape c
  else
    uEscape (0xD800 + (c - 0x10000) / 0x400) ++
      uEscape (0xDC00 + (c - 0x10000) % 0x400)

/-- A code-point list's canonical bytes, with no surrounding quotes. -/
def encodeChars : List Nat → Bytes
  | [] => empty
  | c :: cs => escapeChar c ++ encodeChars cs

/-! ### The serializer -/

mutual

/-- The canonical document for a value.  Total: every constructor and every list
has a branch. -/
def encode : Value → Bytes
  | .null => literal [0x6E, 0x75, 0x6C, 0x6C]
  | .bool true => literal [0x74, 0x72, 0x75, 0x65]
  | .bool false => literal [0x66, 0x61, 0x6C, 0x73, 0x65]
  | .string cs => 0x22 +: (encodeChars cs ++ (0x22 +: empty))
  | .number lex => lex
  | .array es => 0x5B +: (encodeElems es ++ (0x5D +: empty))
  | .object ms => 0x7B +: (encodeMembers ms ++ (0x7D +: empty))

/-- The first element, then the comma-separated tail. -/
def encodeElems : List Value → Bytes
  | [] => empty
  | v :: vs => encode v ++ encodeElemsTail vs

/-- Every element after the first, each preceded by a comma. -/
def encodeElemsTail : List Value → Bytes
  | [] => empty
  | v :: vs => 0x2C +: (encode v ++ encodeElemsTail vs)

/-- The first member, then the comma-separated tail.  The member is inlined
rather than a helper over `(k, v)`, so every recursive call is structural. -/
def encodeMembers : List (List Nat × Value) → Bytes
  | [] => empty
  | (k, v) :: ms =>
      0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ encodeMembersTail ms))))

/-- Every member after the first, each preceded by a comma. -/
def encodeMembersTail : List (List Nat × Value) → Bytes
  | [] => empty
  | (k, v) :: ms =>
      0x2C +: (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ encodeMembersTail ms)))))

end

/-! ### Closed witnesses

The mutual block's auxiliary is not unfolded by the kernel, so each proof rewrites
with the declaration's equation lemmas; a byte-append equality is taken to the
list view first. -/

/-- A number's lexeme is copied as it stands. -/
theorem witness_encode_number :
    encode (.number (literal [0x2D, 0x31])) = literal [0x2D, 0x31] := by
  simp [encode]

/-- A quote is escaped, not raw. -/
theorem witness_encode_string :
    encode (.string [0x22]) = literal [0x22, 0x5C, 0x22, 0x22] := by
  refine ByteString.eq_of_toList_eq ?_
  simp [encode, encodeChars, escapeChar] <;> decide

/-- Structural bytes and element separators. -/
theorem witness_encode_array :
    encode (.array [.number (literal [0x31]), .bool true]) =
      literal [0x5B, 0x31, 0x2C, 0x74, 0x72, 0x75, 0x65, 0x5D] := by
  refine ByteString.eq_of_toList_eq ?_
  simp [encode, encodeElems, encodeElemsTail] <;> decide

/-- U+1F600 is a surrogate pair, lowercase hex, no raw bytes. -/
theorem witness_encode_astral :
    encode (.string [0x1F600]) =
      literal [0x22, 0x5C, 0x75, 0x64, 0x38, 0x33, 0x64,
              0x5C, 0x75, 0x64, 0x65, 0x30, 0x30, 0x22] := by
  refine ByteString.eq_of_toList_eq ?_
  simp [encode, encodeChars, escapeChar, uEscape, hexDigit] <;> decide
