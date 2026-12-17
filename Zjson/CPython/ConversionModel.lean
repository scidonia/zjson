/-
Shared byte-oracle, decimal-conversion and UTF-8 string-conversion models for
the CPython boundary.

A `ByteOracle` answers the byte at a raw C pointer value and a byte offset.
The source constructors (`newBigInt`, `newFloatLexeme`, `newUtf8String`)
receive their bytes through such pointers.  This module fixes the three
conversion semantics over byte lists:

* `parseDecimalLong`: base-10 integer conversion (`PyLong_FromString` with base
  10) over a NUL-terminated C string, including the CPython decimal digit limit
  (4300 digits) and the invalid/error outcome;
* `floatOfDecimalBytes`: strict JSON-decimal-lexeme to binary64 conversion
  (`PyOS_string_to_double`) over a NUL-terminated C string, using the exact
  `Float.Model.ofScientific` rounding model;
* `PyStr.fromUtf8Bytes`: strict RFC 3629 UTF-8 decoding
  (`PyUnicode_FromStringAndSize`) using the shared `PyJson.utf8DecodeList`
  decoder.

The model is over source byte lists; later modules may connect it to pinned
source slices and a ByteOracle.  No claim is made about CPython's
implementation: these are prerequisite C3-style model contracts, not proofs of
the shipped wall rows.  `parseDecimalLong` models signed decimal digit runs
(not whitespace/underscore/non-ASCII syntax), `floatOfDecimalBytes` models the
parser-validated JSON decimal lexeme domain, and `ByteOracle` is an abstract
pointer-byte oracle with no built-in M1 memory provenance; the concrete
witnesses below show the model functions are non-vacuous on small inputs.
-/
import Zjson.CPython.Api
import Zjson.CPython.PyJson

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.CPython

open LeanLLVM.JSON
open ByteString

/-! ## Byte oracle -/

/-- A byte oracle for raw C pointer values: `read p i` is the byte at offset
`i` from pointer value `p`. -/
structure ByteOracle where
  read : Int → Nat → UInt8

/-- The `n` bytes at raw pointer `p`, in source order. -/
def ByteOracle.slice (o : ByteOracle) (p : Int) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => o.read p i)

@[simp] theorem ByteOracle.slice_length (o : ByteOracle) (p : Int) (n : Nat) :
    (o.slice p n).length = n := by
  simp [ByteOracle.slice]

/-- The bytes of a NUL-terminated C string as far as the first zero byte. -/
def cStringBytes (bs : List UInt8) : List UInt8 :=
  bs.takeWhile (fun b => b != 0)

/-! ## Decimal integer conversion -/

/-- One ASCII decimal digit byte. -/
def isDecimalDigit (b : UInt8) : Bool := decide (0x30 ≤ b ∧ b ≤ 0x39)

def allDecimalDigits (bs : List UInt8) : Bool := bs.all isDecimalDigit

/-- Fold a digit run to its value.  Non-digits read as zero; callers require
`allDecimalDigits`. -/
def decimalDigitsValueAux (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: rest => decimalDigitsValueAux (acc * 10 + (b.toNat - 0x30)) rest

def decimalDigitsValue (bs : List UInt8) : Nat :=
  decimalDigitsValueAux 0 bs

/-- The outcome of CPython `PyLong_FromString` at base 10. -/
inductive LongParseResult where
  | ok (value : Int)
  | digitLimit
  | invalid
deriving Repr, DecidableEq

/-- CPython's default maximum number of decimal digits in a string-to-int
conversion (`sys.int_info.default_max_str_digits`). -/
def maxDecimalDigits : Nat := 4300

/-- The base-10 conversion of a NUL-terminated C byte list: optional sign, a
nonempty decimal digit run, and the CPython decimal digit limit. -/
def parseDecimalLong (bs : List UInt8) : LongParseResult :=
  let lit := cStringBytes bs
  match lit with
  | [] => .invalid
  | b :: rest =>
      let (neg, ds) :=
        if b = 0x2D then (true, rest)
        else if b = 0x2B then (false, rest)
        else (false, lit)
      if ds.isEmpty || (allDecimalDigits ds = false) then .invalid
      else if ds.length > maxDecimalDigits then .digitLimit
      else
        let v := decimalDigitsValue ds
        .ok (if neg then -Int.ofNat v else Int.ofNat v)

/-! ## Decimal float conversion -/

/-- Consume a maximal base-10 digit run. -/
def takeDigitsAux (acc count : Nat) : List UInt8 -> Nat × Nat × List UInt8
    | [] => (acc, count, [])
    | b :: rest =>
        if 0x30 ≤ b ∧ b ≤ 0x39 then
          takeDigitsAux (acc * 10 + (b.toNat - 0x30)) (count + 1) rest
        else (acc, count, b :: rest)

def takeDigits (bs : List UInt8) : Nat × Nat × List UInt8 :=
  takeDigitsAux 0 0 bs

/-- A signed decimal exponent, requiring at least one digit and no trailing
bytes, so a malformed exponent is refused rather than read as exponent zero. -/
def parseDecimalExponent (bs : List UInt8) : Option Int :=
  let (neg, rest) := match bs with
    | 0x2D :: r => (true, r)
    | 0x2B :: r => (false, r)
    | _ => (false, bs)
  let (value, count, rest') := takeDigits rest
  if count = 0 ∨ rest' ≠ [] then none
  else some (if neg then -Int.ofNat value else Int.ofNat value)

/-- Strict decimal float lexeme conversion for the screened JSON numeric
lexeme passed by the parser: `[-]d+([.]d+)?([eE][+-]?d+)?`, terminated by
NUL.  Trailing bytes, empty exponents or a dot without fractional digits are
refused instead of being treated as exponent zero. -/
def parseDecimalFloatList (bs : List UInt8) : Option Float :=
  let lit := cStringBytes bs
  let (neg, rest0) := match lit with
    | 0x2D :: r => (true, r)
    | _ => (false, lit)
  let (iv, ic, rest1) := takeDigits rest0
  if ic = 0 then none
  else
    let frac? : Option (Nat × Nat × List UInt8) :=
      match rest1 with
      | 0x2E :: r =>
          let (fv, fc, rest) := takeDigits r
          if fc = 0 then none else some (fv, fc, rest)
      | _ => some (0, 0, rest1)
    match frac? with
    | none => none
    | some (fv, fc, rest2) =>
        let exp? : Option Int :=
          match rest2 with
          | [] => some 0
          | 0x65 :: r => parseDecimalExponent r
          | 0x45 :: r => parseDecimalExponent r
          | _ => none
        match exp? with
        | none => none
        | some e =>
            let m := iv * 10 ^ fc + fv
            let e10 := e - Int.ofNat fc
            let fl : Float := Float.ofModel (Float.Model.ofScientific m e10)
            some (if neg then -fl else fl)

/-- Decimal conversion of a JSON numeric lexeme C string, modelling
`PyOS_string_to_double` on the parser-validated decimal lexeme domain. -/
def floatOfDecimalBytes (bs : List UInt8) : Option Float :=
  parseDecimalFloatList bs

/-! ## UTF-8 string conversion -/

/-- The largest code point of a list, zero for the empty list. -/
def maxCodePoint (cs : List Nat) : Nat :=
  cs.foldl Nat.max 0

/-- CPython's compact-string kind policy. -/
def strKindForMax (m : Nat) : StrKind :=
  if m ≤ 0x7F then .ascii
  else if m ≤ 0xFF then .latin1
  else if m ≤ 0xFFFF then .bmp
  else .ucs4

/-- A string with the compact kind selected by its widest code point. -/
def PyStr.fromCodePoints (cs : List Nat) : PyStr :=
  { kind := strKindForMax (maxCodePoint cs), codePoints := cs }

/-- Strict RFC 3629 decoding of a byte list into the model string. -/
def PyStr.fromUtf8List (bs : List UInt8) : Option PyStr :=
  match PyJson.utf8DecodeList bs with
  | some cs => some (PyStr.fromCodePoints cs)
  | none => none

/-- Strict UTF-8 decoding of a `Bytes` payload. -/
def PyStr.fromUtf8Bytes (b : Bytes) : Option PyStr :=
  match PyJson.utf8Decode b with
  | some cs => some (PyStr.fromCodePoints cs)
  | none => none

/-! ## Concrete non-vacuity witnesses -/

theorem witness_parseDecimalLong_42 :
    parseDecimalLong [0x34, 0x32, 0] = .ok 42 := by
  decide

theorem witness_parseDecimalLong_negative :
    parseDecimalLong [0x2D, 0x31, 0x32, 0x33, 0] = .ok (-123) := by
  decide

theorem witness_parseDecimalLong_invalid :
 parseDecimalLong [0x31, 0x78, 0] = .invalid := by
 decide

set_option maxRecDepth 1000000 in
theorem witness_parseDecimalLong_digitLimit :
 parseDecimalLong (List.replicate (maxDecimalDigits + 1) 0x31 ++ [0]) =
 .digitLimit := by
 decide

theorem witness_floatOfDecimalBytes_zero :
    floatOfDecimalBytes [0x30, 0] =
      some (Float.ofModel (Float.Model.ofScientific 0 0)) := by
  simp [floatOfDecimalBytes, parseDecimalFloatList, cStringBytes, takeDigits,
    takeDigitsAux]

theorem witness_floatOfDecimalBytes_invalid :
    floatOfDecimalBytes [0x31, 0x78, 0] = none := by
  simp [floatOfDecimalBytes, parseDecimalFloatList, cStringBytes, takeDigits,
    takeDigitsAux]

theorem witness_floatOfDecimalBytes_malformed_exponent :
    floatOfDecimalBytes [0x31, 0x65, 0x78, 0] = none := by
  simp [floatOfDecimalBytes, parseDecimalFloatList, cStringBytes, takeDigits,
    takeDigitsAux, parseDecimalExponent]

theorem witness_fromUtf8List_ascii :
    PyStr.fromUtf8List [0x61] = some ⟨.ascii, [0x61]⟩ := by
  have h : PyJson.utf8DecodeList [0x61] = some [0x61] := by decide
  simp [PyStr.fromUtf8List, h, PyStr.fromCodePoints, maxCodePoint,
    strKindForMax]

theorem witness_fromUtf8List_two_byte :
    PyStr.fromUtf8List [0xC2, 0xA3] = some ⟨.latin1, [0xA3]⟩ := by
  have h : PyJson.utf8DecodeList [0xC2, 0xA3] = some [0xA3] := by decide
  simp [PyStr.fromUtf8List, h, PyStr.fromCodePoints, maxCodePoint,
    strKindForMax]

theorem witness_fromUtf8List_invalid :
 PyStr.fromUtf8List [0xFF] = none := by
 have h : PyJson.utf8DecodeList [0xFF] = none := by decide
 simp [PyStr.fromUtf8List, h]

#print axioms witness_parseDecimalLong_42
#print axioms witness_parseDecimalLong_negative
#print axioms witness_parseDecimalLong_invalid
#print axioms witness_parseDecimalLong_digitLimit
#print axioms witness_floatOfDecimalBytes_zero
#print axioms witness_floatOfDecimalBytes_invalid
#print axioms witness_floatOfDecimalBytes_malformed_exponent
#print axioms witness_fromUtf8List_ascii
#print axioms witness_fromUtf8List_two_byte
#print axioms witness_fromUtf8List_invalid

end Zjson.CPython
