/-
# The pure encoder model for the shipped `dumps`

This module is a total, computable model of the bytes the shipped
`zigolean_json_ext.pyDumps` produces over `zigolean_dumps.zig`.  It fixes the
option bits, the refusal set, the object-graph input (sharing and cycles
included), the tree embedding, the UTF-8 and byte-escape functions, the integer
and float-key text, the walk with its depth/cycle/order rules, the shipped
policy serializer (the D11 escape reconciliation), and the exception map, and it
proves the closed byte witnesses W1–W20.

Two parts of the shipped behaviour are deliberately not computed here.

* The `f64` decimal spelling.  Z0 gives `f64` a 64-bit payload with no
  arithmetic, comparison or decimal rendering
  (`docs/planning/z0-zig-subset-semantics.md:174,195`), so a kernel algorithm
  for the shortest spelling would be invented rather than modelled.  The walk
  therefore takes a `FloatRenderers` record (four supplied functions), and the
  three policies (`ValueTextPolicy`, `KeyTextPolicy`, `ShortFormPolicy`) state what it must
  satisfy.
  The model's bytes are exact given the renderers; the closed witnesses use
  constant renderers (`testRenderers`), and the policy Props remain a separate
  obligation.
* The Zig writer's refinement.  Nothing here claims that any function of
  `zigolean_dumps.zig` refines this model; that is D3's obligation.

The escape policy is the shipped one: the writer escapes *bytes*, so `0x7F` and
every byte `≥ 0x80` are copied raw.  E2's `escapeChar` escapes everything above
`0x7E`, so the byte target of an end-to-end `loads ∘ dumps` statement is
`encodeShipped`/`canonicalShipped` below, not E2's `encode`/`canonical`.  The
agreement set is exactly the code points `≤ 0x7E` (witnessed at `0x7F`, `0xE9`
and `U+1F600`, and stated in `DumpsLaws`).
-/
import Zjson.Python.Value
import Zjson.JsonCodec.Encode
import Zjson.JsonCodec.Decode

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Zjson.Python.Dumps

open LeanLLVM.JSON
open ByteString
open Zjson.Python

/-! ### Options

The five flags the writer acts on, read from orjson's `OPT_*` bits
(`python/src/zigolean_dumps.zig:41-62`).  Unknown bits are accepted and ignored,
as `Options.fromBits` does. -/

structure Options where
  indent2 : Bool := false
  nonStrKeys : Bool := false
  sortKeys : Bool := false
  strictInteger : Bool := false
  appendNewline : Bool := false

/-- The shipped bit reader: bit 0 is indent, bit 2 non-str keys, bit 5 sort
keys, bit 6 strict integer, bit 10 append newline. -/
def Options.ofBits (bits : Nat) : Options :=
  { indent2 := bits.testBit 0
    nonStrKeys := bits.testBit 2
    sortKeys := bits.testBit 5
    strictInteger := bits.testBit 6
    appendNewline := bits.testBit 10 }

/-- No flags. -/
def Options.compact : Options := {}

/-! ### Refusals

One constructor per shipped `EncodeError`, plus two the model needs and the
shipped error set does not carry.  `unicodeEncodeError` models the adapter's
`PyFailure` when a string holds a lone surrogate (CPython raises
`UnicodeEncodeError` and keeps the exception); `danglingRef` is the model's
internal case for a heap that is not `WellFormed`.  `noMemory`,
`defaultRecursionLimit`, `timeTzinfoSet` and `unbalancedContainer` are
unreachable here and are kept so that the error universe is the shipped one. -/

inductive DumpsError where
  | noMemory
  | unsupportedType (typeName : String)
  | nonStringKey (typeName : String)
  | nonStringKeyType
  | intKeyRange
  | strictInteger
  | circularReference
  | depthExceeded
  | nonFiniteFloat
  | unbalancedContainer
  | defaultRecursionLimit
  | timeTzinfoSet
  | unicodeEncodeError (codePoint : Nat)
  | danglingRef (ref : Nat)
deriving DecidableEq, Repr

/-! ### Object graph and heap

A Python object graph, not a tree, so that sharing and cycles are explicit: the
shipped writer's guard is over object addresses.  A `list` node covers `list`
and `tuple` (the walk writes both as arrays).  A `dict` node carries
`(keyRef, valueRef)` pairs in insertion order, so a non-`str` key is an ordinary
node. -/

inductive Obj where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | float (f : Float)
  | str (s : PyStr)
  | list (refs : List Nat)
  | dict (members : List (Nat × Nat))
  | other (typeName : String)
deriving Repr

/-- A heap of objects addressed by index. -/
structure Heap where
  nodes : List Obj
deriving Repr

/-- The object at an index, if any. -/
def Heap.get? (h : Heap) (i : Nat) : Option Obj := h.nodes[i]?

/-- Append one object. -/
def Heap.push (h : Heap) (o : Obj) : Heap := ⟨h.nodes ++ [o]⟩

/-- The CPython type name a refusal names. -/
def Obj.typeName : Obj → String
  | .null => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .float _ => "float"
  | .str _ => "str"
  | .list _ => "list"
  | .dict _ => "dict"
  | .other t => t

/-- The references an object holds.  A dict's key references are excluded: in
the modelled subset a key is never a container, so it cannot carry a cycle, and
a missing key node is still reported as `danglingRef` by the walk. -/
def Obj.refs : Obj → List Nat
  | .list refs => refs
  | .dict members => members.map (·.2)
  | _ => []

/-- Every reference of every node is in range. -/
def Heap.WellFormed (h : Heap) : Prop :=
  ∀ o ∈ h.nodes, ∀ r ∈ o.refs, r < h.nodes.length

/-- The entries are no larger than the dict structure.  This is the decreasing
measure for the embedding's dict case. -/
theorem sizeOf_entries_le (d : PyDict) : sizeOf d.entries ≤ sizeOf d := by
  cases d with
  | mk entries => simp +arith

/-! ### Reachability, cyclicity and list chains

The shipped test is a scan of the *ancestor chain*, not a visited set, so the
model needs reachability to say what a cycle is.  Sharing is not a cycle. -/

/-- `Heap.Reaches h r t`: `t` is reachable from `r` by descending into list
elements and dict values. -/
inductive Heap.Reaches (h : Heap) : Nat → Nat → Prop
  | refl (r : Nat) : Heap.Reaches h r r
  | list {r c t : Nat} {refs : List Nat} :
      h.get? r = some (.list refs) → c ∈ refs → Heap.Reaches h c t → Heap.Reaches h r t
  | dict {r c t : Nat} {ms : List (Nat × Nat)} :
      h.get? r = some (.dict ms) → c ∈ ms.map (·.2) → Heap.Reaches h c t → Heap.Reaches h r t

/-- The root reaches a container that reaches the root again. -/
def Heap.Cyclic (h : Heap) (root : Nat) : Prop :=
  (∃ r refs, Heap.Reaches h root r ∧ h.get? r = some (.list refs) ∧
    ∃ c ∈ refs, Heap.Reaches h c r) ∨
  (∃ r ms, Heap.Reaches h root r ∧ h.get? r = some (.dict ms) ∧
    ∃ c, c ∈ ms.map (·.2) ∧ Heap.Reaches h c r)

/-- `n` nested single-element lists from `root` ending at `leaf`: the shape the
depth budget counts. -/
inductive Heap.ListChain (h : Heap) : Nat → Nat → Nat → Prop
  | zero {leaf : Nat} : Heap.ListChain h 0 leaf leaf
  | succ {n root child leaf : Nat} :
      h.get? root = some (.list [child]) →
      Heap.ListChain h n child leaf →
      Heap.ListChain h (n + 1) root leaf

/-! ### UTF-8

The adapter hands the writer a UTF-8 span (`PyUnicode_AsUTF8AndSize`), so the
bytes the writer escapes are UTF-8: a non-ASCII scalar becomes its RFC 3629
sequence and the escape table then copies those bytes raw. -/

/-- RFC 3629 encoding of one code point.  The domain that reaches it from a
Python string is the scalars; `c ≥ 0x110000` takes the replacement bytes and is
unreachable after the scalar check. -/
def utf8Char (c : Nat) : Bytes :=
  if c < 0x80 then literal [UInt8.ofNat c]
  else if c < 0x800 then
    literal [UInt8.ofNat (0xC0 + c / 0x40), UInt8.ofNat (0x80 + c % 0x40)]
  else if c < 0x10000 then
    literal [UInt8.ofNat (0xE0 + c / 0x1000),
             UInt8.ofNat (0x80 + (c / 0x40) % 0x40),
             UInt8.ofNat (0x80 + c % 0x40)]
  else if c < 0x110000 then
    literal [UInt8.ofNat (0xF0 + c / 0x40000),
             UInt8.ofNat (0x80 + (c / 0x1000) % 0x40),
             UInt8.ofNat (0x80 + (c / 0x40) % 0x40),
             UInt8.ofNat (0x80 + c % 0x40)]
  else literal [0xEF, 0xBF, 0xBD]

/-- The UTF-8 bytes of a code-point list. -/
def utf8Chars : List Nat → Bytes
  | [] => empty
  | c :: cs => utf8Char c ++ utf8Chars cs

/-! ### The shipped escape policy

The writer's table (`python/src/zigolean_dumps.zig:940-954`) applies to *bytes*:
quote and backslash are two-byte escapes, the five short escapes are two-byte,
every other byte below `0x20` is six-byte `\u00xx` with lowercase hex, and every
other byte is copied unchanged — including `0x7F` and all bytes `≥ 0x80`. -/

/-- One byte's shipped escape bytes. -/
def escapeByte (b : UInt8) : Bytes :=
  if b = 0x22 then literal [0x5C, 0x22]
  else if b = 0x5C then literal [0x5C, 0x5C]
  else if b = 0x08 then literal [0x5C, 0x62]
  else if b = 0x09 then literal [0x5C, 0x74]
  else if b = 0x0A then literal [0x5C, 0x6E]
  else if b = 0x0C then literal [0x5C, 0x66]
  else if b = 0x0D then literal [0x5C, 0x72]
  else if b < 0x20 then JsonCodec.uEscape b.toNat
  else literal [b]

/-- The writer's byte-level escaping, over the underlying list view so that a
concrete byte string reduces. -/
def escapeBytes (bs : Bytes) : Bytes :=
  literal (bs.data.toList.flatMap (fun b => (escapeByte b).data.toList))

/-- The escape of one code point: UTF-8, then the byte table.  This is the D11
bridge: E2 escapes everything above `0x7E`, the shipped writer emits UTF-8. -/
def escapeCharShipped (c : Nat) : Bytes := escapeBytes (utf8Char c)

/-- The code-point-wise shipped body of a string. -/
def encodeCharsShipped : List Nat → Bytes
  | [] => empty
  | c :: cs => escapeCharShipped c ++ encodeCharsShipped cs

/-! ### Decimal text and indent fill -/

/-- Decimal digits, most significant first.  `Nat.toDigits 10 0 = ['0']`. -/
def decimalDigitList (n : Nat) : List UInt8 :=
  (Nat.toDigits 10 n).map (fun c => UInt8.ofNat c.toNat)

/-- The number of decimal digits. -/
def digitCount (n : Nat) : Nat := (decimalDigitList n).length

/-- A nonnegative integer's decimal text. -/
def decimalDigits (n : Nat) : Bytes := literal (decimalDigitList n)

/-- An integer's decimal text: a leading minus only when negative. -/
def intText (n : Int) : Bytes :=
  if n < 0 then 0x2D +: decimalDigits n.natAbs else decimalDigits n.natAbs

/-- `n` spaces. -/
def spaces (n : Nat) : Bytes := literal (List.replicate n 0x20)

/-- `n` zero bytes, for a positional float key. -/
def zeroFill (n : Nat) : Bytes := literal (List.replicate n 0x30)

/-- A newline then `n` spaces, the writer's indent step. -/
def newlineIndent (n : Nat) : Bytes := 0x0A +: spaces n

/-! ### Integer ranges -/

/-- `OPT_STRICT_INTEGER`'s bound on the magnitude of a value. -/
def intValueInRange (n : Int) : Bool := decide (n.natAbs ≤ 9007199254740991)

/-- `OPT_NON_STR_KEYS`'s asymmetric integer-key range `[-2^63, 2^64-1]`.  The
strict bound never applies to keys. -/
def intKeyInRange (n : Int) : Bool :=
  if 0 ≤ n then decide (n.natAbs ≤ 18446744073709551615)
  else decide (n.natAbs ≤ 9223372036854775808)

/-! ### Float key text

`keyFloatText` is almost entirely a pure reformatting of the renderer's
scientific spelling: parse the digits and exponent, renormalise to the exponent
of the leading digit, then write positionally while `-5 ≤ exp < 16` and
scientifically otherwise.  The digits themselves come from the renderer. -/

/-- Split at the first byte satisfying `p`; the delimiter is dropped. -/
def breakOn (p : UInt8 → Bool) : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: bs => if p b then ([], bs) else
      let r := breakOn p bs
      (b :: r.1, r.2)

/-- The value and digit count of a digit run.  An empty run reads as `(0, 0)`;
a non-digit yields `none`. -/
def parseDigits (l : List UInt8) : Option (Nat × Nat) :=
  l.foldl (fun acc (b : UInt8) =>
    if 0x30 ≤ b ∧ b ≤ 0x39 then
      match acc with
      | some (v, n) => some (v * 10 + (b.toNat - 0x30), n + 1)
      | none => none
    else none) (some (0, 0))

/-- Parse `[-]d+[.d+][eE[+-]d+]` into `(negative, mantissa, exponent)` where
the exponent belongs to the mantissa (so `"1.5e-6"` is `(false, 15, -7)`). -/
def parseDecimal? (t : Bytes) : Option (Bool × Nat × Int) :=
  let l := t.data.toList
  let (neg, l) := match l with
    | 0x2D :: rest => (true, rest)
    | _ => (false, l)
  let (mant, expPart) := breakOn (fun b => b = 0x65 || b = 0x45) l
  let (ip, fp) := breakOn (fun b => b = 0x2E) mant
  let fpart := match fp with
    | [] => some (0, 0)
    | _ => parseDigits fp
  match parseDigits ip, fpart with
  | some (iv, ic), some (fv, fc) =>
      if ic = 0 then none
      else
        let m := iv * 10 ^ fc + fv
        let e0 : Int := -(Int.ofNat fc)
        let e := match expPart with
          | [] => e0
          | 0x2D :: ds =>
              match parseDigits ds with
              | some (ev, _) => e0 - Int.ofNat ev
              | none => e0
          | 0x2B :: ds =>
              match parseDigits ds with
              | some (ev, _) => e0 + Int.ofNat ev
              | none => e0
          | ds =>
              match parseDigits ds with
              | some (ev, _) => e0 + Int.ofNat ev
              | none => e0
        some (neg, m, e)
  | _, _ => none

/-- Re-normalise the mantissa exponent to the exponent of the leading digit. -/
def keyParts? (sci : Bytes) : Option (Bool × Nat × Int) :=
  match parseDecimal? sci with
  | none => none
  | some (negative, m, e) => some (negative, m, e + Int.ofNat (digitCount m) - 1)

/-- Write a decimal `±m × 10^exp` in the key policy's spelling: positional while
`-5 ≤ exp < 16` (with a trailing `.0` for an integer-valued positional form),
scientific otherwise with an explicit nonnegative exponent sign and no zero
padding. -/
def keyTextFromParts (negative : Bool) (m : Nat) (exp : Int) : Bytes :=
  let ds := decimalDigitList m
  let nd := ds.length
  let sign : Bytes := if negative then literal [0x2D] else empty
  sign ++
    (if -5 ≤ exp ∧ exp < 16 then
      if exp < 0 then
        literal [0x30, 0x2E] ++ zeroFill (Int.toNat (-exp - 1)) ++ literal ds
      else
        let e := exp.toNat
        if nd ≤ e + 1 then
          literal ds ++ zeroFill (e + 1 - nd) ++ literal [0x2E, 0x30]
        else
          literal (ds.take (e + 1)) ++ literal [0x2E] ++ literal (ds.drop (e + 1))
    else
      literal (ds.take 1) ++
        (if 1 < nd then literal [0x2E] ++ literal (ds.drop 1) else empty) ++
        literal [0x65] ++
        (if exp < 0 then literal [0x2D] ++ decimalDigits exp.natAbs
         else literal [0x2B] ++ decimalDigits exp.toNat))

/-- The key spelling of a renderer's scientific text.  The identity on bytes
`parseDecimal?` rejects, which the renderer's own output never produces. -/
def keyTextFromScientific (sci : Bytes) : Bytes :=
  match keyParts? sci with
  | some (negative, m, exp) => keyTextFromParts negative m exp
  | none => sci

/-! ### Float renderers and their policy

The exact decimal decisions are the platform renderer's.  The model takes the
renderer as a parameter and states the policies it must satisfy. -/

/-- The supplied `f64` renderers: the general scientific spelling, the
short-form search's result, and the two text functions.  Finite input only,
except where the walk refuses or writes `null` before consulting them. -/
structure FloatRenderers where
  scientific : Float → Bytes
  shortForm : Float → Option Bytes
  valueText : Float → Bytes
  keyText : Float → Bytes

/-- The decimal `text` denotes the binary64 value `f` (one rounding of the exact
decimal). -/
def DecimalModel (text : Bytes) (f : Float) : Prop :=
  match parseDecimal? text with
  | some (neg, m, e) =>
      (if neg then -(Float.ofModel (Float.Model.ofScientific m e))
       else Float.ofModel (Float.Model.ofScientific m e)).toModel = f.toModel
  | none => False

/-- No decimal spelling of `f` is shorter than `text`. -/
def FloatShortest (text : Bytes) (f : Float) : Prop :=
  ∀ t : Bytes, DecimalModel t f → text.length ≤ t.length

/-- The short form the writer emits: `m e0`, or `m e-k`. -/
def shortFormBytes (negative : Bool) (m k : Nat) : Bytes :=
  (if negative then literal [0x2D] else empty) ++
    decimalDigits m ++ literal [0x65] ++
    (if k = 0 then literal [0x30] else literal [0x2D] ++ decimalDigits k)

/-- `m / 10^k` rounds to `|f|` (as exact operands, one binary64 rounding). -/
def ShortRoundTrips (f : Float) (k m : Nat) : Prop :=
  1 ≤ m ∧ m ≤ 9007199254740992 ∧
    DecimalModel (shortFormBytes false m k) (Float.abs f)

/-- The sixteen `pow10_f64` entries of the pinned source table
(`python/src/zigolean_dumps.zig:461-464`), totalized to `0` outside the table. -/
def shortPow10F64 : Nat → Float
  | 0 => 1e0
  | 1 => 1e1
  | 2 => 1e2
  | 3 => 1e3
  | 4 => 1e4
  | 5 => 1e5
  | 6 => 1e6
  | 7 => 1e7
  | 8 => 1e8
  | 9 => 1e9
  | 10 => 1e10
  | 11 => 1e11
  | 12 => 1e12
  | 13 => 1e13
  | 14 => 1e14
  | 15 => 1e15
  | _ => 0

/-- The source `roundToInteger` on `Float`; the `@round` branch is written as
the identity because every finite binary64 value at or above `2^52` is
integral.  Equality with `Float.round` is the existing opaque-round gap. -/
def shortRoundToInteger (value : Float) : Float :=
  let shift : Float := 4503599627370496.0
  if Float.lt value shift then
    let rounded := Float.sub (Float.add value shift) shift
    if Float.beq (Float.sub value rounded) (0.5 : Float) then
      Float.add rounded (1.0 : Float)
    else rounded
  else value

/-- The scaled, rounded source candidate for the short form at `k`. -/
def shortCandidateRounded (f : Float) (k : Nat) : Float :=
  shortRoundToInteger (Float.mul (Float.abs f) (shortPow10F64 k))

/-- The integer magnitude of the source candidate at `k`. -/
def shortCandidateM (f : Float) (k : Nat) : Nat :=
  (Float.toUInt64 (shortCandidateRounded f k)).toNat

/-- The source candidate is in range and reproduces `|f|` under the model. -/
def ShortCandidateOk (f : Float) (k : Nat) : Prop :=
  let r := shortCandidateRounded f k
  Float.le (1.0 : Float) r = true ∧
    Float.le r 9007199254740992.0 = true ∧
    1 ≤ shortCandidateM f k ∧ shortCandidateM f k ≤ 9007199254740992 ∧
    DecimalModel (shortFormBytes false (shortCandidateM f k) k) (Float.abs f)

/-- Deterministic selection at one `(f, k)`: the source candidate if it is a
valid hit, else the least round-tripping mantissa.  The fallback branch is a
canonical completion, not a claim that the shipped Zig function emits that
form there; the source-to-observation equality remains behind the
`zig-f64-int-conversion-short-obs` gap and `ShortObsMatches`. -/
def ShortSelected (f : Float) (k m : Nat) : Prop :=
  1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m ∧
    ((ShortCandidateOk f k ∧ m = shortCandidateM f k) ∨
     (¬ ShortCandidateOk f k ∧
       ∀ m', ShortRoundTrips f k m' → m ≤ m'))

/-- Deterministic integer magnitude: the least `m` with `|f| = Float.ofNat m`. -/
def ShortIntegerSelected (f : Float) (m : Nat) : Prop :=
  Float.abs f = Float.ofNat m ∧
    ∀ m', Float.abs f = Float.ofNat m' → m ≤ m'

/-- `floatValue`'s composition: the short form when one exists, else the
scientific text. -/
def ValueTextPolicy (r : FloatRenderers) : Prop :=
  ∀ f, Float.isFinite f = true →
    r.valueText f = (match r.shortForm f with
      | some t => t
      | none => r.scientific f)

/-- `writeShortFloat`'s behaviour, stated over the supplied short-form search:
zero and negative zero; `none` below `1e-9` and at or above `1e15`; the
deterministically selected integral form; the deterministically selected least
`k ∈ [1,9]` reproducing the magnitude; `none` otherwise. -/
def ShortFormPolicy (short : Float → Option Bytes) : Prop :=
  short 0 = some (shortFormBytes false 0 0) ∧
  short (-0.0) = some (shortFormBytes true 0 0) ∧
  (∀ f, Float.isFinite f = true → Float.abs f ≠ 0 →
      Float.lt (Float.abs f) 1e-9 = true → short f = none) ∧
  (∀ f, Float.isFinite f = true → Float.le 1e15 (Float.abs f) = true → short f = none) ∧
  (∀ (f : Float) (m : Nat), Float.isFinite f = true →
      Float.le 1e-9 (Float.abs f) = true → Float.lt (Float.abs f) 1e15 = true →
      ShortIntegerSelected f m →
      short f = some (shortFormBytes (Float.lt f 0 = true) m 0)) ∧
  (∀ (f : Float) (k m : Nat), Float.isFinite f = true →
      Float.le 1e-9 (Float.abs f) = true → Float.lt (Float.abs f) 1e15 = true →
      (∀ m', Float.abs f ≠ Float.ofNat m') →
      1 ≤ k → k ≤ 9 → ShortSelected f k m →
      (∀ (j : Nat) (m' : Nat), 1 ≤ j → j < k → ¬ ShortRoundTrips f j m') →
      short f = some (shortFormBytes (Float.lt f 0 = true) m k)) ∧
  (∀ f, Float.isFinite f = true →
      Float.le 1e-9 (Float.abs f) = true → Float.lt (Float.abs f) 1e15 = true →
      (∀ m', Float.abs f ≠ Float.ofNat m') →
      (∀ (k : Nat) (m : Nat), 1 ≤ k → k ≤ 9 → ¬ ShortRoundTrips f k m) →
      short f = none)

/-- `keyFloatText` is the pure reformatting of the scientific spelling. -/
def KeyTextPolicy (r : FloatRenderers) : Prop :=
  ∀ f, Float.isFinite f = true →
    r.keyText f = keyTextFromScientific (r.scientific f)

/-! ### Key bodies -/

/-- The first non-scalar code point, if any. -/
def nonScalar? : List Nat → Option Nat
  | [] => none
  | c :: cs => if IsScalar c then nonScalar? cs else some c

/-- One dict key's unescaped body.  The `str` case comes before the
`nonStrKeys` test; the float key's `null` is written without consulting a
renderer; integer keys use the asymmetric range and never the strict bound. -/
def keyBody (r : FloatRenderers) (o : Options) (h : Heap) (ref : Nat) :
    Except DumpsError Bytes :=
  match h.get? ref with
  | none => .error (.danglingRef ref)
  | some (.str s) =>
      match nonScalar? s.codePoints with
      | some c => .error (.unicodeEncodeError c)
      | none => .ok (utf8Chars s.codePoints)
  | some node =>
      if !o.nonStrKeys then .error (.nonStringKey node.typeName)
      else match node with
        | .bool true => .ok (literal [0x74, 0x72, 0x75, 0x65])
        | .bool false => .ok (literal [0x66, 0x61, 0x6C, 0x73, 0x65])
        | .null => .ok (literal [0x6E, 0x75, 0x6C, 0x6C])
        | .int n => if intKeyInRange n then .ok (intText n) else .error .intKeyRange
        | .float f => if Float.isFinite f then .ok (r.keyText f)
            else .ok (literal [0x6E, 0x75, 0x6C, 0x6C])
        | _ => .error .nonStringKeyType

/-! ### The walk

`encodeRef r o h budget ancestors ref` spends one budget unit per opened
container, so the depth test is `budget = 0` at a container, and it tests the
ancestor chain after that (depth before cycle, as `Guard.push`).  The helpers
take the child encoder as a function argument, which keeps the recursion on the
budget structural: a children call always passes the predecessor. -/

/-- Byte-wise lexicographic order of the underlying byte lists, the sorted-key
comparator. -/
def bytesLt (a b : Bytes) : Bool :=
  let rec go : List UInt8 → List UInt8 → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys =>
        if x < y then true else if y < x then false else go xs ys
  go a.data.toList b.data.toList

/-- Insert one member into a stable sorted list: after every element not
strictly less, so equal bodies keep insertion order. -/
def insertSorted (x : Bytes × Nat) : List (Bytes × Nat) → List (Bytes × Nat)
  | [] => [x]
  | y :: ys => if bytesLt x.1 y.1 then x :: y :: ys else y :: insertSorted x ys

/-- Stable insertion sort of key bodies. -/
def sortBodies (xs : List (Bytes × Nat)) : List (Bytes × Nat) :=
  xs.foldl (fun acc x => insertSorted x acc) []

/-- Every item after the first: comma, then indent. -/
def encodeItemsTail (item : Nat → Except DumpsError Bytes) (indent : Bool) (width : Nat) :
    List Nat → Except DumpsError Bytes
  | [] => .ok empty
  | r :: rs => do
      let v ← item r
      let rest ← encodeItemsTail item indent width rs
      .ok (0x2C +: ((if indent then newlineIndent width else empty) ++ (v ++ rest)))

/-- Encode items with their separators and optional indentation. -/
def encodeItems (item : Nat → Except DumpsError Bytes) (indent : Bool) (width : Nat) :
    List Nat → Except DumpsError Bytes
  | [] => .ok empty
  | r :: rs => do
      let v ← item r
      let rest ← encodeItemsTail item indent width rs
      .ok ((if indent then newlineIndent width else empty) ++ (v ++ rest))

/-- One member: quoted, escaped key, `:` (and ` ` when indenting), value. -/
def memberText (o : Options) (body value : Bytes) : Bytes :=
  0x22 +: (escapeBytes body ++
    (0x22 +: ((if o.indent2 then literal [0x3A, 0x20] else literal [0x3A]) ++ value)))

/-- Every insertion-order member after the first. -/
def encodeMembersPlainTail (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (indent : Bool) (width : Nat) :
    List (Nat × Nat) → Except DumpsError Bytes
  | [] => .ok empty
  | (k, v) :: rest => do
      let body ← keyBody r o h k
      let value ← item v
      let tail ← encodeMembersPlainTail r o h item indent width rest
      .ok (0x2C +: ((if indent then newlineIndent width else empty) ++
        (memberText o body value ++ tail)))

/-- The members of an object in insertion order: key then value, per member. -/
def encodeMembersPlain (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (indent : Bool) (width : Nat) :
    List (Nat × Nat) → Except DumpsError Bytes
  | [] => .ok empty
  | (k, v) :: rest => do
      let body ← keyBody r o h k
      let value ← item v
      let tail ← encodeMembersPlainTail r o h item indent width rest
      .ok ((if indent then newlineIndent width else empty) ++ (memberText o body value ++ tail))

/-- Compute every key body in insertion order, before any value is written. -/
def collectKeyBodies (r : FloatRenderers) (o : Options) (h : Heap) :
    List (Nat × Nat) → Except DumpsError (List (Bytes × Nat))
  | [] => .ok []
  | (k, v) :: rest => do
      let body ← keyBody r o h k
      let restBodies ← collectKeyBodies r o h rest
      .ok ((body, v) :: restBodies)

/-- Every sorted-order member after the first. -/
def encodeMembersSortedTail (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (indent : Bool) (width : Nat) :
    List (Bytes × Nat) → Except DumpsError Bytes
  | [] => .ok empty
  | (body, v) :: rest => do
      let value ← item v
      let tail ← encodeMembersSortedTail r o h item indent width rest
      .ok (0x2C +: ((if indent then newlineIndent width else empty) ++
        (memberText o body value ++ tail)))

/-- The members of an object in sorted-key order. -/
def encodeMembersSorted (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (indent : Bool) (width : Nat) :
    List (Bytes × Nat) → Except DumpsError Bytes
  | [] => .ok empty
  | (body, v) :: rest => do
      let value ← item v
      let tail ← encodeMembersSortedTail r o h item indent width rest
      .ok ((if indent then newlineIndent width else empty) ++ (memberText o body value ++ tail))

/-- One array body: `[]` when empty, otherwise items and the prettified close. -/
def encodeArrayBody (item : Nat → Except DumpsError Bytes) (indent : Bool) (d : Nat) :
    List Nat → Except DumpsError Bytes
  | [] => .ok (literal [0x5B, 0x5D])
  | refs@(_ :: _) =>
      match encodeItems item indent (2 * d) refs with
      | .error e => .error e
      | .ok body =>
          let close := if indent then newlineIndent (2 * (d - 1)) else empty
          .ok (0x5B +: (body ++ (close ++ (0x5D +: empty))))

/-- One object body: sorted keys are all collected first, insertion order writes
key then value per member. -/
def encodeDictBody (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (indent : Bool) (d : Nat) :
    List (Nat × Nat) → Except DumpsError Bytes
  | [] => .ok (literal [0x7B, 0x7D])
  | ms@(_ :: _) =>
      let close := if indent then newlineIndent (2 * (d - 1)) else empty
      let finish (body : Except DumpsError Bytes) : Except DumpsError Bytes :=
        match body with
        | .error e => .error e
        | .ok b => .ok (0x7B +: (b ++ (close ++ (0x7D +: empty))))
      if o.sortKeys then
        match collectKeyBodies r o h ms with
        | .error e => .error e
        | .ok bodies =>
            finish (encodeMembersSorted r o h item indent (2 * d) (sortBodies bodies))
      else finish (encodeMembersPlain r o h item indent (2 * d) ms)

/-- One scalar node's text.  The container cases are unreachable here: the walk
tests a container for depth before calling this. -/
def encodeScalar (r : FloatRenderers) (o : Options) : Obj → Except DumpsError Bytes
  | .null => .ok (literal [0x6E, 0x75, 0x6C, 0x6C])
  | .bool true => .ok (literal [0x74, 0x72, 0x75, 0x65])
  | .bool false => .ok (literal [0x66, 0x61, 0x6C, 0x73, 0x65])
  | .int n =>
      if o.strictInteger && !intValueInRange n then .error .strictInteger
      else .ok (intText n)
  | .float f => if Float.isFinite f then .ok (r.valueText f) else .error .nonFiniteFloat
  | .str s =>
      match nonScalar? s.codePoints with
      | some c => .error (.unicodeEncodeError c)
      | none => .ok (0x22 +: (escapeBytes (utf8Chars s.codePoints) ++ (0x22 +: empty)))
  | .other t => .error (.unsupportedType t)
  | .list _ => .error .depthExceeded
  | .dict _ => .error .depthExceeded

/-- The walk.  `budget` is the remaining container levels, `ancestors` the open
container refs, `ref` the node.  At zero budget a container is refused before
the cycle scan; otherwise a repeated ancestor is a cycle. -/
def encodeRef (r : FloatRenderers) (o : Options) (h : Heap) :
    Nat → List Nat → Nat → Except DumpsError Bytes
  | 0, _, ref =>
      match h.get? ref with
      | none => .error (.danglingRef ref)
      | some (.list _) => .error .depthExceeded
      | some (.dict _) => .error .depthExceeded
      | some node => encodeScalar r o node
  | b + 1, ancestors, ref =>
      match h.get? ref with
      | none => .error (.danglingRef ref)
      | some (.list refs) =>
          if ref ∈ ancestors then .error .circularReference
          else encodeArrayBody (fun c => encodeRef r o h b (ref :: ancestors) c)
            o.indent2 (ancestors.length + 1) refs
      | some (.dict ms) =>
          if ref ∈ ancestors then .error .circularReference
          else encodeDictBody r o h (fun c => encodeRef r o h b (ref :: ancestors) c)
            o.indent2 (ancestors.length + 1) ms
      | some node => encodeScalar r o node

/-! ### The tree embedding

A node is appended after its children and carries the index it had before its
own push.  A dict key is a `.str` node added before its value, so the plain walk
reaches it as an ordinary node. -/

mutual
  /-- Embed one value as a post-order heap; the returned index is its root. -/
  def Heap.addValue (h : Heap) : PyValue → Heap × Nat
    | .none => (h.push .null, h.nodes.length)
    | .bool b => (h.push (.bool b), h.nodes.length)
    | .int n => (h.push (.int n), h.nodes.length)
    | .float f => (h.push (.float f), h.nodes.length)
    | .str s => (h.push (.str s), h.nodes.length)
    | .list xs =>
        let p := Heap.addValues h xs
        (p.1.push (.list p.2), p.1.nodes.length)
    | .dict d =>
        let p := Heap.addEntries h d.entries
        (p.1.push (.dict p.2), p.1.nodes.length)
  termination_by v => sizeOf v
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith

  /-- Embed a list's elements in order. -/
  def Heap.addValues (h : Heap) : List PyValue → Heap × List Nat
    | [] => (h, [])
    | v :: vs =>
        let p := Heap.addValue h v
        let q := Heap.addValues p.1 vs
        (q.1, p.2 :: q.2)
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith

  /-- Embed a dict's entries in order, adding each key as a `.str` node. -/
  def Heap.addEntries (h : Heap) : List (PyStr × PyValue) → Heap × List (Nat × Nat)
    | [] => (h, [])
    | (k, v) :: rest =>
        let rk := h.nodes.length
        let p := Heap.addValue (h.push (.str k)) v
        let q := Heap.addEntries p.1 rest
        (q.1, (rk, p.2) :: q.2)
  termination_by es => sizeOf es
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith
end

/-- Embed one tree into a fresh heap. -/
def Heap.ofValue (v : PyValue) : Heap × Nat := Heap.addValue ⟨[]⟩ v

/-- The document entry: walk at the full budget, then append the option's
newline only on success. -/
def encodeGraph (r : FloatRenderers) (o : Options) (h : Heap) (root : Nat) :
    Except DumpsError Bytes :=
  match encodeRef r o h 1024 [] root with
  | .ok bs => .ok (bs ++ (if o.appendNewline then literal [0x0A] else empty))
  | .error e => .error e

/-- The tree entry the round-trip statements use. -/
def encodePyValue (r : FloatRenderers) (o : Options) (v : PyValue) :
    Except DumpsError Bytes :=
  let p := Heap.ofValue v
  encodeGraph r o p.1 p.2

/-! ### The shipped-policy canonical serializer (D11)

E2's `encode` with the shipped string and key escapes.  This, not `canonical`, is
the byte target of an end-to-end `loads ∘ dumps` statement: `dumps` never emits
`\uXXXX` for a non-ASCII code point.  Value-level canonicality (E4) is unchanged. -/

mutual
  /-- The shipped-policy document for a value. -/
  def encodeShipped : Value → Bytes
    | .null => literal [0x6E, 0x75, 0x6C, 0x6C]
    | .bool true => literal [0x74, 0x72, 0x75, 0x65]
    | .bool false => literal [0x66, 0x61, 0x6C, 0x73, 0x65]
    | .string cs => 0x22 +: (encodeCharsShipped cs ++ (0x22 +: empty))
    | .number lex => lex
    | .array es => 0x5B +: (encodeShippedElems es ++ (0x5D +: empty))
    | .object ms => 0x7B +: (encodeShippedMembers ms ++ (0x7D +: empty))

  /-- The first element, then the comma-separated tail. -/
  def encodeShippedElems : List Value → Bytes
    | [] => empty
    | v :: vs => encodeShipped v ++ encodeShippedElemsTail vs

  /-- Every element after the first, each preceded by a comma. -/
  def encodeShippedElemsTail : List Value → Bytes
    | [] => empty
    | v :: vs => 0x2C +: (encodeShipped v ++ encodeShippedElemsTail vs)

  /-- The first member, then the comma-separated tail. -/
  def encodeShippedMembers : List (List Nat × Value) → Bytes
    | [] => empty
    | (k, v) :: ms =>
        0x22 +: (encodeCharsShipped k ++
          (0x22 +: (0x3A +: (encodeShipped v ++ encodeShippedMembersTail ms))))

  /-- Every member after the first, each preceded by a comma. -/
  def encodeShippedMembersTail : List (List Nat × Value) → Bytes
    | [] => empty
    | (k, v) :: ms =>
        0x2C +: (0x22 +: (encodeCharsShipped k ++
          (0x22 +: (0x3A +: (encodeShipped v ++ encodeShippedMembersTail ms)))))
end

/-- Canonicalize under the shipped policy: decode and re-encode, leaving a
refusal untouched. -/
def canonicalShipped (bs : Bytes) : Bytes :=
  match JsonCodec.decode bs with
  | some v => encodeShipped v
  | none => bs

/-! ### Tree denotation and the round-trip predicates -/

mutual
  /-- The JSON value a tree denotes under a float renderer. -/
  def toJson (r : FloatRenderers) : PyValue → Value
    | .none => .null
    | .bool b => .bool b
    | .int n => .number (intText n)
    | .float f => .number (r.valueText f)
    | .str s => .string s.codePoints
    | .list xs => .array (toJsonList r xs)
    | .dict d => .object (toJsonEntries r d.entries)
  termination_by v => sizeOf v
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith

  /-- The denotation of a list's elements. -/
  def toJsonList (r : FloatRenderers) : List PyValue → List Value
    | [] => []
    | v :: vs => toJson r v :: toJsonList r vs
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith

  /-- The denotation of a dict's entries. -/
  def toJsonEntries (r : FloatRenderers) : List (PyStr × PyValue) →
      List (List Nat × Value)
    | [] => []
    | (k, v) :: rest => (k.codePoints, toJson r v) :: toJsonEntries r rest
  termination_by es => sizeOf es
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith
end

/-! ### Tree predicates -/

mutual
  /-- The tree is encodable with the predicate `p` on string code points (keys
  included) and finite floats: `True` on the other scalars, conjunctive over
  lists and dict entries. -/
  def TreeOk (p : Nat → Prop) : PyValue → Prop
    | .none => True
    | .bool _ => True
    | .int _ => True
    | .float f => Float.isFinite f = true
    | .str s => ∀ c ∈ s.codePoints, p c
    | .list xs => treeOkList p xs
    | .dict d => treeOkEntries p d.entries
  termination_by v => sizeOf v
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith

  def treeOkList (p : Nat → Prop) : List PyValue → Prop
    | [] => True
    | v :: vs => TreeOk p v ∧ treeOkList p vs
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith

  def treeOkEntries (p : Nat → Prop) : List (PyStr × PyValue) → Prop
    | [] => True
    | (k, v) :: rest => (∀ c ∈ k.codePoints, p c) ∧ TreeOk p v ∧ treeOkEntries p rest
  termination_by es => sizeOf es
  decreasing_by
    all_goals simp_wf
    all_goals
      first
        | (have := sizeOf_entries_le ‹PyDict›; omega)
        | simp +arith
end

/-- The encoder succeeds on this tree: scalar strings, finite floats. -/
def DumpsOk (v : PyValue) : Prop := TreeOk IsScalar v

/-- The output also parses under the reference parser: scalar and noncharacter-free
strings, finite floats. -/
def RoundTrips (v : PyValue) : Prop := TreeOk CharAllowed v

/-- The bytes are a document `decode` accepts. -/
def EncodableBytes (bs : Bytes) : Prop := ∃ v, JsonCodec.decode bs = some v

/-! ### Witness renderers -/

/-- Constant renderers: every float in a witness has the known text `1`, and the
policy Props stay a separate obligation. -/
def testRenderers : FloatRenderers :=
  { scientific := fun _ => literal [0x31]
    shortForm := fun _ => some (literal [0x31])
    valueText := fun _ => literal [0x31]
    keyText := fun _ => literal [0x31] }

/-! ### The exception map -/

/-- The CPython exception class the adapter raises for a refusal. -/
inductive PyExceptionClass where
  | typeError
  | valueError
  | memoryError
  | unicodeEncodeError
deriving DecidableEq, Repr

/-- The class table of `raiseEncodeError` over the shipped constructors
(`python/src/zigolean_json_ext.zig:4399-4432`): `noMemory` is CPython's `MemoryError`.
`danglingRef` is the model's internal case and has no shipped class, so it takes
`valueError` only to keep the function total. -/
def DumpsError.exceptionClass : DumpsError → PyExceptionClass
  | .unsupportedType _ => .typeError
  | .nonStringKey _ => .typeError
  | .nonStringKeyType => .typeError
  | .intKeyRange => .typeError
  | .strictInteger => .typeError
  | .timeTzinfoSet => .typeError
  | .defaultRecursionLimit => .typeError
  | .circularReference => .valueError
  | .depthExceeded => .valueError
  | .nonFiniteFloat => .valueError
  | .unbalancedContainer => .valueError
  | .noMemory => .memoryError
  | .danglingRef _ => .valueError
  | .unicodeEncodeError _ => .unicodeEncodeError

/-- The message table of `raiseEncodeError`.  `noMemory`, `unicodeEncodeError`
and `danglingRef` have no model message (`empty`); the first is CPython's own,
the second is the interpreter's UTF-8 conversion, the third is internal. -/
def DumpsError.message : DumpsError → Bytes
  | .unsupportedType name =>
      String.toUTF8 ("Object of type " ++ name ++ " is not JSON serializable")
  | .nonStringKey name => String.toUTF8 ("Dict keys must be str, not " ++ name)
  | .nonStringKeyType =>
      String.toUTF8 "Dict key must be a type serializable with OPT_NON_STR_KEYS"
  | .intKeyRange => String.toUTF8 "Dict integer key must be within 64-bit range"
  | .strictInteger => String.toUTF8 "Integer exceeds 53-bit range"
  | .circularReference => String.toUTF8 "Circular reference detected"
  | .depthExceeded => String.toUTF8 "Nesting depth exceeds 1024"
  | .nonFiniteFloat => String.toUTF8 "Out of range float values are not JSON compliant"
  | .unbalancedContainer => String.toUTF8 "unbalanced container"
  | .timeTzinfoSet => String.toUTF8 "datetime.time must not have tzinfo set"
  | .defaultRecursionLimit => String.toUTF8 "default serializer exceeds recursion limit"
  | .noMemory => empty
  | .unicodeEncodeError _ => empty
  | .danglingRef _ => empty

/-! ### Closed witnesses -/

/-- `Except` has no `DecidableEq`; the witnesses compare `.ok`/`.error` results.
This local instance is a proof helper, not part of the model. -/
instance instDecidableEqExceptDumpsError : DecidableEq (Except DumpsError Bytes)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error e, .error f => decidable_of_iff (e = f) (by simp)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- W1: the five option bits, and that bit 4 is ignored. -/
theorem witness_options_bits :
    (Options.ofBits 0).indent2 = false ∧
    (Options.ofBits 65).indent2 = true ∧
    (Options.ofBits 65).strictInteger = true ∧
    (Options.ofBits 1024).appendNewline = true ∧
    (Options.ofBits 16).indent2 = false := by
  decide

/-- W2: the shipped policy copies UTF-8 and DEL raw. -/
theorem witness_escape_shipped_latin :
    escapeCharShipped 0xE9 = literal [0xC3, 0xA9] ∧
    escapeCharShipped 0x7F = literal [0x7F] := by
  constructor
  · decide
  · decide

/-- W3: E2 escapes `0xE9` and DEL. -/
theorem witness_escape_e2_latin :
    JsonCodec.escapeChar 0xE9 = literal [0x5C, 0x75, 0x30, 0x30, 0x65, 0x39] ∧
    JsonCodec.escapeChar 0x7F = literal [0x5C, 0x75, 0x30, 0x30, 0x37, 0x66] := by
  constructor
  · decide
  · decide

/-- W4: an astral code point is four raw UTF-8 bytes. -/
theorem witness_escape_shipped_astral :
    escapeCharShipped 0x1F600 = literal [0xF0, 0x9F, 0x98, 0x80] := by
  decide

/-- W5: the `\u00xx` control case, a short escape, and the quote. -/
theorem witness_escape_control :
    escapeCharShipped 0x0B = literal [0x5C, 0x75, 0x30, 0x30, 0x30, 0x62] ∧
    escapeCharShipped 0x08 = literal [0x5C, 0x62] ∧
    escapeCharShipped 0x22 = literal [0x5C, 0x22] := by
  constructor
  · decide
  · constructor
    · decide
    · decide

/-- W6: decimal text with no leading zeros and a minus only when negative. -/
theorem witness_int_text :
    intText 0 = literal [0x30] ∧
    intText 42 = literal [0x34, 0x32] ∧
    intText (-42) = literal [0x2D, 0x34, 0x32] := by
  constructor
  · decide
  · constructor
    · decide
    · decide

/-- W7: the key policy's positional/scientific switch, trailing `.0`, explicit
exponent sign and no zero padding. -/
theorem witness_key_text :
    keyTextFromScientific (literal [0x31, 0x2E, 0x35, 0x65, 0x31]) =
      literal [0x31, 0x35, 0x2E, 0x30] ∧
    keyTextFromScientific (literal [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x36]) =
      literal [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x36] ∧
    keyTextFromScientific (literal [0x31, 0x65, 0x31, 0x36]) =
      literal [0x31, 0x65, 0x2B, 0x31, 0x36] ∧
    keyTextFromScientific (literal [0x2D, 0x30, 0x65, 0x30]) =
      literal [0x2D, 0x30, 0x2E, 0x30] ∧
    keyTextFromScientific (literal [0x31, 0x2E, 0x35, 0x65, 0x2B, 0x31]) =
      literal [0x31, 0x35, 0x2E, 0x30] := by
  constructor
  · decide
  · constructor
    · decide
    · constructor
      · decide
      · constructor
        · decide
        · decide

/-- W8: the value path consults the supplied renderer and wraps nothing. -/
theorem witness_value_text_composition :
    testRenderers.valueText 1.0 = literal [0x31] ∧
    encodePyValue testRenderers Options.compact (.float 1.0) = .ok (literal [0x31]) := by
  constructor
  · rfl
  · simp [encodePyValue, Heap.ofValue, Heap.addValue]
    decide

/-- W9: the compact document `{"a":[1,true,null]}`. -/
theorem witness_document_compact :
    encodePyValue testRenderers Options.compact
      (.dict ⟨[(⟨[0x61]⟩, .list [.int 1, .bool true, .none])]⟩) =
    .ok (literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x31, 0x2C,
                  0x74, 0x72, 0x75, 0x65, 0x2C, 0x6E, 0x75, 0x6C, 0x6C,
                  0x5D, 0x7D]) := by
  simp [encodePyValue, Heap.ofValue, Heap.addValue, Heap.addValues, Heap.addEntries]
  decide

/-- W10: the indented form, with `2*nesting` items and `2*(nesting-1)` close. -/
theorem witness_document_indented :
    encodePyValue testRenderers { Options.compact with indent2 := true }
      (.dict ⟨[(⟨[0x61]⟩, .list [.int 1, .bool true, .none])]⟩) =
    .ok (literal [0x7B, 0x0A, 0x20, 0x20, 0x22, 0x61, 0x22, 0x3A, 0x20, 0x5B,
                  0x0A, 0x20, 0x20, 0x20, 0x20, 0x31, 0x2C,
                  0x0A, 0x20, 0x20, 0x20, 0x20, 0x74, 0x72, 0x75, 0x65, 0x2C,
                  0x0A, 0x20, 0x20, 0x20, 0x20, 0x6E, 0x75, 0x6C, 0x6C,
                  0x0A, 0x20, 0x20, 0x5D, 0x0A, 0x7D]) := by
  simp [encodePyValue, Heap.ofValue, Heap.addValue, Heap.addValues, Heap.addEntries]
  decide

/-- W11: sorted mode orders by key body bytes. -/
theorem witness_document_sorted :
    encodePyValue testRenderers { Options.compact with sortKeys := true }
      (.dict ⟨[(⟨[0x62]⟩, .int 1), (⟨[0x61]⟩, .int 2)]⟩) =
    .ok (literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x32, 0x2C,
                  0x22, 0x62, 0x22, 0x3A, 0x31, 0x7D]) := by
  simp [encodePyValue, Heap.ofValue, Heap.addValue, Heap.addEntries]
  decide

/-- W12: the asymmetric integer-key range, at both boundaries and one past. -/
theorem witness_int_key_range :
    encodeGraph testRenderers { Options.compact with nonStrKeys := true }
      ⟨[.dict [(1, 2)], .int 18446744073709551616, .null]⟩ 0 =
      .error .intKeyRange ∧
    encodeGraph testRenderers { Options.compact with nonStrKeys := true }
      ⟨[.dict [(1, 2)], .int (-9223372036854775809), .null]⟩ 0 =
      .error .intKeyRange ∧
    encodeGraph testRenderers { Options.compact with nonStrKeys := true }
      ⟨[.dict [(1, 2)], .int 18446744073709551615, .null]⟩ 0 ≠
      .error .intKeyRange ∧
    encodeGraph testRenderers { Options.compact with nonStrKeys := true }
      ⟨[.dict [(1, 2)], .int (-9223372036854775808), .null]⟩ 0 ≠
      .error .intKeyRange ∧
    encodeGraph testRenderers
      { Options.compact with nonStrKeys := true, strictInteger := true }
      ⟨[.dict [(1, 2)], .int 20000000000000000, .null]⟩ 0 ≠
      .error .strictInteger := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- W13: equal key bodies keep insertion order (stable sort). -/
theorem witness_sorted_tie :
    encodeGraph testRenderers
      { Options.compact with nonStrKeys := true, sortKeys := true }
      ⟨[.dict [(1, 2), (3, 4)], .str ⟨[0x31]⟩, .int 10, .int 1, .int 11]⟩ 0 =
    .ok (literal [0x7B, 0x22, 0x31, 0x22, 0x3A, 0x31, 0x30, 0x2C,
                  0x22, 0x31, 0x22, 0x3A, 0x31, 0x31, 0x7D]) := by
  decide

/-- W14: the newline is appended after a successful walk only. -/
theorem witness_append_newline :
    encodeGraph testRenderers { Options.compact with appendNewline := true }
      ⟨[.null]⟩ 0 = .ok (literal [0x6E, 0x75, 0x6C, 0x6C, 0x0A]) ∧
    encodeGraph testRenderers { Options.compact with appendNewline := true }
      ⟨[.other "set"]⟩ 0 = .error (.unsupportedType "set") := by
  constructor
  · decide
  · decide

/-- W15: a self-containing list and a two-node cycle are refused. -/
theorem witness_cycle :
    encodeGraph testRenderers Options.compact ⟨[.list [0]]⟩ 0 =
      .error .circularReference ∧
    encodeGraph testRenderers Options.compact
      ⟨[.list [1], .list [0]]⟩ 0 = .error .circularReference := by
  constructor
  · decide
  · decide

/-- W16: depth is tested before the cycle scan, and an empty container at a
positive budget is `[]`. -/
theorem witness_depth :
    encodeRef testRenderers Options.compact ⟨[.list [0]]⟩ 0 [0] 0 =
      .error .depthExceeded ∧
    encodeRef testRenderers Options.compact ⟨[.list [0]]⟩ 1 [0] 0 =
      .error .circularReference ∧
    encodeRef testRenderers Options.compact ⟨[.list []]⟩ 0 [] 0 =
      .error .depthExceeded ∧
    encodeRef testRenderers Options.compact ⟨[.list []]⟩ 1 [] 0 =
      .ok (literal [0x5B, 0x5D]) ∧
    encodeGraph testRenderers Options.compact
      ⟨[.list [1], .list [2], .list []]⟩ 0 =
      .ok (literal [0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x5D]) := by
  constructor
  · decide
  · constructor
    · decide
    · constructor
      · decide
      · constructor
        · decide
        · decide

/-- W17: the strict bound is `2^53-1` on the magnitude, values only. -/
theorem witness_strict_integer :
    encodePyValue testRenderers { Options.compact with strictInteger := true }
      (.int 9007199254740991) ≠ .error .strictInteger ∧
    encodePyValue testRenderers { Options.compact with strictInteger := true }
      (.int 9007199254740992) = .error .strictInteger ∧
    encodePyValue testRenderers { Options.compact with strictInteger := true }
      (.int (-9007199254740992)) = .error .strictInteger ∧
    encodePyValue testRenderers Options.compact (.int 9007199254740992) ≠
      .error .strictInteger := by
  constructor
  · simp [encodePyValue, Heap.ofValue, Heap.addValue]
    decide
  · constructor
    · simp [encodePyValue, Heap.ofValue, Heap.addValue]
      decide
    · constructor
      · simp [encodePyValue, Heap.ofValue, Heap.addValue]
        decide
      · simp [encodePyValue, Heap.ofValue, Heap.addValue]
        decide

/-- W18: a non-finite value is refused before any renderer is consulted. -/
theorem witness_non_finite :
    encodePyValue testRenderers Options.compact (.float (0.0 / 0.0)) =
      .error .nonFiniteFloat ∧
    encodePyValue testRenderers Options.compact (.float (1.0 / 0.0)) =
      .error .nonFiniteFloat := by
  constructor
  · simp [encodePyValue, Heap.ofValue, Heap.addValue]
    decide
  · simp [encodePyValue, Heap.ofValue, Heap.addValue]
    decide

/-- W19: insertion order reaches an earlier bad value first; sorted order
collects every key first and reaches a later bad key first. -/
theorem witness_sorted_key_precedes_value :
    encodeGraph testRenderers { Options.compact with nonStrKeys := true }
      ⟨[.dict [(1, 2), (3, 4)], .str ⟨[0x61]⟩, .other "set", .list [], .null]⟩ 0 =
      .error (.unsupportedType "set") ∧
    encodeGraph testRenderers
      { Options.compact with nonStrKeys := true, sortKeys := true }
      ⟨[.dict [(1, 2), (3, 4)], .str ⟨[0x61]⟩, .other "set", .list [], .null]⟩ 0 =
      .error .nonStringKeyType := by
  constructor
  · decide
  · decide

/-- W20: the TypeError/ValueError/UnicodeEncodeError split. -/
theorem witness_exception_class :
    DumpsError.noMemory.exceptionClass = .memoryError ∧
    DumpsError.strictInteger.exceptionClass = .typeError ∧
    DumpsError.intKeyRange.exceptionClass = .typeError ∧
    DumpsError.nonStringKeyType.exceptionClass = .typeError ∧
    (DumpsError.unsupportedType "set").exceptionClass = .typeError ∧
    DumpsError.circularReference.exceptionClass = .valueError ∧
    DumpsError.depthExceeded.exceptionClass = .valueError ∧
    DumpsError.nonFiniteFloat.exceptionClass = .valueError ∧
    (DumpsError.unicodeEncodeError 0xD800).exceptionClass = .unicodeEncodeError := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- W21: the zero guard is consistent — `Float.abs` maps both zeros to `0.0`,
the `< 1e-9` test holds for both, and bit-pattern equality keeps the two zero
literals distinct. -/
theorem witness_short_form_zero_guard :
    Float.abs (0.0 : Float) = 0.0 ∧
    Float.abs (-0.0) = 0.0 ∧
    Float.lt (Float.abs (0.0 : Float)) 1e-9 = true ∧
    Float.lt (Float.abs (-0.0 : Float)) 1e-9 = true ∧
    (0.0 : Float) ≠ -0.0 := by
  decide

end Zjson.Python.Dumps
