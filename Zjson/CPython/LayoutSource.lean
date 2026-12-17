/-
Source-level denotations for the shipped CPython layout helpers used by the
adapter (`python/src/zigolean_json_ext.zig:2870-2911`): `unicodeSpan`,
`longTag` and `longDigits`.

Each helper is pinned by its exact source slice and SHA-256 digest. The
denotations are abstract over the CPython 3.12 x86-64 layout record
`Zjson.CPython.CpythonLayout` and prove the branch selection, the raw
little-endian field loads at their measured offsets, the aligned pointer casts
with explicit byte-readability and address-alignment obligations, and the
byte/tag offsets the source performs under that record's assumptions. The
interpreter API call `unicodeSpanUncached` remains the CPython boundary, and the
layout-probe call results abstracted by `detectUnicodeLayout`/`detectLongLayout`
remain external; their source control is denotated in `Zjson.CPython.ProbeSource`.
-/
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

/-! ## Pinned source text -/

/-- Exact text of `unicodeSpan` (`zigolean_json_ext.zig:2870-2892`),
sha256 `22bcc267166f8e07eab576f04b18df108eb2e20c1c4d22491cd19daa83c3b31d`. -/
def unicodeSpanSourceText : String :=
  "inline fn unicodeSpan(obj: *PyObject) ?[]const u8 {\n" ++
  "    const head: *const PyASCIIObject = @ptrCast(obj);\n" ++
  "    if (unicode_ascii_data_offset != 0 and (head.state & unicode_compact) != 0) {\n" ++
  "        const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "        if ((head.state & unicode_ascii) != 0) {\n" ++
  "            return (raw + unicode_ascii_data_offset)[0..@intCast(head.length)];\n" ++
  "        }\n" ++
  "        if (unicode_units_data_offset >= 2 * @sizeOf(usize)) {\n" ++
  "            const text = @as(\n" ++
  "                *align(1) const ?[*]const u8,\n" ++
  "                @ptrCast(raw + unicode_units_data_offset - @sizeOf(usize)),\n" ++
  "            ).*;\n" ++
  "            if (text) |bytes| {\n" ++
  "                const length = @as(\n" ++
  "                    *align(1) const isize,\n" ++
  "                    @ptrCast(raw + unicode_units_data_offset - 2 * @sizeOf(usize)),\n" ++
  "                ).*;\n" ++
  "                if (length >= 0) return bytes[0..@intCast(length)];\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return unicodeSpanUncached(obj);\n" ++
  "}\n"

def unicodeSpanSha256 : String :=
  "22bcc267166f8e07eab576f04b18df108eb2e20c1c4d22491cd19daa83c3b31d"

/-- Exact text of `longTag` (`zigolean_json_ext.zig:2903-2906`),
sha256 `5434301435f1a7439796c9a894e28e2d83171325a389902dfc960af8cdac3915`. -/
def longTagSourceText : String :=
  "inline fn longTag(obj: *PyObject) usize {\n" ++
  "    const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "    return @as(*const usize, @ptrCast(@alignCast(raw + @sizeOf(PyObject)))).*;\n" ++
  "}\n"

def longTagSha256 : String :=
  "5434301435f1a7439796c9a894e28e2d83171325a389902dfc960af8cdac3915"

/-- Exact text of `longDigits` (`zigolean_json_ext.zig:2908-2911`),
sha256 `7e2171f8113f1a080410f4afbfa6903b8b37267f559b9f4059f7457e629f7b7b`. -/
def longDigitsSourceText : String :=
  "fn longDigits(obj: *PyObject) [*]const u32 {\n" ++
  "    const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "    return @ptrCast(@alignCast(raw + @sizeOf(PyObject) + @sizeOf(usize)));\n" ++
  "}\n"

def longDigitsSha256 : String :=
  "7e2171f8113f1a080410f4afbfa6903b8b37267f559b9f4059f7457e629f7b7b"

theorem layoutSource_pin_shape :
    unicodeSpanSha256.length = 64 ∧ longTagSha256.length = 64 ∧
      longDigitsSha256.length = 64 := by decide

/-! ## Layout-helper denotations -/

/-- A pointer/length span as the Zig source returns it: the start offset is
relative to the object bytes for the in-place reads, and an interpreter-returned
span uses its own pointer value as `start`. -/
structure SpanRef where
  start : Nat
  length : Nat
deriving Repr, DecidableEq

/-- Read the little-endian `usize` word at byte offset `off` of an object byte
view (the pinned target is little-endian, `CpythonLayout.littleEndian`). -/
def readLEWord (bytes : Nat → UInt8) (off : Nat) : Nat :=
  (List.range 8).foldl
    (fun acc k => acc + (bytes (off + k)).toNat * 256 ^ k) 0

/-- The source `longTag` reads `@sizeOf(PyObject)` bytes past the object head. -/
def longTagModel (L : CpythonLayout) (bytes : Nat → UInt8) : Nat :=
  readLEWord bytes L.object.objectSize

/-- The literal `@sizeOf(PyObject)` word read in the shipped source. -/
def longTagSource (bytes : Nat → UInt8) : Nat :=
  readLEWord bytes 16

/-- The source `longTag` denotation: under the layout assumptions the word is
the object's 8-byte tag at offset 16. -/
theorem longTag_source_denotation (L : CpythonLayout) (hL : L.Assumptions)
    (bytes : Nat → UInt8) :
    longTagModel L bytes = longTagSource bytes ∧
      longTagSource bytes = readLEWord bytes L.long.tagOffset ∧
      longTagSource bytes = readLEWord bytes 16 := by
  obtain ⟨hObj, -, -, hLong, -, -, -, -, -, -⟩ := hL
  obtain ⟨-, -, -, -, hObjSize⟩ := hObj
  obtain ⟨hTagOff, -, -, -, -, -, -, -, -, -, -⟩ := hLong
  unfold longTagModel longTagSource
  rw [hObjSize, hTagOff]
  exact ⟨rfl, rfl, rfl⟩

/-- The source `longDigits` pointer offset is `@sizeOf(PyObject)` plus
`@sizeOf(usize)`. -/
def longDigitsOffsetModel (L : CpythonLayout) : Nat :=
  L.object.objectSize + L.pointerSize

/-- The literal `@sizeOf(PyObject) + @sizeOf(usize)` offset. -/
def longDigitsSourceOffset : Nat := 16 + 8

/-- The source `longDigits` denotation: the returned pointer is the base-2^30
digit array at offset 24 under the pinned long layout. -/
theorem longDigits_source_denotation (L : CpythonLayout) (hL : L.Assumptions) :
    longDigitsOffsetModel L = longDigitsSourceOffset ∧
      longDigitsSourceOffset = L.long.digitsOffset ∧
      longDigitsSourceOffset = 24 := by
  obtain ⟨hObj, -, -, hLong, -, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, -, -, hObjSize⟩ := hObj
  obtain ⟨-, -, hDigitsOff, -, -, -, -, -, -, -, -⟩ := hLong
  unfold longDigitsOffsetModel longDigitsSourceOffset
  rw [hObjSize, hPtr, hDigitsOff]
  exact ⟨rfl, rfl, rfl⟩

/-- The layout-level compact Unicode span selection: measured ASCII and unit
offsets, the object's `state`/`length` fields, the cached pointer/length pair,
and the interpreter fallback.  The compact ASCII length is the object's
nonnegative `head.length` (`Nat`), so the source `@intCast` is exact on valid
compact objects. -/
def unicodeSpanModel (L : CpythonLayout) (asciiOff unitsOff : Nat)
    (state : Nat) (headLength : Nat) (cachedPtr : Option Nat)
    (cachedLength : Int) (fallback : Option SpanRef) : Option SpanRef :=
  if asciiOff ≠ 0 ∧ (state &&& L.unicode.compactStateBit) ≠ 0 then
    if (state &&& L.unicode.asciiStateBit) ≠ 0 then
      some { start := asciiOff, length := headLength }
    else if 2 * L.pointerSize ≤ unitsOff then
      match cachedPtr with
      | none => fallback
      | some p =>
          if 0 ≤ cachedLength then
            some { start := p, length := cachedLength.toNat }
          else fallback
    else fallback
  else fallback

/-- The literal source branch tree with the shipped constants `unicode_ascii`
= 64, `unicode_compact` = 32, and `2 * @sizeOf(usize)` = 16. -/
def unicodeSpanSourceModel (asciiOff unitsOff : Nat) (state : Nat)
    (headLength : Nat) (cachedPtr : Option Nat) (cachedLength : Int)
    (fallback : Option SpanRef) : Option SpanRef :=
  if asciiOff ≠ 0 ∧ (state &&& 32) ≠ 0 then
    if (state &&& 64) ≠ 0 then
      some { start := asciiOff, length := headLength }
    else if 2 * 8 ≤ unitsOff then
      match cachedPtr with
      | none => fallback
      | some p =>
          if 0 ≤ cachedLength then
            some { start := p, length := cachedLength.toNat }
          else fallback
    else fallback
  else fallback

/-- The branch result of `unicodeSpan` agrees with the layout-indexed model
when the measured offsets lie at the pinned layout data positions. -/
theorem unicodeSpan_source_denotation (L : CpythonLayout) (hL : L.Assumptions)
    (asciiOff unitsOff : Nat) (state : Nat) (headLength : Nat)
    (cachedPtr : Option Nat) (cachedLength : Int)
    (fallback : Option SpanRef) :
    unicodeSpanModel L asciiOff unitsOff state headLength cachedPtr
        cachedLength fallback =
      unicodeSpanSourceModel asciiOff unitsOff state headLength cachedPtr
        cachedLength fallback := by
  obtain ⟨-, -, -, -, hUni, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, -, -, -, hAsciiBit, hCompactBit, -, -, -, -, -⟩ := hUni
  unfold unicodeSpanModel unicodeSpanSourceModel
  rw [hPtr]
  simp only [hAsciiBit, hCompactBit]

/-- The source field offsets `unicodeSpan` reads: length 16, state 32, cached
pointer at `unitsOffset - 8` and cached length at `unitsOffset - 16` under the
pinned compact-header layout. -/
theorem unicodeSpan_field_offsets (L : CpythonLayout) (hL : L.Assumptions) :
    L.unicode.lengthOffset = 16 ∧ L.unicode.stateOffset = 32 ∧
      L.unicode.asciiDataOffset = 40 ∧ L.unicode.asciiAltDataOffset = 48 ∧
      L.unicode.unitsDataOffset = 56 ∧
      L.unicode.unitsDataOffset - L.pointerSize = L.unicode.utf8PointerOffset ∧
      L.unicode.unitsDataOffset - 2 * L.pointerSize = L.unicode.utf8LengthOffset ∧
      2 * L.pointerSize = 16 ∧
      L.unicode.asciiStateBit = 64 ∧ L.unicode.compactStateBit = 32 := by
  obtain ⟨-, -, -, -, hUni, -, -, -, hPtr, -⟩ := hL
  obtain ⟨hLen, -, hState, -, -, hAsciiBit, hCompactBit, hAsciiData, hAlt,
    hUnits, hUtf8Len, hUtf8Ptr⟩ := hUni
  refine ⟨hLen, hState, hAsciiData, hAlt, hUnits, ?_, ?_, ?_, hAsciiBit, hCompactBit⟩
  · rw [hUnits, hUtf8Ptr, hPtr]
  · rw [hUnits, hUtf8Len, hPtr]
  · rw [hPtr]

/-! ## Byte-memory reads and alignment obligations -/

/-- A target byte view: the object's base address, its readable byte function,
and the per-byte readability predicate of the viewed allocation. -/
structure ByteView where
  base : Nat
  bytes : Nat → UInt8
  readable : Nat → Bool

/-- `len` bytes from `off` are readable in the view. -/
def ByteView.readableRange (v : ByteView) (off len : Nat) : Bool :=
  (List.range len).all (fun k => v.readable (off + k))

/-- Read `n` little-endian bytes at `off` as an unsigned word. -/
def readLEBytes (bytes : Nat → UInt8) (off n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc k => acc + (bytes (off + k)).toNat * 256 ^ k) 0

theorem readLEBytes_eight (bytes : Nat → UInt8) (off : Nat) :
    readLEBytes bytes off 8 = readLEWord bytes off := rfl

/-- Decode an unsigned `n`-byte word as a two's-complement signed value. -/
def signedFromLE (bytes : Nat → UInt8) (off n : Nat) : Int :=
  let u := readLEBytes bytes off n
  if u < 2 ^ (8 * n - 1) then (u : Int)
  else (u : Int) - ((2 ^ (8 * n) : Nat) : Int)

/-- A typed load at alignment `align` succeeds only when the target address is
aligned and the whole field is readable. -/
def loadLE (v : ByteView) (align off n : Nat) : Option Nat :=
  if (v.base + off) % align = 0 ∧ v.readableRange off n = true then
    some (readLEBytes v.bytes off n)
  else none

/-- A typed signed load at alignment `align`. -/
def loadLESigned (v : ByteView) (align off n : Nat) : Option Int :=
  match loadLE v align off n with
  | none => none
  | some u =>
      if u < 2 ^ (8 * n - 1) then some (u : Int)
      else some ((u : Int) - ((2 ^ (8 * n) : Nat) : Int))

/-- An optional pointer word; the null pointer is the zero word. -/
def optPtrOfWord (w : Nat) : Option Nat :=
  if w = 0 then none else some w

/-- An unaligned optional pointer field. -/
def loadOptPtr (v : ByteView) (align off : Nat) : Option (Option Nat) :=
  optPtrOfWord <$> loadLE v align off 8

theorem optPtrOfWord_eq_zero {w : Nat} (h : w = 0) : optPtrOfWord w = none := by
  simp [optPtrOfWord, h]

theorem optPtrOfWord_eq_some {w : Nat} (h : w ≠ 0) : optPtrOfWord w = some w := by
  simp [optPtrOfWord, h]

private theorem readableRange_sub (v : ByteView) {off len off' len' : Nat}
    (h : v.readableRange off len = true) (hlo : off ≤ off')
    (hhi : off' + len' ≤ off + len) :
    v.readableRange off' len' = true := by
  unfold ByteView.readableRange at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro k hk
  rw [List.mem_range] at hk
  have hkL : off' + k < off + len := by omega
  have hidx : off' + k = off + ((off' - off) + k) := by omega
  have hmem : (off' - off) + k < len := by omega
  have hres := h ((off' - off) + k) (List.mem_range.mpr hmem)
  simpa [hidx] using hres

private theorem mod_add_zero {a b m : Nat} (ha : a % m = 0) (hb : b % m = 0) :
    (a + b) % m = 0 := by
  rw [Nat.add_mod, ha, hb]
  simp

private theorem mod_of_dvd {a m d : Nat} (hd : d ∣ m) (h : a % m = 0) :
    a % d = 0 := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  rw [hk] at hc
  exact Nat.mod_eq_zero_of_dvd ⟨k * c, by rw [hc, Nat.mul_assoc]⟩

theorem loadLE_some_of {v : ByteView} {align off n : Nat}
    (halign : (v.base + off) % align = 0)
    (hread : v.readableRange off n = true) :
    loadLE v align off n = some (readLEBytes v.bytes off n) := by
  simp [loadLE, halign, hread]

theorem loadLESigned_some_of {v : ByteView} {align off n : Nat}
    (halign : (v.base + off) % align = 0)
    (hread : v.readableRange off n = true) :
    loadLESigned v align off n = some (signedFromLE v.bytes off n) := by
  unfold loadLESigned
  rw [loadLE_some_of halign hread]
  by_cases hlt : readLEBytes v.bytes off n < 2 ^ (8 * n - 1)
  · simp [signedFromLE, hlt]
  · simp [signedFromLE, hlt]

/-- The source `longTag` typed field load at byte offset 16, alignment 8. -/
def longTagByteSource (v : ByteView) : Option Nat :=
  loadLE v 8 16 8

/-- The layout-indexed `longTag` load at the pinned object size and pointer
width. -/
def longTagByteLayout (L : CpythonLayout) (v : ByteView) : Option Nat :=
  loadLE v L.pointerSize L.object.objectSize L.pointerSize

/-- The source `longTag` byte load agrees with the layout-indexed load, and
under readability its value is the layout model's little-endian word. -/
theorem longTag_byte_denotation (L : CpythonLayout) (hL : L.Assumptions)
    (v : ByteView) (hbase : v.base % 8 = 0) :
    longTagByteLayout L v = longTagByteSource v ∧
      (v.readableRange 16 8 = true →
        longTagByteSource v = some (longTagSource v.bytes)) := by
  obtain ⟨hObj, -, -, hLong, -, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, -, -, hObjSize⟩ := hObj
  obtain ⟨hTagOff, -, -, -, -, -, -, -, -, -, -⟩ := hLong
  have halign : (v.base + 16) % 8 = 0 := by
    have hb : v.base % 8 = 0 := hbase
    have h16 : (16 : Nat) % 8 = 0 := by decide
    exact mod_add_zero hb h16
  refine ⟨?_, ?_⟩
  · unfold longTagByteLayout longTagByteSource
    rw [hObjSize, hPtr]
  · intro hread
    unfold longTagByteSource
    rw [loadLE_some_of halign hread, readLEBytes_eight]
    exact congrArg some (by
      unfold longTagSource
      rfl)

/-- A returned digit-array pointer: offset from the object base and element
width, with the alignment of the original `@alignCast`. -/
structure DigitsRef where
  start : Nat
  elemSize : Nat
deriving Repr, DecidableEq

/-- The source `longDigits` pointer cast at byte offset 24, alignment 4. -/
def longDigitsByteSource (v : ByteView) : Option DigitsRef :=
  if (v.base + (16 + 8)) % 4 = 0 then
    some { start := 16 + 8, elemSize := 4 }
  else none

/-- The layout-indexed `longDigits` pointer cast at the pinned object size and
pointer width, aligned to the long digit width. -/
def longDigitsByteLayout (L : CpythonLayout) (v : ByteView) : Option DigitsRef :=
  let start := L.object.objectSize + L.pointerSize
  if (v.base + start) % L.long.digitSize = 0 then
    some { start := start, elemSize := L.long.digitSize }
  else none

/-- The source `longDigits` aligned pointer cast matches the layout-indexed
cast: offset 24, width 4, aligned whenever the object base is 8-byte aligned
(the source cast requires 4-byte alignment). -/
theorem longDigits_byte_denotation (L : CpythonLayout) (hL : L.Assumptions)
    (v : ByteView) (hbase : v.base % 8 = 0) :
    longDigitsByteLayout L v = longDigitsByteSource v ∧
      longDigitsByteSource v = some { start := 24, elemSize := 4 } := by
  obtain ⟨hObj, -, -, hLong, -, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, -, -, hObjSize⟩ := hObj
  obtain ⟨-, -, hDigitsOff, hDigitSize, -, -, -, -, -, -, -⟩ := hLong
  have halign : (v.base + (16 + 8)) % 4 = 0 := by
    have hb : v.base % 4 = 0 := by
      exact mod_of_dvd (show (4 : Nat) ∣ 8 by decide) hbase
    have h24 : ((16 + 8 : Nat)) % 4 = 0 := by decide
    exact mod_add_zero hb h24
  refine ⟨?_, ?_⟩
  · unfold longDigitsByteLayout longDigitsByteSource
    rw [hObjSize, hPtr, hDigitSize]
  · unfold longDigitsByteSource
    simp [halign]

/-- The source `unicodeSpan` reads typed header fields and unaligned cached
pair fields from the object's byte memory.  A failed read or an unrepresentable
negative ASCII length is a fault (`.error`); the source branch tree otherwise
returns the same span or interpreter fallback. -/
def unicodeSpanByteSource (v : ByteView) (asciiOff unitsOff : Nat)
    (fallback : Option SpanRef) : Except Unit (Option SpanRef) :=
  if asciiOff = 0 then .ok fallback
  else
    match loadLE v 4 32 4 with
    | none => .error ()
    | some state =>
        if (state &&& 32) ≠ 0 then
          if (state &&& 64) ≠ 0 then
            match loadLESigned v 8 16 8 with
            | none => .error ()
            | some len =>
                if 0 ≤ len then
                  .ok (some { start := asciiOff, length := len.toNat })
                else .error ()
          else if 2 * 8 ≤ unitsOff then
            match loadOptPtr v 1 (unitsOff - 8) with
            | none => .error ()
            | some none => .ok fallback
            | some (some p) =>
                match loadLESigned v 1 (unitsOff - 16) 8 with
                | none => .error ()
                | some clen =>
                    if 0 ≤ clen then
                      .ok (some { start := p, length := clen.toNat })
                    else .ok fallback
          else .ok fallback
        else .ok fallback

/-- The layout-indexed `unicodeSpan` byte reads: state and length at their
pinned offsets and widths, cached pair fields at `unitsOff - pointerSize` and
`unitsOff - 2 * pointerSize`, and the same source branch tree. -/
def unicodeSpanByteLayout (L : CpythonLayout) (v : ByteView)
    (asciiOff unitsOff : Nat) (fallback : Option SpanRef) :
    Except Unit (Option SpanRef) :=
  if asciiOff = 0 then .ok fallback
  else
    match loadLE v 4 L.unicode.stateOffset 4 with
    | none => .error ()
    | some state =>
        if (state &&& L.unicode.compactStateBit) ≠ 0 then
          if (state &&& L.unicode.asciiStateBit) ≠ 0 then
            match loadLESigned v L.pointerSize L.unicode.lengthOffset L.pointerSize with
            | none => .error ()
            | some len =>
                if 0 ≤ len then
                  .ok (some { start := asciiOff, length := len.toNat })
                else .error ()
          else if 2 * L.pointerSize ≤ unitsOff then
            match loadOptPtr v 1 (unitsOff - L.pointerSize) with
            | none => .error ()
            | some none => .ok fallback
            | some (some p) =>
                match loadLESigned v 1 (unitsOff - 2 * L.pointerSize) L.pointerSize with
                | none => .error ()
                | some clen =>
                    if 0 ≤ clen then
                      .ok (some { start := p, length := clen.toNat })
                    else .ok fallback
          else .ok fallback
        else .ok fallback

/-- The layout-indexed byte reads are the source reads under the pinned layout
assumptions. -/
theorem unicodeSpan_byte_layout_eq (L : CpythonLayout) (hL : L.Assumptions)
    (v : ByteView) (asciiOff unitsOff : Nat) (fallback : Option SpanRef) :
    unicodeSpanByteLayout L v asciiOff unitsOff fallback =
      unicodeSpanByteSource v asciiOff unitsOff fallback := by
  obtain ⟨-, -, -, -, hUni, -, -, -, hPtr, -⟩ := hL
  obtain ⟨hLen, -, hState, -, -, hAsciiBit, hCompactBit, -, -, -, -, -⟩ := hUni
  unfold unicodeSpanByteLayout unicodeSpanByteSource
  rw [hState, hLen, hPtr, hAsciiBit, hCompactBit]

/-- The source byte reads equal the abstract layout branch model under the
readability and alignment obligations. -/
theorem unicodeSpan_byte_model (v : ByteView)
    (hbase : v.base % 8 = 0)
    (hheader : v.readableRange 0 40 = true)
    (hunitsRead : ∀ unitsOff, 2 * 8 ≤ unitsOff →
      v.readableRange (unitsOff - 8) 8 = true ∧
        v.readableRange (unitsOff - 16) 8 = true)
    (hheadLen : 0 ≤ signedFromLE v.bytes 16 8)
    (asciiOff unitsOff : Nat) (fallback : Option SpanRef) :
    unicodeSpanByteSource v asciiOff unitsOff fallback =
      .ok (unicodeSpanSourceModel asciiOff unitsOff
        (readLEBytes v.bytes 32 4)
        (signedFromLE v.bytes 16 8).toNat
        (optPtrOfWord (readLEBytes v.bytes (unitsOff - 8) 8))
        (signedFromLE v.bytes (unitsOff - 16) 8)
        fallback) := by
  have hstateAlign : (v.base + 32) % 4 = 0 := by
    have hb : v.base % 4 = 0 :=
      mod_of_dvd (show (4 : Nat) ∣ 8 by decide) hbase
    exact mod_add_zero hb (by decide)
  have hlenAlign : (v.base + 16) % 8 = 0 := mod_add_zero hbase (by decide)
  have hstateRead : v.readableRange 32 4 = true :=
    readableRange_sub v hheader (by omega) (by omega)
  have hlenRead : v.readableRange 16 8 = true :=
    readableRange_sub v hheader (by omega) (by omega)
  have hstateLoad := loadLE_some_of (v := v) (align := 4) (off := 32) (n := 4)
    hstateAlign hstateRead
  unfold unicodeSpanByteSource
  unfold unicodeSpanSourceModel
  by_cases hzero : asciiOff = 0
  · simp only [if_pos hzero]
    simp [hzero]
  · rw [if_neg hzero]
    rw [hstateLoad]
    dsimp only
    by_cases hcompact : (readLEBytes v.bytes 32 4 &&& 32) ≠ 0
    · rw [if_pos hcompact]
      have houter : asciiOff ≠ 0 ∧ (readLEBytes v.bytes 32 4 &&& 32) ≠ 0 :=
        ⟨hzero, hcompact⟩
      simp only [if_pos houter]
      by_cases hascii : (readLEBytes v.bytes 32 4 &&& 64) ≠ 0
      · simp only [if_pos hascii]
        rw [loadLESigned_some_of (v := v) (align := 8) (off := 16) (n := 8)
          hlenAlign hlenRead]
        dsimp only
        simp only [if_pos hheadLen]
      · simp only [if_neg hascii]
        by_cases hunit : 2 * 8 ≤ unitsOff
        · simp only [if_pos hunit]
          have hreads := hunitsRead unitsOff hunit
          have hptrAlign : (v.base + (unitsOff - 8)) % 1 = 0 := by omega
          have hptrLoad := loadLE_some_of (v := v) (align := 1)
            (off := unitsOff - 8) (n := 8) hptrAlign hreads.1
          have hopt : loadOptPtr v 1 (unitsOff - 8) =
              some (optPtrOfWord (readLEBytes v.bytes (unitsOff - 8) 8)) := by
            simp [loadOptPtr, hptrLoad]
          rw [hopt]
          by_cases hptrZero : readLEBytes v.bytes (unitsOff - 8) 8 = 0
          · simp only [optPtrOfWord_eq_zero hptrZero]
          · simp only [optPtrOfWord_eq_some hptrZero]
            have hclenAlign : (v.base + (unitsOff - 16)) % 1 = 0 := by omega
            have hclenSigned := loadLESigned_some_of (v := v) (align := 1)
              (off := unitsOff - 16) (n := 8) hclenAlign hreads.2
            rw [hclenSigned]
            dsimp only
            by_cases hclenNonneg : 0 ≤ signedFromLE v.bytes (unitsOff - 16) 8
            · simp only [if_pos hclenNonneg]
            · simp only [if_neg hclenNonneg]
        · simp only [if_neg hunit]
    · have houter : ¬ (asciiOff ≠ 0 ∧ (readLEBytes v.bytes 32 4 &&& 32) ≠ 0) := by
        intro h; exact hcompact h.2
      simp only [if_neg hcompact, if_neg houter]

/-- Closed witnesses: an ASCII compact string reads at offset 40 with its length,
a compact non-ASCII cached string reads the cached pointer/length pair, a zero
ASCII offset falls back to the interpreter, and the long helpers name offsets
16 and 24. -/
theorem witness_layout_helpers :
    longTagSource (fun k => if k = 16 then 5 else 0) = 5 ∧
    longDigitsSourceOffset = 24 ∧
    unicodeSpanSourceModel 40 56 96 3 none 0 none =
      some { start := 40, length := 3 } ∧
    unicodeSpanSourceModel 40 56 32 2 (some 100) 4 none =
      some { start := 100, length := 4 } ∧
    unicodeSpanSourceModel 0 56 96 3 none 0 (some { start := 7, length := 1 }) =
      some { start := 7, length := 1 } := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold longTagSource readLEWord
  decide

#print axioms layoutSource_pin_shape
#print axioms longTag_source_denotation
#print axioms longDigits_source_denotation
#print axioms unicodeSpan_source_denotation
#print axioms unicodeSpan_field_offsets
#print axioms longTag_byte_denotation
#print axioms longDigits_byte_denotation
#print axioms unicodeSpan_byte_layout_eq
#print axioms unicodeSpan_byte_model
#print axioms witness_layout_helpers

end Zjson.CPython
