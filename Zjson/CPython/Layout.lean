/-
The CPython 3.12 x86-64 storage layouts the Zig code reads at fixed offsets,
the probe postconditions for the long/Unicode fast paths, the combined-table
gate, the bytes assumptions, and the pinned bundle.

Every offset and probe result is a `Nat` field or a `Prop` predicate; no layout
fact is an axiom.  The pinned bundle is the literal `CpythonLayout.pinned`, and
its `Assumptions` predicate is discharged by `decide`, not assumed.  The
`littleEndian` field records the split-refcount assumption.

This module states layouts and probe interfaces only.  Which layout a running
interpreter actually has is measured externally (C4); a failed probe leaves the
read path on `PyObject_Str`, and the C2/C3 laws are separate items.
-/
import Zjson.CPython.Object

set_option autoImplicit false

namespace Zjson.CPython

/-- `PyObject`: `ob_refcnt` at 0, `ob_type` at 8, 16 bytes. -/
structure PyObjectLayout where
  refcntOffset : Nat := 0
  refcntSize : Nat := 8
  typeOffset : Nat := 8
  typeSize : Nat := 8
  objectSize : Nat := 16
deriving Repr, DecidableEq

/-- The pin a `PyObjectLayout` must satisfy. -/
@[reducible] def PyObjectLayout.Assumptions (L : PyObjectLayout) : Prop :=
  L.refcntOffset = 0 ∧ L.refcntSize = 8 ∧ L.typeOffset = 8 ∧ L.typeSize = 8 ∧
  L.objectSize = 16

/-- `PyVarObject`: adds `ob_size` at 16, 24 bytes. -/
structure PyVarObjectLayout extends PyObjectLayout where
  sizeOffset : Nat := 16
  varObjectSize : Nat := 24
deriving Repr, DecidableEq

/-- The pin a `PyVarObjectLayout` must satisfy. -/
@[reducible] def PyVarObjectLayout.Assumptions (L : PyVarObjectLayout) : Prop :=
  L.toPyObjectLayout.Assumptions ∧ L.sizeOffset = 16 ∧ L.varObjectSize = 24

/-- `PyFloat`: `ob_fval` at 16, 24 bytes. -/
structure PyFloatLayout extends PyObjectLayout where
  valueOffset : Nat := 16
  floatObjectSize : Nat := 24
deriving Repr, DecidableEq

/-- The pin a `PyFloatLayout` must satisfy. -/
@[reducible] def PyFloatLayout.Assumptions (L : PyFloatLayout) : Prop :=
  L.toPyObjectLayout.Assumptions ∧ L.valueOffset = 16 ∧ L.floatObjectSize = 24

/-- Tagged `PyLongObject`: sign/count tag at 16, base-2³⁰ digits at 24. -/
structure PyLongLayout where
  tagOffset : Nat := 16
  tagSize : Nat := 8
  digitsOffset : Nat := 24
  digitSize : Nat := 4
  digitBase : Nat := 2 ^ 30
  signMask : Nat := 3
  signShift : Nat := 3
  positiveSign : Nat := 0
  negativeSign : Nat := 2
  zeroSign : Nat := 1
  zeroTag : Nat := 1
deriving Repr, DecidableEq

/-- The model-side tag encoding the probe checks: count in the high bits, sign
in the low two. -/
def PyLongLayout.tagOf (L : PyLongLayout) (n : PyLong) : Nat :=
  (n.count <<< L.signShift) ||| (match n.sign with
    | .positive => L.positiveSign | .negative => L.negativeSign | .zero => L.zeroSign)

/-- The pin a `PyLongLayout` must satisfy. -/
@[reducible] def PyLongLayout.Assumptions (L : PyLongLayout) : Prop :=
  L.tagOffset = 16 ∧ L.tagSize = 8 ∧ L.digitsOffset = 24 ∧ L.digitSize = 4 ∧
  L.digitBase = 2 ^ 30 ∧ L.signMask = 3 ∧ L.signShift = 3 ∧
  L.positiveSign = 0 ∧ L.negativeSign = 2 ∧ L.zeroSign = 1 ∧ L.zeroTag = 1

/-- The tags and first digits the `0`, `12345`, `-12345` probes read. -/
structure LongProbe where
  zeroTag : Nat
  positiveTag : Nat
  negativeTag : Nat
  zeroDigit : Nat
  positiveDigit : Nat
  negativeDigit : Nat
deriving Repr, DecidableEq

/-- The probe postcondition that enables the long fast path. -/
@[reducible] def LongProbe.Consistent (p : LongProbe) (L : PyLongLayout) : Prop :=
  p.zeroTag = L.zeroTag ∧ p.zeroDigit = 0 ∧
  p.positiveTag = ((1 : Nat) <<< L.signShift) ||| L.positiveSign ∧
  p.negativeTag = ((1 : Nat) <<< L.signShift) ||| L.negativeSign ∧
  p.positiveDigit = 12345 ∧ p.negativeDigit = 12345

/-- Compact Unicode: `PyASCIIObject` is 40 bytes, the compact non-ASCII header
56 bytes.  ASCII data begins at 40, or at 48 when the ASCII header carries a
trailing `wchar_t *`; compact non-ASCII code units begin at 56, with the cached
UTF-8 length/pointer at 40/48. -/
structure PyUnicodeLayout where
  lengthOffset : Nat := 16
  hashOffset : Nat := 24
  stateOffset : Nat := 32
  asciiHeaderSize : Nat := 40
  compactHeaderSize : Nat := 56
  asciiStateBit : Nat := 64
  compactStateBit : Nat := 32
  asciiDataOffset : Nat := 40
  asciiAltDataOffset : Nat := 48
  unitsDataOffset : Nat := 56
  utf8LengthOffset : Nat := 40
  utf8PointerOffset : Nat := 48
deriving Repr, DecidableEq

/-- The pin a `PyUnicodeLayout` must satisfy. -/
@[reducible] def PyUnicodeLayout.Assumptions (L : PyUnicodeLayout) : Prop :=
  L.lengthOffset = 16 ∧ L.hashOffset = 24 ∧ L.stateOffset = 32 ∧
  L.asciiHeaderSize = 40 ∧ L.compactHeaderSize = 56 ∧
  L.asciiStateBit = 64 ∧ L.compactStateBit = 32 ∧
  L.asciiDataOffset = 40 ∧ L.asciiAltDataOffset = 48 ∧ L.unitsDataOffset = 56 ∧
  L.utf8LengthOffset = 40 ∧ L.utf8PointerOffset = 48

/-- The `PyUnicode_New(maxchar)` width rule the write path implements. -/
def StrKind.ofMaxChar (maxChar : Nat) : StrKind :=
  if maxChar ≤ 0x7F then .ascii
  else if maxChar ≤ 0xFF then .latin1
  else if maxChar ≤ 0xFFFF then .bmp
  else .ucs4

/-- How the Unicode reader may proceed after its probes. -/
inductive UnicodeReadMode where
  | inPlace
  | viaInterpreter
deriving DecidableEq, Repr

/-- The measured ASCII and code-unit deltas. -/
structure UnicodeProbe where
  asciiDetected : Bool
  asciiOffset : Nat
  unitsDetected : Bool
  unitsOffset : Nat
deriving Repr, DecidableEq

/-- A fully detected probe selects the in-place read; any failure leaves the
interpreter path. -/
def UnicodeProbe.readMode (p : UnicodeProbe) : UnicodeReadMode :=
  if p.asciiDetected = true ∧ p.unitsDetected = true then .inPlace else .viaInterpreter

/-- The probe postcondition: the ASCII delta is the ASCII header's data offset
(40, or 48 with a trailing `wchar_t *`), the units delta is the compact units
offset, and a fully-detected probe selects the in-place read. -/
@[reducible] def UnicodeProbe.Consistent (p : UnicodeProbe) (L : PyUnicodeLayout) : Prop :=
  (p.asciiDetected = true →
      (p.asciiOffset = L.asciiDataOffset ∨ p.asciiOffset = L.asciiAltDataOffset)) ∧
  (p.unitsDetected = true → p.unitsOffset = L.unitsDataOffset) ∧
  (p.asciiDetected = true ∧ p.unitsDetected = true → p.readMode = .inPlace)

/-- List and tuple prefixes: `ob_size` at 16, items at 24; the list prefix is
32 bytes for the reader and 40 including `allocated`. -/
structure PySequenceLayout where
  sizeOffset : Nat := 16
  listItemsOffset : Nat := 24
  listPrefixSize : Nat := 32
  listFullSize : Nat := 40
  tupleItemsOffset : Nat := 24
deriving Repr, DecidableEq

/-- The pin a `PySequenceLayout` must satisfy. -/
@[reducible] def PySequenceLayout.Assumptions (L : PySequenceLayout) : Prop :=
  L.sizeOffset = 16 ∧ L.listItemsOffset = 24 ∧ L.listPrefixSize = 32 ∧
  L.listFullSize = 40 ∧ L.tupleItemsOffset = 24

/-- Dict layout: the 48-byte prefix, the keys object, entry sizes and the split
kind. -/
structure PyDictLayout where
  usedOffset : Nat := 16
  versionOffset : Nat := 24
  keysOffset : Nat := 32
  valuesOffset : Nat := 40
  dictPrefixSize : Nat := 48
  keysRefcntOffset : Nat := 0
  keysLog2SizeOffset : Nat := 8
  keysLog2IndexBytesOffset : Nat := 9
  keysKindOffset : Nat := 10
  keysVersionOffset : Nat := 12
  keysUsableOffset : Nat := 16
  keysNentriesOffset : Nat := 24
  keysIndicesOffset : Nat := 32
  generalEntrySize : Nat := 24
  unicodeEntrySize : Nat := 16
  splitKind : Nat := 2
deriving Repr, DecidableEq

/-- The pin a `PyDictLayout` must satisfy. -/
@[reducible] def PyDictLayout.Assumptions (L : PyDictLayout) : Prop :=
  L.usedOffset = 16 ∧ L.versionOffset = 24 ∧ L.keysOffset = 32 ∧ L.valuesOffset = 40 ∧
  L.dictPrefixSize = 48 ∧ L.keysRefcntOffset = 0 ∧ L.keysLog2SizeOffset = 8 ∧
  L.keysLog2IndexBytesOffset = 9 ∧ L.keysKindOffset = 10 ∧ L.keysVersionOffset = 12 ∧
  L.keysUsableOffset = 16 ∧ L.keysNentriesOffset = 24 ∧ L.keysIndicesOffset = 32 ∧
  L.generalEntrySize = 24 ∧ L.unicodeEntrySize = 16 ∧ L.splitKind = 2

/-- What the in-place dict walker measured before it may proceed. -/
structure DictTableGate where
  combined : Bool
  kind : Nat
  log2IndexBytes : Nat
  nentries : Int
  valuesPresent : Bool
deriving Repr, DecidableEq

/-- The walker gate: combined table, not split, at least 8 index bytes, a
non-negative entry count, and no separate values array. -/
@[reducible] def DictTableGate.Accepts (g : DictTableGate) (L : PyDictLayout) : Prop :=
  g.combined = true ∧ g.kind ≠ L.splitKind ∧ 3 ≤ g.log2IndexBytes ∧
  0 ≤ g.nentries ∧ g.valuesPresent = false

/-- The three bytes structural facts C3's bytes contract must carry. -/
structure PyBytesAssumptions where
  writableFromNull : Bool := true
  resizeInPlace : Bool := true
  resizeDestroysOnFailure : Bool := true
deriving Repr, DecidableEq

/-- The pin the bytes assumptions must satisfy. -/
@[reducible] def PyBytesAssumptions.Holds (b : PyBytesAssumptions) : Prop :=
  b.writableFromNull = true ∧ b.resizeInPlace = true ∧ b.resizeDestroysOnFailure = true

/-- One bundle naming every layout the ABI reads. -/
structure CpythonLayout where
  object : PyObjectLayout := {}
  varObject : PyVarObjectLayout := {}
  float : PyFloatLayout := {}
  long : PyLongLayout := {}
  unicode : PyUnicodeLayout := {}
  sequence : PySequenceLayout := {}
  dict : PyDictLayout := {}
  bytes : PyBytesAssumptions := {}
  pointerSize : Nat := 8
  littleEndian : Bool := true
deriving Repr, DecidableEq

/-- The pinned CPython 3.12 x86-64 instance. -/
def CpythonLayout.pinned : CpythonLayout := {}

/-- The joint pin a measured `CpythonLayout` must satisfy. -/
@[reducible] def CpythonLayout.Assumptions (L : CpythonLayout) : Prop :=
  L.object.Assumptions ∧ L.varObject.Assumptions ∧ L.float.Assumptions ∧
  L.long.Assumptions ∧ L.unicode.Assumptions ∧ L.sequence.Assumptions ∧
  L.dict.Assumptions ∧ L.bytes.Holds ∧ L.pointerSize = 8 ∧ L.littleEndian = true

end Zjson.CPython
