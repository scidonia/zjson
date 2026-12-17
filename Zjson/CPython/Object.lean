/-
The logical object universe the Zig translation units observe in CPython 3.12
storage: heap identities, the ten object-kind buckets, string and long payloads,
the denotation of an object, and the key-identity relation the dict invariant
uses.

This is a *logical* object model, not a model of the interpreter.  The CPython
interpreter's own correctness is external (X4).  The heap/refcount/ownership/
exception laws (C2) and the per-API contracts (C3) are separate items; this
module states no law and no heap transition.  It is also a separate storage
layer from `Zjson.Python`, the JSON materializer's denotation, which is
deliberately not imported.

`PyObject.keyEqual` has two deliberate limits.  Tuple key equality is `False`:
C1's key identity is heap-free, CPython tuple equality is recursive over item
denotations, and C3/C6 own `__eq__`.  The float branch is Lean's syntactic
`DecidableEq Float`, not CPython's NaN/`-0.0` rules; CPython key equality is
C3/C6's subject.

The universe is the nine used built-in kinds — None, bool, int, float, str,
bytes, list, tuple, dict — plus `other`, the exact-type refusal path.
Containers hold heap `ObjId`s, not nested values, so a container edge is a
heap reference.
-/
import LeanLLVM.JSON.Bytes

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON

/-- A heap identity: the key a container edge and an ownership set mention. -/
abbrev ObjId := Nat

/-- The ten object-kind buckets: the nine exact-type buckets the Zig dispatch
tests and the `other` refusal path.  These are buckets, not CPython type
objects. -/
inductive ObjKind where
  | none | bool | int | float | str | bytes | list | tuple | dict | other
deriving DecidableEq, Repr

/-- The type name the encoder prints on an exact-type refusal. -/
def ObjKind.typeName : ObjKind → String
  | .none => "NoneType" | .bool => "bool" | .int => "int" | .float => "float"
  | .str => "str" | .bytes => "bytes" | .list => "list" | .tuple => "tuple"
  | .dict => "dict" | .other => "object"

/-- The four compact-Unicode widths `PyUnicode_New(maxchar)` selects. -/
inductive StrKind where
  | ascii
  | latin1
  | bmp
  | ucs4
deriving DecidableEq, Repr

/-- A string is its code points; an embedded NUL stays visible as `0`. -/
structure PyStr where
  kind : StrKind
  codePoints : List Nat
deriving Repr, DecidableEq

/-- Code points in range, with the per-kind bound the `maxchar` policy fixes;
the `Bool` checker is the single source of truth, so a concrete string reduces
under `decide`. -/
def PyStr.wellFormedB (s : PyStr) : Bool :=
  s.codePoints.all (fun c => decide (c ≤ 0x10FFFF)) &&
  (match s.kind with
   | .ascii => s.codePoints.all (fun c => decide (c ≤ 0x7F))
   | .latin1 => s.codePoints.all (fun c => decide (c ≤ 0xFF))
   | .bmp => s.codePoints.all (fun c => decide (c ≤ 0xFFFF))
   | .ucs4 => true)

@[reducible] def PyStr.wellFormed (s : PyStr) : Prop := s.wellFormedB = true

/-- The producer policy: no unpaired surrogate is part of a scalar string.
Kept apart from `wellFormed` because the write path's UTF-8 decoder is what
guarantees it; C1 does not claim `wellFormed` implies it. -/
def PyStr.scalarOnlyB (s : PyStr) : Bool :=
  s.codePoints.all (fun c => decide (¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)))

@[reducible] def PyStr.scalarOnly (s : PyStr) : Prop := s.scalarOnlyB = true

/-- The sign half of CPython 3.12's tagged `PyLongObject`. -/
inductive LongSign where
  | negative
  | zero
  | positive
deriving DecidableEq, Repr

/-- Base-2³⁰ digits, little-endian, matching storage. -/
structure PyLong where
  sign : LongSign
  digits : List Nat
deriving Repr, DecidableEq

/-- The digit count the low tag word encodes. -/
def PyLong.count (n : PyLong) : Nat := n.digits.length

/-- Normalization the layout probe relies on: base-2³⁰ limbs, no most-
significant zero, `zero` exactly for the empty digit list.  The `Bool`
checker is the single source of truth, so a concrete long reduces under
`decide`. -/
def PyLong.wellFormedB (n : PyLong) : Bool :=
  n.digits.all (fun d => decide (d < 2 ^ 30)) &&
  (decide (n.sign = .zero) == decide (n.digits = [])) &&
  (decide (n.digits = []) || decide (n.digits.getLast? ≠ some 0))

@[reducible] def PyLong.wellFormed (n : PyLong) : Prop := n.wellFormedB = true

/-- The object universe.  Containers hold heap identities, not nested values.
`Repr` makes the tree printable.  The derived `DecidableEq` is *structural*
equality of the value tree, provided for witness computation only: it is not
Python equality and is never the key relation, which is `keyEqual`. -/
inductive PyObject where
  | none
  | bool (b : Bool)
  | int (n : PyLong)
  | float (f : Float)
  | str (s : PyStr)
  | bytes (b : Bytes)
  | list (items : List ObjId)
  | tuple (items : List ObjId)
  | dict (entries : List (ObjId × ObjId))
  | other (name : String)
deriving Repr, DecidableEq

/-- The bucket an object falls in. -/
def PyObject.kind : PyObject → ObjKind
  | .none => .none | .bool _ => .bool | .int _ => .int | .float _ => .float
  | .str _ => .str | .bytes _ => .bytes | .list _ => .list | .tuple _ => .tuple
  | .dict _ => .dict | .other _ => .other

/-- The heap references an object holds.  A dict yields keys and values. -/
def PyObject.children : PyObject → List ObjId
  | .list xs => xs | .tuple xs => xs | .dict es => es.flatMap (fun e => [e.1, e.2])
  | _ => []

/-- The dict entry list, empty for every other shape. -/
def PyObject.dictEntries : PyObject → List (ObjId × ObjId)
  | .dict es => es | _ => []

/-- Payload well-formedness; structural shapes add nothing at C1. -/
def PyObject.wellFormedB : PyObject → Bool
  | .none => true
  | .bool _ => true
  | .int n => n.wellFormedB
  | .float _ => true
  | .str s => s.wellFormedB
  | .bytes _ => true
  | .list _ => true
  | .tuple _ => true
  | .dict _ => true
  | .other _ => true

@[reducible] def PyObject.wellFormed (o : PyObject) : Prop := o.wellFormedB = true

/-- The model's key identity: code-point equality for `str`, byte-content
equality for `bytes`, sign+digit equality for normalized `int`, structural for
`none`/`bool`/`float`.  Tuple equality is deliberately `False` and float
equality is Lean's syntactic stand-in (see the module header). -/
def PyObject.keyEqualB : PyObject → PyObject → Bool
  | .none, .none => true
  | .bool a, .bool b => decide (a = b)
  | .int a, .int b => decide (a.sign = b.sign) && decide (a.digits = b.digits)
  | .float a, .float b => decide (a = b)
  | .str a, .str b => decide (a.codePoints = b.codePoints)
  | .bytes a, .bytes b => decide (a.data.toList = b.data.toList)
  | .tuple _, .tuple _ => false
  | _, _ => false

@[reducible] def PyObject.keyEqual (a b : PyObject) : Prop := a.keyEqualB b = true

end Zjson.CPython
