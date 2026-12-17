/-
# Python values of the JSON materializer

The value language the `zigolean_json.loads` materializer constructs, written
apart from CPython's storage so that the frozen mapping can be stated without
mentioning a reference count.  `PyValue` is the *denotation* of a returned
object, not the object: one Python object may be shared, while the denotation
only says what it currently looks like.

Three choices are deliberate.

* A string is its code points, not a Lean `String`.  The pinned parser refuses
  unpaired surrogate escapes and raw invalid UTF-8 before the builder runs, so
  every decodable string is scalar-only, but the model still keeps the code
  points so that an embedded NUL and the parser's noncharacter policy stay
  visible instead of being hidden by a UTF-8 round trip.
* An object is an ordered member list, not a map.  Duplicate decoded keys use
  the last value and keep the first insertion position, which is exactly what
  `PyDict.insert` does below.
* Integers are `Int` and floats are `Float`.  The mapping from a JSON number
  lexeme to one or the other, and the conversion failures, are frozen in the P0
  record; this module only fixes the two value constructors.

Nothing here is a theorem, and nothing here imports CPython.  The builder target
that consumes these values is `Zjson/Python/Target.lean`.
-/
import LeanLLVM.JSON.Parse

set_option autoImplicit false

namespace Zjson.Python

open LeanLLVM.JSON

/-! ### Strings -/

/-- A Python string as the sequence of code points it holds.  `0` is a legal
member (an embedded NUL), and the list is the value the string compares by. -/
structure PyStr where
  codePoints : List Nat
deriving DecidableEq, Repr

/-- The empty string. -/
def PyStr.empty : PyStr := ⟨[]⟩

/-- The string holding one code point. -/
def PyStr.singleton (c : Nat) : PyStr := ⟨[c]⟩

/-- Append two strings: the builder's result of joining a decoded key with a
later segment without an intermediate all-document buffer. -/
def PyStr.append (a b : PyStr) : PyStr := ⟨a.codePoints ++ b.codePoints⟩

/-! ### Values and dictionaries -/

mutual

/-- A Python dict's contents in insertion order.  A repeated key never appends a
second entry; `insert` replaces the value at the existing position. -/
structure PyDict where
  entries : List (PyStr × PyValue)
deriving Repr

/-- A Python value.  `dict` carries the ordered member list; `list` carries the
element sequence; `none`, `bool`, `int`, `float` and `str` are the scalar
constructors. -/
inductive PyValue where
  | none : PyValue
  | bool (b : Bool) : PyValue
  | int (n : Int) : PyValue
  | float (f : Float) : PyValue
  | str (s : PyStr) : PyValue
  | list (xs : List PyValue) : PyValue
  | dict (d : PyDict) : PyValue
deriving Repr

end

/-- The empty dict. -/
def PyDict.empty : PyDict := ⟨[]⟩

/-- The dict's membership test on decoded keys. -/
def PyDict.contains (d : PyDict) (k : PyStr) : Bool :=
  d.entries.any (fun e => decide (e.1 = k))

/-- Dict assignment: an existing key keeps its position and takes the new value;
a new key appends.  This is the semantic rule for duplicate JSON members. -/
def PyDict.insert (d : PyDict) (k : PyStr) (v : PyValue) : PyDict :=
  if d.contains k then
    ⟨d.entries.map (fun e => if e.1 = k then (e.1, v) else e)⟩
  else
    ⟨d.entries ++ [(k, v)]⟩

/-- The dict as a Python value. -/
def PyDict.toValue (d : PyDict) : PyValue := .dict d

/-- A list as a Python value. -/
def PyValue.ofList (xs : List PyValue) : PyValue := .list xs

/-- The number lexeme's syntax class: a '`.`', 'e' or 'E' in the source span makes
the value a float, otherwise it is an integer.  The parser has already fixed the
lexeme's grammar; this predicate only separates the two materializations, and it
is the same split frozen in the P0 record (`PyOS_string_to_double` versus
`PyLong_FromString`). -/
def numberHasFloatSyntax (lexeme : Bytes) : Bool :=
  lexeme.toList.any (fun b => b == 0x2E || b == 0x65 || b == 0x45)

end Zjson.Python
