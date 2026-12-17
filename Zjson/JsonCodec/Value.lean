import LeanLLVM.JSON.Bytes
import LeanLLVM.JSON.Spec

set_option autoImplicit false

namespace Zjson.JsonCodec

open LeanLLVM.JSON

/-! ### The supported subset

`Value` is the vendor carrier: strings are `List Nat` of code points, numbers keep
their source lexeme, objects keep order and duplicates.  `Encodable` is the
predicate the reference codec is specified for. -/

mutual

/-- The values with a canonical document: allowed code points in every string and
member name, an RFC 8259 number lexeme, and the same condition recursively. -/
def Encodable : Value → Prop
  | .null => True
  | .bool _ => True
  | .string cs => ∀ c ∈ cs, CharAllowed c
  | .number lex => RfcNumber lex
  | .array es => elemsEncodable es
  | .object ms => membersEncodable ms

/-- The array branch's list half. -/
def elemsEncodable : List Value → Prop
  | [] => True
  | v :: vs => Encodable v ∧ elemsEncodable vs

/-- The object branch's list half: member names are code-point lists under the
same character policy. -/
def membersEncodable : List (List Nat × Value) → Prop
  | [] => True
  | (k, v) :: ms => (∀ c ∈ k, CharAllowed c) ∧ Encodable v ∧ membersEncodable ms

end

/-- The canonical value form.  The canonical *byte* form is the graph of
`encode` (E2), so at the value level the predicate is the supported subset. -/
def CanonicalValue (v : Value) : Prop := Encodable v

/-- The definitional bridge the E4 statements use. -/
theorem canonicalValue_iff_encodable (v : Value) :
    CanonicalValue v ↔ Encodable v :=
  Iff.rfl

/-! ### Closed witnesses -/

/-- A nested value with no string or number part: the `True` conjuncts close by
`simp`. -/
theorem witness_nested :
    Encodable (.array [.null, .bool true, .array [.object []]]) := by
  simp [Encodable, elemsEncodable, membersEncodable]

/-- A string whose code points are all allowed; each `CharAllowed` closes by
`decide` through its instance in `LeanLLVM.JSON.Bytes`. -/
theorem witness_string_chars : Encodable (.string [0x61, 0x7A]) := by
  simp only [Encodable]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · decide
  rcases List.mem_cons.mp hc with rfl | hc
  · decide
  cases hc
