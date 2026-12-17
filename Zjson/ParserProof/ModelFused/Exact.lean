/-
# The exact-form pre-scan

The bounded pre-scan of `materializeInner`: a document of at most `tinyBound`
bytes whose whitespace-trimmed form is exactly `[]`, `{}`, `""`, `true`,
`false` or `null` becomes that value without the parser.  Every other input,
including a document whose trimmed form matches but whose length exceeds the
bound, returns `none` and falls through.
-/
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- Drop leading JSON whitespace. -/
def trimFront : List UInt8 → List UInt8
  | [] => []
  | b :: t => if IsSpaceB b then trimFront t else b :: t

/-- Drop trailing JSON whitespace. -/
def trimBack (l : List UInt8) : List UInt8 := (trimFront l.reverse).reverse

/-- The document's whitespace-trimmed byte list. -/
def trimmed (bs : Bytes) : List UInt8 := trimFront (trimBack bs.toList)

/-- The exact-form value of a bounded document, if it is one of the six forms. -/
def exactForm (bs : Bytes) : Option Value :=
  if bs.length ≤ tinyBound then
    match trimmed bs with
    | [0x5B, 0x5D] => some (.array [])
    | [0x7B, 0x7D] => some (.object [])
    | [0x22, 0x22] => some (.string [])
    | [0x74, 0x72, 0x75, 0x65] => some (.bool true)
    | [0x66, 0x61, 0x6C, 0x73, 0x65] => some (.bool false)
    | [0x6E, 0x75, 0x6C, 0x6C] => some .null
    | _ => none
  else none

end Zjson.ParserProof.ModelFused
