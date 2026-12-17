/-
# The entry point

The extension's entry order: a byte-order mark is refused first, then the exact
tiny forms, then the bounded tiny builder, then the single pass.  The pure entry
never produces a construction or allocator status; those belong to the
extension's build step, not to the document verdict.
-/
import Zjson.ParserProof.ModelFused.Fused
import Zjson.ParserProof.ModelFused.Exact
import Zjson.ParserProof.ModelFused.Tiny

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- `d + 1` nested empty arrays: `[]`, `[[]]`, `[[[]]]`, … -/
def nestedArray : Nat → Value
  | 0 => .array []
  | d + 1 => .array [nestedArray d]

/-- `d + 1` opens followed by `d + 1` closes. -/
def nestedDoc (d : Nat) : Bytes :=
  ByteString.literal
    (List.replicate (d + 1) (0x5B : UInt8) ++
      List.replicate (d + 1) (0x5D : UInt8))

/-- The fused entry, before construction. -/
def entry (bs : Bytes) : Outcome :=
  if HasBOMB bs then .invalid ⟨.byteOrderMark, 0⟩
  else
    match exactForm bs with
    | some v => .ok v
    | none =>
        match tinyAccept bs with
        | some v => .ok v
        | none => fusedParse bs

end Zjson.ParserProof.ModelFused
