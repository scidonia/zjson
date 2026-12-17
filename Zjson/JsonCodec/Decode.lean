import LeanLLVM.JSON.Bytes
import LeanLLVM.JSON.Spec
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Tape
import Zjson.JsonCodec.Value

set_option autoImplicit false

namespace Zjson.JsonCodec

open LeanLLVM.JSON
open ByteString

/-- The reference parse: the vendor parser with limits derived from the input, then
the tape decoder.  The limits cannot refuse a document that is valid before limits:
input length is checked with `>` against the input's own length, and depth/token
counts are bounded by the byte count.  A refusal yields `none`. -/
def decode (bs : Bytes) : Option Value :=
  match parseBytes
      ({ maxInput := bs.length, maxDepth := bs.length, maxTokens := bs.length } :
        Limits) bs with
  | .ok t => decodeTape t
  | .error _ => none

/-- A byte-order mark is refused, and no value is produced. -/
theorem witness_decode_bom :
    decode (literal [0xEF, 0xBB, 0xBF]) = none := by
  simp [decode, parseBytes, HasBOMB, ByteAtB] <;> decide
