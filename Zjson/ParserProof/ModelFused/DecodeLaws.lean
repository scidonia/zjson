/-
# The reference codec is the valid-document relation

`Zjson.JsonCodec.decode` runs the vendor reference parser with limits derived
from the input's own length and then decodes the tape it returns.  The vendor's
`parseRef_sound` and `parseRef_complete` relate that parser to `ValidDocument`;
this module lifts them across the codec's outer match, so the codec's success is
exactly validity, and its failure (on the syntactic branches) is exactly
non-validity.

The completeness direction needs the two grammar bounds `ReferenceBounds`: the
codec's limits are the input length, and a valid document's depth and token
count are at most that length.  Soundness needs no such premise.
-/
import Zjson.ParserProof.ModelFused.CoreContracts
import LeanLLVM.JSON.Correct

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ### The two directions -/

/-- A successful reference decode yields a valid document.  This direction is
unconditional: the parser's soundness theorem makes no limit assumption, and the
outer match only discards the error branches. -/
theorem decode_sound (bs : Bytes) (v : Value)
    (h : Zjson.JsonCodec.decode bs = some v) : ValidDocument bs v := by
  unfold Zjson.JsonCodec.decode at h
  cases hp : parseBytes
      { maxInput := bs.length, maxDepth := bs.length, maxTokens := bs.length } bs with
  | ok t =>
      simp only [hp] at h
      obtain ⟨-, v', hv', hdt⟩ :=
        (parseRef_sound { maxInput := bs.length, maxDepth := bs.length, maxTokens := bs.length } bs).1 t hp
      rw [hdt] at h
      injection h with hveq
      rw [hveq] at hv'
      exact hv'
  | error e =>
      simp only [hp] at h
      exact absurd h (by simp)

/-- Every valid document that fits the codec's limits decodes to itself. -/
theorem decode_complete (hb : ReferenceBounds) (bs : Bytes) (v : Value)
    (h : ValidDocument bs v) : Zjson.JsonCodec.decode bs = some v := by
  obtain ⟨hdepth, htokens⟩ := hb bs v h
  obtain ⟨t, hok, -, hdt⟩ :=
    parseRef_complete
      { maxInput := bs.length, maxDepth := bs.length, maxTokens := bs.length }
      bs v h (Nat.le_refl bs.length) hdepth htokens
  unfold Zjson.JsonCodec.decode
  rw [hok]
  exact hdt

/-- Under the grammar bounds, the reference codec is the valid-document
relation. -/
theorem decode_iff_validDocument_of_bounds (hb : ReferenceBounds) : DecodeIff :=
  fun bs v => ⟨decode_sound bs v, decode_complete hb bs v⟩

/-- A non-valid document is never the result of a successful reference decode:
the contrapositive of the soundness direction. -/
theorem decode_none_of_not_valid (bs : Bytes) (v : Value)
    (h : ¬ ValidDocument bs v) : Zjson.JsonCodec.decode bs ≠ some v :=
  fun hdec => h (decode_sound bs v hdec)

/-- A byte-order mark is refused, and no value is produced. -/
theorem decode_bom_none :
    Zjson.JsonCodec.decode (ByteString.literal [0xEF, 0xBB, 0xBF]) = none :=
  Zjson.JsonCodec.witness_decode_bom

/-! ### Closed witnesses -/

/-- `true` decodes to the boolean value. -/
theorem witness_decode_true :
    Zjson.JsonCodec.decode (ByteString.literal [0x74, 0x72, 0x75, 0x65]) =
      some (.bool true) := by
  decide +kernel

/-- A leading-zero number is not valid JSON and the codec refuses it. -/
theorem witness_decode_leading_zero :
    Zjson.JsonCodec.decode (ByteString.literal [0x30, 0x31]) = none := by
  decide +kernel

/-- `[1]` decodes to a singleton array holding the number lexeme `1`. -/
theorem witness_decode_array :
    Zjson.JsonCodec.decode (ByteString.literal [0x5B, 0x31, 0x5D]) =
      some (.array [.number (ByteString.literal [0x31])]) := by
  decide +kernel

end Zjson.ParserProof.ModelFused

#print axioms Zjson.ParserProof.ModelFused.decode_sound
#print axioms Zjson.ParserProof.ModelFused.decode_complete
#print axioms Zjson.ParserProof.ModelFused.decode_iff_validDocument_of_bounds
#print axioms Zjson.ParserProof.ModelFused.decode_none_of_not_valid
#print axioms Zjson.ParserProof.ModelFused.decode_bom_none
#print axioms Zjson.ParserProof.ModelFused.witness_decode_true
#print axioms Zjson.ParserProof.ModelFused.witness_decode_leading_zero
#print axioms Zjson.ParserProof.ModelFused.witness_decode_array
