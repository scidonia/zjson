/-
The closed witnesses, exclusion witnesses and axiom census for the Python
object graph's JSON denotation.

One closed graph exercises every `Denote` constructor, sharing, and a `str` dict
key.  Its instances cover the graph invariants, the denotation, and the
encodability and round-trip chain; each exclusion has a negative witness beside
the positive control that shows the check fires before it is claimed absent; and
every declaration gets a `#print axioms` line.

The proofs are kernel-checked terms (`decide`, `rfl`, or small derivations); none
is an axiom and none delegates the decision to compiled code.
-/
import Zjson.CPython.PyJson

set_option autoImplicit false
-- The unfolded invariant conjunctions exceed the default instance-search size.
set_option synthInstance.maxSize 4096

open LeanLLVM.JSON
open ByteString

namespace Zjson.CPython

/-! ### Sample payloads -/

def jsonSampleFiniteFloat : Float := Float.ofModel (Float.Model.ofBits 0)

theorem witness_jsonSampleFiniteFloat : jsonSampleFiniteFloat.isFinite = true := by
  decide

/-- A legal (if semantically dull) renderer: `"0"` is an RFC number. -/
def jsonSampleFloatText : FloatText :=
  { render := fun _ => literal [0x30]
    rfc := fun _ _ => RfcNumber.pos (NumBody.plain IntPart.zero) }

def jsonSampleLong : PyLong := { sign := .positive, digits := [42] }
theorem witness_jsonSampleLong : jsonSampleLong.wellFormed := by
  decide

def jsonSampleStr : PyStr := { kind := .ascii, codePoints := [0x61] }
theorem witness_jsonSampleStr : jsonSampleStr.charsAllowed := by
  decide
theorem witness_jsonSampleStr_scalar : jsonSampleStr.scalarOnly :=
  PyStr.scalarOnly_of_charsAllowed witness_jsonSampleStr

def jsonSampleBytes : Bytes := literal [0x61]
theorem witness_jsonSampleBytes : PyJson.bytesCharsAllowedB jsonSampleBytes = true := by
  decide
theorem witness_jsonSampleLong_lexeme : PyLong.lexeme jsonSampleLong = literal [0x34, 0x32] := by
  simp [PyLong.lexeme, jsonSampleLong, PyLong.value, PyLong.limbValue, PyJson.decimalText,
    PyJson.decDigits, ByteString.empty_append]
  rw [ByteString.cons_append, ByteString.empty_append]
  rfl
theorem witness_decimalText_zero : PyJson.decimalText 0 = literal [0x30] := rfl

/-! ### The sample graph -/

@[reducible] def jsonSampleSingletons : Singletons := { none := 0, true := 1, false := 2 }

@[reducible] def jsonSampleHeap : Heap :=
  [ (0,  { obj := .none, refcnt := 1, immortal := true }),
    (1,  { obj := .bool true, refcnt := 1, immortal := true }),
    (2,  { obj := .bool false, refcnt := 1, immortal := true }),
    (3,  { obj := .int jsonSampleLong, refcnt := 1, immortal := false }),
    (4,  { obj := .float jsonSampleFiniteFloat, refcnt := 1, immortal := false }),
    (5,  { obj := .str jsonSampleStr, refcnt := 1, immortal := false }),
    (6,  { obj := .bytes jsonSampleBytes, refcnt := 1, immortal := false }),
    (7,  { obj := .str { kind := .ascii, codePoints := [0x6B] }, refcnt := 1, immortal := false }),
    (8,  { obj := .dict [(7, 3)], refcnt := 1, immortal := false }),
    (9,  { obj := .list [0, 1, 2, 3, 4, 3], refcnt := 1, immortal := false }),
    (10, { obj := .tuple [9, 8, 6, 5], refcnt := 1, immortal := false }) ]

def jsonSamplePyJson : PyJson :=
  { singletons := jsonSampleSingletons, heap := jsonSampleHeap, root := 10 }

def jsonSampleRank : ObjId → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3
  | 6 => 4 | 7 => 5 | 8 => 6 | 9 => 7 | 10 => 8 | _ => 0

theorem witness_jsonSampleRanked : jsonSampleHeap.Ranked :=
  ⟨jsonSampleRank, by decide⟩

/-! ### Per-node lookup and denotation facts -/

theorem jsonSample_lookup_0 :
    jsonSampleHeap.lookup 0 = some { obj := .none, refcnt := 1, immortal := true } := rfl
theorem jsonSample_lookup_1 :
    jsonSampleHeap.lookup 1 = some { obj := .bool true, refcnt := 1, immortal := true } := rfl
theorem jsonSample_lookup_2 :
    jsonSampleHeap.lookup 2 = some { obj := .bool false, refcnt := 1, immortal := true } := rfl
theorem jsonSample_lookup_3 :
    jsonSampleHeap.lookup 3 = some { obj := .int jsonSampleLong, refcnt := 1, immortal := false } := rfl
theorem jsonSample_lookup_4 :
    jsonSampleHeap.lookup 4 = some { obj := .float jsonSampleFiniteFloat, refcnt := 1, immortal := false } := rfl
theorem jsonSample_lookup_5 :
    jsonSampleHeap.lookup 5 = some { obj := .str jsonSampleStr, refcnt := 1, immortal := false } := rfl
theorem jsonSample_lookup_6 :
    jsonSampleHeap.lookup 6 = some { obj := .bytes jsonSampleBytes, refcnt := 1, immortal := false } := rfl
theorem jsonSample_lookup_7 :
    jsonSampleHeap.lookup 7 =
      some { obj := .str { kind := .ascii, codePoints := [0x6B] }, refcnt := 1,
             immortal := false } := rfl
theorem jsonSample_lookup_8 :
    jsonSampleHeap.lookup 8 = some { obj := .dict [(7, 3)], refcnt := 1, immortal := false } := rfl
theorem jsonSample_lookup_9 :
    jsonSampleHeap.lookup 9 =
      some { obj := .list [0, 1, 2, 3, 4, 3], refcnt := 1, immortal := false } := rfl
theorem jsonSample_lookup_10 :
    jsonSampleHeap.lookup 10 = some { obj := .tuple [9, 8, 6, 5], refcnt := 1, immortal := false } := rfl

theorem jsonSample_denotes_0 : jsonSampleHeap.denotes 0 .none :=
  Heap.denotes_lookup jsonSample_lookup_0 rfl
theorem jsonSample_denotes_1 : jsonSampleHeap.denotes 1 (.bool true) :=
  Heap.denotes_lookup jsonSample_lookup_1 rfl
theorem jsonSample_denotes_2 : jsonSampleHeap.denotes 2 (.bool false) :=
  Heap.denotes_lookup jsonSample_lookup_2 rfl
theorem jsonSample_denotes_3 : jsonSampleHeap.denotes 3 (.int jsonSampleLong) :=
  Heap.denotes_lookup jsonSample_lookup_3 rfl
theorem jsonSample_denotes_4 : jsonSampleHeap.denotes 4 (.float jsonSampleFiniteFloat) :=
  Heap.denotes_lookup jsonSample_lookup_4 rfl
theorem jsonSample_denotes_5 : jsonSampleHeap.denotes 5 (.str jsonSampleStr) :=
  Heap.denotes_lookup jsonSample_lookup_5 rfl
theorem jsonSample_denotes_6 : jsonSampleHeap.denotes 6 (.bytes jsonSampleBytes) :=
  Heap.denotes_lookup jsonSample_lookup_6 rfl
theorem jsonSample_denotes_7 :
    jsonSampleHeap.denotes 7 (.str { kind := .ascii, codePoints := [0x6B] }) :=
  Heap.denotes_lookup jsonSample_lookup_7 rfl
theorem jsonSample_denotes_8 : jsonSampleHeap.denotes 8 (.dict [(7, 3)]) :=
  Heap.denotes_lookup jsonSample_lookup_8 rfl
theorem jsonSample_denotes_9 : jsonSampleHeap.denotes 9 (.list [0, 1, 2, 3, 4, 3]) :=
  Heap.denotes_lookup jsonSample_lookup_9 rfl
theorem jsonSample_denotes_10 : jsonSampleHeap.denotes 10 (.tuple [9, 8, 6, 5]) :=
  Heap.denotes_lookup jsonSample_lookup_10 rfl

/-! ### The graph invariants -/

theorem witness_jsonSampleWellFormed : Heap.WellFormed jsonSampleSingletons jsonSampleHeap := by
  decide

theorem witness_jsonSampleGraphOk : jsonSamplePyJson.GraphOk :=
  { wellFormed := witness_jsonSampleWellFormed
    rootLive := by decide
    ranked := witness_jsonSampleRanked
    payloads := by decide
    dictKeys := by decide
    noOther := by decide }

theorem witness_jsonSampleCompact : jsonSampleHeap.Compact jsonSamplePyJson.root := by
  intro e he
  simp only [jsonSampleHeap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_9 (by decide))
        (Heap.Reaches.refl _))
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_9 (by decide))
        (Heap.Reaches.refl _))
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_9 (by decide))
        (Heap.Reaches.refl _))
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_9 (by decide))
        (Heap.Reaches.refl _))
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_9 (by decide))
        (Heap.Reaches.refl _))
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.refl _)
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.refl _)
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_8 (by decide))
        (Heap.Reaches.refl _))
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.refl _)
  · exact Heap.Reaches.head (Heap.edge_of_lookup jsonSample_lookup_10 (by decide))
      (Heap.Reaches.refl _)
  · exact Heap.Reaches.refl _

/-! ### The denoted value and its derivations -/

def jsonSampleValue : Value :=
  .array [ .array [ .null, .bool true, .bool false,
                     .number (PyLong.lexeme jsonSampleLong),
                     .number (jsonSampleFloatText.render jsonSampleFiniteFloat),
                     .number (PyLong.lexeme jsonSampleLong) ],
           .object [([0x6B], .number (PyLong.lexeme jsonSampleLong))],
           .string [0x61],
           .string [0x61] ]

theorem witness_jsonSampleDenote :
    Denote jsonSampleFloatText jsonSampleHeap jsonSamplePyJson.root jsonSampleValue := by
  refine Denote.tuple (jsonSample_denotes_10) ?_
  refine DenoteList.cons ?_ ?_
  · refine Denote.list (jsonSample_denotes_9) ?_
    refine DenoteList.cons (Denote.null (jsonSample_denotes_0)) ?_
    refine DenoteList.cons (Denote.bool (jsonSample_denotes_1)) ?_
    refine DenoteList.cons (Denote.bool (jsonSample_denotes_2)) ?_
    refine DenoteList.cons (Denote.int (jsonSample_denotes_3)) ?_
    refine DenoteList.cons (Denote.float (jsonSample_denotes_4)) ?_
    exact DenoteList.cons (Denote.int (jsonSample_denotes_3)) DenoteList.nil
  · refine DenoteList.cons ?_ ?_
    · exact Denote.dict (jsonSample_denotes_8)
        (DenoteMembers.cons (Denote.str (jsonSample_denotes_7))
          (Denote.int (jsonSample_denotes_3)) DenoteMembers.nil)
    · refine DenoteList.cons ?_ ?_
      · exact Denote.bytes (jsonSample_denotes_6) (by decide)
      · exact DenoteList.cons (Denote.str (jsonSample_denotes_5)) DenoteList.nil

theorem jsonSampleEncodable : Encodable jsonSampleFloatText jsonSamplePyJson jsonSampleValue :=
  ⟨witness_jsonSampleGraphOk, witness_jsonSampleDenote⟩

theorem witness_jsonSampleEncodable_json :
    Zjson.JsonCodec.Encodable jsonSampleValue :=
  jsonSampleEncodable.encodable

theorem witness_jsonSampleEncodable_unique {v : Value}
    (h : Encodable jsonSampleFloatText jsonSamplePyJson v) : v = jsonSampleValue :=
  (jsonSampleEncodable.deterministic h).symm

theorem witness_jsonSampleDecodeEncode :
    Zjson.JsonCodec.decode (Zjson.JsonCodec.encode jsonSampleValue) = some jsonSampleValue :=
  jsonSampleEncodable.decode_encode

theorem witness_jsonSampleDecodable :
    Decodable jsonSampleFloatText jsonSampleValue jsonSamplePyJson :=
  Decodable.ofEncodable jsonSampleEncodable witness_jsonSampleCompact

/-! ### UTF-8 decoder witnesses -/

theorem witness_utf8Decode_ascii : PyJson.utf8Decode (literal [0x61]) = some [0x61] := by
  decide
theorem witness_utf8Decode_two :
    PyJson.utf8Decode (literal [0xC2, 0xA3]) = some [0xA3] := by
  decide
theorem witness_utf8Decode_three :
    PyJson.utf8Decode (literal [0xE2, 0x98, 0x83]) = some [0x2603] := by
  decide
theorem witness_utf8Decode_four :
    PyJson.utf8Decode (literal [0xF0, 0x9F, 0x98, 0x80]) = some [0x1F600] := by
  decide
theorem witness_utf8Decode_sound : Utf8Chars (literal [0xC2, 0xA3]) :=
  PyJson.utf8Decode_sound witness_utf8Decode_two

/-! ### Exclusion witnesses -/

theorem witness_utf8_reject_ff : PyJson.utf8Decode (literal [0xFF]) = none := by
  decide
theorem witness_utf8_reject_c0 : PyJson.utf8Decode (literal [0xC0, 0x80]) = none := by
  decide
theorem witness_utf8_reject_e0 : PyJson.utf8Decode (literal [0xE0, 0x80, 0x80]) = none := by
  decide
theorem witness_utf8_reject_ed : PyJson.utf8Decode (literal [0xED, 0xA0, 0x80]) = none := by
  decide
theorem witness_utf8_reject_f4 : PyJson.utf8Decode (literal [0xF4, 0x90, 0x80, 0x80]) = none := by
  decide
theorem witness_invalidUtf8_rejected :
    PyJson.bytesCharsAllowedB (literal [0xFF]) = false := by
  decide

theorem witness_surrogate_rejected :
    PyStr.charsAllowedB { kind := .bmp, codePoints := [0xD800] } = false := by
  decide
theorem witness_noncharacter_rejected :
    PyStr.charsAllowedB { kind := .bmp, codePoints := [0xFFFE] } = false := by
  decide

theorem witness_inf_rejected : PyObject.jsonPayloadB (.float Float.inf) = false := by
  decide
theorem witness_nan_rejected : PyObject.jsonPayloadB (.float Float.nan) = false := by
  decide

def jsonSampleOtherHeap : Heap :=
  [(0, { obj := .other "x", refcnt := 1, immortal := false })]
theorem witness_other_rejected : jsonSampleOtherHeap.NoOther = false := by
  decide

def jsonSampleNonStrKeyHeap : Heap :=
  [(0, { obj := .int { sign := .positive, digits := [1] }, refcnt := 1, immortal := false }),
   (1, { obj := .dict [(0, 0)], refcnt := 1, immortal := false })]
theorem witness_nonStrKey_rejected : jsonSampleNonStrKeyHeap.DictKeysStr = false := by
  decide

def jsonSampleDupKeyHeap : Heap :=
  [(0, { obj := .str { kind := .ascii, codePoints := [0x6B] }, refcnt := 1, immortal := false }),
   (1, { obj := .str { kind := .ascii, codePoints := [0x6B] }, refcnt := 1, immortal := false }),
   (2, { obj := .dict [(0, 0), (1, 0)], refcnt := 1, immortal := false })]
theorem witness_dupKeys_rejected :
    jsonSampleDupKeyHeap.keysDistinct [(0, 0), (1, 0)] = false := by
  decide

def jsonSampleCycleHeap : Heap :=
  [(0, { obj := .list [0], refcnt := 1, immortal := false })]
theorem jsonSampleCycleEdge : jsonSampleCycleHeap.Edge 0 0 :=
  ⟨{ obj := .list [0], refcnt := 1, immortal := false }, rfl, by decide⟩
theorem witness_cycle_unranked : ¬ jsonSampleCycleHeap.Ranked :=
  fun hr => hr.no_selfEdge jsonSampleCycleEdge

/-! ### Axiom census -/

#print axioms Heap.denotes
#print axioms Heap.denotes_lookup
#print axioms Heap.denotes_functional
#print axioms Heap.row_mem_of_lookup
#print axioms Heap.live_of_row_mem
#print axioms Heap.RankedB
#print axioms Heap.Ranked
#print axioms Heap.Edge
#print axioms Heap.edge_of_lookup
#print axioms Heap.Reaches
#print axioms Heap.edge_rank_lt
#print axioms Heap.Reaches.rank_le
#print axioms Heap.Reaches.rank_lt
#print axioms Heap.Ranked.no_cycle
#print axioms Heap.Ranked.no_selfEdge
#print axioms Heap.Compact
#print axioms PyJson.utf8DecodeList
#print axioms PyJson.utf8Decode
#print axioms PyJson.utf8DecodeList_sound
#print axioms PyJson.utf8Decode_sound
#print axioms PyJson.utf8Decode_deterministic
#print axioms PyStr.charsAllowedB
#print axioms PyStr.charsAllowed
#print axioms PyStr.charsAllowed_codePoints
#print axioms PyStr.scalarOnly_of_charsAllowed
#print axioms PyJson.bytesCharsAllowedB
#print axioms PyJson.bytesCharsAllowed_decode
#print axioms PyLong.limbValue
#print axioms PyLong.value
#print axioms PyJson.decDigits
#print axioms PyJson.u8_le_ofNat_ofNat
#print axioms PyJson.isDigitB_ofNat_digit
#print axioms Digits.append
#print axioms Digits.toDigits0
#print axioms Digits0.append
#print axioms PyJson.decDigits_digits
#print axioms PyJson.decDigits_decomp
#print axioms PyJson.decDigits_head
#print axioms PyJson.decimalText
#print axioms PyLong.lexeme
#print axioms PyJson.intPart_decimalText
#print axioms PyLong.lexeme_rfcNumber
#print axioms FloatText
#print axioms PyJson
#print axioms PyObject.jsonPayloadB
#print axioms Heap.JsonPayloads
#print axioms Heap.NoOther
#print axioms Heap.DictKeysStr
#print axioms Heap.jsonPayload_of_lookup
#print axioms Heap.noOther_of_lookup
#print axioms Heap.dictKeysStr_of_lookup
#print axioms PyJson.GraphOk
#print axioms Denote
#print axioms DenoteList
#print axioms DenoteMembers
#print axioms Denote.deterministic
#print axioms DenoteList.deterministic
#print axioms DenoteMembers.deterministic
#print axioms Encodable
#print axioms Encodable.deterministic
#print axioms Denote.encodable
#print axioms DenoteList.encodable
#print axioms DenoteMembers.encodable
#print axioms Encodable.encodable
#print axioms Encodable.decode_encode
#print axioms Decodable
#print axioms Decodable.ofEncodable
#print axioms Decodable.reaches

#print axioms jsonSampleFiniteFloat
#print axioms witness_jsonSampleFiniteFloat
#print axioms jsonSampleFloatText
#print axioms jsonSampleLong
#print axioms witness_jsonSampleLong
#print axioms jsonSampleStr
#print axioms witness_jsonSampleStr
#print axioms witness_jsonSampleStr_scalar
#print axioms jsonSampleBytes
#print axioms witness_jsonSampleBytes
#print axioms witness_jsonSampleLong_lexeme
#print axioms witness_decimalText_zero
#print axioms jsonSampleSingletons
#print axioms jsonSampleHeap
#print axioms jsonSamplePyJson
#print axioms jsonSampleRank
#print axioms witness_jsonSampleRanked
#print axioms jsonSample_lookup_0
#print axioms jsonSample_lookup_1
#print axioms jsonSample_lookup_2
#print axioms jsonSample_lookup_3
#print axioms jsonSample_lookup_4
#print axioms jsonSample_lookup_5
#print axioms jsonSample_lookup_6
#print axioms jsonSample_lookup_7
#print axioms jsonSample_lookup_8
#print axioms jsonSample_lookup_9
#print axioms jsonSample_lookup_10
#print axioms jsonSample_denotes_0
#print axioms jsonSample_denotes_1
#print axioms jsonSample_denotes_2
#print axioms jsonSample_denotes_3
#print axioms jsonSample_denotes_4
#print axioms jsonSample_denotes_5
#print axioms jsonSample_denotes_6
#print axioms jsonSample_denotes_7
#print axioms jsonSample_denotes_8
#print axioms jsonSample_denotes_9
#print axioms jsonSample_denotes_10
#print axioms witness_jsonSampleWellFormed
#print axioms witness_jsonSampleGraphOk
#print axioms witness_jsonSampleCompact
#print axioms jsonSampleValue
#print axioms witness_jsonSampleDenote
#print axioms jsonSampleEncodable
#print axioms witness_jsonSampleEncodable_json
#print axioms witness_jsonSampleEncodable_unique
#print axioms witness_jsonSampleDecodeEncode
#print axioms witness_jsonSampleDecodable
#print axioms witness_utf8Decode_ascii
#print axioms witness_utf8Decode_two
#print axioms witness_utf8Decode_three
#print axioms witness_utf8Decode_four
#print axioms witness_utf8Decode_sound
#print axioms witness_utf8_reject_ff
#print axioms witness_utf8_reject_c0
#print axioms witness_utf8_reject_e0
#print axioms witness_utf8_reject_ed
#print axioms witness_utf8_reject_f4
#print axioms witness_invalidUtf8_rejected
#print axioms witness_surrogate_rejected
#print axioms witness_noncharacter_rejected
#print axioms witness_inf_rejected
#print axioms witness_nan_rejected
#print axioms jsonSampleOtherHeap
#print axioms witness_other_rejected
#print axioms jsonSampleNonStrKeyHeap
#print axioms witness_nonStrKey_rejected
#print axioms jsonSampleDupKeyHeap
#print axioms witness_dupKeys_rejected
#print axioms jsonSampleCycleHeap
#print axioms jsonSampleCycleEdge
#print axioms witness_cycle_unranked

end Zjson.CPython
