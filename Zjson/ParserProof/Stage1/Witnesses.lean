/-
# Stage-1 witnesses: the model on pinned documents

Each row is a concrete kernel check of `entryArray` against a value computed by
hand from the byte-level entry rule.  The rows span every entry class — literal,
truncated literal, trailing byte, two scalars, string, unterminated string,
array, object, truncated array, malformed object — and the empty and
all-whitespace documents.  Every expected list has `n + 8` entries and is
exactly the real positions followed by `n`s.

The checks use `decide` on the filter form, so the pinned mask pipeline
(`stage1Word`, `positionsOf`) and the byte rule (`docEntry`) are both reduced by
the kernel; no external evaluator is consulted.
-/
import Zjson.ParserProof.Stage1.Filter

set_option autoImplicit false

namespace Zjson.ParserProof.Stage1

theorem witness_empty :
    entryArray [] 0 = [0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [entryArray_eq_filter [] 0 (by decide)]
  decide
#print axioms witness_empty

theorem witness_spaces :
    entryArray [0x20, 0x20] 2 = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by
  rw [entryArray_eq_filter [0x20, 0x20] 2 (by decide)]
  decide
#print axioms witness_spaces

theorem witness_literal :
    entryArray [0x74, 0x72, 0x75, 0x65] 4 =
      [0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] := by
  rw [entryArray_eq_filter [0x74, 0x72, 0x75, 0x65] 4 (by decide)]
  decide
#print axioms witness_literal

theorem witness_literal_truncated :
    entryArray [0x74, 0x72, 0x75] 3 =
      [0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
  rw [entryArray_eq_filter [0x74, 0x72, 0x75] 3 (by decide)]
  decide
#print axioms witness_literal_truncated

theorem witness_literal_trailing :
    entryArray [0x74, 0x72, 0x75, 0x65, 0x78] 5 =
      [0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] := by
  rw [entryArray_eq_filter [0x74, 0x72, 0x75, 0x65, 0x78] 5 (by decide)]
  decide
#print axioms witness_literal_trailing

theorem witness_two_scalars :
    entryArray [0x31, 0x20, 0x32] 3 =
      [0, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
  rw [entryArray_eq_filter [0x31, 0x20, 0x32] 3 (by decide)]
  decide
#print axioms witness_two_scalars

theorem witness_string :
    entryArray [0x22, 0x61, 0x62, 0x63, 0x22] 5 =
      [0, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] := by
  rw [entryArray_eq_filter [0x22, 0x61, 0x62, 0x63, 0x22] 5 (by decide)]
  decide
#print axioms witness_string

theorem witness_string_unterminated :
    entryArray [0x22, 0x61, 0x62, 0x63] 4 =
      [0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] := by
  rw [entryArray_eq_filter [0x22, 0x61, 0x62, 0x63] 4 (by decide)]
  decide
#print axioms witness_string_unterminated

theorem witness_array :
    entryArray [0x5B, 0x30, 0x5D] 3 =
      [0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by
  rw [entryArray_eq_filter [0x5B, 0x30, 0x5D] 3 (by decide)]
  decide
#print axioms witness_array

theorem witness_object :
    entryArray [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D] 7 =
      [0, 1, 3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7] := by
  rw [entryArray_eq_filter [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D] 7 (by decide)]
  decide
#print axioms witness_object

theorem witness_array_truncated :
    entryArray [0x5B, 0x30] 2 =
      [0, 1, 2, 2, 2, 2, 2, 2, 2, 2] := by
  rw [entryArray_eq_filter [0x5B, 0x30] 2 (by decide)]
  decide
#print axioms witness_array_truncated

theorem witness_object_malformed :
    entryArray [0x7B, 0x22, 0x61, 0x22, 0x20, 0x31, 0x7D] 7 =
      [0, 1, 3, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] := by
  rw [entryArray_eq_filter [0x7B, 0x22, 0x61, 0x22, 0x20, 0x31, 0x7D] 7 (by decide)]
  decide
#print axioms witness_object_malformed

end Zjson.ParserProof.Stage1
