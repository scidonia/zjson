/-
# Defined-body differential rows

The nineteen defined-body rows the native check drives both the Lean model and
the pinned C validator over: the document bytes, the span's quote and close, the
body-scoped escape table, the pinned validator's expected `ret`/`reason`/`off`/
`xj`, and the model's answer.

Every row's expected answer is asserted against `bodyVerdict` here, and the
table column is asserted against `specialPositions`, so the model and the table
cannot drift apart. `checks/Emit.lean` prints the rows for the native harness,
which re-derives the C side and compares it with both columns.

The two malformed-`\u` rows `bad_uchar_hex` and `paired_bad_uchar_hex` are the
rows where the model follows the pinned C while the reference scanner differs
(`divergence_uchar_badHex`, `divergence_pair_badHex` in `RefusalShape.lean`).
The joined-pair noncharacter row `pair_noncharacter` is where both the model and
the C refuse at the second table entry.
-/
import Zjson.ParserProof.StringBody.Oracle

namespace Zjson.ParserProof.StringBody

/-- The model's result code: `1` accepts, `0` refuses. -/
def modelRet (doc : List Nat) (quote close : Nat) : Nat :=
  match bodyVerdict doc quote close with
  | none => 1
  | some _ => 0

/-- The model's refusal reason code, absent on acceptance. -/
def modelReason (doc : List Nat) (quote close : Nat) : Option Nat :=
  (bodyVerdict doc quote close).map (fun p => p.1.toCInt)

/-- The model's refusal offset, absent on acceptance. -/
def modelOff (doc : List Nat) (quote close : Nat) : Option Nat :=
  (bodyVerdict doc quote close).map (fun p => p.2)

/-- One defined-body row: the input, the pinned validator's expected
observation, and the table the caller supplies. -/
structure Row where
  /-- The row's name, shared with the C harness's report. -/
  name : String
  /-- The document bytes. -/
  doc : List Nat
  /-- The opening quote's position. -/
  quote : Nat
  /-- The closing quote's position. -/
  close : Nat
  /-- The body-scoped escape-table entries. -/
  xp : List Nat
  /-- The pinned validator's `ret`. -/
  ret : Nat
  /-- The pinned validator's `reason`, absent on acceptance. -/
  reason : Option Nat
  /-- The pinned validator's `off`, absent on acceptance. -/
  off : Option Nat
  /-- The pinned validator's `xj` after the call. -/
  xj : Nat
deriving Repr

/-- The defined-body table. -/
def rows : List Row :=
  [ { name := "plain", doc := [0x22, 0x61, 0x62, 0x63, 0x22],
      quote := 0, close := 4, xp := [], ret := 1, reason := none, off := none, xj := 0 }
  , { name := "empty", doc := [0x22, 0x22],
      quote := 0, close := 1, xp := [], ret := 1, reason := none, off := none, xj := 0 }
  , { name := "escaped_quote", doc := [0x22, 0x61, 0x5C, 0x22, 0x62, 0x22],
      quote := 0, close := 5, xp := [2], ret := 1, reason := none, off := none, xj := 1 }
  , { name := "escaped_simple", doc := [0x22, 0x5C, 0x6E, 0x22],
      quote := 0, close := 3, xp := [1], ret := 1, reason := none, off := none, xj := 1 }
  , { name := "uchar_ascii",
      doc := [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22],
      quote := 0, close := 7, xp := [1], ret := 1, reason := none, off := none, xj := 1 }
  , { name := "uchar_pair",
      doc := [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
              0x5C, 0x75, 0x44, 0x45, 0x30, 0x30, 0x22],
      quote := 0, close := 13, xp := [1, 7], ret := 1, reason := none, off := none, xj := 2 }
  , { name := "uchar_nul", doc := [0x22, 0x5C, 0x75, 0x30, 0x30, 0x30, 0x30, 0x22],
      quote := 0, close := 7, xp := [1], ret := 1, reason := none, off := none, xj := 1 }
  , { name := "byte_7f", doc := [0x22, 0x61, 0x7F, 0x22],
      quote := 0, close := 3, xp := [], ret := 1, reason := none, off := none, xj := 0 }
  , { name := "bad_escape", doc := [0x22, 0x61, 0x5C, 0x71, 0x22],
      quote := 0, close := 4, xp := [2], ret := 0, reason := some 6, off := some 2, xj := 1 }
  , { name := "control", doc := [0x22, 0x61, 0x01, 0x62, 0x22],
      quote := 0, close := 4, xp := [2], ret := 0, reason := some 9, off := some 2, xj := 1 }
  , { name := "lone_high", doc := [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22],
      quote := 0, close := 7, xp := [1], ret := 0, reason := some 8, off := some 1, xj := 1 }
  , { name := "lone_low", doc := [0x22, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30, 0x22],
      quote := 0, close := 7, xp := [1], ret := 0, reason := some 8, off := some 1, xj := 1 }
  , { name := "noncharacter_ffff",
      doc := [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x45, 0x22],
      quote := 0, close := 7, xp := [1], ret := 0, reason := some 16, off := some 1, xj := 1 }
  , { name := "noncharacter_fdd0",
      doc := [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22],
      quote := 0, close := 7, xp := [1], ret := 0, reason := some 16, off := some 1, xj := 1 }
  , { name := "paired_bad_low",
      doc := [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
              0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22],
      quote := 0, close := 13, xp := [1, 7], ret := 0, reason := some 8, off := some 1, xj := 1 }
  , { name := "pair_noncharacter",
      doc := [0x22, 0x5C, 0x75, 0x44, 0x42, 0x46, 0x46,
              0x5C, 0x75, 0x44, 0x46, 0x46, 0x46, 0x22],
      quote := 0, close := 13, xp := [1, 7], ret := 0, reason := some 16, off := some 1,
      xj := 2 }
  , { name := "bad_uchar_hex",
      doc := [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22],
      quote := 0, close := 7, xp := [1], ret := 0, reason := some 6, off := some 1, xj := 1 }
  , { name := "paired_bad_uchar_hex",
      doc := [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
              0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22],
      quote := 0, close := 13, xp := [1, 7], ret := 0, reason := some 8, off := some 1, xj := 1 }
  , { name := "trailing_backslash", doc := [0x22, 0x61, 0x5C, 0x22],
      quote := 0, close := 3, xp := [2], ret := 0, reason := some 6, off := some 2, xj := 1 }
  ]

/-- The model's answer agrees with every row's expected pinned answer. -/
theorem rows_model_agree :
    rows.all (fun r =>
      modelRet r.doc r.quote r.close == r.ret &&
      modelReason r.doc r.quote r.close == r.reason &&
      modelOff r.doc r.quote r.close == r.off) = true := by
  decide

/-- The table column is exactly the body-scoped escape list. -/
theorem rows_table_agree :
    rows.all (fun r => specialPositions r.doc r.quote r.close == r.xp) = true := by
  decide

/-- The table has the nineteen defined-body rows. -/
theorem rows_length : rows.length = 19 := by
  decide

#print axioms rows_model_agree
#print axioms rows_table_agree
#print axioms rows_length

end Zjson.ParserProof.StringBody
