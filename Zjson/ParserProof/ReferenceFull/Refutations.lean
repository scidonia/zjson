/-
# Refutations: the old exact-error maps fail on the staged domain

The fuel bound is `ModelFull.machineFuel`; this module defines no local bound.
The facts below are concrete kernel facts about the reference parser and
the old entry-count fuel; that old value is the insufficiency witness and
records why the exact-error claims are false. No exact-error agreement theorem
is stated here.

The withdrawn exact claim mapped the model's rejection error onto the
reference's as though both shared one reason/offset rule. The documents below
refute that on the staged entry array (`ep = entryArray doc n`), with kernel
equalities only — the reference parser is well-founded, so `decide` cannot be
used but `with_unfolding_all rfl` / `decide +kernel` reduce it.

Each comparison is a mismatch witness, not a reason/offset agreement claim; the
class-level agreement is stated in `Agreement.lean`.

| document | model | reference |
|---|---|---|
| `truex` | `.badLiteral 4` | `.trailingData 4` |
| `1x` | `.badNumber 1` | `.trailingData 1` |
| empty | `.unexpectedByte 0` | `.unexpectedEnd 0` |
| `"  "` | `.unexpectedByte 2` | `.unexpectedEnd 2` |
| `01` | `.badNumber 1` | `.badNumber 0` |
| `[1` | `.expectedComma 2` | `.expectedCloseBracket 2` |
| 129 × `[` | `.invalid .unexpectedByte 0` | `.error .depthExceeded` |

The last row is the old entry-count fuel's red: that fuel reports
`.invalid .unexpectedByte 0` where the reference reports `.depthExceeded`, and
`ModelFull.Depth.old_fuel_129_truncates` pins it. On the settled machine the
same document returns the matching limit rejection
(`.limit/.depthExceeded/128` against `.error .depthExceeded`), witnessed by
`fuel_fixed_129_limit` below.
-/
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Stage1.StageContract
import Zjson.ParserProof.Agreement.Defs
import LeanLLVM.JSON.Parse

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1

/-! ## Witness states -/

/-- The witness state: empty tape, the document mirrored into the window,
capacity `Limits.default.maxTokens`. -/
def refState (doc : List Nat) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

/-- The witness input: the policy-free configuration, the producer entry array,
depth limit `128`, empty escape list. -/
def refInput (doc : List Nat) (n : Nat) : EntryInput where
  cfg := cfgNopol
  base := { n := n, ep := entryArray doc n, xp := [], nxp := 0, depthLimit := 128 }

/-! ## Reference outcomes -/

/-- `truex`: reference accepts `true`, rejects the trailing `x` at `4`. -/
theorem ref_truex : parseBytes Limits.default (bytesOf [0x74, 0x72, 0x75, 0x65, 0x78]) =
    .error (.invalid (.trailingData 4)) := by
  with_unfolding_all rfl

/-- `1x`: reference accepts `1`, rejects the trailing `x` at `1`. -/
theorem ref_1x : parseBytes Limits.default (bytesOf [0x31, 0x78]) =
    .error (.invalid (.trailingData 1)) := by
  with_unfolding_all rfl

/-- Empty input: reference rejects `unexpectedEnd 0`. -/
theorem ref_empty : parseBytes Limits.default (bytesOf []) =
    .error (.invalid (.unexpectedEnd 0)) := by
  with_unfolding_all rfl

/-- Whitespace only: reference rejects `unexpectedEnd 2`. -/
theorem ref_whitespace : parseBytes Limits.default (bytesOf [0x20, 0x20]) =
    .error (.invalid (.unexpectedEnd 2)) := by
  with_unfolding_all rfl

/-- `01`: reference rejects `badNumber` at the run's start `0`. -/
theorem ref_01 : parseBytes Limits.default (bytesOf [0x30, 0x31]) =
    .error (.invalid (.badNumber 0)) := by
  with_unfolding_all rfl

/-- `[1`: reference reaches the missing close at `2`. -/
theorem ref_array_missing_close : parseBytes Limits.default (bytesOf [0x5B, 0x31]) =
    .error (.invalid (.expectedCloseBracket 2)) := by
  with_unfolding_all rfl

/-- 129 nested opens: reference rejects the depth limit. -/
theorem ref_depth_exceeded :
    parseBytes Limits.default (bytesOf (List.replicate 129 0x5B)) = .error .depthExceeded := by
  decide +kernel

/-! ## Model outcomes -/

/-- `truex`: the model rejects `.badLiteral 4`. -/
theorem model_truex :
    (walkFull (refInput [0x74, 0x72, 0x75, 0x65, 0x78] 5)
      (refState [0x74, 0x72, 0x75, 0x65, 0x78])).state.error =
      some ⟨.invalid, .badLiteral, 4⟩ := by
  with_unfolding_all rfl

/-- `1x`: the model rejects `.badNumber 1`. -/
theorem model_1x :
    (walkFull (refInput [0x31, 0x78] 2) (refState [0x31, 0x78])).state.error =
      some ⟨.invalid, .badNumber, 1⟩ := by
  decide +kernel

/-- Empty input: the model rejects `.unexpectedByte 0`. -/
theorem model_empty :
    (walkFull (refInput [] 0) (refState [])).state.error =
      some ⟨.invalid, .unexpectedByte, 0⟩ := by
  with_unfolding_all rfl

/-- Whitespace only: the model rejects `.unexpectedByte 2` (the staged first
entry is the end of the skip). -/
theorem model_whitespace :
    (walkFull (refInput [0x20, 0x20] 2) (refState [0x20, 0x20])).state.error =
      some ⟨.invalid, .unexpectedByte, 2⟩ := by
  with_unfolding_all rfl

/-- `01`: the model rejects `.badNumber 1` (the grammar index added to the
start). -/
theorem model_01 :
    (walkFull (refInput [0x30, 0x31] 2) (refState [0x30, 0x31])).state.error =
      some ⟨.invalid, .badNumber, 1⟩ := by
  with_unfolding_all rfl

/-- `[1`: the model's after-value reports `.expectedComma 2`. -/
theorem model_array_missing_close :
    (walkFull (refInput [0x5B, 0x31] 2) (refState [0x5B, 0x31])).state.error =
      some ⟨.invalid, .expectedComma, 2⟩ := by
  with_unfolding_all rfl

/-! ## The refutations -/

/-- Same offset, different reason: no reason-preserving exact map identifies the
two rejections of `truex`. -/
theorem truex_errors_differ :
    (walkFull (refInput [0x74, 0x72, 0x75, 0x65, 0x78] 5)
      (refState [0x74, 0x72, 0x75, 0x65, 0x78])).state.error =
      some ⟨.invalid, .badLiteral, 4⟩ ∧
    parseBytes Limits.default (bytesOf [0x74, 0x72, 0x75, 0x65, 0x78]) =
      .error (.invalid (.trailingData 4)) :=
  ⟨model_truex, ref_truex⟩

/-- `1x`: model `.badNumber 1`, reference `.trailingData 1`. -/
theorem oneX_errors_differ :
    (walkFull (refInput [0x31, 0x78] 2) (refState [0x31, 0x78])).state.error =
      some ⟨.invalid, .badNumber, 1⟩ ∧
    parseBytes Limits.default (bytesOf [0x31, 0x78]) =
      .error (.invalid (.trailingData 1)) :=
  ⟨model_1x, ref_1x⟩

/-- Same reason, different offset: `01` is `.badNumber` on both sides, offsets
`1` (model) and `0` (reference). -/
theorem zeroOne_offsets_differ :
    (walkFull (refInput [0x30, 0x31] 2) (refState [0x30, 0x31])).state.error =
      some ⟨.invalid, .badNumber, 1⟩ ∧
    parseBytes Limits.default (bytesOf [0x30, 0x31]) =
      .error (.invalid (.badNumber 0)) :=
  ⟨model_01, ref_01⟩

/-- Empty input: reason differs (`unexpectedByte` vs `unexpectedEnd`), offset `0`
on both sides. -/
theorem empty_errors_differ :
    (walkFull (refInput [] 0) (refState [])).state.error =
      some ⟨.invalid, .unexpectedByte, 0⟩ ∧
    parseBytes Limits.default (bytesOf []) =
      .error (.invalid (.unexpectedEnd 0)) :=
  ⟨model_empty, ref_empty⟩

/-- Whitespace only: reason differs, offset `2` on both sides. -/
theorem whitespace_errors_differ :
    (walkFull (refInput [0x20, 0x20] 2) (refState [0x20, 0x20])).state.error =
      some ⟨.invalid, .unexpectedByte, 2⟩ ∧
    parseBytes Limits.default (bytesOf [0x20, 0x20]) =
      .error (.invalid (.unexpectedEnd 2)) :=
  ⟨model_whitespace, ref_whitespace⟩

/-- A missing close: model `.expectedComma 2`, reference
`.expectedCloseBracket 2`. -/
theorem arrayClose_errors_differ :
    (walkFull (refInput [0x5B, 0x31] 2) (refState [0x5B, 0x31])).state.error =
      some ⟨.invalid, .expectedComma, 2⟩ ∧
    parseBytes Limits.default (bytesOf [0x5B, 0x31]) =
      .error (.invalid (.expectedCloseBracket 2)) :=
  ⟨model_array_missing_close, ref_array_missing_close⟩

/-- 129 nested opens: the walk reports the matching limit rejection at
the 129th opening (offset `128`), and the reference reports `.depthExceeded`. -/
theorem fuel_fixed_129_limit :
    (walkFull (refInput (List.replicate 129 0x5B) 129)
      (refState (List.replicate 129 0x5B))).res = .limit ∧
    (walkFull (refInput (List.replicate 129 0x5B) 129)
      (refState (List.replicate 129 0x5B))).state.error =
      some ⟨.limit, .depthExceeded, 128⟩ ∧
    parseBytes Limits.default (bytesOf (List.replicate 129 0x5B)) =
      .error .depthExceeded := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

#print axioms ref_truex
#print axioms ref_1x
#print axioms ref_empty
#print axioms ref_whitespace
#print axioms ref_01
#print axioms ref_array_missing_close
#print axioms ref_depth_exceeded
#print axioms model_truex
#print axioms model_1x
#print axioms model_empty
#print axioms model_whitespace
#print axioms model_01
#print axioms model_array_missing_close
#print axioms truex_errors_differ
#print axioms oneX_errors_differ
#print axioms zeroOne_offsets_differ
#print axioms empty_errors_differ
#print axioms whitespace_errors_differ
#print axioms arrayClose_errors_differ
#print axioms fuel_fixed_129_limit

end Zjson.ParserProof.ReferenceFull
