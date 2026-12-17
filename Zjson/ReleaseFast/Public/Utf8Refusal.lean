import Zjson.ReleaseFast.Public.Utf8RefusalBridge
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Boundary.Entry
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ReleaseFast.Pin.Entry

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Pin

namespace Zjson.ReleaseFast.Public

noncomputable section

/-! ## The bad-UTF-8 refusal, without a replay witness

The staging bad-UTF-8 branch tests the adapter's whole logical input against
`utf8Ok`.  `Utf8RefusalBridge` proves that a document the gate rejects is refused
by the reference parser; this module instantiates that theorem at the produced
execution, identifies the staging offset with the input size, and reads the
observable public pair through the pinned decoder `pinErrorFull`.

The reference's error is whichever `ParseError` its own outcome priority
produces (length, byte-order mark, syntax and depth, then capacity), so the
refusal is stated as an arbitrary `ParseError`, not as `.invalid`.  The public
offset is `pinErrorFull`'s, not the staging offset.  Both used to be supplied by
the caller through `AdapterReplay`; neither is supplied any more.

The old `AdapterReplay` statement is not merely redundant but false on some
inputs: a deep ASCII prefix exhausts the depth limit before the parser reaches a
malformed byte, so the reference refuses with `.depthExceeded` while
`AdapterReplay` demands `.invalid`.  `deepBad_not_replay` records that witness.
The corrected row is `AdapterRefusal`, which permits the reference's own error
class; it is proved unconditionally at `adapterRefusal_pinErrorFull`. -/

/-- A staged run whose outcome is `.badUtf8 off` fixes `off` at the adapter's
logical length: the only constructor with that outcome concludes `.badUtf8 a.n`. -/
private theorem stageRun_badUtf8_off {a : AdapterInput} {off : Nat}
    (h : StageRun a (.badUtf8 off)) : off = a.n := by
  cases h
  rfl

/-- The produced bad-UTF-8 staging offset is the input size. -/
theorem badUtf8_offset_eq_inputSize {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = .badUtf8 off) :
    off = bs.size := by
  have hrun : StageRun (adapterOf bs) (.badUtf8 off) := by
    rw [← h]
    exact producedExecution_stageRun bs
  rw [stageRun_badUtf8_off hrun]
  simp [adapterOf, AdapterInput.n, ByteString.toList_length]

/-- A staged bad-UTF-8 run at the adapter's input is the whole-buffer gate
failing: the adapter's logical bytes are the caller's bytes verbatim. -/
private theorem adapterOf_badUtf8_gate {bs : ByteArray} {off : Nat}
    (h : StageRun (adapterOf bs) (.badUtf8 off)) : utf8OkB bs = false := by
  cases h with
  | badUtf8 _ _ _ _ _ _ h7 =>
      have htake : (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data := by
        simp [AdapterInput.n]
      rw [htake] at h7
      simpa [utf8OkB, adapterOf] using h7

/-- **The reference refuses a produced bad-UTF-8 staging outcome.**  The staging
offset is the input size.  The reference's own error class is retained: it may be
lexical or a limit outcome. -/
theorem badUtf8_reference_refusal {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = .badUtf8 off) :
    off = bs.size ∧ ∃ err : ParseError, parseBytes Limits.default bs = .error err := by
  have hoff := badUtf8_offset_eq_inputSize h
  have hrun : StageRun (adapterOf bs) (.badUtf8 off) := by
    rw [← h]
    exact producedExecution_stageRun bs
  exact ⟨hoff, utf8OkB_false_refuses (adapterOf_badUtf8_gate hrun)⟩

/-- The refusal shape the boundary composition consumes: some reference refusal,
with no caller-supplied replay witness and no `.invalid` restriction. -/
theorem utf8Refuses {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = .badUtf8 off) :
    ∃ err : ParseError, parseBytes Limits.default bs = .error err :=
  (badUtf8_reference_refusal h).2

/-- Every `ParseError` has a public pair under the pinned map. -/
theorem pinErrorFull_total (doc : List Nat) (n : Nat) (err : ParseError) :
    ∃ cls : LoadsResult, ∃ reason : LoadsReason, ∃ off : Nat,
      pinErrorFull doc n err = some ⟨cls, reason, off⟩ := by
  cases err with
  | invalid r => cases r <;> exact ⟨_, _, _, rfl⟩
  | inputTooLong => exact ⟨_, _, _, rfl⟩
  | depthExceeded => exact ⟨_, _, _, rfl⟩
  | outOfCapacity => exact ⟨_, _, _, rfl⟩

/-- **The observable public pair.**  The reference error the staging branch
implies is mapped by the pinned public decoder; the public offset is the
decoder's and need not equal the staging offset (`bs.size`). -/
theorem badUtf8_public_decoder {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = .badUtf8 off) :
    ∃ err cls reason off',
      parseBytes Limits.default bs = .error err ∧
        pinErrorFull (adapterOf bs).data (adapterOf bs).n err =
          some ⟨cls, reason, off'⟩ := by
  obtain ⟨-, err, hpar⟩ := badUtf8_reference_refusal h
  obtain ⟨cls, reason, off', hp⟩ := pinErrorFull_total _ _ err
  exact ⟨err, cls, reason, off', hpar, hp⟩

/-- The corrected adapter-refusal row: whenever staging refuses with bad UTF-8,
the reference refuses on the same bytes and the adapter's decoder exposes some
public pair for the reference's own error.  Unlike `AdapterReplay`, the error is
not required to be lexical. -/
def AdapterRefusal (a : AdapterInput) (expose : ParseError → Option LoadsError) : Prop :=
  ∀ off, StageRun a (.badUtf8 off) →
    ∃ err, parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error err ∧
      ∃ cls reason off', expose err = some ⟨cls, reason, off'⟩

/-- The corrected row holds unconditionally with the pinned public decoder: no
caller supplies a witness. -/
theorem adapterRefusal_pinErrorFull (bs : ByteArray) :
    AdapterRefusal (adapterOf bs)
      (pinErrorFull (adapterOf bs).data (adapterOf bs).n) := by
  intro off hrun
  have hgate : utf8OkB bs = false := adapterOf_badUtf8_gate hrun
  obtain ⟨err, hpar⟩ := utf8OkB_false_refuses hgate
  have hdata : bytesOf ((adapterOf bs).data.take (adapterOf bs).n) = bs := by
    rw [adapterOf_take_n bs, bytesOf_adapterOf bs]
  have hpar' : parseBytes Limits.default
      (bytesOf ((adapterOf bs).data.take (adapterOf bs).n)) = .error err := by
    rwa [hdata]
  obtain ⟨cls, reason, off', hp⟩ := pinErrorFull_total _ _ err
  exact ⟨err, hpar', cls, reason, off', hp⟩

/-! ## The malformed fixture -/

/-- The malformed fixture: the reference refuses with `.invalid (.badUTF8 1)`,
the public map sends it through its `.invalid _` wildcard row to
`⟨.invalid, .unexpectedByte, 0⟩`, and the reference index `1` is interior to the
three-byte document. -/
theorem badUtf8_fixture_refusal :
    parseBytes Limits.default (bytesOf badUtf8Data) =
        .error (.invalid (.badUTF8 1)) ∧
      pinErrorFull aBadUtf8.data aBadUtf8.n (.invalid (.badUTF8 1)) =
        some ⟨.invalid, .unexpectedByte, 0⟩ ∧
      aBadUtf8.n = 3 ∧ 1 < aBadUtf8.n := by
  refine ⟨badUtf8_refuses, rfl, rfl, ?_⟩
  with_unfolding_all decide

/-! ## `AdapterReplay` is false, not merely redundant

A deep ASCII prefix reaches the depth limit before a trailing malformed byte.
Staging sees the malformed byte (the whole-buffer gate fails); the reference
refuses with `.depthExceeded`.  `AdapterReplay` demands `.invalid`, so no
`expose` inhabits it at this input. -/

/-- 129 opening brackets followed by the invalid byte `0x80`. -/
def deepBadBytes : Bytes :=
  ByteString.literal (List.replicate 129 (0x5B : UInt8) ++ [0x80])

theorem deepBad_utf8 : utf8OkB deepBadBytes = false := by
  with_unfolding_all decide

theorem deepBad_run :
    StageRun (adapterOf deepBadBytes) (.badUtf8 (adapterOf deepBadBytes).n) := by
  refine StageRun.badUtf8 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [adapterCheckPasses, adapterOf, AdapterInput.n, deepBadBytes, inputBound]
    decide
  · simp [capGuardPasses, adapterOf, AdapterInput.cap, sizeMax64]
    decide
  · simp [fallbackPasses, adapterOf, AdapterInput.cap, AdapterInput.n]
    decide
  · simp [stagingCheckPasses, adapterOf, AdapterInput.n, inputBound]
    decide
  · simp [adapterOf, AdapterInput.n, deepBadBytes, HasBOMB]
    decide
  · simp [allocPasses, adapterOf, AdapterInput.n, deepBadBytes, stageBytes,
      blockCount, sizeMax64]
    decide
  · simpa [utf8OkB, adapterOf, AdapterInput.n, deepBadBytes] using deepBad_utf8

theorem deepBad_parseBytes :
    parseBytes Limits.default deepBadBytes = .error .depthExceeded := by
  with_unfolding_all decide

/-- The staging branch is reachable at a document the reference refuses with a
limit outcome. -/
theorem deepBad_not_adapterReplay (expose : ParseError → Option LoadsError) :
    ¬ AdapterReplay (adapterOf deepBadBytes) expose := by
  intro h
  obtain ⟨e, hpar, -⟩ := h (adapterOf deepBadBytes).n deepBad_run
  have hdata : bytesOf ((adapterOf deepBadBytes).data.take (adapterOf deepBadBytes).n) =
      deepBadBytes := by
    rw [adapterOf_take_n deepBadBytes, bytesOf_adapterOf deepBadBytes]
  rw [hdata, deepBad_parseBytes] at hpar
  cases hpar

/-- No caller-supplied adapter replay exists at this input. -/
theorem deepBad_not_replay :
    ¬ ∃ expose : ParseError → Option LoadsError,
        AdapterReplay (adapterOf deepBadBytes) expose := by
  rintro ⟨expose, h⟩
  exact deepBad_not_adapterReplay expose h

#print axioms badUtf8_offset_eq_inputSize
#print axioms badUtf8_reference_refusal
#print axioms utf8Refuses
#print axioms pinErrorFull_total
#print axioms badUtf8_public_decoder
#print axioms adapterRefusal_pinErrorFull
#print axioms badUtf8_fixture_refusal
#print axioms deepBad_utf8
#print axioms deepBad_run
#print axioms deepBad_parseBytes
#print axioms deepBad_not_adapterReplay
#print axioms deepBad_not_replay

end

end Zjson.ReleaseFast.Public
