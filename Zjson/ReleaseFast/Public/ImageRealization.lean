/-
# The source write image and the extern realization

The produced execution's returned object is the source adapter's allocation and
write sequence: a two-word header whose status byte is the word the selected
branch writes (`sourceStatus`), followed by one little-endian eight-byte record
per word the walk emitted (`sourceRecords`), for a `16 + 8 * count` extent. The
status byte and the records are derived here from the write model in `Write`;
the opaque call is related to that model by one realization contract,
`NativeObjectRealization`, whose per-call residual is `NativeObjectResidual`.

The residual is exact: the image fixes the status byte and every record word,
and leaves only the header's unread high bits and the offset word to the
adapter's ABI. The realization says nothing about the reference parser —
`parseBytes` does not occur in its type — so the parser may still be wrong and
acceptance remains a separate theorem.

`stagedSourceStatus`, `sourceStatus`, `sourceRecords` and `sourceCount` in
`Write` read `pinnedWalk`. The image lemmas below quantify over the write model
and do not otherwise mention the walk.
-/
import Zjson.ReleaseFast.Public.Write

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Classical
open Zjson.ParserProof.Core
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary

noncomputable section

/-! ## The source write image -/

/-- The status word `stagedSourceStatus` selects is below 256, so it fits the
header's low byte. -/
theorem stagedSourceStatus_lt_256 (st : Staged) : stagedSourceStatus st < 256 := by
  unfold stagedSourceStatus
  cases h : (pinnedWalk st).res with
  | ok => simp [h]
  | invalid => simp [h]
  | limit =>
      cases he : (pinnedWalk st).state.error with
      | none => simp [h, he]
      | some e =>
          by_cases hd : e.reason = LoadsReason.depthExceeded
          · simp [h, he, hd]
          · simp [h, he, hd]
  | aborted =>
      cases hr : (pinnedWalk st).state.refusal with
      | none => simp [h, hr]
      | some r =>
          by_cases hz : r.reason = 0
          · simp [h, hr, hz]
          · simp [h, hr, hz]

/-- The branch status word fits the header's low byte. -/
theorem sourceStatus_lt_256 (bs : ByteArray) : sourceStatus bs < 256 := by
  unfold sourceStatus
  cases h : (producedExecution bs).staging with
  | staged st => simpa [h] using stagedSourceStatus_lt_256 st
  | adapterInputTooLong off => simp [h]
  | adapterCapGuard => simp [h]
  | adapterNoMemory => simp [h]
  | capacityFallback => simp [h]
  | stagingInputTooLong off => simp [h]
  | byteOrderMark => simp [h]
  | badUtf8 off => simp [h]
  | allocOverflow => simp [h]
  | allocFail => simp [h]

/-- The source call's written object at `bs`: the header word whose low byte is
the status the selected branch writes (with `rest` its unread remaining bits),
the offset word, and one little-endian record per emitted word. This is the
allocation-and-write sequence of one source call, not a read-back contract. -/
def sourceImage (bs : ByteArray) (rest offsetWord : Nat) : ByteArray :=
  objectImage bs (sourceStatus bs + 256 * rest) offsetWord

/-- The image's status byte is the branch's status word. -/
theorem sourceImage_status (bs : ByteArray) (rest offsetWord : Nat) :
    (readWord (sourceImage bs rest offsetWord) 0 &&& 0xFF).toNat = sourceStatus bs := by
  unfold sourceImage
  rw [objectImage_readWord_zero, toNat_and_255_ofNat, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (sourceStatus_lt_256 bs)]

/-- The image's extent is the header plus one eight-byte record per emitted
word, at the walk's count. -/
theorem sourceImage_extent (bs : ByteArray) (rest offsetWord : Nat) :
    (sourceImage bs rest offsetWord).size = 16 + 8 * sourceCount bs := by
  unfold sourceImage
  rw [objectImage_size, ← sourceCount_eq_length]

/-- Record `i` of the image is the walk's `i`-th emitted word, written
little-endian. -/
theorem sourceImage_record (bs : ByteArray) (rest offsetWord : Nat) {i : Nat}
    (hi : i < (sourceRecords bs).length) :
    readWord (sourceImage bs rest offsetWord) (recordOffset i) =
      UInt64.ofNat ((sourceRecords bs).getD i 0) := by
  unfold sourceImage
  exact objectImage_readWord_record bs _ _ hi

/-- The source image satisfies the read-back observation its consumers use. -/
theorem sourceImage_observation (bs : ByteArray) (rest offsetWord : Nat) :
    SourceWriteObservation bs (sourceImage bs rest offsetWord) := by
  refine ⟨sourceImage_status bs rest offsetWord, sourceImage_extent bs rest offsetWord,
    sourceCount_eq_length bs, ?_⟩
  intro i hi
  exact sourceImage_record bs rest offsetWord hi

/-! ## The extern realization and its exact residual -/

/-- The exact residual at one native call: the returned object is the source
adapter's write image for the header remainder and offset word the adapter
wrote. The status byte and the records are fixed by `sourceImage`, so only
those two unread header words remain unconstrained. -/
def NativeObjectResidual (bs : ByteArray) : Prop :=
  ∃ rest offsetWord : Nat, nativeObject bs = sourceImage bs rest offsetWord

/-- The agreed extern realization: the compiled call returns exactly the object
the source adapter allocates and writes, with one fixed header-remainder
function and one fixed offset-word function over inputs. The status byte and the
records are the source write model's, so the contract fixes only the two header
words this API does not read. It mentions only the returned bytes and the source
write model; it does not mention `parseBytes`, so it does not make the reference
parser correct. -/
def NativeObjectRealization : Prop :=
  ∃ header offset : ByteArray → Nat,
    ∀ bs : ByteArray, nativeObject bs = sourceImage bs (header bs) (offset bs)

/-- The source image the residual exposes is the consumer's object image, at
every input: the status byte is the branch's and the records are the walk's. -/
theorem NativeObjectImage_of_residual {bs : ByteArray} (h : NativeObjectResidual bs) :
    NativeObjectImage bs := by
  obtain ⟨rest, offsetWord, hout⟩ := h
  refine ⟨sourceStatus bs + 256 * rest, offsetWord, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sourceStatus_lt_256 bs)]
  · simpa [sourceImage] using hout

/-- The realization's per-call residual. -/
theorem NativeObjectResidual_of_realization (h : NativeObjectRealization)
    (bs : ByteArray) : NativeObjectResidual bs := by
  obtain ⟨header, offset, hout⟩ := h
  exact ⟨header bs, offset bs, hout bs⟩

/-- Every reached native call's consumer image is derived from the realization,
not supplied. -/
theorem NativeObjectImage_of_realization (h : NativeObjectRealization) (bs : ByteArray) :
    NativeObjectImage bs :=
  NativeObjectImage_of_residual (NativeObjectResidual_of_realization h bs)

/-- The source write observation at the returned object, derived from the
realization. -/
theorem SourceWriteObservation_of_realization (h : NativeObjectRealization)
    (bs : ByteArray) : SourceWriteObservation bs (nativeObject bs) := by
  obtain ⟨header, offset, hout⟩ := h
  rw [hout bs]
  exact sourceImage_observation bs (header bs) (offset bs)

/-! ## Checks -/

#check sourceImage
#check sourceImage_status
#check sourceImage_extent
#check sourceImage_record
#check sourceImage_observation
#check NativeObjectResidual
#check NativeObjectRealization
#check NativeObjectImage_of_residual
#check NativeObjectResidual_of_realization
#check NativeObjectImage_of_realization
#check SourceWriteObservation_of_realization

#print axioms stagedSourceStatus_lt_256
#print axioms sourceStatus_lt_256
#print axioms sourceImage_status
#print axioms sourceImage_extent
#print axioms sourceImage_record
#print axioms sourceImage_observation
#print axioms NativeObjectResidual
#print axioms NativeObjectRealization
#print axioms NativeObjectImage_of_residual
#print axioms NativeObjectResidual_of_realization
#print axioms NativeObjectImage_of_realization
#print axioms SourceWriteObservation_of_realization

end

end Zjson.ReleaseFast.Public
