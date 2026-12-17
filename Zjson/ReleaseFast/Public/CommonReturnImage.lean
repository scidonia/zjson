/-
# The common return path's object image

The common return path of the adapter writes one packed header word
(`status | reason << 8 | found << 16 | lit << 24`), one offset word, and one
little-endian eight-byte record per emitted word.  `AdapterModel`'s
`outcomeImage` is that write sequence at a producer result (`TapeOutcome` and
the record words); this module reads it back at word level, and relates it to
`ImageRealization`'s `sourceImage` whenever the producer result agrees with the
source write model.

That agreement is a hypothesis, not a consequence of the adapter relation: the
relation excludes the panic code (`status ≠ 5`) on the returned path and bounds
its record count by the input capacity.  `ProducerResultAt` is the
explicit producer obligation: the status word is `sourceStatus` and the record
words are `sourceRecords`.  The empty-record branches (`byteOrderMark`,
`badUtf8`) discharge it at concrete byte strings, and two different producer
results at the same input show that the adapter relation does not determine it.

The allocated capacity and the object's logical size are distinct: the adapter
publishes `16 + 8 * count` bytes inside an allocation of `16 + 8 * cap` bytes.
-/
import Zjson.ReleaseFast.Public.AdapterModel
import Zjson.ReleaseFast.Public.InputTooLongImage
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Public.ImageRealization

set_option autoImplicit false
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ReleaseFast.Staging
open Zjson.ParserProof.Agreement

namespace Zjson.ReleaseFast.Public

/-! ## The producer obligation -/

/-- The producer obligation at one common return: the model's status word and
record sequence are the source execution's at the same input. The offset word is
the adapter's own offset word and is not part of the obligation; the source image
takes it as a parameter too. -/
def ProducerResultAt (bs : ByteArray) (o : TapeOutcome) (recs : List Nat) : Prop :=
  o.status = sourceStatus bs ∧ recs = sourceRecords bs

/-! ## The packed header word -/

/-- The header word's low byte is the status byte; the reason, found and literal
fields occupy bits at or above eight. -/
theorem headerWord_mod_256 (o : TapeOutcome) :
    o.headerWord % 256 = o.status % 256 := by
  have hshift : ∀ (x k n : Nat), n ≤ k → (x <<< k) % 2 ^ n = 0 := by
    intro x k n hk
    rw [Nat.shiftLeft_eq]
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hk
    rw [hc, Nat.mul_left_comm, Nat.mul_mod_right]
  unfold TapeOutcome.headerWord
  rw [show (256 : Nat) = 2 ^ 8 from by decide]
  rw [Nat.or_mod_two_pow, Nat.or_mod_two_pow, Nat.or_mod_two_pow]
  rw [hshift o.reason 8 8 (by decide), hshift o.found 16 8 (by decide),
    hshift o.lit 24 8 (by decide)]
  simp

/-- A status word below 256 is exactly the header word's low byte, so the header
is the status word plus 256 times its remaining quotient. -/
theorem headerWord_eq_status_add (o : TapeOutcome) (h : o.status < 256) :
    o.headerWord = o.status + 256 * (o.headerWord / 256) := by
  have hmod := headerWord_mod_256 o
  rw [Nat.mod_eq_of_lt h] at hmod
  calc o.headerWord = o.headerWord % 256 + 256 * (o.headerWord / 256) :=
        (Nat.mod_add_div o.headerWord 256).symm
    _ = o.status + 256 * (o.headerWord / 256) := by rw [hmod]

/-! ## The returned image's words -/

/-- Word zero of the returned image is the packed header word. -/
theorem outcomeImage_statusWord (o : TapeOutcome) (recs : List Nat) :
    readWord (outcomeImage o recs) 0 = UInt64.ofNat o.headerWord := by
  unfold outcomeImage
  have hidx : (0 : Nat) = ByteArray.empty.size + 8 * 0 := by simp
  rw [hidx, readWord_writeWords (b := ByteArray.empty)
    (ws := o.headerWord :: o.offset :: recs) (i := 0) (by simp)]
  simp

/-- The status byte read from word zero is the status word modulo 256. -/
theorem outcomeImage_statusByte (o : TapeOutcome) (recs : List Nat) :
    (readWord (outcomeImage o recs) 0 &&& (255 : UInt64)).toNat = o.status % 256 := by
  rw [outcomeImage_statusWord, toNat_and_255_ofNat, headerWord_mod_256]

/-- Word one of the returned image is the offset word. -/
theorem outcomeImage_offsetWord (o : TapeOutcome) (recs : List Nat) :
    readWord (outcomeImage o recs) 8 = UInt64.ofNat o.offset := by
  unfold outcomeImage
  have hidx : (8 : Nat) = ByteArray.empty.size + 8 * 1 := by simp
  rw [hidx, readWord_writeWords (b := ByteArray.empty)
    (ws := o.headerWord :: o.offset :: recs) (i := 1) (by simp)]
  simp

/-- Record `i` of the returned image is the `i`-th emitted word, in order. -/
theorem outcomeImage_record (o : TapeOutcome) (recs : List Nat) {i : Nat}
    (hi : i < recs.length) :
    readWord (outcomeImage o recs) (recordOffset i) = UInt64.ofNat (recs.getD i 0) := by
  unfold outcomeImage
  have hidx : recordOffset i = ByteArray.empty.size + 8 * (i + 2) := by
    simp [recordOffset]
    omega
  rw [hidx, readWord_writeWords (b := ByteArray.empty)
    (ws := o.headerWord :: o.offset :: recs) (i := i + 2)
    (by simp only [List.length_cons]; omega)]
  simp

/-! ## Visible bytes and allocation capacity -/

/-- The common return's visible extent is `16 + 8 * count`, while the allocation
capacity is the separate `16 + 8 * cap` bound the adapter publishes; the record
count is at most the capacity. -/
theorem commonWriteFacts {a : AdapterInput} {o : AdapterObject}
    (hcheck : adapterCheckPasses a) (hrun : AdapterRun a (.returned o)) :
    ∃ (t : TapeOutcome) (recs : List Nat),
      o.out = outcomeImage t recs ∧ (o.out).size = 16 + 8 * t.count ∧
        o.capacity = 16 + 8 * a.cap ∧ t.count ≤ a.cap := by
  obtain ⟨t, recs, hout, hcap, _, _, hlen, hcount⟩ :=
    adapterRun_returned_common hcheck hrun
  exact ⟨t, recs, hout, by rw [hout, outcomeImage_size t recs hlen], hcap, hcount⟩

/-- The visible bytes never exceed the allocation's element capacity. -/
theorem commonVisible_le_capacity {a : AdapterInput} {o : AdapterObject}
    (hcheck : adapterCheckPasses a) (hrun : AdapterRun a (.returned o)) :
    (o.out).size ≤ o.capacity := by
  obtain ⟨t, recs, _, hsize, hcap, hcount⟩ := commonWriteFacts hcheck hrun
  rw [hsize, hcap]
  omega

/-- The concrete common input's capacity is one record. -/
theorem commonInput_cap : commonInput.cap = 1 := rfl

/-- The empty producer result's visible length is 16 bytes, strictly below the
24-byte allocation capacity of the one-record common input: capacity is not the
visible length. -/
theorem commonInput_visible_lt_capacity :
    (outcomeImage emptyOutcome []).size < 16 + 8 * commonInput.cap := by
  rw [outcomeImage_size emptyOutcome [] rfl, commonInput_cap]
  decide

/-! ## The producer obligation against the source image -/

/-- Under the producer obligation the returned status byte is the source's. -/
theorem outcomeImage_status_of_producer {bs : ByteArray} {t : TapeOutcome}
    {recs : List Nat} (h : ProducerResultAt bs t recs) :
    (readWord (outcomeImage t recs) 0 &&& (255 : UInt64)).toNat = sourceStatus bs := by
  obtain ⟨hstat, _⟩ := h
  rw [outcomeImage_statusByte, hstat, Nat.mod_eq_of_lt (sourceStatus_lt_256 bs)]

/-- Under the producer obligation record `i` of the returned image is the source
walk's `i`-th emitted word, in order. -/
theorem outcomeImage_record_of_producer {bs : ByteArray} {t : TapeOutcome}
    {recs : List Nat} (h : ProducerResultAt bs t recs) {i : Nat}
    (hi : i < (sourceRecords bs).length) :
    readWord (outcomeImage t recs) (recordOffset i) =
      UInt64.ofNat ((sourceRecords bs).getD i 0) := by
  obtain ⟨_, hrecs⟩ := h
  rw [hrecs]
  exact outcomeImage_record t (sourceRecords bs) hi

/-- Under the producer obligation the visible length is `16 + 8 * count` at the
source walk's count. -/
theorem outcomeImage_size_of_producer {bs : ByteArray} {t : TapeOutcome}
    {recs : List Nat} (h : ProducerResultAt bs t recs) (hlen : recs.length = t.count) :
    (outcomeImage t recs).size = 16 + 8 * sourceCount bs := by
  obtain ⟨_, hrecs⟩ := h
  rw [outcomeImage_size t recs hlen]
  have hc : t.count = sourceCount bs := by
    rw [← hlen, hrecs, ← sourceCount_eq_length bs]
  rw [hc]

/-- The producer obligation turns the returned image into the source write image
at the header remainder and offset word the adapter chose. -/
theorem outcomeImage_eq_sourceImage_of_producer {bs : ByteArray} {t : TapeOutcome}
    {recs : List Nat} (h : ProducerResultAt bs t recs) :
    outcomeImage t recs = sourceImage bs (t.headerWord / 256) t.offset := by
  obtain ⟨hstat, hrecs⟩ := h
  have hlt : t.status < 256 := by
    rw [hstat]
    exact sourceStatus_lt_256 bs
  have hhead : t.headerWord = sourceStatus bs + 256 * (t.headerWord / 256) := by
    have hh := headerWord_eq_status_add t hlt
    rwa [hstat] at hh
  unfold outcomeImage sourceImage objectImage
  rw [hrecs]
  exact congrArg (writeWords ByteArray.empty)
    (congrArg (fun w => w :: t.offset :: sourceRecords bs) hhead)

/-- The compiled object at a common return whose model object writes the chosen
producer result, under the producer obligation, is the source image. -/
theorem nativeObject_eq_sourceImage_common {bs : ByteArray} {o : AdapterObject}
    {t : TapeOutcome} {recs : List Nat}
    (hrun : AdapterRun (adapterOf bs) (.returned o)) (hout : nativeObject bs = o.out)
    (hwrites : o.out = outcomeImage t recs) (hprod : ProducerResultAt bs t recs) :
    nativeObject bs = sourceImage bs (t.headerWord / 256) t.offset := by
  rw [hout, hwrites, outcomeImage_eq_sourceImage_of_producer hprod]

/-- The per-call residual at the common return, under the modeled-return premise,
a selected producer-result shape, and the producer obligation. -/
theorem nativeObjectResidual_common {bs : ByteArray} {t : TapeOutcome} {recs : List Nat}
    (hm : NativeObjectModeledAt bs) (hcheck : adapterCheckPasses (adapterOf bs))
    (hshape : ∀ o : AdapterObject, AdapterRun (adapterOf bs) (.returned o) →
      nativeObject bs = o.out → o.out = outcomeImage t recs)
    (hprod : ProducerResultAt bs t recs) :
    NativeObjectResidual bs := by
  obtain ⟨o, hrun, hout⟩ := hm
  exact ⟨t.headerWord / 256, t.offset,
    nativeObject_eq_sourceImage_common hrun hout (hshape o hrun hout) hprod⟩

/-! ## Discharging the obligation where the source emits no records -/

/-- The byte-order-mark branch emits no record words. -/
theorem sourceRecords_byteOrderMark (bs : ByteArray)
    (h : (producedExecution bs).staging = StageOutcome.byteOrderMark) :
    sourceRecords bs = [] := by
  simp [sourceRecords, h]

/-- The bad-UTF-8 branch emits no record words. -/
theorem sourceRecords_badUtf8 (bs : ByteArray) {off : Nat}
    (h : (producedExecution bs).staging = StageOutcome.badUtf8 off) :
    sourceRecords bs = [] := by
  simp [sourceRecords, h]

/-- The status word and empty record sequence of the byte-order-mark branch. -/
def bomOutcome : TapeOutcome :=
  { status := 1, reason := 0, found := 0, lit := 0, offset := 0, count := 0 }

/-- The producer obligation is inhabited at the byte-order-mark input. -/
theorem producerResultAt_bom : ProducerResultAt (bytesOf bomData) bomOutcome [] := by
  refine ⟨?_, ?_⟩
  · rw [bom_sourceStatus]
    rfl
  · rw [sourceRecords_byteOrderMark _ bom_produced_staging]

/-- The producer obligation is inhabited at the bad-UTF-8 input. -/
theorem producerResultAt_badUtf8 : ProducerResultAt (bytesOf badUtf8Data) bomOutcome [] := by
  refine ⟨?_, ?_⟩
  · rw [badUtf8_sourceStatus]
    rfl
  · rw [sourceRecords_badUtf8 _ badUtf8_produced_staging]

/-- The byte-order-mark input reaches the common return with the source's empty
producer result. -/
theorem bom_commonRun :
    AdapterRun (adapterOf (bytesOf bomData))
      (.returned ⟨outcomeImage bomOutcome [], 16 + 8 * (adapterOf (bytesOf bomData)).cap, true⟩) := by
  have hstage : StageRun (adapterOf (bytesOf bomData)) .byteOrderMark := by
    have h := producedExecution_stageRun (bytesOf bomData)
    rwa [bom_produced_staging] at h
  cases hstage with
  | byteOrderMark h1 h2 _ _ _ =>
      exact AdapterRun.returnedOutcome h1 h2 bomOutcome [] rfl (by decide) (Nat.zero_le _)

/-- The bad-UTF-8 input reaches the common return with the source's empty
producer result. -/
theorem badUtf8_commonRun :
    AdapterRun (adapterOf (bytesOf badUtf8Data))
      (.returned ⟨outcomeImage bomOutcome [], 16 + 8 * (adapterOf (bytesOf badUtf8Data)).cap, true⟩) := by
  have hstage : StageRun (adapterOf (bytesOf badUtf8Data))
      (.badUtf8 (adapterOf (bytesOf badUtf8Data)).n) := by
    have h := producedExecution_stageRun (bytesOf badUtf8Data)
    rwa [badUtf8_produced_staging] at h
  cases hstage with
  | badUtf8 h1 h2 _ _ _ _ _ =>
      exact AdapterRun.returnedOutcome h1 h2 bomOutcome [] rfl (by decide) (Nat.zero_le _)

/-- A second common-path result at the same in-limit input carries a different
status word and a record. The relation does not determine the producer result,
so the producer obligation is not implied by the modeled return. -/
def alternateOutcome : TapeOutcome :=
  { status := 1, reason := 0, found := 0, lit := 0, offset := 0, count := 1 }

/-- The alternate producer result is another inhabitant of the common path. -/
theorem commonInput_run_alternate :
    AdapterRun commonInput
      (.returned ⟨outcomeImage alternateOutcome [0], 16 + 8 * commonInput.cap, true⟩) := by
  refine AdapterRun.returnedOutcome (by unfold adapterCheckPasses; decide)
    (by unfold capGuardPasses; decide) alternateOutcome [0] rfl (by decide) ?_
  rw [commonInput_cap]
  decide

/-! ## Checks -/

#check ProducerResultAt
#check headerWord_mod_256
#check headerWord_eq_status_add
#check outcomeImage_statusWord
#check outcomeImage_statusByte
#check outcomeImage_offsetWord
#check outcomeImage_record
#check commonWriteFacts
#check commonVisible_le_capacity
#check commonInput_cap
#check commonInput_visible_lt_capacity
#check outcomeImage_status_of_producer
#check outcomeImage_record_of_producer
#check outcomeImage_size_of_producer
#check outcomeImage_eq_sourceImage_of_producer
#check nativeObject_eq_sourceImage_common
#check nativeObjectResidual_common
#check sourceRecords_byteOrderMark
#check sourceRecords_badUtf8
#check producerResultAt_bom
#check producerResultAt_badUtf8
#check bom_commonRun
#check badUtf8_commonRun
#check commonInput_run_alternate

#print axioms ProducerResultAt
#print axioms headerWord_mod_256
#print axioms headerWord_eq_status_add
#print axioms outcomeImage_statusWord
#print axioms outcomeImage_statusByte
#print axioms outcomeImage_offsetWord
#print axioms outcomeImage_record
#print axioms commonWriteFacts
#print axioms commonVisible_le_capacity
#print axioms commonInput_cap
#print axioms commonInput_visible_lt_capacity
#print axioms outcomeImage_status_of_producer
#print axioms outcomeImage_record_of_producer
#print axioms outcomeImage_size_of_producer
#print axioms outcomeImage_eq_sourceImage_of_producer
#print axioms nativeObject_eq_sourceImage_common
#print axioms nativeObjectResidual_common
#print axioms sourceRecords_byteOrderMark
#print axioms sourceRecords_badUtf8
#print axioms bomOutcome
#print axioms producerResultAt_bom
#print axioms producerResultAt_badUtf8
#print axioms bom_commonRun
#print axioms badUtf8_commonRun
#print axioms alternateOutcome
#print axioms commonInput_run_alternate

end Zjson.ReleaseFast.Public
