/-
# Capacity, extent and offset arithmetic for the JSON tape

The output extent `16 + 8 * count` (`recordOffset`'s arithmetic), the public tape
capacity `Limits.default.maxTokens`, and a 64-bit representability predicate over
the tape model, with the `writeWord`/`writeWords`/`objectImage` extent identities,
the record-offset bounds, and the public slot facts of `PushRecPre`.

Boundary. This module proves the Lean tape model's `Nat` arithmetic. It does not
prove the compiled C adapter's `size_t` expression (`tape_abi.c:143-147`), it does
not derive an allocation's `extent` from the native object, and it does not close
the `PushRecPre` caller obligations below.

Caller obligations left open by `PushRecPre`:
* `capacity ≤ publicCapacity` is not a field. The staged producer supplies it:
  `Staged.capacity = a.maxTokens` (`Staging/Run.lean:199`),
  `AdapterPre.maxTokensEq : a.maxTokens = Limits.default.maxTokens`
  (`Staging/Run.lean:97`), and `adapterOf` sets
  `maxTokens := Limits.default.maxTokens` (`Public/Entry.lean:80`).
* `fitsU64 a.extent` is not a field. The staging guard bounds the staging
  allocation's byte count (`allocPasses`, `Staging/Run.lean:150`), not an
  arbitrary heap allocation's extent.
* The `TapePrefix` that `pushRecPre_prefix_checked` consumes is not derived here.
  `PushRecPre.prefix` (`PushRecDefs.lean:81`, with `prefixLen : ws.length = k`
  at `:82`) is a caller-supplied field; the caller supplies it through its tape
  representation (`TapeRep`, `ParserProof/Consume/Defs.lean:31`).
-/
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Staging.Entry
import Zjson.Semantics.Exec.MemSafe
import Zjson.Writer.PushRecDefs
import Zjson.Writer.PushRecProof

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.JsonSurface.DenoteExt (EEnv)
open Zjson.ReleaseFast.Staging
open Zjson.Writer (PushRecPre)
open Zjson.JsonSurface.Writer (writerRecDesc writerHeap)

/-- The byte extent of a packed tape carrying `count` records: two eight-byte
header words plus one eight-byte record per token (`recordOffset`'s own form). -/
def objectExtent (count : Nat) : Nat := 16 + 8 * count

/-- The public tape capacity: the reference token limit
`Limits.default.maxTokens`. -/
def publicCapacity : Nat := Limits.default.maxTokens

/-- `n` is representable in the target's 64-bit size arithmetic: at most
`SIZE_MAX`. -/
def fitsU64 (n : Nat) : Prop := n ≤ sizeMax64

theorem writeWord_extent (b : ByteArray) (w : Nat) :
    (writeWord b w).size = b.size + 8 := writeWord_size b w

theorem writeWords_extent (b : ByteArray) (ws : List Nat) :
    (writeWords b ws).size = b.size + 8 * ws.length := writeWords_size b ws

theorem objectImage_extent (bs : ByteArray) (h0 h1 : Nat) :
    (objectImage bs h0 h1).size = objectExtent (sourceRecords bs).length := by
  rw [objectImage_size]
  rfl

theorem objectImage_size_sourceCount (bs : ByteArray) (h0 h1 : Nat) :
    (objectImage bs h0 h1).size = objectExtent (sourceCount bs) := by
  rw [sourceCount_eq_length]
  exact objectImage_extent bs h0 h1

theorem publicCapacity_fitsU64 : fitsU64 publicCapacity := by
  show publicCapacity ≤ sizeMax64
  unfold publicCapacity sizeMax64
  simp only [Limits.default]
  decide

theorem objectExtent_fitsU64 {count : Nat} (h : count ≤ publicCapacity) :
    fitsU64 (objectExtent count) := by
  show objectExtent count ≤ sizeMax64
  have hc : count ≤ 1048576 := by
    simpa only [publicCapacity, Limits.default] using h
  unfold objectExtent sizeMax64
  omega

theorem recordOffset_add_eight_le_objectExtent {i count : Nat} (hi : i < count) :
    recordOffset i + 8 ≤ objectExtent count := by
  simp only [recordOffset, objectExtent]
  omega

theorem recordOffset_add_eight_fitsU64 {i count : Nat} (hi : i < count)
    (hc : count ≤ publicCapacity) :
    fitsU64 (recordOffset i + 8) := by
  show recordOffset i + 8 ≤ sizeMax64
  have h1 := recordOffset_add_eight_le_objectExtent hi
  have h2 : objectExtent count ≤ sizeMax64 := objectExtent_fitsU64 hc
  omega

theorem objectImage_recordOffset_in_bounds (bs : ByteArray) (h0 h1 : Nat)
    {i : Nat} (hi : i < (sourceRecords bs).length) :
    recordOffset i + 8 ≤ (objectImage bs h0 h1).size := by
  rw [objectImage_extent]
  exact recordOffset_add_eight_le_objectExtent hi

theorem objectImage_fitsU64 (bs : ByteArray) (h0 h1 : Nat)
    (h : (sourceRecords bs).length ≤ publicCapacity) :
    fitsU64 (objectImage bs h0 h1).size := by
  show (objectImage bs h0 h1).size ≤ sizeMax64
  rw [objectImage_extent]
  exact objectExtent_fitsU64 h

theorem pushRecPre_slot_range {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ a : Alloc, h.lookup rec.alloc = some a ∧
      rec.offset + k * rec.elem.bytes + rec.elem.bytes ≤ a.extent := by
  obtain ⟨a, ha, hext⟩ := hpre.tapeExtent
  refine ⟨a, ha, ?_⟩
  have hk : k < capacity := hpre.roomBound
  have hbytes : rec.elem.bytes = 8 := by rw [hpre.recElem]; rfl
  have hext8 : rec.offset + capacity * 8 ≤ a.extent := by
    simpa [hbytes] using hext
  simp only [hbytes]
  omega

theorem pushRecPre_slot_writeFault_none {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    Ptr.writeFault? rec h k = none := by
  obtain ⟨a, ha, hbound⟩ := pushRecPre_slot_range hpre
  have hbytes : rec.elem.bytes = 8 := by rw [hpre.recElem]; rfl
  have hw : rec.isConst = false := hpre.recWritable
  simp [Ptr.writeFault?, hw, ha, hbytes]
  simpa [hbytes] using hbound

theorem pushRecPre_slot_writeFault_none_shift {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    Ptr.writeFault? { rec with offset := rec.offset + k * rec.elem.bytes } h 0 = none := by
  obtain ⟨a, ha, hbound⟩ := pushRecPre_slot_range hpre
  have hbytes : rec.elem.bytes = 8 := by rw [hpre.recElem]; rfl
  have hw : rec.isConst = false := hpre.recWritable
  simp [Ptr.writeFault?, hw, ha, hbytes]
  simpa [hbytes] using hbound

theorem pushRecPre_prefix_checked {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∀ i, i < ws.length → CheckedPtrRead rec h i := by
  intro i hi
  exact checkedPtrRead_iff.mp ⟨ws.getD i 0, hpre.prefix i hi⟩

theorem pushRecPre_capacity_fitsU64 {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws)
    (hcap : capacity ≤ publicCapacity)
    (hext64 : ∀ a : Alloc, h.lookup rec.alloc = some a → fitsU64 a.extent) :
    fitsU64 (objectExtent capacity) ∧
      fitsU64 (recordOffset k + 8) ∧
      (∀ a : Alloc, h.lookup rec.alloc = some a → fitsU64 a.extent) := by
  refine ⟨objectExtent_fitsU64 hcap, ?_, hext64⟩
  exact recordOffset_add_eight_fitsU64 hpre.roomBound hcap

-- witnesses
example : objectExtent 0 = 16 := rfl
example : objectExtent 1 = 24 := rfl
example : objectExtent 1048576 = 8388624 := rfl
example : publicCapacity = 1048576 := rfl
example : fitsU64 0 := by unfold fitsU64; decide
example : fitsU64 16 := by unfold fitsU64; decide
example : fitsU64 1048576 := by unfold fitsU64; decide
example : recordOffset 0 + 8 ≤ objectExtent 1 :=
  recordOffset_add_eight_le_objectExtent (by decide)
example : objectExtent 4 ≤ sizeMax64 :=
  objectExtent_fitsU64 (by decide)
example : Ptr.writeFault? writerRecDesc writerHeap 1 = none :=
  pushRecPre_slot_writeFault_none Zjson.Writer.pushRecPre_witness
example : Ptr.writeFault? { writerRecDesc with offset := 0 + 1 * 8 } writerHeap 0 = none :=
  pushRecPre_slot_writeFault_none_shift Zjson.Writer.pushRecPre_witness
example : CheckedPtrRead writerRecDesc writerHeap 0 :=
  pushRecPre_prefix_checked Zjson.Writer.pushRecPre_witness 0 (by decide)
example : fitsU64 (objectExtent 4) ∧ fitsU64 (recordOffset 1 + 8) ∧
    (∀ a : Alloc, writerHeap.lookup writerRecDesc.alloc = some a → fitsU64 a.extent) :=
  pushRecPre_capacity_fitsU64 Zjson.Writer.pushRecPre_witness (by decide) (by
    intro a ha
    have hsome : writerHeap.lookup writerRecDesc.alloc =
        some Zjson.JsonSurface.Writer.writerTape := rfl
    rw [hsome] at ha
    have ha' : a = Zjson.JsonSurface.Writer.writerTape := (Option.some.inj ha).symm
    rw [ha']
    unfold fitsU64
    decide)

#print axioms writeWord_extent
#print axioms writeWords_extent
#print axioms objectImage_extent
#print axioms objectImage_size_sourceCount
#print axioms publicCapacity_fitsU64
#print axioms objectExtent_fitsU64
#print axioms recordOffset_add_eight_le_objectExtent
#print axioms recordOffset_add_eight_fitsU64
#print axioms objectImage_recordOffset_in_bounds
#print axioms objectImage_fitsU64
#print axioms pushRecPre_slot_range
#print axioms pushRecPre_slot_writeFault_none
#print axioms pushRecPre_slot_writeFault_none_shift
#print axioms pushRecPre_prefix_checked
#print axioms pushRecPre_capacity_fitsU64

end Zjson.ReleaseFast.Public
