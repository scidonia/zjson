/-
Complete source-level model, interface, denotation and non-vacuity witness
statements for `materializeInner` (`python/src/zigolean_fused_ext.zig:1490-1575`).

The module supplies:

* `MaterializeInnerOutcomeOps`, `MaterializeInnerDomOps`,
  `MaterializeInnerPolicyOps` and `MaterializeInnerEnv` for the outcome-cell
  writes, the six DOM constructors (`newEmptyList`, `newEmptyDict`,
  `newAsciiString`, `newTrue`, `newFalse`, `newNone`), `isAscii` and
  `rejectOf`, with `MaterializeInnerEnv.Spec` bundling the existing source
  contract postconditions, `TinyMaterializeOps.Admissible`, the `Utf8CheckOp`
  read-boundedness fact and `Invocation.MultiSafe` of the entry invocation;
* exact source-order helpers for the document byte view, the bounded
  whitespace-trimmed exact-form pre-scan (`[]`, `{}`, `""`, `true`, `false`,
  `null`), the outcome-field writes at offsets 0/8/16, the tiny-builder call
  guard, the `Fused` setup/finishValue/deinit transitions and the parser catch
  switch;
* `MaterializeInnerResult`, `materializeInnerSource`, `MaterializeInnerDenotes`,
  `MaterializeInnerAcceptedDenotes` and `MaterializeInnerDeinitOwnership`;
* the source-denotation theorem `materializeInner_source_denotation` (C19),
  carrying the accepted-path `ParserValueDenotes` fact and the deferred
  `snk.deinit()` `Fused_deinit_contract` ownership facts;
* the non-vacuity conjunction `materializeInner_witnesses` (C20) covering the
  six exact forms, tiny accept, full-parser accept for `[1]` and `{"a":1}`,
  BOM refusal, ordinary refusal through `rejectOf`, depth refusal, bad-UTF-8
  override refusal, the `validUtf8` total-overflow boundary, `PyError`,
  `NoMemory` and `BadTape` propagation, and a deferred-deinit release witness
  with a pre-existing tracked reference.

The helper lemmas are proved; the main source-denotation theorem and witness
conjunction remain open proof obligations.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntrySource
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceDepthCore
import Zjson.ParserProof.FusedRefinement.SourceWalls.MaterializeFrameContent
import Zjson.ParserProof.FusedRefinement.ParserEntryClosures
import Zjson.ParserProof.FusedRefinement.ValidUtf8SourceClosure
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringSource
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.ModelFused.Entry
import Zjson.ParserProof.ModelFused.Exact
import Zjson.ParserProof.ModelFused.ExactLaws
import Zjson.ParserProof.ModelFused.Fused
import Zjson.Theory.ZigSubset.SourceClosure.PolicyCheck
import Zjson.Theory.ZigSubset.SourceClosure.RejectOf
import Zjson.Theory.ZigSubset.SourceClosure.AsciiScan
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8CleanupClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkStatusStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserRunCatchSwitchClosure
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.BuilderSourceWalls.TinyRunClosure
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.RefcountLane
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.MemoryBridge.FusedDomEndContracts
import Zjson.MemoryBridge.FusedDomDeinitContracts
import Zjson.ParserProof.FusedRefinement.SourceWalls.MaterializeFrameLemmas

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (PtrDesc AllocId Ty)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Constants pinned to `python/src/zigolean_sink.zig` and `zigolean_dom.zig` -/

def materializeInnerTinyBound : Nat := 64

theorem materializeInnerTinyBound_eq_tinyBound :
    materializeInnerTinyBound = ModelFused.tinyBound := by
  decide

theorem materializeInnerTinyBound_eq_tinyDocumentBytes :
    materializeInnerTinyBound = tinyDocumentBytes := by
  decide

/-- `sink.status_ok` (`zigolean_sink.zig:72`). -/
def materializeInnerStatusOk : Nat := 0

/-- `sink.status_invalid` (`zigolean_sink.zig:73`). -/
def materializeInnerStatusInvalid : Nat := 1

/-- `sink.status_depth_exceeded` (`zigolean_sink.zig:75`). -/
def materializeInnerStatusDepthExceeded : Nat := 3

/-- `sink.reject_none` (`zigolean_sink.zig:78`). -/
def materializeInnerRejectNone : Nat := 0

/-- `sink.reject_byte_order_mark` (`zigolean_sink.zig:82`); the BOM refusal
writes this value into `Outcome.reason`. -/
def materializeInnerRejectByteOrderMark : Nat := 16

/-- `sink.reason_bad_utf8` (`zigolean_sink.zig:93`). -/
def materializeInnerReasonBadUtf8 : Nat := 7

/-- `sink.reason_byte_order_mark` (`zigolean_sink.zig:101`). -/
def materializeInnerReasonByteOrderMark : Nat := 15

/-- `sink.reason_depth_exceeded` (`zigolean_sink.zig:103`). -/
def materializeInnerReasonDepthExceeded : Nat := 18

/-! ## Result type -/

/-- Result of the complete `materializeInner` source model: a value return
(possibly null) with the final memory, the actual model receiver state, the
actual source/model JSON value when one is available, and exact `Outcome`
fields, or a `Fail` error return. -/
inductive MaterializeInnerResult where
  | value (root : Option ObjId) (m : Mem) (snk : FusedDomState)
      (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat)
  | fail (e : Fail)

/-! ## Outcome-cell writes -/

/-- Write an eight-byte little-endian field into the `Outcome` record cell at
`outDesc.offset + fieldOff`. -/
def materializeInnerOutcomeFieldWrite (m : Mem) (outDesc : PtrDesc)
    (fieldOff value : Nat) : Mem :=
  match m.cells outDesc.alloc with
  | none => m
  | some c =>
      m.setCell outDesc.alloc (c.writeBytes (outDesc.offset + fieldOff) value 8)

/-- The source's three `Outcome` field writes in order: `status` at offset 0,
`reason` at offset 8, `offset` at offset 16. -/
def materializeInnerWriteOutcome (m : Mem) (outDesc : PtrDesc)
    (status reason offset : Nat) : Mem :=
  let m1 := materializeInnerOutcomeFieldWrite m outDesc 0 status
  let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 8 reason
  materializeInnerOutcomeFieldWrite m2 outDesc 16 offset

/-- Read back an eight-byte little-endian `Outcome` field. -/
def materializeInnerOutcomeField (m : Mem) (outDesc : PtrDesc)
    (fieldOff : Nat) : Nat :=
  match m.cells outDesc.alloc with
  | none => 0
  | some c => c.bytesNat (outDesc.offset + fieldOff) 8

/-- The outcome-write interface: the environment's three writes and readback. -/
structure MaterializeInnerOutcomeOps where
  writeField : Mem → PtrDesc → Nat → Nat → Mem
  writeOutcome : Mem → PtrDesc → Nat → Nat → Nat → Mem
  readField : Mem → PtrDesc → Nat → Nat

def MaterializeInnerOutcomeOps.Spec (ops : MaterializeInnerOutcomeOps) : Prop :=
  (∀ (m : Mem) (outDesc : PtrDesc) (fieldOff value : Nat),
    ops.writeField m outDesc fieldOff value =
      materializeInnerOutcomeFieldWrite m outDesc fieldOff value) ∧
  (∀ (m : Mem) (outDesc : PtrDesc) (status reason offset : Nat),
    ops.writeOutcome m outDesc status reason offset =
      materializeInnerWriteOutcome m outDesc status reason offset) ∧
  (∀ (m : Mem) (outDesc : PtrDesc) (fieldOff : Nat),
    ops.readField m outDesc fieldOff =
      materializeInnerOutcomeField m outDesc fieldOff)

def materializeInnerDefaultOutcomeOps : MaterializeInnerOutcomeOps where
  writeField := materializeInnerOutcomeFieldWrite
  writeOutcome := materializeInnerWriteOutcome
  readField := materializeInnerOutcomeField

/-- The `Outcome` cell is writable and has room for the three fields. -/
def MaterializeInnerOutcomeWritable (m : Mem) (outDesc : PtrDesc) : Prop :=
  outDesc.isConst = false ∧
    ∃ c : Cell, m.cells outDesc.alloc = some c ∧
      outDesc.offset + 24 ≤ c.extent

/-- Exact denotation of a three-field outcome write: no write outside the
24-byte `Outcome` range, cell metadata preserved, and the three field readbacks
equal the written values. -/
def MaterializeInnerOutcomeWriteSpec (m m' : Mem) (outDesc : PtrDesc)
    (status reason offset : Nat) : Prop :=
  outDesc.isConst = false ∧
  m' = materializeInnerWriteOutcome m outDesc status reason offset ∧
  (∀ c : Cell, m.cells outDesc.alloc = some c →
    ∃ c' : Cell, m'.cells outDesc.alloc = some c' ∧
      c'.gen = c.gen ∧ c'.extent = c.extent ∧ c'.owner = c.owner ∧
      c'.refs = c.refs ∧ c'.borrows = c.borrows ∧
      (∀ j, j < outDesc.offset ∨ outDesc.offset + 24 ≤ j →
        c'.bytes j = c.bytes j ∧ c'.init j = c.init j)) ∧
  (∀ id : AllocId, id ≠ outDesc.alloc → m'.cells id = m.cells id) ∧
  materializeInnerOutcomeField m' outDesc 0 = status ∧
  materializeInnerOutcomeField m' outDesc 8 = reason ∧
  materializeInnerOutcomeField m' outDesc 16 = offset

/-! ## Outcome write readback and frame facts -/

private theorem materializeInnerWriteBytes_get_word (c : Cell) (base v n : Nat)
    {j : Nat} (hj : j < n) :
    (c.writeBytes base v n).bytes (base + j) =
      Zjson.Semantics.Model.wordByte v j := by
  have hlt : base + j < base + n := Nat.add_lt_add_left hj base
  have hge : base ≤ base + j := Nat.le_add_right base j
  have hsub : base + j - base = j := Nat.add_sub_cancel_left base j
  simp [Cell.writeBytes, hlt, hge, hsub, Zjson.Semantics.Model.wordByte,
    Nat.shiftRight_eq_div_pow]

private theorem materializeInnerBytesNat_write_same (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).bytesNat base n = v % 2 ^ (8 * n) := by
  unfold Cell.bytesNat
  rw [Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (c.writeBytes base v n).toAlloc base v n]
  intro j hj
  exact materializeInnerWriteBytes_get_word c base v n hj

private theorem materializeInnerWriteBytes_other (c : Cell) (base v n : Nat)
    {j : Nat} (hnot : ¬ (base ≤ j ∧ j < base + n)) :
    (c.writeBytes base v n).bytes j = c.bytes j := by
  unfold Cell.writeBytes
  have hc : ¬ (j < base + n ∧ base ≤ j) := fun h => hnot ⟨h.2, h.1⟩
  simp [hc]

private theorem materializeInnerWriteBytes_init_other (c : Cell)
    (base v n : Nat) {j : Nat}
    (hnot : ¬ (base ≤ j ∧ j < base + n)) :
    (c.writeBytes base v n).init j = c.init j := by
  unfold Cell.writeBytes
  have hc : ¬ (j < base + n ∧ base ≤ j) := fun h => hnot ⟨h.2, h.1⟩
  simp [hc]

private theorem materializeInnerBytesNat_write_disjoint (c : Cell)
    (base v n base' n' : Nat)
    (hdisj : base + n ≤ base' ∨ base' + n' ≤ base) :
    (c.writeBytes base v n).bytesNat base' n' = c.bytesNat base' n' := by
  unfold Cell.bytesNat
  rw [Zjson.Semantics.Model.Ptr.bytesNat_congr
    c.toAlloc (c.writeBytes base v n).toAlloc base' n']
  intro j hj
  apply materializeInnerWriteBytes_other
  rcases hdisj with h | h <;> omega

theorem materializeInnerOutcomeFieldWrite_same (m : Mem) (outDesc : PtrDesc)
    (fieldOff value : Nat) {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    materializeInnerOutcomeField
        (materializeInnerOutcomeFieldWrite m outDesc fieldOff value)
        outDesc fieldOff = value % 2 ^ 64 := by
  unfold materializeInnerOutcomeFieldWrite materializeInnerOutcomeField
  simp [hc, Mem.setCell]
  simpa using materializeInnerBytesNat_write_same c
    (outDesc.offset + fieldOff) value 8

theorem materializeInnerOutcomeFieldWrite_other (m : Mem) (outDesc : PtrDesc)
    (fieldOff value otherOff : Nat)
    (hdisj : fieldOff + 8 ≤ otherOff ∨ otherOff + 8 ≤ fieldOff) :
    materializeInnerOutcomeField
        (materializeInnerOutcomeFieldWrite m outDesc fieldOff value)
        outDesc otherOff =
      materializeInnerOutcomeField m outDesc otherOff := by
  unfold materializeInnerOutcomeFieldWrite materializeInnerOutcomeField
  cases hc : m.cells outDesc.alloc with
  | none => simp [hc]
  | some c =>
      simp [hc, Mem.setCell]
      exact materializeInnerBytesNat_write_disjoint c
        (outDesc.offset + fieldOff) value 8
        (outDesc.offset + otherOff) 8 (by omega)

theorem materializeInnerOutcomeFieldWrite_cells (m : Mem) (outDesc : PtrDesc)
    (fieldOff value : Nat) {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    (materializeInnerOutcomeFieldWrite m outDesc fieldOff value).cells
        outDesc.alloc =
      some (c.writeBytes (outDesc.offset + fieldOff) value 8) := by
  unfold materializeInnerOutcomeFieldWrite
  simp [hc, Mem.setCell]

theorem materializeInnerOutcomeFieldWrite_cells_other (m : Mem)
    (outDesc : PtrDesc) (fieldOff value : Nat) {id : AllocId}
    (hid : id ≠ outDesc.alloc) :
    (materializeInnerOutcomeFieldWrite m outDesc fieldOff value).cells id =
      m.cells id := by
  unfold materializeInnerOutcomeFieldWrite
  cases hc : m.cells outDesc.alloc <;> simp [hc, Mem.setCell, hid]

theorem materializeInnerOutcomeFieldWrite_wf {m : Mem} (hwf : m.WF)
    (outDesc : PtrDesc) (fieldOff value : Nat) :
    (materializeInnerOutcomeFieldWrite m outDesc fieldOff value).WF := by
  unfold materializeInnerOutcomeFieldWrite
  cases hc : m.cells outDesc.alloc with
  | none => simpa [hc] using hwf
  | some c =>
      simp only [hc]
      exact Mem.setCell_wf hwf hc
        (Cell.writeBytes_gen c (outDesc.offset + fieldOff) value 8)

theorem materializeInnerWriteOutcome_wf {m : Mem} (hwf : m.WF)
    (outDesc : PtrDesc) (status reason offset : Nat) :
    (materializeInnerWriteOutcome m outDesc status reason offset).WF := by
  unfold materializeInnerWriteOutcome
  exact materializeInnerOutcomeFieldWrite_wf
    (materializeInnerOutcomeFieldWrite_wf
      (materializeInnerOutcomeFieldWrite_wf hwf outDesc 0 status)
      outDesc 8 reason)
    outDesc 16 offset

theorem materializeInnerWriteOutcome_readbacks (m : Mem) (outDesc : PtrDesc)
    (status reason offset : Nat) {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    materializeInnerOutcomeField
        (materializeInnerWriteOutcome m outDesc status reason offset)
        outDesc 0 = status % 2 ^ 64 ∧
    materializeInnerOutcomeField
        (materializeInnerWriteOutcome m outDesc status reason offset)
        outDesc 8 = reason % 2 ^ 64 ∧
    materializeInnerOutcomeField
        (materializeInnerWriteOutcome m outDesc status reason offset)
        outDesc 16 = offset % 2 ^ 64 := by
  unfold materializeInnerWriteOutcome
  have h1 := materializeInnerOutcomeFieldWrite_cells
    m outDesc 0 status hc
  have h2 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite m outDesc 0 status)
    outDesc 8 reason h1
  refine ⟨?_, ?_, ?_⟩
  · rw [materializeInnerOutcomeFieldWrite_other _ _ 16 offset 0 (by omega)]
    rw [materializeInnerOutcomeFieldWrite_other _ _ 8 reason 0 (by omega)]
    exact materializeInnerOutcomeFieldWrite_same m outDesc 0 status hc
  · rw [materializeInnerOutcomeFieldWrite_other _ _ 16 offset 8 (by omega)]
    exact materializeInnerOutcomeFieldWrite_same _ outDesc 8 reason h1
  · exact materializeInnerOutcomeFieldWrite_same _ outDesc 16 offset h2

theorem materializeInnerWriteOutcome_readbacks_of_lt {m : Mem}
    (outDesc : PtrDesc) {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c)
    (hs : status < 2 ^ 64) (hr : reason < 2 ^ 64)
    (ho : offset < 2 ^ 64) :
    materializeInnerOutcomeField
        (materializeInnerWriteOutcome m outDesc status reason offset) outDesc 0 =
        status ∧
      materializeInnerOutcomeField
        (materializeInnerWriteOutcome m outDesc status reason offset) outDesc 8 =
        reason ∧
      materializeInnerOutcomeField
        (materializeInnerWriteOutcome m outDesc status reason offset) outDesc 16 =
        offset := by
  have hrb := materializeInnerWriteOutcome_readbacks m outDesc status reason offset hc
  refine ⟨?_, ?_, ?_⟩
  · simpa [Nat.mod_eq_of_lt hs] using hrb.1
  · simpa [Nat.mod_eq_of_lt hr] using hrb.2.1
  · simpa [Nat.mod_eq_of_lt ho] using hrb.2.2

theorem M1ProtectedCell.validUtf8Source_preserves {A : AllocOp}
    {E : Utf8CheckOp} {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    {st : FusedDomState} {id : AllocId}
    (hA : A.Admissible) (hmwf : m.WF) (hprot : M1ProtectedCell id m st) :
    (match validUtf8Source A E pbytes n m with
     | .ok _ m' _ => M1ProtectedCell id m' st
     | .noMemory m' => M1ProtectedCell id m' st
     | .overflow m' => M1ProtectedCell id m' st) := by
  have hcells := validUtf8Source_preserves_cell (A := A) (E := E)
    (pbytes := pbytes) (n := n) (m := m) (id := id)
    hA hmwf (M1ProtectedCell.cells hprot)
  cases hv : validUtf8Source A E pbytes n m with
  | ok b m' obj =>
      rw [hv] at hcells
      have hne : m'.cells id ≠ none := by
        rw [show m'.cells id = m.cells id from hcells]
        exact M1ProtectedCell.cells hprot
      exact ⟨hne, hprot.stack, hprot.cache, hprot.scratch⟩
  | noMemory m' =>
      rw [hv] at hcells
      have hne : m'.cells id ≠ none := by
        rw [show m'.cells id = m.cells id from hcells]
        exact M1ProtectedCell.cells hprot
      exact ⟨hne, hprot.stack, hprot.cache, hprot.scratch⟩
  | overflow m' =>
      rw [hv] at hcells
      have hne : m'.cells id ≠ none := by
        rw [show m'.cells id = m.cells id from hcells]
        exact M1ProtectedCell.cells hprot
      exact ⟨hne, hprot.stack, hprot.cache, hprot.scratch⟩

theorem materializeInnerDepthExit_readbacks {m : Mem} {st : FusedDomState}
    {outDesc : PtrDesc} (hmwf : m.WF)
    (hprot : M1ProtectedCell outDesc.alloc m st)
    {offset : Nat} (ho : offset < 2 ^ 64)
    (hzero : materializeInnerOutcomeField m outDesc 8 = 0) :
    let m1 := materializeInnerOutcomeFieldWrite m outDesc 0
      materializeInnerStatusDepthExceeded
    let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 16 offset
    let d := FusedDeinitDenotes m2 st
    d.2.WF ∧
      materializeInnerOutcomeField d.2 outDesc 0 =
        materializeInnerStatusDepthExceeded ∧
      materializeInnerOutcomeField d.2 outDesc 8 = 0 ∧
      materializeInnerOutcomeField d.2 outDesc 16 = offset := by
  intro m1 m2 d
  obtain ⟨c, hc⟩ : ∃ c : Cell, m.cells outDesc.alloc = some c := by
    cases h : m.cells outDesc.alloc with
    | none => exact absurd h (M1ProtectedCell.cells hprot)
    | some c => exact ⟨c, rfl⟩
  have hm1wf : m1.WF :=
    materializeInnerOutcomeFieldWrite_wf hmwf outDesc 0
      materializeInnerStatusDepthExceeded
  have hm2wf : m2.WF :=
    materializeInnerOutcomeFieldWrite_wf hm1wf outDesc 16 offset
  have h1cell := materializeInnerOutcomeFieldWrite_cells m outDesc 0
    materializeInnerStatusDepthExceeded hc
  have h2cell := materializeInnerOutcomeFieldWrite_cells m1 outDesc 16
    offset h1cell
  have hm2ne : m2.cells outDesc.alloc ≠ none := by
    rw [h2cell]
    simp
  have hprot2 : M1ProtectedCell outDesc.alloc m2 st :=
    ⟨hm2ne, hprot.stack, hprot.cache, hprot.scratch⟩
  have hd : d = FusedDeinitDenotes m2 st := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact FusedDeinitDenotes_wf hm2wf
  · rw [hd]
    have hcells : (FusedDeinitDenotes m2 st).2.cells outDesc.alloc =
        m2.cells outDesc.alloc :=
      FusedDeinitDenotes_preserves_protected (id := outDesc.alloc) hprot2
    have hf : materializeInnerOutcomeField
        (FusedDeinitDenotes m2 st).2 outDesc 0 =
        materializeInnerOutcomeField m2 outDesc 0 := by
      unfold materializeInnerOutcomeField
      rw [hcells]
    rw [hf]
    rw [materializeInnerOutcomeFieldWrite_other _ _ 16 offset 0 (by omega)]
    exact materializeInnerOutcomeFieldWrite_same m outDesc 0
      materializeInnerStatusDepthExceeded hc
  · rw [hd]
    have hcells : (FusedDeinitDenotes m2 st).2.cells outDesc.alloc =
        m2.cells outDesc.alloc :=
      FusedDeinitDenotes_preserves_protected (id := outDesc.alloc) hprot2
    have hf : materializeInnerOutcomeField
        (FusedDeinitDenotes m2 st).2 outDesc 8 =
        materializeInnerOutcomeField m2 outDesc 8 := by
      unfold materializeInnerOutcomeField
      rw [hcells]
    rw [hf]
    rw [materializeInnerOutcomeFieldWrite_other _ _ 16 offset 8 (by omega)]
    rw [materializeInnerOutcomeFieldWrite_other _ _ 0
      materializeInnerStatusDepthExceeded 8 (by omega)]
    exact hzero
  · rw [hd]
    have hcells : (FusedDeinitDenotes m2 st).2.cells outDesc.alloc =
        m2.cells outDesc.alloc :=
      FusedDeinitDenotes_preserves_protected (id := outDesc.alloc) hprot2
    have hf : materializeInnerOutcomeField
        (FusedDeinitDenotes m2 st).2 outDesc 16 =
        materializeInnerOutcomeField m2 outDesc 16 := by
      unfold materializeInnerOutcomeField
      rw [hcells]
    rw [hf]
    have hs := materializeInnerOutcomeFieldWrite_same m1 outDesc 16 offset h1cell
    simpa [Nat.mod_eq_of_lt ho] using hs

theorem materializeInnerWriteOutcome_cells_ne_none {m : Mem}
    (outDesc : PtrDesc) {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    (materializeInnerWriteOutcome m outDesc status reason offset).cells
        outDesc.alloc ≠ none := by
  have h1 := materializeInnerOutcomeFieldWrite_cells m outDesc 0 status hc
  have h2 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite m outDesc 0 status)
    outDesc 8 reason h1
  have h3 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite
      (materializeInnerOutcomeFieldWrite m outDesc 0 status)
      outDesc 8 reason) outDesc 16 offset h2
  unfold materializeInnerWriteOutcome
  rw [h3]
  simp

theorem materializeInnerRefusalExit_readbacks {m : Mem} {st : FusedDomState}
    {outDesc : PtrDesc} (hmwf : m.WF)
    (hprot : M1ProtectedCell outDesc.alloc m st)
    {status reason offset : Nat}
    (hs : status < 2 ^ 64) (hr : reason < 2 ^ 64)
    (ho : offset < 2 ^ 64) :
    let mOut := materializeInnerWriteOutcome m outDesc status reason offset
    let d := FusedDeinitDenotes mOut st
    d.2.WF ∧
      materializeInnerOutcomeField d.2 outDesc 0 = status ∧
      materializeInnerOutcomeField d.2 outDesc 8 = reason ∧
      materializeInnerOutcomeField d.2 outDesc 16 = offset := by
  intro mOut d
  obtain ⟨c, hc⟩ : ∃ c : Cell, m.cells outDesc.alloc = some c := by
    cases h : m.cells outDesc.alloc with
    | none => exact absurd h (M1ProtectedCell.cells hprot)
    | some c => exact ⟨c, rfl⟩
  have hmOutwf : mOut.WF :=
    materializeInnerWriteOutcome_wf hmwf outDesc status reason offset
  have h1 := materializeInnerOutcomeFieldWrite_cells m outDesc 0 status hc
  have h2 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite m outDesc 0 status)
    outDesc 8 reason h1
  have h3 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite
      (materializeInnerOutcomeFieldWrite m outDesc 0 status)
      outDesc 8 reason) outDesc 16 offset h2
  have hmOutNe : mOut.cells outDesc.alloc ≠ none := by
    unfold mOut materializeInnerWriteOutcome
    rw [h3]
    simp
  have hprotOut : M1ProtectedCell outDesc.alloc mOut st :=
    ⟨hmOutNe, hprot.stack, hprot.cache, hprot.scratch⟩
  have hd : d = FusedDeinitDenotes mOut st := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact FusedDeinitDenotes_wf hmOutwf
  · rw [hd]
    have hcells : (FusedDeinitDenotes mOut st).2.cells outDesc.alloc =
        mOut.cells outDesc.alloc :=
      FusedDeinitDenotes_preserves_protected (id := outDesc.alloc) hprotOut
    have hf : materializeInnerOutcomeField
        (FusedDeinitDenotes mOut st).2 outDesc 0 =
        materializeInnerOutcomeField mOut outDesc 0 := by
      unfold materializeInnerOutcomeField
      rw [hcells]
    rw [hf]
    exact (materializeInnerWriteOutcome_readbacks_of_lt outDesc hc hs hr ho).1
  · rw [hd]
    have hcells : (FusedDeinitDenotes mOut st).2.cells outDesc.alloc =
        mOut.cells outDesc.alloc :=
      FusedDeinitDenotes_preserves_protected (id := outDesc.alloc) hprotOut
    have hf : materializeInnerOutcomeField
        (FusedDeinitDenotes mOut st).2 outDesc 8 =
        materializeInnerOutcomeField mOut outDesc 8 := by
      unfold materializeInnerOutcomeField
      rw [hcells]
    rw [hf]
    exact (materializeInnerWriteOutcome_readbacks_of_lt outDesc hc hs hr ho).2.1
  · rw [hd]
    have hcells : (FusedDeinitDenotes mOut st).2.cells outDesc.alloc =
        mOut.cells outDesc.alloc :=
      FusedDeinitDenotes_preserves_protected (id := outDesc.alloc) hprotOut
    have hf : materializeInnerOutcomeField
        (FusedDeinitDenotes mOut st).2 outDesc 16 =
        materializeInnerOutcomeField mOut outDesc 16 := by
      unfold materializeInnerOutcomeField
      rw [hcells]
    rw [hf]
    exact (materializeInnerWriteOutcome_readbacks_of_lt outDesc hc hs hr ho).2.2

theorem materializeInnerWriteOutcome_spec_zero {m : Mem} (hwf : m.WF)
    {outDesc : PtrDesc} (hout : MaterializeInnerOutcomeWritable m outDesc) :
    MaterializeInnerOutcomeWriteSpec m
      (materializeInnerWriteOutcome m outDesc 0 0 0) outDesc 0 0 0 := by
  obtain ⟨hconst, c0, hc0, hext⟩ := hout
  refine ⟨hconst, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hcEq : c0 = c := by
      rw [hc0] at hc
      exact Option.some.inj hc
    subst c
    let c1 : Cell := c0.writeBytes (outDesc.offset + 0) 0 8
    let c2 : Cell := c1.writeBytes (outDesc.offset + 8) 0 8
    let c3 : Cell := c2.writeBytes (outDesc.offset + 16) 0 8
    have hcell : (materializeInnerWriteOutcome m outDesc 0 0 0).cells
        outDesc.alloc = some c3 := by
      unfold materializeInnerWriteOutcome
      have h1 := materializeInnerOutcomeFieldWrite_cells
        m outDesc 0 0 hc0
      have h2 := materializeInnerOutcomeFieldWrite_cells
        (materializeInnerOutcomeFieldWrite m outDesc 0 0)
        outDesc 8 0 h1
      have h3 := materializeInnerOutcomeFieldWrite_cells
        (materializeInnerOutcomeFieldWrite
          (materializeInnerOutcomeFieldWrite m outDesc 0 0) outDesc 8 0)
        outDesc 16 0 h2
      simpa [c1, c2, c3] using h3
    refine ⟨c3, hcell, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro j hj
    have hnot3 : ¬ (outDesc.offset + 16 ≤ j ∧
        j < outDesc.offset + 16 + 8) := by omega
    have hnot2 : ¬ (outDesc.offset + 8 ≤ j ∧
        j < outDesc.offset + 8 + 8) := by omega
    have hnot1 : ¬ (outDesc.offset + 0 ≤ j ∧
        j < outDesc.offset + 0 + 8) := by omega
    constructor
    · simp only [c3, c2, c1]
      rw [materializeInnerWriteBytes_other _ _ _ _ hnot3]
      rw [materializeInnerWriteBytes_other _ _ _ _ hnot2]
      rw [materializeInnerWriteBytes_other _ _ _ _ hnot1]
    · simp only [c3, c2, c1]
      rw [materializeInnerWriteBytes_init_other _ _ _ _ hnot3]
      rw [materializeInnerWriteBytes_init_other _ _ _ _ hnot2]
      rw [materializeInnerWriteBytes_init_other _ _ _ _ hnot1]
  · intro id hid
    unfold materializeInnerWriteOutcome
    rw [materializeInnerOutcomeFieldWrite_cells_other _ outDesc 16 0 hid]
    rw [materializeInnerOutcomeFieldWrite_cells_other _ outDesc 8 0 hid]
    exact materializeInnerOutcomeFieldWrite_cells_other m outDesc 0 0 hid
  · have hrb := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hc0
    simpa using hrb.1
  · have hrb := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hc0
    simpa using hrb.2.1
  · have hrb := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hc0
    simpa using hrb.2.2

/-! ## Document byte view and the exact-form pre-scan -/

/-- The document byte view `doc[i]` over M1 memory. -/
def materializeInnerDocumentBytes (doc : Ptr) (m : Mem) : Nat → UInt8 :=
  fun i =>
    match m.cells doc.prov.id with
    | some c => c.bytes (doc.offset + i * doc.width)
    | none => 0

/-- The document bytes as a `Bytes` value for the parser and fused model. -/
def materializeInnerDocBytes (doc : Ptr) (m : Mem) (n : Nat) : Bytes :=
  ByteString.literal
    ((List.range n).map (fun i => materializeInnerDocumentBytes doc m i))

/-- Pointer arithmetic `doc + k` for a `[*]const u8` pointer. -/
def materializeInnerDocPtrAt (doc : Ptr) (k : Nat) : Ptr :=
  { doc with offset := doc.offset + k * doc.width }

/-- `while (s < n and isWs(doc[s])) s += 1`, with fuel `n`. -/
def materializeInnerScanFront (pbytes : Nat → UInt8) (n : Nat) :
    Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
      if s < n ∧ IsSpaceB (pbytes s) then
        materializeInnerScanFront pbytes n fuel (s + 1)
      else s

/-- `while (e > s and isWs(doc[e - 1])) e -= 1`, with fuel `n`. -/
def materializeInnerScanBack (pbytes : Nat → UInt8) (lower : Nat) :
    Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e =>
      if e > lower ∧ IsSpaceB (pbytes (e - 1)) then
        materializeInnerScanBack pbytes lower fuel (e - 1)
      else e

/-- The whitespace-trimmed bounds `(s, e)`: leading index after `s` scan and
one-past trailing index after `e` scan. -/
def materializeInnerTrimBounds (pbytes : Nat → UInt8) (n : Nat) : Nat × Nat :=
  let s := materializeInnerScanFront pbytes n n 0
  let e := materializeInnerScanBack pbytes s n n
  (s, e)

/-- Byte-wise literal match at `start`. -/
def materializeInnerMatchAt (pbytes : Nat → UInt8) (start : Nat) :
    List UInt8 → Bool
  | [] => true
  | b :: rest =>
      decide (pbytes start = b) &&
        materializeInnerMatchAt pbytes (start + 1) rest

private theorem map_range_succ_cons {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 1)).map f =
      f 0 :: (List.range n).map (fun j => f (j + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private theorem range_map_drop_eq (f : Nat → UInt8) (n s : Nat) (hs : s ≤ n) :
    ((List.range n).map f).drop s =
      (List.range (n - s)).map (fun j => f (s + j)) := by
  induction n generalizing s f with
  | zero =>
      have hs0 : s = 0 := by omega
      subst hs0
      simp
  | succ n ih =>
      cases s with
      | zero => simp
      | succ s =>
          have hs' : s ≤ n := by omega
          rw [map_range_succ_cons (f := f) n, List.drop_succ_cons]
          rw [ih (s := s) (f := fun j => f (j + 1)) hs']
          have hsub : n + 1 - (s + 1) = n - s := by omega
          rw [hsub]
          apply List.map_congr_left
          intro j hj
          congr 1
          omega

private theorem map_range_drop_cons (f : Nat → UInt8) (n s : Nat)
    (hs : s < n) :
    ((List.range n).map f).drop s =
      f s :: ((List.range n).map f).drop (s + 1) := by
  rw [range_map_drop_eq f n s (Nat.le_of_lt hs),
    range_map_drop_eq f n (s + 1) (Nat.succ_le_of_lt hs)]
  have hsub : n - s = (n - (s + 1)) + 1 := by omega
  rw [hsub, map_range_succ_cons]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j hj
  congr 1
  omega

private theorem materializeInnerMatchAt_eq_true_iff
    (pbytes : Nat → UInt8) (start : Nat) (form : List UInt8) :
    materializeInnerMatchAt pbytes start form = true ↔
      (List.range form.length).map (fun j => pbytes (start + j)) = form := by
  induction form generalizing start with
  | nil => simp [materializeInnerMatchAt]
  | cons b rest ih =>
      rw [materializeInnerMatchAt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ih (start + 1)]
      constructor
      · rintro ⟨hb, hrest⟩
        rw [List.length_cons, map_range_succ_cons, List.cons.injEq]
        constructor
        · simpa using hb
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest
      · intro h
        rw [List.length_cons, map_range_succ_cons] at h
        rw [List.cons.injEq] at h
        refine ⟨?_, ?_⟩
        · simpa using h.1
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.2

private theorem materializeInnerScanFront_eq_leadSpaces
    (pbytes : Nat → UInt8) (n fuel s : Nat) (hs : s ≤ n)
    (hfuel : n ≤ fuel + s) :
    materializeInnerScanFront pbytes n fuel s =
      s + ModelFused.leadSpaces
        (((List.range n).map pbytes).drop s) := by
  induction fuel generalizing s with
  | zero =>
      have hn : n = s := by omega
      rw [hn]
      simp [materializeInnerScanFront, ModelFused.leadSpaces,
        range_map_drop_eq pbytes s s (Nat.le_refl s)]
  | succ fuel ih =>
      by_cases hslt : s < n
      · have hcons := map_range_drop_cons pbytes n s hslt
        rw [materializeInnerScanFront]
        by_cases hsp : IsSpaceB (pbytes s) = true
        · rw [if_pos ⟨hslt, hsp⟩]
          rw [ih (s + 1) (by omega) (by omega)]
          rw [hcons]
          simp [ModelFused.leadSpaces, hsp]
          omega
        · have hspf : IsSpaceB (pbytes s) = false := by
            cases h : IsSpaceB (pbytes s) <;> simp_all
          rw [if_neg (by simp [hslt, hsp])]
          rw [hcons]
          simp [ModelFused.leadSpaces, hspf]
      · have hn : n = s := by omega
        rw [hn]
        rw [materializeInnerScanFront]
        rw [if_neg (by omega)]
        rw [range_map_drop_eq pbytes s s (Nat.le_refl s)]
        simp [ModelFused.leadSpaces]

private theorem leadSpaces_le_length (l : List UInt8) :
    ModelFused.leadSpaces l ≤ l.length := by
  induction l with
  | nil => simp [ModelFused.leadSpaces]
  | cons b t ih =>
      by_cases hb : IsSpaceB b = true
      · simp [ModelFused.leadSpaces, hb]
        omega
      · simp [ModelFused.leadSpaces, hb]

private theorem materializeInnerScanBack_le (pbytes : Nat → UInt8)
    (lower e fuel : Nat) :
    materializeInnerScanBack pbytes lower fuel e ≤ e := by
  induction fuel generalizing e with
  | zero => exact Nat.le_refl e
  | succ fuel ih =>
      rw [materializeInnerScanBack]
      by_cases hcond : e > lower ∧ IsSpaceB (pbytes (e - 1)) = true
      · rw [if_pos hcond]
        exact Nat.le_trans (ih (e - 1)) (Nat.sub_le e 1)
      · rw [if_neg hcond]
        exact Nat.le_refl e

private theorem materializeInnerScanBack_eq_scanFront_rev
    (pbytes : Nat → UInt8) (n lower e fuel : Nat)
    (hlo : lower ≤ e) (he : e ≤ n) (hfuel : e - lower ≤ fuel) :
    n - materializeInnerScanBack pbytes lower fuel e =
      materializeInnerScanFront (fun j => pbytes (n - 1 - j))
        (n - lower) fuel (n - e) := by
  induction fuel generalizing e with
  | zero =>
      rfl
  | succ fuel ih =>
      rw [materializeInnerScanBack]
      by_cases hcond : e > lower ∧ IsSpaceB (pbytes (e - 1)) = true
      · rw [if_pos hcond]
        have hlo' : lower ≤ e - 1 := by omega
        have he' : e - 1 ≤ n := by omega
        have hf' : e - 1 - lower ≤ fuel := by omega
        rw [ih (e - 1) hlo' he' hf']
        have hstart : n - e < n - lower := by omega
        have hidx : n - 1 - (n - e) = e - 1 := by omega
        have hq : IsSpaceB ((fun j => pbytes (n - 1 - j)) (n - e)) = true := by
          simpa [hidx] using hcond.2
        rw [materializeInnerScanFront]
        rw [if_pos ⟨hstart, hq⟩]
        congr 1
        omega
      · rw [if_neg hcond]
        have hnotq : ¬ (n - e < n - lower ∧
            IsSpaceB ((fun j => pbytes (n - 1 - j)) (n - e)) = true) := by
          intro hq
          apply hcond
          refine ⟨by omega, ?_⟩
          have hidx : n - 1 - (n - e) = e - 1 := by omega
          simpa [hidx] using hq.2
        rw [materializeInnerScanFront]
        rw [if_neg hnotq]

private theorem range_map_sub_append_zero (m : Nat) :
    (List.range m).map (fun j => m - j) ++ [0] =
      m :: (List.range m).map (fun j => m - 1 - j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [map_range_succ_cons (f := fun j => m + 1 - j),
        map_range_succ_cons (f := fun j => m + 1 - 1 - j),
        List.cons_append]
      have h1 : (List.range m).map (fun j => m + 1 - (j + 1)) =
          (List.range m).map (fun j => m - j) := by
        apply List.map_congr_left
        intro j hj
        have hjlt : j < m := by simpa using hj
        change m + 1 - (j + 1) = m - j
        omega
      have h2 : (List.range m).map (fun j => m + 1 - 1 - (j + 1)) =
          (List.range m).map (fun j => m - 1 - j) := by
        apply List.map_congr_left
        intro j hj
        have hjlt : j < m := by simpa using hj
        change m + 1 - 1 - (j + 1) = m - 1 - j
        omega
      rw [h1, ih, h2]
      simp

private theorem range_reverse_eq_map (m : Nat) :
    (List.range m).reverse = (List.range m).map (fun j => m - 1 - j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hcomp : (List.range m).map (Nat.succ ∘ fun j => m - 1 - j) =
          (List.range m).map (fun j => m - j) := by
        apply List.map_congr_left
        intro j hj
        have hjlt : j < m := by simpa using hj
        dsimp only [Function.comp]
        change (m - 1 - j) + 1 = m - j
        omega
      have hL : (List.range (m + 1)).reverse =
          (List.range m).map (fun j => m - j) ++ [0] := by
        rw [List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse,
          ih, List.map_map, hcomp]
      have hR : (List.range (m + 1)).map (fun j => m + 1 - 1 - j) =
          m :: (List.range m).map (fun j => m - 1 - j) := by
        rw [map_range_succ_cons (f := fun j => m + 1 - 1 - j) m]
        have hhead : m + 1 - 1 - 0 = m := by omega
        have htail : (List.range m).map (fun j => m + 1 - 1 - (j + 1)) =
            (List.range m).map (fun j => m - 1 - j) := by
          apply List.map_congr_left
          intro j hj
          have hjlt : j < m := by simpa using hj
          change m + 1 - 1 - (j + 1) = m - 1 - j
          omega
        rw [hhead, htail]
      rw [hL, range_map_sub_append_zero m, hR]

private theorem range_map_reverse_eq (f : Nat → UInt8) (n s : Nat) (hs : s ≤ n) :
    ((List.range (n - s)).map (fun j => f (n - 1 - j))) =
      (((List.range (n - s)).map (fun j => f (s + j))).reverse) := by
  have hm : n = s + (n - s) := by omega
  rw [← List.map_reverse, range_reverse_eq_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hjlt : j < n - s := by simpa using hj
  congr 1
  change n - 1 - j = s + (n - s - 1 - j)
  omega

private theorem materializeInnerScanBack_eq_leadSpaces_reverse
    (pbytes : Nat → UInt8) (n s : Nat) (hs : s ≤ n) :
    materializeInnerScanBack pbytes s n n =
      n - ModelFused.leadSpaces
        ((((List.range n).map pbytes).drop s).reverse) := by
  have h1 := materializeInnerScanBack_eq_scanFront_rev
    pbytes n s n n hs (Nat.le_refl n) (by omega)
  have hfront := materializeInnerScanFront_eq_leadSpaces
    (fun j => pbytes (n - 1 - j)) (n - s) n 0
    (by omega) (by omega)
  have hmap : ((List.range (n - s)).map (fun j => pbytes (n - 1 - j))) =
      ((((List.range n).map pbytes).drop s).reverse) := by
    rw [range_map_drop_eq pbytes n s hs]
    exact range_map_reverse_eq pbytes n s hs
  have hfront0 : materializeInnerScanFront
      (fun j => pbytes (n - 1 - j)) (n - s) n 0 =
      ModelFused.leadSpaces
        ((List.range (n - s)).map (fun j => pbytes (n - 1 - j))) := by
    simpa using hfront
  have h1' : n - materializeInnerScanBack pbytes s n n =
      materializeInnerScanFront (fun j => pbytes (n - 1 - j))
        (n - s) n 0 := by
    simpa [Nat.sub_self] using h1
  have hscan : n - materializeInnerScanBack pbytes s n n =
      ModelFused.leadSpaces
        ((((List.range n).map pbytes).drop s).reverse) := by
    rw [h1', hfront0, hmap]
  have hb_le := materializeInnerScanBack_le pbytes s n n
  have hlen : ((((List.range n).map pbytes).drop s).reverse).length = n - s := by
    rw [List.length_reverse, range_map_drop_eq pbytes n s hs]
    simp
  have hle := leadSpaces_le_length
    ((((List.range n).map pbytes).drop s).reverse)
  have hk_le : ModelFused.leadSpaces
      ((((List.range n).map pbytes).drop s).reverse) ≤ n := by
    calc ModelFused.leadSpaces
          ((((List.range n).map pbytes).drop s).reverse)
        ≤ ((((List.range n).map pbytes).drop s).reverse).length := hle
      _ = n - s := hlen
      _ ≤ n := by omega
  omega

/-- The six bounded exact tiny forms. -/
inductive MaterializeInnerExactForm where
  | emptyList
  | emptyDict
  | emptyString
  | trueLit
  | falseLit
  | nullLit
deriving Repr, DecidableEq

def MaterializeInnerExactForm.value :
    MaterializeInnerExactForm → LeanLLVM.JSON.Value
  | .emptyList => .array []
  | .emptyDict => .object []
  | .emptyString => .string []
  | .trueLit => .bool true
  | .falseLit => .bool false
  | .nullLit => .null

/-- The bounded exact-form pre-scan of `materializeInner`: `n ≤ 64` with the
whitespace-trimmed document exactly one of `[]`, `{}`, `""`, `true`, `false`,
`null`, in source check order. -/
def materializeInnerExactForm? (pbytes : Nat → UInt8) (n : Nat) :
    Option MaterializeInnerExactForm :=
  if n ≤ materializeInnerTinyBound then
    let s := (materializeInnerTrimBounds pbytes n).1
    let e := (materializeInnerTrimBounds pbytes n).2
    let len := e - s
    if len = 2 then
      if materializeInnerMatchAt pbytes s [0x5B, 0x5D] then
        some MaterializeInnerExactForm.emptyList
      else if materializeInnerMatchAt pbytes s [0x7B, 0x7D] then
        some MaterializeInnerExactForm.emptyDict
      else if materializeInnerMatchAt pbytes s [0x22, 0x22] then
        some MaterializeInnerExactForm.emptyString
      else none
    else if len = 4 ∧
        materializeInnerMatchAt pbytes s [0x74, 0x72, 0x75, 0x65] then
      some MaterializeInnerExactForm.trueLit
    else if len = 5 ∧
        materializeInnerMatchAt pbytes s [0x66, 0x61, 0x6C, 0x73, 0x65] then
      some MaterializeInnerExactForm.falseLit
    else if len = 4 ∧
        materializeInnerMatchAt pbytes s [0x6E, 0x75, 0x6C, 0x6C] then
      some MaterializeInnerExactForm.nullLit
    else none
  else none

/-- The source exact-form value of a byte view, `none` when not one of the six
bounded forms. -/
def materializeInnerExactFormValue? (pbytes : Nat → UInt8) (n : Nat) :
    Option LeanLLVM.JSON.Value :=
  (materializeInnerExactForm? pbytes n).map MaterializeInnerExactForm.value

private theorem trimFront_eq_nil_of_allSpace {l : List UInt8}
    (h : ModelFused.allSpace l) : ModelFused.trimFront l = [] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      have hb := ModelFused.allSpace_head h
      have ht := ModelFused.allSpace_tail h
      simp [ModelFused.trimFront, hb, ih ht]

private theorem trimFront_nil_or_head_nonspace (l : List UInt8) :
    ModelFused.trimFront l = [] ∨
      ∃ b t, ModelFused.trimFront l = b :: t ∧ IsSpaceB b = false := by
  induction l with
  | nil => exact Or.inl rfl
  | cons b t ih =>
      by_cases hb : IsSpaceB b = true
      · simp only [ModelFused.trimFront, hb, if_true]
        exact ih
      · have hbf : IsSpaceB b = false := by
          cases h : IsSpaceB b <;> simp_all
        refine Or.inr ⟨b, t, ?_, hbf⟩
        simp [ModelFused.trimFront, hbf]

private theorem trimFront_append_single_allSpace (l : List UInt8) (b : UInt8)
    (h : ModelFused.allSpace l) :
    ModelFused.trimFront (l ++ [b]) =
      if IsSpaceB b = true then [] else [b] := by
  induction l with
  | nil =>
      by_cases hb : IsSpaceB b = true
      · simp [ModelFused.trimFront, hb]
      · have hbf : IsSpaceB b = false := by
          cases h : IsSpaceB b <;> simp_all
        simp [ModelFused.trimFront, hbf, hb]
  | cons a t ih =>
      have ha := ModelFused.allSpace_head h
      have ht := ModelFused.allSpace_tail h
      simp [List.cons_append, ModelFused.trimFront, ha, ih ht]

private theorem trimFront_append_single_not_allSpace (l : List UInt8) (b : UInt8)
    (h : ¬ ModelFused.allSpace l) :
    ModelFused.trimFront (l ++ [b]) = ModelFused.trimFront l ++ [b] := by
  induction l with
  | nil => exact absurd ModelFused.allSpace_nil h
  | cons a t ih =>
      by_cases ha : IsSpaceB a = true
      · have hnt : ¬ ModelFused.allSpace t := by
          intro ht
          exact h (ModelFused.allSpace_cons ha ht)
        simp [List.cons_append, ModelFused.trimFront, ha, ih hnt]
      · have haf : IsSpaceB a = false := by
          cases h' : IsSpaceB a <;> simp_all
        simp [List.cons_append, ModelFused.trimFront, haf]

private theorem trimBack_cons_nonspace {b : UInt8} (hb : IsSpaceB b = false)
    (t : List UInt8) :
    ModelFused.trimBack (b :: t) = b :: ModelFused.trimBack t := by
  unfold ModelFused.trimBack
  simp only [List.reverse_cons]
  by_cases hall : ModelFused.allSpace t.reverse
  · have ht : ModelFused.allSpace t := by
      simpa using ModelFused.allSpace_reverse hall
    rw [trimFront_append_single_allSpace t.reverse b hall]
    simp [hb, trimFront_eq_nil_of_allSpace hall]
  · rw [trimFront_append_single_not_allSpace t.reverse b hall]
    simp

private theorem trimBack_cons_space_all {b : UInt8} (hb : IsSpaceB b = true)
    {t : List UInt8} (hall : ModelFused.allSpace t) :
    ModelFused.trimBack (b :: t) = [] := by
  unfold ModelFused.trimBack
  simp only [List.reverse_cons]
  have htr : ModelFused.allSpace t.reverse := ModelFused.allSpace_reverse hall
  rw [trimFront_append_single_allSpace t.reverse b htr]
  simp [hb]

private theorem trimBack_cons_space_not_all {b : UInt8} (hb : IsSpaceB b = true)
    {t : List UInt8} (hall : ¬ ModelFused.allSpace t) :
    ModelFused.trimBack (b :: t) = b :: ModelFused.trimBack t := by
  unfold ModelFused.trimBack
  simp only [List.reverse_cons]
  have htr : ¬ ModelFused.allSpace t.reverse := by
    intro hr
    exact hall (by simpa using ModelFused.allSpace_reverse hr)
  rw [trimFront_append_single_not_allSpace t.reverse b htr]
  simp

private theorem trimFront_trimBack_comm (l : List UInt8) :
    ModelFused.trimFront (ModelFused.trimBack l) =
      ModelFused.trimBack (ModelFused.trimFront l) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      by_cases hb : IsSpaceB b = true
      · have hft : ModelFused.trimFront (b :: t) = ModelFused.trimFront t := by
          simp [ModelFused.trimFront, hb]
        rw [hft]
        by_cases hall : ModelFused.allSpace t
        · have htb := trimBack_cons_space_all hb hall
          have htn := trimFront_eq_nil_of_allSpace hall
          rw [htb, htn]
          rfl
        · have htb := trimBack_cons_space_not_all hb hall
          rw [htb]
          have hftb : ModelFused.trimFront (b :: ModelFused.trimBack t) =
              ModelFused.trimFront (ModelFused.trimBack t) := by
            simp [ModelFused.trimFront, hb]
          rw [hftb, ih]
      · have hbf : IsSpaceB b = false := by
          cases h : IsSpaceB b <;> simp_all
        have hft : ModelFused.trimFront (b :: t) = b :: t := by
          simp [ModelFused.trimFront, hbf]
        have htb := trimBack_cons_nonspace hbf t
        rw [htb, hft]
        simp [ModelFused.trimFront, hbf, htb]

private theorem take_append_length (l1 l2 : List UInt8) :
    (l1 ++ l2).take l1.length = l1 := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
      simp [List.take_succ_cons, ih]

private theorem materializeInnerTrimmed_eq (pbytes : Nat → UInt8) (n : Nat) :
    let l := (List.range n).map pbytes
    let s := materializeInnerScanFront pbytes n n 0
    let e := materializeInnerScanBack pbytes s n n
    ModelFused.trimmed (ByteString.literal l) = (l.drop s).take (e - s) := by
  intro l s e
  have hs : s = ModelFused.leadSpaces l := by
    simpa using materializeInnerScanFront_eq_leadSpaces pbytes n n 0 (by omega) (by omega)
  have hsle : s ≤ n := by
    rw [hs]
    have hle := leadSpaces_le_length l
    have hlen : l.length = n := by simp [l]
    omega
  have he : e = n - ModelFused.leadSpaces ((l.drop s).reverse) := by
    simpa [l, s, e] using materializeInnerScanBack_eq_leadSpaces_reverse pbytes n s hsle
  have hfront : l.drop s = ModelFused.trimFront l := by
    rw [hs]
    exact (ModelFused.trimFront_eq_drop_leadSpaces l).symm
  have hlen_drop : (l.drop s).length = n - s := by
    simp [l]
  have htrimlen : (ModelFused.trimBack (l.drop s)).length =
      (l.drop s).length - ModelFused.leadSpaces ((l.drop s).reverse) := by
    unfold ModelFused.trimBack
    rw [ModelFused.trimFront_eq_drop_leadSpaces]
    simp
  have hback : (l.drop s).take (e - s) = ModelFused.trimBack (l.drop s) := by
    have hklen := leadSpaces_le_length (l.drop s).reverse
    have hlen : (l.drop s).length = n - s := hlen_drop
    have hlenrev : ((l.drop s).reverse).length = n - s := by simp [hlen]
    have hsub : e - s = (l.drop s).length -
        ModelFused.leadSpaces ((l.drop s).reverse) := by
      rw [he]
      omega
    rw [hsub]
    rw [← htrimlen]
    obtain ⟨post, -, hsplit⟩ := ModelFused.trimBack_spec (l.drop s)
    have htake := take_append_length (ModelFused.trimBack (l.drop s)) post
    rw [← hsplit] at htake
    exact htake
  rw [show ModelFused.trimmed (ByteString.literal l) =
      ModelFused.trimFront (ModelFused.trimBack l) from by
        simp [ModelFused.trimmed, ByteString.toList_literal]]
  rw [trimFront_trimBack_comm l]
  rw [← hfront]
  exact hback.symm

private theorem range_map_take (f : Nat → UInt8) (n m : Nat) (hm : m ≤ n) :
    ((List.range n).map f).take m = (List.range m).map f := by
  induction m generalizing n f with
  | zero => simp
  | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [map_range_succ_cons (f := f) n,
            map_range_succ_cons (f := f) m, List.take_succ_cons]
          congr 1
          exact ih (fun j => f (j + 1)) n (by omega)

private theorem materializeInnerTrimBounds_bounds (pbytes : Nat → UInt8) (n : Nat) :
    let s := materializeInnerScanFront pbytes n n 0
    let e := materializeInnerScanBack pbytes s n n
    s ≤ e ∧ e ≤ n := by
  intro s e
  have hs_eq : s = ModelFused.leadSpaces ((List.range n).map pbytes) := by
    simpa using materializeInnerScanFront_eq_leadSpaces pbytes n n 0 (by omega) (by omega)
  have hsle : s ≤ n := by
    rw [hs_eq]
    have hlen : ((List.range n).map pbytes).length = n := by simp
    have h := leadSpaces_le_length ((List.range n).map pbytes)
    omega
  have he_eq : e = n - ModelFused.leadSpaces
      ((((List.range n).map pbytes).drop s).reverse) := by
    simpa [s] using materializeInnerScanBack_eq_leadSpaces_reverse pbytes n s hsle
  have hlen : ((((List.range n).map pbytes).drop s).reverse).length = n - s := by
    rw [List.length_reverse, range_map_drop_eq pbytes n s hsle]
    simp
  have hk_le_ns : ModelFused.leadSpaces
      ((((List.range n).map pbytes).drop s).reverse) ≤ n - s := by
    rw [← hlen]
    exact leadSpaces_le_length ((((List.range n).map pbytes).drop s).reverse)
  constructor <;> omega

private theorem range_map_drop_take_eq (f : Nat → UInt8) (n s e : Nat)
    (hs : s ≤ n) (he : e ≤ n) (hse : s ≤ e) :
    ((((List.range n).map f).drop s).take (e - s)) =
      (List.range (e - s)).map (fun j => f (s + j)) := by
  rw [range_map_drop_eq f n s hs]
  have hle : e - s ≤ n - s := by omega
  exact range_map_take (fun j => f (s + j)) (n - s) (e - s) hle

private theorem materializeInnerTrim_matchAt_iff
    (pbytes : Nat → UInt8) (n s e : Nat)
    (hs : s ≤ n) (he : e ≤ n) (hse : s ≤ e)
    (pat : List UInt8) :
    let l := (List.range n).map pbytes
    ((l.drop s).take (e - s) = pat) ↔
      (e - s = pat.length ∧ materializeInnerMatchAt pbytes s pat = true) := by
  intro l
  constructor
  · intro h
    have hlenld : (l.drop s).length = n - s := by simp [l]
    have htake_len : ((l.drop s).take (e - s)).length = e - s := by
      rw [List.length_take, hlenld]
      exact Nat.min_eq_left (by omega)
    have hl := congrArg List.length h
    rw [htake_len] at hl
    refine ⟨hl, ?_⟩
    rw [materializeInnerMatchAt_eq_true_iff]
    have hsub : pat.length = e - s := hl.symm
    rw [hsub, ← range_map_drop_take_eq pbytes n s e hs he hse]
    exact h
  · rintro ⟨hlen, hmatch⟩
    rw [materializeInnerMatchAt_eq_true_iff] at hmatch
    rw [range_map_drop_take_eq pbytes n s e hs he hse]
    rw [hlen]
    exact hmatch

private theorem exactForm_match_eq (xs : List UInt8) :
    (match xs with
     | [0x5B, 0x5D] => some (LeanLLVM.JSON.Value.array [])
     | [0x7B, 0x7D] => some (LeanLLVM.JSON.Value.object [])
     | [0x22, 0x22] => some (LeanLLVM.JSON.Value.string [])
     | [0x74, 0x72, 0x75, 0x65] => some (LeanLLVM.JSON.Value.bool true)
     | [0x66, 0x61, 0x6C, 0x73, 0x65] => some (LeanLLVM.JSON.Value.bool false)
     | [0x6E, 0x75, 0x6C, 0x6C] => some LeanLLVM.JSON.Value.null
     | _ => none)
    =
    if xs.length = 2 then
      (if xs = [0x5B, 0x5D] then some (LeanLLVM.JSON.Value.array [])
       else if xs = [0x7B, 0x7D] then some (LeanLLVM.JSON.Value.object [])
       else if xs = [0x22, 0x22] then some (LeanLLVM.JSON.Value.string [])
       else none)
    else if xs.length = 4 ∧ xs = [0x74, 0x72, 0x75, 0x65] then
      some (LeanLLVM.JSON.Value.bool true)
    else if xs.length = 5 ∧ xs = [0x66, 0x61, 0x6C, 0x73, 0x65] then
      some (LeanLLVM.JSON.Value.bool false)
    else if xs.length = 4 ∧ xs = [0x6E, 0x75, 0x6C, 0x6C] then
      some LeanLLVM.JSON.Value.null
    else none := by
  rcases xs with _ | ⟨a0, r1⟩
  · simp
  · rcases r1 with _ | ⟨a1, r2⟩
    · simp
    · rcases r2 with _ | ⟨a2, r3⟩
      · simp
        repeat (first | split | simp_all)
      · rcases r3 with _ | ⟨a3, r4⟩
        · simp
          repeat (first | split | simp_all)
        · rcases r4 with _ | ⟨a4, r5⟩
          · simp
            repeat (first | split | simp_all)
          · rcases r5 with _ | ⟨a5, r6⟩
            · simp
              repeat (first | split | simp_all)
            · simp
              repeat (first | split | simp_all)

private theorem materializeInnerMatchAt_eq_decide_of_trim
    (pbytes : Nat → UInt8) (n s e : Nat) (xs : List UInt8)
    (hs : s ≤ n) (he : e ≤ n) (hse : s ≤ e)
    (hxs : xs = (((List.range n).map pbytes).drop s).take (e - s))
    (pat : List UInt8) (hlen : e - s = pat.length) :
    materializeInnerMatchAt pbytes s pat = decide (xs = pat) := by
  have hiff : xs = pat ↔ e - s = pat.length ∧
      materializeInnerMatchAt pbytes s pat = true := by
    rw [hxs]
    simpa using materializeInnerTrim_matchAt_iff pbytes n s e hs he hse pat
  by_cases h : xs = pat
  · have hmt : materializeInnerMatchAt pbytes s pat = true := (hiff.mp h).2
    simp [hmt, h]
  · have hmt : materializeInnerMatchAt pbytes s pat ≠ true := by
      intro ht
      exact h (hiff.mpr ⟨hlen, ht⟩)
    cases hb : materializeInnerMatchAt pbytes s pat <;> simp_all

private theorem materializeInnerExactForm_branch_eq
    (pbytes : Nat → UInt8) (n s e : Nat) (xs : List UInt8)
    (hs : s ≤ n) (he : e ≤ n) (hse : s ≤ e)
    (hxslen : xs.length = e - s)
    (hxs : xs = (((List.range n).map pbytes).drop s).take (e - s)) :
    (let len := e - s
     if len = 2 then
       if materializeInnerMatchAt pbytes s [0x5B, 0x5D] then some MaterializeInnerExactForm.emptyList
       else if materializeInnerMatchAt pbytes s [0x7B, 0x7D] then some MaterializeInnerExactForm.emptyDict
       else if materializeInnerMatchAt pbytes s [0x22, 0x22] then some MaterializeInnerExactForm.emptyString
       else none
     else if len = 4 ∧ materializeInnerMatchAt pbytes s [0x74, 0x72, 0x75, 0x65] then
       some MaterializeInnerExactForm.trueLit
     else if len = 5 ∧
         materializeInnerMatchAt pbytes s [0x66, 0x61, 0x6C, 0x73, 0x65] then
       some MaterializeInnerExactForm.falseLit
     else if len = 4 ∧ materializeInnerMatchAt pbytes s [0x6E, 0x75, 0x6C, 0x6C] then
       some MaterializeInnerExactForm.nullLit
     else none)
    =
    (if xs.length = 2 then
       if xs = [0x5B, 0x5D] then some MaterializeInnerExactForm.emptyList
       else if xs = [0x7B, 0x7D] then some MaterializeInnerExactForm.emptyDict
       else if xs = [0x22, 0x22] then some MaterializeInnerExactForm.emptyString
       else none
     else if xs.length = 4 ∧ xs = [0x74, 0x72, 0x75, 0x65] then some MaterializeInnerExactForm.trueLit
     else if xs.length = 5 ∧ xs = [0x66, 0x61, 0x6C, 0x73, 0x65] then some MaterializeInnerExactForm.falseLit
     else if xs.length = 4 ∧ xs = [0x6E, 0x75, 0x6C, 0x6C] then some MaterializeInnerExactForm.nullLit
     else none) := by
  dsimp only
  by_cases h2 : e - s = 2
  · have hm1 := materializeInnerMatchAt_eq_decide_of_trim pbytes n s e xs hs he hse hxs
      [0x5B, 0x5D] (by simpa using h2)
    have hm2 := materializeInnerMatchAt_eq_decide_of_trim pbytes n s e xs hs he hse hxs
      [0x7B, 0x7D] (by simpa using h2)
    have hm3 := materializeInnerMatchAt_eq_decide_of_trim pbytes n s e xs hs he hse hxs
      [0x22, 0x22] (by simpa using h2)
    simp [h2, hxslen, hm1, hm2, hm3, decide_eq_true_eq]
  · by_cases h4 : e - s = 4
    · have hmTrue := materializeInnerMatchAt_eq_decide_of_trim pbytes n s e xs hs he hse hxs
        [0x74, 0x72, 0x75, 0x65] (by simpa using h4)
      have hmNull := materializeInnerMatchAt_eq_decide_of_trim pbytes n s e xs hs he hse hxs
        [0x6E, 0x75, 0x6C, 0x6C] (by simpa using h4)
      simp [h2, h4, hxslen, hmTrue, hmNull, decide_eq_true_eq]
    · by_cases h5 : e - s = 5
      · have hmFalse := materializeInnerMatchAt_eq_decide_of_trim pbytes n s e xs hs he hse hxs
          [0x66, 0x61, 0x6C, 0x73, 0x65] (by simpa using h5)
        simp [h2, h4, h5, hxslen, hmFalse, decide_eq_true_eq]
      · simp [h2, h4, h5, hxslen]

private theorem materializeInnerExactFormValue?_agreement
    (pbytes : Nat → UInt8) (n : Nat) :
    materializeInnerExactFormValue? pbytes n =
      ModelFused.exactForm (ByteString.literal ((List.range n).map pbytes)) := by
  let l := (List.range n).map pbytes
  let s := materializeInnerScanFront pbytes n n 0
  let e := materializeInnerScanBack pbytes s n n
  let xs := (l.drop s).take (e - s)
  have hb := materializeInnerTrimBounds_bounds pbytes n
  have hse : s ≤ e := by simpa [l, s, e] using hb.1
  have hele : e ≤ n := by simpa [l, s, e] using hb.2
  have hsle : s ≤ n := Nat.le_trans hse hele
  have hxslen : xs.length = e - s := by
    have hlenld : (l.drop s).length = n - s := by simp [l]
    dsimp only [xs]
    rw [List.length_take, hlenld]
    exact Nat.min_eq_left (by omega)
  have hxs : xs = (((List.range n).map pbytes).drop s).take (e - s) := by
    simp [l, xs]
  have htrim : ModelFused.trimmed
      (ByteString.literal ((List.range n).map pbytes)) = xs := by
    simpa [l, s, e, xs] using materializeInnerTrimmed_eq pbytes n
  have hbranch := materializeInnerExactForm_branch_eq pbytes n s e xs
    hsle hele hse hxslen hxs
  unfold materializeInnerExactFormValue? materializeInnerExactForm? ModelFused.exactForm
  rw [materializeInnerTinyBound_eq_tinyBound]
  have hlenLit : (ByteString.literal ((List.range n).map pbytes)).length = n := by
    simp
  rw [hlenLit]
  by_cases hguard : n ≤ ModelFused.tinyBound
  · rw [if_pos hguard, if_pos hguard]
    dsimp only [materializeInnerTrimBounds, s, e] at hbranch ⊢
    rw [hbranch, htrim]
    apply Eq.trans ?_ (exactForm_match_eq xs).symm
    repeat (first | split | simp [Option.map, MaterializeInnerExactForm.value])
  · rw [if_neg hguard, if_neg hguard]
    rfl

/-! ## DOM constructor interface -/

/-- Frame condition for a single-invocation DOM constructor other than the
empty container constructors and `newAsciiString`: only the fused receiver's
CPython invocation advances and parser memory is unchanged. -/
structure MaterializeInnerDomFrame (s s' : ParserState) : Prop where
  doc_eq : s'.doc = s.doc
  n_eq : s'.n = s.n
  i_eq : s'.i = s.i
  mem_eq : s'.mem = s.mem
  sawHigh_eq : s'.sawHigh = s.sawHigh
  refusal_eq : s'.refusal = s.refusal
  cacheOn_eq : s'.cacheOn = s.cacheOn
  keyCache_eq : s'.keyCache = s.keyCache
  frames_eq : s'.snk.base.frames = s.snk.base.frames
  root_eq : s'.snk.base.refs.root = s.snk.base.refs.root
  stack_eq : s'.snk.base.refs.stack = s.snk.base.refs.stack
  cache_eq : s'.snk.base.refs.cache = s.snk.base.refs.cache

/-- Frame condition for a single-invocation `newAsciiString` call: the parser
control fields and the receiver's non-invocation state are unchanged, while
the parser memory may gain the lifted result cell. -/
structure MaterializeInnerNewAsciiFrame (s s' : ParserState) : Prop where
  doc_eq : s'.doc = s.doc
  n_eq : s'.n = s.n
  i_eq : s'.i = s.i
  sawHigh_eq : s'.sawHigh = s.sawHigh
  refusal_eq : s'.refusal = s.refusal
  cacheOn_eq : s'.cacheOn = s.cacheOn
  keyCache_eq : s'.keyCache = s.keyCache
  frames_eq : s'.snk.base.frames = s.snk.base.frames
  root_eq : s'.snk.base.refs.root = s.snk.base.refs.root
  stack_eq : s'.snk.base.refs.stack = s.snk.base.refs.stack
  cache_eq : s'.snk.base.refs.cache = s.snk.base.refs.cache

/-- A width-one source span of `len` readable bytes. -/
def MaterializeInnerReadableSpan (m : Mem) (src : Ptr) (len : Nat) : Prop :=
  src.width = 1 ∧ ∀ k, k < len → src.Readable m k

/-- The bytes read from a readable parser source span `(src, len)`. -/
def materializeInnerSourceSpanBytes (m : Mem) (src : Ptr) (len : Nat) :
    List UInt8 :=
  (List.range len).map (fun k => asciiSourceByte m src k)

/-- Parser-framed lifted `newAsciiString` relation: the CPython
`PyUnicode_New` call advances only the receiver invocation; on success the
source bytes from the parser document span are the exact code points of the
fresh ascii string, and the parser memory carries the parser-framed write
image `ParserStringWriteImage` (preserving every non-result cell and the
document cell, with the stored little-endian content equal to those source
bytes). -/
def MaterializeInnerNewAsciiLifted (S : Singletons) (E : Env)
    (s s' : ParserState) (src : Ptr) (len : Nat)
    (built : Except Fail ObjId) : Prop :=
  ∃ o : ObjId,
    built = .ok o ∧
    ParserNewAsciiStringOk S E s s'
      (materializeInnerSourceSpanBytes s.mem src len) o

/-- The fresh result cell of a parser-framed string write never overwrites a
live parser cell: `ParserStringWriteImage` freshness (`s.mem.cells o = none`)
together with the overlay clause preserves every cell already present before
the write, in particular the document and outcome cells on the `.emptyString`
exact-form path. -/
theorem materializeInnerStringWrite_preserves_cell {L : PyUnicodeLayout}
    {s s' : ParserState} {o : ObjId} {st : PyStr}
    (h : ParserStringWriteImage L s s' o st)
    {id : AllocId} (hlive : s.mem.cells id ≠ none) :
    s'.mem.cells id = s.mem.cells id := by
  unfold ParserStringWriteImage at h
  obtain ⟨cell, hrest⟩ := h
  have hfresh : s.mem.cells o = none := hrest.1
  have hoverlay : s'.mem = parserMemOverlayCell s.mem o cell := hrest.2.1
  have hne : id ≠ o := by
    intro heq
    rw [heq] at hlive
    rw [hfresh] at hlive
    exact hlive rfl
  rw [hoverlay]
  simp [parserMemOverlayCell, hne]

/-- Critical failure state for `newAsciiString`: raising the pinned
`PyUnicode_New` memory error leaves the parser memory untouched. -/
def materializeInnerNewAsciiFailureState (s : ParserState) : ParserState :=
  { s with
      snk := { s.snk with
        base := { s.snk.base with
          refs := { s.snk.base.refs with
            inv := s.snk.base.refs.inv.raise
              ⟨.memory, "PyUnicode_New", none, none⟩ } } } }

/-- `dom.newAsciiString(src, len)` over a readable source span: the successful
branch is the parser-framed lifted constructor relation, and every length has
a generic `PyUnicode_New` failure branch that raises the pinned `PyError`
without changing parser memory. -/
def MaterializeInnerNewAsciiCall (S : Singletons) (E : Env)
    (s s' : ParserState) (src : Ptr) (len : Nat)
    (built : Except Fail ObjId) : Prop :=
  MaterializeInnerNewAsciiFrame s s' ∧
    (MaterializeInnerNewAsciiLifted S E s s' src len built ∨
     (built = .error .pyError ∧ s'.mem = s.mem ∧
        s'.snk.base.refs.inv = s.snk.base.refs.inv.raise
          ⟨.memory, "PyUnicode_New", none, none⟩))

/-- `dom.newTrue()`: the pinned `True` singleton retained on the receiver. -/
def MaterializeInnerNewTrueCall (S : Singletons) (s s' : ParserState)
    (built : Except Fail ObjId) : Prop :=
  MaterializeInnerDomFrame s s' ∧ built = .ok S.true ∧
    s'.snk.base.refs.inv = (newTrueDenotes S s.snk.base.refs.inv).2

/-- `dom.newFalse()`: the pinned `False` singleton retained on the receiver. -/
def MaterializeInnerNewFalseCall (S : Singletons) (s s' : ParserState)
    (built : Except Fail ObjId) : Prop :=
  MaterializeInnerDomFrame s s' ∧ built = .ok S.false ∧
    s'.snk.base.refs.inv = (newFalseDenotes S s.snk.base.refs.inv).2

/-- `dom.newNone()`: the pinned `None` singleton retained on the receiver. -/
def MaterializeInnerNewNoneCall (S : Singletons) (s s' : ParserState)
    (built : Except Fail ObjId) : Prop :=
  MaterializeInnerDomFrame s s' ∧ built = .ok S.none ∧
    s'.snk.base.refs.inv = (newNoneDenotes S s.snk.base.refs.inv).2

/-- The six DOM constructor effects of `materializeInner`. -/
structure MaterializeInnerDomOps (S : Singletons) (E : Env) where
  newEmptyList : ParserState → ParserState × Except Fail ObjId
  newEmptyDict : ParserState → ParserState × Except Fail ObjId
  newAsciiString : ParserState → Ptr → Nat → ParserState × Except Fail ObjId
  newTrue : ParserState → ParserState × Except Fail ObjId
  newFalse : ParserState → ParserState × Except Fail ObjId
  newNone : ParserState → ParserState × Except Fail ObjId

def MaterializeInnerDomOps.Spec (S : Singletons) (E : Env)
    (dom : MaterializeInnerDomOps S E) : Prop :=
  (∀ s, ParserInv S s →
    NewEmptyListCall E s (dom.newEmptyList s).1 (dom.newEmptyList s).2) ∧
  (∀ s, ParserInv S s →
    NewEmptyDictCall E s (dom.newEmptyDict s).1 (dom.newEmptyDict s).2) ∧
  (∀ s src len, ParserInv S s → MaterializeInnerReadableSpan s.mem src len →
    MaterializeInnerNewAsciiCall S E s
      (dom.newAsciiString s src len).1 src len
      (dom.newAsciiString s src len).2) ∧
  (∀ s, ParserInv S s → MaterializeInnerNewTrueCall S s
      (dom.newTrue s).1 (dom.newTrue s).2) ∧
  (∀ s, ParserInv S s → MaterializeInnerNewFalseCall S s
      (dom.newFalse s).1 (dom.newFalse s).2) ∧
  (∀ s, ParserInv S s → MaterializeInnerNewNoneCall S s
      (dom.newNone s).1 (dom.newNone s).2)

/-- Total selector for a source-denoted `newAsciiString` call: prefers an
`.ok` witness whenever one exists, and otherwise returns the generic
`PyUnicode_New` failure state and `PyError`. -/
noncomputable def materializeInnerChooseNewAscii (S : Singletons) (E : Env)
    (s : ParserState) (src : Ptr) (len : Nat) :
    ParserState × Except Fail ObjId := by
  classical
  exact
    if hok : ∃ p : ParserState × ObjId,
        MaterializeInnerNewAsciiCall S E s p.1 src len (.ok p.2) then
      let p := Classical.choose hok;
      (p.1, .ok p.2)
    else
      (materializeInnerNewAsciiFailureState s, .error .pyError)

theorem materializeInnerChooseNewAscii_ok_of_exists
    {S : Singletons} {E : Env} {s : ParserState} {src : Ptr} {len : Nat}
    (h : ∃ p : ParserState × ObjId,
      MaterializeInnerNewAsciiCall S E s p.1 src len (.ok p.2)) :
    ∃ p : ParserState × ObjId,
      materializeInnerChooseNewAscii S E s src len = (p.1, .ok p.2) ∧
      MaterializeInnerNewAsciiCall S E s p.1 src len (.ok p.2) := by
  classical
  let hok := h
  let q := Classical.choose hok
  refine ⟨q, ?_, Classical.choose_spec hok⟩
  unfold materializeInnerChooseNewAscii
  rw [dif_pos hok]

private theorem materializeInnerParserMemOverlayCell_wf (m : Mem) (id : AllocId)
    (c : Cell) (hm : m.WF) : (parserMemOverlayCell m id c).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold parserMemOverlayCell
    exact List.nodup_filter (fun j => decide (j ≠ id)) hm.freeList_nodup
  · intro j hj
    unfold parserMemOverlayCell at hj ⊢
    rcases List.mem_filter.mp hj with ⟨hmem, hp⟩
    have hne : j ≠ id := decide_eq_true_eq.mp hp
    have hnone := hm.freeList_dead j hmem
    simp [hne, hnone]
  · intro j cj hc
    unfold parserMemOverlayCell at hc ⊢
    by_cases hji : j = id
    · rw [hji] at hc ⊢
      simp only [if_true] at hc ⊢
      injection hc with hcEq
      subst hcEq
      rfl
    · simp only [if_neg hji] at hc ⊢
      exact hm.live_gen j cj hc
  · intro j hj
    unfold parserMemOverlayCell at hj ⊢
    rcases List.mem_filter.mp hj with ⟨hmem, _⟩
    have hlt := hm.freeList_lt j hmem
    exact Nat.lt_of_lt_of_le hlt (Nat.le_max_left _ _)
  · intro j hne
    unfold parserMemOverlayCell at hne ⊢
    by_cases hji : j = id
    · rw [hji] at hne ⊢
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self id) (Nat.le_max_right _ _)
    · simp only [if_neg hji] at hne ⊢
      exact Nat.lt_of_lt_of_le (hm.live_lt j hne) (Nat.le_max_left _ _)
  · intro j hge
    unfold parserMemOverlayCell at hge ⊢
    by_cases hji : j = id
    · rw [hji] at hge ⊢
      have hle : id + 1 ≤ Nat.max m.nextId (id + 1) := Nat.le_max_right _ _
      have hbad : id + 1 ≤ id := Nat.le_trans hle (by simpa [hji] using hge)
      exact False.elim ((Nat.not_succ_le_self id) hbad)
    · have hge' : Nat.max m.nextId (id + 1) ≤ j := by
        simpa [parserMemOverlayCell] using hge
      simp only [if_neg hji]
      exact hm.beyond j (Nat.le_trans (Nat.le_max_left _ _) hge')

private theorem materializeInnerAllocLookupSelf {s : Invocation} {o : ObjId}
    {obj : PyObject} (hfresh : o ∉ s.heap.objects) :
    (s.alloc o obj).heap.lookup o =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp

/-- Update only the receiver's invocation with a retained cached singleton. -/
def materializeInnerRetainSingleton (s : ParserState)
    (out : ObjId × Invocation) : ParserState × Except Fail ObjId :=
  ({ s with
      snk := { s.snk with
        base := { s.snk.base with
          refs := { s.snk.base.refs with inv := out.2 } } } },
   .ok out.1)

/-- Canonical DOM-constructor effects built from the supplied parser
operations and the existing singleton/Unicode contracts. -/
noncomputable def materializeInnerDefaultDomOps (S : Singletons) (E : Env)
    (ops : ParserInvOps S) : MaterializeInnerDomOps S E where
  newEmptyList := ops.ops.newEmptyList
  newEmptyDict := ops.ops.newEmptyDict
  newAsciiString := fun s src len =>
    materializeInnerChooseNewAscii S E s src len
  newTrue := fun s =>
    materializeInnerRetainSingleton s (newTrueDenotes S s.snk.base.refs.inv)
  newFalse := fun s =>
    materializeInnerRetainSingleton s (newFalseDenotes S s.snk.base.refs.inv)
  newNone := fun s =>
    materializeInnerRetainSingleton s (newNoneDenotes S s.snk.base.refs.inv)

/-! ## Policy interface: `isAscii` and `rejectOf` -/

/-- The source `isAscii` and `rejectOf` effects. -/
structure MaterializeInnerPolicyOps where
  isAscii : (Nat → UInt8) → Nat → Bool
  rejectOf : Nat → Nat

def MaterializeInnerPolicyOps.Spec (p : MaterializeInnerPolicyOps) : Prop :=
  (∀ pbytes n, p.isAscii pbytes n = isAsciiModel pbytes n) ∧
  (∀ r, p.rejectOf r = rejectOfModel r)

def materializeInnerDefaultPolicyOps : MaterializeInnerPolicyOps where
  isAscii := isAsciiModel
  rejectOf := rejectOfModel

/-! ## Environment -/

/-- The canonical entry invocation: the heap carries the three static singleton
cells and no owned or borrowed references. -/
def materializeInnerInitialInvocation (S : Singletons) : Invocation :=
  { heap :=
      [ (S.none, { obj := .none, refcnt := 1, immortal := true }),
        (S.true, { obj := .bool true, refcnt := 1, immortal := true }),
        (S.false, { obj := .bool false, refcnt := 1, immortal := true }) ]
    owned := []
    borrowed := []
    err := none }

/-- Complete environment of the `materializeInner` source model. -/
structure MaterializeInnerEnv (S : Singletons) (A : AllocOp) (E : Env) where
  inv0 : Invocation
  ops : ParserInvOps S
  tiny : TinyMaterializeOps
  utf8 : Utf8CheckOp
  dom : MaterializeInnerDomOps S E
  policy : MaterializeInnerPolicyOps
  outcome : MaterializeInnerOutcomeOps

def MaterializeInnerEnv.Spec {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) : Prop :=
  env.tiny.Admissible ∧
  (∀ (f g : Int → UInt8) (n : Nat),
    (∀ k : Int, -3 ≤ k ∧ k < ((n + 64 : Nat) : Int) → f k = g k) →
      env.utf8.check f n = env.utf8.check g n) ∧
  env.dom.Spec S E ∧
  env.policy.Spec ∧
  env.outcome.Spec ∧
  Invocation.MultiSafe S env.inv0

/-- Canonical environment derived from the C19 signature arguments. -/
noncomputable def materializeInnerEnvOf (S : Singletons) (A : AllocOp) (E : Env)
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp) :
    MaterializeInnerEnv S A E :=
  { inv0 := materializeInnerInitialInvocation S
    ops := ops
    tiny := tiny
    utf8 := u
    dom := materializeInnerDefaultDomOps S E ops
    policy := materializeInnerDefaultPolicyOps
    outcome := materializeInnerDefaultOutcomeOps }

/-! ## Fused receiver initialization and finishValue -/

/-- The `Fused` receiver after `snk.setup(n)`: `Fused.init` over the entry
invocation and document length. -/
def materializeInnerSnkStart (inv0 : Invocation) (n : Nat) : FusedDomState :=
  { base := FusedInitDenotes inv0 n
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

/-- The initial parser state before `parser.run()`: zero cursor, empty refusal
record, initial global key cache, and document bytes read from M1 memory. -/
def materializeInnerBaseState {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat) :
    ParserState :=
  { doc := materializeInnerDocBytes doc m n
    n := n
    i := 0
    snk := materializeInnerSnkStart env.inv0 n
    mem := m
    sawHigh := false
    refusal := { reason := 0, offset := 0, depth := false }
    cacheOn := false
    keyCache := initialKeyCache }

theorem materializeInnerBaseState_parserInv
    {S : Singletons} {A : AllocOp} {E : Env}
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    {m0 : Mem} (hm0wf : m0.WF) (doc : Ptr) (n : Nat) :
    ParserInv S (materializeInnerBaseState
      (materializeInnerEnvOf S A E ops tiny u) m0 doc n) := by
  let env := materializeInnerEnvOf S A E ops tiny u
  let s := materializeInnerBaseState env m0 doc n
  have hinv0 : env.inv0 = materializeInnerInitialInvocation S := rfl
  have hmulti : Invocation.MultiSafe S env.inv0 := by
    simpa [hinv0] using hInit
  have hown0 : ∀ o, env.inv0.owned.occurs o = 0 := by
    intro o
    show (materializeInnerInitialInvocation S).owned.occurs o = 0
    simp [materializeInnerInitialInvocation, List.occurs]
  have htrack : ∀ o,
      (materializeInnerSnkStart env.inv0 n).trackedOccurs o = 0 := by
    intro o
    simp [materializeInnerSnkStart, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds, FusedRefs.stackIds, FusedInitDenotes,
      rootOccurs, List.occurs]
  have hvalid : FusedBuilderValid S m0 (FusedInitDenotes env.inv0 n) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hmulti, ?_⟩
      unfold FusedRefs.OwnedBound
      intro o
      change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
        rootOccurs none o ≤ env.inv0.owned.occurs o
      have hroot : rootOccurs none o = 0 := rfl
      rw [hroot, hown0 o]
      change 0 + 0 + 0 ≤ 0
      omega
    · show ([] : List (Option ObjId)).length ≤ 0
      decide
    · show 0 ≤ maxUsize
      exact Nat.zero_le maxUsize
    · show ([] : List FusedFrame).length ≤ maxFrames
      exact Nat.zero_le maxFrames
    · intro f hf
      cases hf
    · show ScratchState.empty.WF m0
      unfold ScratchState.WF ScratchState.empty
      rfl
    · intro kc hkc
      change none = some kc at hkc
      cases hkc
  have hdom : FusedDomInv S m0 (materializeInnerSnkStart env.inv0 n) := by
    refine ⟨hm0wf, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [materializeInnerSnkStart, FusedInitDenotes]
    · intro hon
      simp [materializeInnerSnkStart, FusedInitDenotes] at hon
    · intro _
      exact ⟨rfl, Or.inl rfl⟩
    · constructor
      · simp [materializeInnerSnkStart, FusedInitDenotes]
      · intro kc hkc
        simp [materializeInnerSnkStart, FusedInitDenotes] at hkc
    · rfl
    · intro o
      show (materializeInnerSnkStart env.inv0 n).trackedOccurs o ≤
        env.inv0.owned.occurs o
      rw [htrack o, hown0 o]
      exact Nat.le_refl 0
    · intro sp cp hsp
      simp [materializeInnerSnkStart, FusedInitDenotes] at hsp
    · intro sp q hsp
      simp [materializeInnerSnkStart, FusedInitDenotes] at hsp
    · intro cp q hcp
      simp [materializeInnerSnkStart, FusedInitDenotes] at hcp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show n = (materializeInnerDocBytes doc m0 n).size
    simp [materializeInnerDocBytes, ByteString.size_literal, List.length_map]
  · show (0 : Nat) ≤ n
    exact Nat.zero_le n
  · unfold ParserRefusalWellFormed
    refine ⟨?_, ?_⟩
    · show (0 : Nat) ≤ n
      exact Nat.zero_le n
    · intro hd
      cases hd
  · simpa [s, materializeInnerBaseState] using hdom
  · exact initialKeyCache_valid S hmulti
  · intro o
    have hkb := (initialKeyCache_valid S hmulti).owned_bound o
    have ht := htrack o
    have ho := hown0 o
    show (materializeInnerSnkStart env.inv0 n).trackedOccurs o +
      initialKeyCache.ids.occurs o ≤ env.inv0.owned.occurs o
    rw [ht, ho]
    omega

private theorem materializeInnerWitness_emptyString_newAscii
    (ops : ParserInvOps sampleSingletons) (tiny : TinyMaterializeOps)
    (u : Utf8CheckOp) {m0 : Mem} (hm0wf : m0.WF) (doc : Ptr) (n : Nat)
    (hfreshM : m0.cells 3 = none) :
    ∃ s' o, ParserNewAsciiStringOk sampleSingletons dictEnv
      (materializeInnerBaseState
        (materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops tiny u)
        m0 doc n) s' [] o := by
  let env := materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops tiny u
  let s0 := materializeInnerBaseState env m0 doc n
  have hInit : Invocation.MultiSafe sampleSingletons
      (materializeInnerInitialInvocation sampleSingletons) :=
    Invocation.Safe.toMultiSafe
      (by decide : Invocation.Safe sampleSingletons
        (materializeInnerInitialInvocation sampleSingletons))
  have h0 : ParserInv sampleSingletons s0 :=
    materializeInnerBaseState_parserInv (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) ops tiny u hInit hm0wf doc n
  let st : PyStr := ⟨.ascii, []⟩
  let t : Invocation := s0.snk.base.refs.inv.alloc 3 (.str st)
  let cell : Cell :=
    { gen := 0,
      extent := unicodeDataOffset dictEnv.layout.unicode .ascii,
      bytes := fun _ => 0,
      init := fun _ => true,
      refs := 0, borrows := 0, owner := .cpython }
  let mem : Mem := parserMemOverlayCell m0 3 cell
  let s' : ParserState :=
    { s0 with
      snk := { s0.snk with
        base := { s0.snk.base with
          refs := { s0.snk.base.refs with inv := t } } },
      mem := mem }
  have hfreshCP : (3 : ObjId) ∉ s0.snk.base.refs.inv.heap.objects := by
    change (3 : ObjId) ∉
      (materializeInnerInitialInvocation sampleSingletons).heap.objects
    decide
  have hlook := materializeInnerAllocLookupSelf
    (s := s0.snk.base.refs.inv) (o := 3) (obj := .str st) hfreshCP
  have hcellIs : CellIs t 3 (.str st) :=
    ⟨{ obj := .str st, refcnt := 1, immortal := false }, hlook, rfl⟩
  have hpost : (unicodeNew dictEnv).postOk s0.snk.base.refs.inv
      [.num (0 : Int), .num (0x7F : Int)] (.newRef 3) [] t := by
    unfold unicodeNew
    dsimp only
    refine ⟨3, [], rfl, ?_, rfl, rfl, ?_⟩
    · intro c hc
      simp at hc
    · simp [t, st, StrKind.ofMaxChar]
  have hnew : UnicodeNewSuccess dictEnv s0.snk.base.refs.inv t
      (0 : Int) (0x7F : Int) (.newRef 3) [] 3 st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfreshCP
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, StrKind.ofMaxChar]
      bound := by
        intro c hc
        simp [st] at hc }
  have hmulti' : Invocation.MultiSafe sampleSingletons t :=
    unicodeNewSuccess_multiSafe hInit hnew
      (by decide : (0x7F : Int).toNat ≤ 0x10FFFF)
  have hmemWF : mem.WF :=
    materializeInnerParserMemOverlayCell_wf m0 3 cell hm0wf
  have hptr : (unicodeAllocPtr 3).prov.id = 3 := rfl
  have hstor : UnicodeStorageAt dictEnv.layout.unicode mem
      (unicodeAllocPtr 3)
      (unicodeDataOffset dictEnv.layout.unicode .ascii)
      (unicodeUnitSize .ascii) 0 := by
    refine ⟨cell, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mem, parserMemOverlayCell, cell, hptr]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [cell, unicodeUnitSize]
  have hcontent : UnicodeStorageContent dictEnv.layout.unicode mem 3 st := by
    intro i hi
    simp [st] at hi
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s0 s' 3 st := by
    refine ⟨cell, ?_, ?_, hmemWF, ?_, rfl, rfl, ?_, hcontent⟩
    · exact hfreshM
    · rfl
    · intro id hid
      simp [s', s0, mem, materializeInnerBaseState, parserMemOverlayCell, hid]
    · simpa [s', st] using hstor
  have hdom' : FusedDomInv sampleSingletons mem s'.snk := by
    refine ⟨hmemWF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hmulti', ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro o
        change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
          rootOccurs (none : Option ObjId) o ≤ t.owned.occurs o
        unfold rootOccurs
        rw [Option.toList_none]
        change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
          ([] : List ObjId).occurs o ≤ t.owned.occurs o
        simp [List.occurs]
      · show ([] : List (Option ObjId)).length ≤ 0
        decide
      · show 0 ≤ maxUsize
        exact Nat.zero_le maxUsize
      · show ([] : List FusedFrame).length ≤ maxFrames
        exact Nat.zero_le maxFrames
      · intro f hf
        cases hf
      · show ScratchState.empty.WF mem
        unfold ScratchState.WF ScratchState.empty
        rfl
      · intro kc hkc
        change none = some kc at hkc
        cases hkc
    · simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes]
    · intro hon
      simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes] at hon
    · intro _
      exact ⟨rfl, Or.inl rfl⟩
    · refine ⟨?_, ?_⟩
      · simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
          FusedInitDenotes]
      · intro kc hkc
        simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
          FusedInitDenotes] at hkc
    · rfl
    · intro o
      rw [parserDom_trackedOccurs_eq_components]
      simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes, FusedRefs.stackIds, rootOccurs, Option.toList_some,
        List.occurs]
    · intro sp cp hsp _
      simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes] at hsp
    · intro sp q hsp _
      simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes] at hsp
    · intro cp q hcp _
      simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes] at hcp
  have hinv' : ParserInv sampleSingletons s' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s'.n = s'.doc.size
      simpa [s'] using h0.docShape
    · show s'.i ≤ s'.n
      simpa [s'] using h0.cursorBound
    · show ParserRefusalWellFormed s'
      simpa [s', ParserRefusalWellFormed] using h0.refusalWellFormed
    · show FusedDomInv sampleSingletons s'.mem s'.snk
      exact hdom'
    · show KeyCacheValid sampleSingletons s'.keyCache s'.snk.base.refs.inv
      simpa [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes] using
        (initialKeyCache_valid (S := sampleSingletons) hmulti')
    · intro o
      show s'.snk.trackedOccurs o + s'.keyCache.ids.occurs o ≤
        s'.snk.base.refs.inv.owned.occurs o
      have hkb := (initialKeyCache_valid (S := sampleSingletons) hmulti').owned_bound o
      have htr : s'.snk.trackedOccurs o = 0 := by
        simp [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
          FusedInitDenotes, FusedDomState.trackedOccurs,
          FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs, List.occurs]
      rw [htr]
      simpa [s', s0, materializeInnerBaseState, materializeInnerSnkStart,
        FusedInitDenotes] using hkb
  refine ⟨s', 3, .newRef 3, [], st, hnew, rfl, rfl, ?_, ?_, ?_,
    hcellIs, hmulti', hwrite, hinv', rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [st]
  · simp [st]
  · intro b hb
    simp at hb
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The source `Fused.finishValue()` transition over the receiver state:
depth check, pending-failure stack release, missing-root check, or root return
with `root = null`. -/
def materializeInnerFinishValue (st : FusedDomState) (m : Mem) :
    FusedDomState × Except Fail (Option ObjId) × Mem :=
  if st.base.frames.length ≠ 0 then
    (st, .error .badTape, m)
  else
    match st.base.pending with
    | some e =>
        let refs' := { st.base.refs with
            inv := releaseOneAll st.base.refs.inv st.base.refs.stackIds
            stack := [] }
        let st' := { st with base := { st.base with refs := refs' } }
        (st', .error e, m)
    | none =>
        match st.base.refs.root with
        | none => (st, .error .badTape, m)
        | some r =>
            let st' := { st with
                base := { st.base with
                  refs := { st.base.refs with root := none } } }
            (st', .ok (some r), m)

/-! ## Exact-form DOM exits and tiny call -/

/-- The call-site guard wrapper for `zigolean_tiny_materialize`, alias of the
existing `materializeInnerTinyCall` contract. -/
def MaterializeInnerTinyCall (op : TinyMaterializeOps) (m : Mem) (doc : Ptr)
    (n : Nat) : Option Ptr × Mem :=
  materializeInnerTinyCall op m doc n

theorem MaterializeInnerTinyCall_eq (op : TinyMaterializeOps) (m : Mem)
    (doc : Ptr) (n : Nat) :
    MaterializeInnerTinyCall op m doc n = materializeInnerTinyCall op m doc n := by
  rfl

/-- The source exact-form branch: call the selected DOM constructor and return
its value or propagate its `Fail` error. -/
def materializeInnerExactFormExit {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (mInit : Mem) (doc : Ptr) (n : Nat)
    (form : MaterializeInnerExactForm) : MaterializeInnerResult :=
  let s0 := materializeInnerBaseState env mInit doc n
  let front := (materializeInnerTrimBounds
    (materializeInnerDocumentBytes doc mInit) n).1
  match form with
  | .emptyList =>
      let out := env.dom.newEmptyList s0
      match out.2 with
      | .ok o => .value (some o) out.1.mem out.1.snk (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0
      | .error e => .fail e
  | .emptyDict =>
      let out := env.dom.newEmptyDict s0
      match out.2 with
      | .ok o => .value (some o) out.1.mem out.1.snk (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0
      | .error e => .fail e
  | .emptyString =>
      let src := materializeInnerDocPtrAt doc (front + 1)
      let out := env.dom.newAsciiString s0 src 0
      match out.2 with
      | .ok o => .value (some o) out.1.mem out.1.snk (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0
      | .error e => .fail e
  | .trueLit =>
      let out := env.dom.newTrue s0
      match out.2 with
      | .ok o => .value (some o) out.1.mem out.1.snk (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0
      | .error e => .fail e
  | .falseLit =>
      let out := env.dom.newFalse s0
      match out.2 with
      | .ok o => .value (some o) out.1.mem out.1.snk (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0
      | .error e => .fail e
  | .nullLit =>
      let out := env.dom.newNone s0
      match out.2 with
      | .ok o => .value (some o) out.1.mem out.1.snk (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0
      | .error e => .fail e

theorem materializeInnerExactFormExit_emptyList_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    {s' : ParserState} {o : ObjId}
    (h : env.dom.newEmptyList (materializeInnerBaseState env m doc n) =
      (s', .ok o)) :
    materializeInnerExactFormExit env m doc n .emptyList =
      .value (some o) s'.mem s'.snk
        (some MaterializeInnerExactForm.emptyList.value)
        materializeInnerStatusOk materializeInnerRejectNone 0 := by
  unfold materializeInnerExactFormExit
  simp only [h]

theorem materializeInnerExactFormExit_emptyDict_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    {s' : ParserState} {o : ObjId}
    (h : env.dom.newEmptyDict (materializeInnerBaseState env m doc n) =
      (s', .ok o)) :
    materializeInnerExactFormExit env m doc n .emptyDict =
      .value (some o) s'.mem s'.snk
        (some MaterializeInnerExactForm.emptyDict.value)
        materializeInnerStatusOk materializeInnerRejectNone 0 := by
  unfold materializeInnerExactFormExit
  simp only [h]

theorem materializeInnerExactFormExit_trueLit_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    {s' : ParserState} {o : ObjId}
    (h : env.dom.newTrue (materializeInnerBaseState env m doc n) =
      (s', .ok o)) :
    materializeInnerExactFormExit env m doc n .trueLit =
      .value (some o) s'.mem s'.snk
        (some MaterializeInnerExactForm.trueLit.value)
        materializeInnerStatusOk materializeInnerRejectNone 0 := by
  unfold materializeInnerExactFormExit
  simp only [h]

theorem materializeInnerExactFormExit_falseLit_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    {s' : ParserState} {o : ObjId}
    (h : env.dom.newFalse (materializeInnerBaseState env m doc n) =
      (s', .ok o)) :
    materializeInnerExactFormExit env m doc n .falseLit =
      .value (some o) s'.mem s'.snk
        (some MaterializeInnerExactForm.falseLit.value)
        materializeInnerStatusOk materializeInnerRejectNone 0 := by
  unfold materializeInnerExactFormExit
  simp only [h]

theorem materializeInnerExactFormExit_nullLit_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    {s' : ParserState} {o : ObjId}
    (h : env.dom.newNone (materializeInnerBaseState env m doc n) =
      (s', .ok o)) :
    materializeInnerExactFormExit env m doc n .nullLit =
      .value (some o) s'.mem s'.snk
        (some MaterializeInnerExactForm.nullLit.value)
        materializeInnerStatusOk materializeInnerRejectNone 0 := by
  unfold materializeInnerExactFormExit
  simp only [h]

theorem materializeInnerExactFormExit_emptyString_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    {s' : ParserState} {o : ObjId}
    (h : env.dom.newAsciiString
        (materializeInnerBaseState env m doc n)
        (materializeInnerDocPtrAt doc
          ((materializeInnerTrimBounds
            (materializeInnerDocumentBytes doc m) n).1 + 1)) 0 =
      (s', .ok o)) :
    materializeInnerExactFormExit env m doc n .emptyString =
      .value (some o) s'.mem s'.snk
        (some MaterializeInnerExactForm.emptyString.value)
        materializeInnerStatusOk materializeInnerRejectNone 0 := by
  unfold materializeInnerExactFormExit
  simp only [h]

theorem sourceEmptyListAdapter_ok_of_call {E : Env} {s : ParserState}
    {s' : ParserState} {o : ObjId}
    (h : NewEmptyListCall E s s' (.ok o)) :
    ∃ (s'' : ParserState) (o' : ObjId),
      sourceEmptyListAdapter E s = (s'', .ok o') ∧
      NewEmptyListCall E s s'' (.ok o') := by
  classical
  let hok : ∃ p : ParserState × ObjId,
      NewEmptyListCall E s p.1 (.ok p.2) := ⟨(s', o), h⟩
  let q := Classical.choose hok
  refine ⟨q.1, q.2, ?_, Classical.choose_spec hok⟩
  unfold sourceEmptyListAdapter
  rw [dif_pos hok]

theorem sourceEmptyDictAdapter_ok_of_call {E : Env} {s : ParserState}
    {s' : ParserState} {o : ObjId}
    (h : NewEmptyDictCall E s s' (.ok o)) :
    ∃ (s'' : ParserState) (o' : ObjId),
      sourceEmptyDictAdapter E s = (s'', .ok o') ∧
      NewEmptyDictCall E s s'' (.ok o') := by
  classical
  let hok : ∃ p : ParserState × ObjId,
      NewEmptyDictCall E s p.1 (.ok p.2) := ⟨(s', o), h⟩
  let q := Classical.choose hok
  refine ⟨q.1, q.2, ?_, Classical.choose_spec hok⟩
  unfold sourceEmptyDictAdapter
  rw [dif_pos hok]

/-- Denotation of the exact-form DOM constructor call selected by `form`. -/
def MaterializeInnerExactDomCall {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (form : MaterializeInnerExactForm)
    (s0 s' : ParserState) (src : Ptr) (built : Except Fail ObjId) : Prop :=
  match form with
  | .emptyList =>
      env.dom.newEmptyList s0 = (s', built) ∧
        (match built with
         | .ok o => NewEmptyListCall E s0 s' (.ok o)
         | .error e => e = .pyError)
  | .emptyDict =>
      env.dom.newEmptyDict s0 = (s', built) ∧
        (match built with
         | .ok o => NewEmptyDictCall E s0 s' (.ok o)
         | .error e => e = .pyError)
  | .emptyString =>
      env.dom.newAsciiString s0 src 0 = (s', built) ∧
        MaterializeInnerNewAsciiCall S E s0 s' src 0 built
  | .trueLit =>
      env.dom.newTrue s0 = (s', built) ∧
        MaterializeInnerNewTrueCall S s0 s' built
  | .falseLit =>
      env.dom.newFalse s0 = (s', built) ∧
        MaterializeInnerNewFalseCall S s0 s' built
  | .nullLit =>
      env.dom.newNone s0 = (s', built) ∧
        MaterializeInnerNewNoneCall S s0 s' built

private theorem parserRunSourceInv_firstByteRefusal {S : Singletons}
    (H : ParserInvOps S) {s : ParserState} {b : UInt8}
    (hi : s.i = 0) (hpos : 0 < s.n) (hshape : s.n = s.doc.size)
    (hb : s.doc[0]? = some b)
    (hnw : Zjson.ParserProof.Core.isWsSpace b.toNat = false)
    (hne : b ≠ 0x7B ∧ b ≠ 0x5B ∧ b ≠ 0x22 ∧ b ≠ 0x2D ∧
      ¬ (0x30 ≤ b ∧ b ≤ 0x39) ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x6E) :
    let s3 := { { s with cacheOn := parserCacheUsable s } with
      keyCache := keyCacheBegin s.keyCache s.n }
    parserRunSourceInv H s =
      .error
        { s3 with refusal :=
            { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }
        .refused := by
  intro s3
  have hs3i : s3.i = 0 := by simp [s3, hi]
  have hnw3 : Zjson.ParserProof.Core.isWsSpace
      ((s3.doc[s3.i]?).getD 0).toNat = false := by
    simp [s3, hi, hs3i, hb, hnw]
  have hskip : parserSkipWs s3 = s3 :=
    parserSkipWs_eq_of_nonws_state (s := s3)
      (by simp [s3, hi, hpos])
      (by simpa [s3] using hshape) hnw3
  have hnot : ¬ s3.i ≥ s3.n := by
    simp [s3, hi]
    omega
  have hdoc : s3.doc[s3.i]? = some b := by
    simp [s3, hi, hb]
  obtain ⟨h7b, h5b, h22, h2d, hdigit, h74, h66, h6e⟩ := hne
  have hrun : parseValueHereSourceInv H 0 s3 =
      .error
        { s3 with refusal :=
            { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }
        .refused := by
    unfold parseValueHereSourceInv
    simp only [parseValueHereAuxInv]
    rw [if_neg hnot]
    rw [hdoc]
    simp [hs3i, h7b, h5b, h22, h2d, hdigit, h74, h66, h6e,
      returnErrorOutcome, parserFailSource]
  unfold parserRunSourceInv parserRunInitInv
  dsimp only
  rw [hskip, hrun]

/-- The `validUtf8` `.overflow` source branch: the 64-bit `total` computation
left `usize` range (ReleaseFast undefined behavior).  The model records a
designated result slot for this UB branch. -/
def materializeInnerOverflowResult (st : FusedDomState) (m : Mem) :
    MaterializeInnerResult :=
  .value none m st none materializeInnerStatusOk materializeInnerRejectNone 0

def MaterializeInnerOverflowUb (r : MaterializeInnerResult)
    (st : FusedDomState) (m : Mem) : Prop :=
  r = materializeInnerOverflowResult st m

/-! ## Deferred deinit exits and parser catch switch -/

/-- Depth-refusal exit: write `status = status_depth_exceeded` at offset 0 and
`offset` at offset 16 (reason was initialized to 0 and is not rewritten), then
run the deferred `snk.deinit()`. -/
def materializeInnerExitDepthRefusal {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (st : FusedDomState) (m : Mem)
    (outDesc : PtrDesc) (offset : Nat) : MaterializeInnerResult :=
  let m1 := env.outcome.writeField m outDesc 0
    materializeInnerStatusDepthExceeded
  let m2 := env.outcome.writeField m1 outDesc 16 offset
  let d := FusedDeinitDenotes m2 st
  .value none d.2 d.1 none materializeInnerStatusDepthExceeded 0 offset

/-- Ordinary refusal exit: write `status = status_invalid` at 0,
`reason = rejectOf(refusal.reason)` at 8 and `offset` at 16, then run the
deferred `snk.deinit()`. -/
def materializeInnerExitRefusal {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (st : FusedDomState) (m : Mem)
    (outDesc : PtrDesc) (reason offset : Nat) : MaterializeInnerResult :=
  let mOut := env.outcome.writeOutcome m outDesc materializeInnerStatusInvalid
    reason offset
  let d := FusedDeinitDenotes mOut st
  .value none d.2 d.1 none materializeInnerStatusInvalid reason offset

/-- Bad-UTF-8 recheck refusal exit: invalid status, `reason_bad_utf8`, offset
`n`, then deferred `snk.deinit()`. -/
def materializeInnerExitBadUtf8 {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (st : FusedDomState) (m : Mem)
    (outDesc : PtrDesc) (n : Nat) : MaterializeInnerResult :=
  let mOut := env.outcome.writeOutcome m outDesc materializeInnerStatusInvalid
    materializeInnerReasonBadUtf8 n
  let d := FusedDeinitDenotes mOut st
  .value none d.2 d.1 none materializeInnerStatusInvalid
    materializeInnerReasonBadUtf8 n

/-- The `parser.refusal` mapping switch: depth refuses with
`status_depth_exceeded`, ordinary refusals with `status_invalid` and
`rejectOf(reason)`, both carrying `refusal.offset`. -/
def materializeInnerRefusalMapping {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (st : FusedDomState) (m : Mem)
    (outDesc : PtrDesc) (refusal : ParserRefusal) : MaterializeInnerResult :=
  if refusal.depth then
    materializeInnerExitDepthRefusal env st m outDesc refusal.offset
  else
    materializeInnerExitRefusal env st m outDesc
      (env.policy.rejectOf refusal.reason) refusal.offset

/-- Deferred `snk.deinit()` ownership and lifetime facts from
`Fused_deinit_contract` for one post-setup exit: under the caller's
`FusedDomInv` and release preconditions, the deinit transition preserves
memory well-formedness, releases every tracked stack/root/key-cache occurrence
once, resets the receiver to the empty state and frees the heap stack,
key-cache and scratch cells.  The result type does not carry memory on the
`Fail` exits, so the denotation names the deinit transition over the exiting
state instead. -/
def MaterializeInnerDeinitFacts (S : Singletons) (m : Mem)
    (st : FusedDomState) : Prop :=
  let out := FusedDeinitDenotes m st
  FusedDomInv S m st →
  (∀ o ∈ st.deinitIds, o ∉ st.base.refs.inv.errRefs) →
  (∀ o ∈ st.deinitIds, ∀ c : HeapObject,
    st.base.refs.inv.heap.lookup o = some c →
      ∃ w : RefcountWord, ReleaseWordMatches w c) →
  out.2.WF ∧
  out.1.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
  Invocation.MultiSafe S out.1.base.refs.inv ∧
  (∀ o, out.1.base.refs.inv.owned.occurs o =
    st.base.refs.inv.owned.occurs o - st.deinitIds.occurs o) ∧
  out.1.base.refs.stack = [] ∧ out.1.base.refs.root = none ∧
  out.1.base.stackCap = 0 ∧ out.1.base.onHeap = false ∧
  out.1.base.keyCache = none ∧ out.1.base.scratch = ScratchState.empty ∧
  out.1.stackPtr = none ∧ out.1.cachePtr = none ∧
  out.1.base.frames = st.base.frames ∧
  out.1.base.pending = st.base.pending ∧
  out.1.base.cacheEnabled = st.base.cacheEnabled ∧
  out.1.base.refs.cache = st.base.refs.cache ∧
  (∀ p : Ptr, st.base.onHeap = true → st.stackPtr = some p →
    out.2.cells p.prov.id = none) ∧
  (∀ p : Ptr, st.base.keyCache ≠ none → st.cachePtr = some p →
    out.2.cells p.prov.id = none) ∧
  (∀ q : Ptr, st.base.scratch.ptr = some q →
    out.2.cells q.prov.id = none) ∧
  FusedRefs.Valid S out.1.base.refs ∧
  (st.base.frames.all (fun f => f.start = 0) → FusedDomInv S out.2 out.1)

/-- Denotation of a mapped refusal exit, including the deferred deinit facts. -/
def MaterializeInnerRefusalDenotes {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (st : FusedDomState) (m : Mem)
    (outDesc : PtrDesc) (refusal : ParserRefusal)
    (r : MaterializeInnerResult) : Prop :=
  if refusal.depth then
    let m1 := env.outcome.writeField m outDesc 0
      materializeInnerStatusDepthExceeded
    let m2 := env.outcome.writeField m1 outDesc 16 refusal.offset
    let d := FusedDeinitDenotes m2 st
    r = .value none d.2 d.1 none materializeInnerStatusDepthExceeded 0
        refusal.offset ∧
      MaterializeInnerDeinitFacts S m2 st ∧
      d.2.WF ∧
      materializeInnerOutcomeField d.2 outDesc 0 =
        materializeInnerStatusDepthExceeded ∧
      materializeInnerOutcomeField d.2 outDesc 8 = 0 ∧
      materializeInnerOutcomeField d.2 outDesc 16 = refusal.offset ∧
      d.1.base.refs.stack = [] ∧ d.1.base.refs.root = none ∧
      d.1.base.keyCache = none ∧ d.1.base.scratch = ScratchState.empty ∧
      d.1.stackPtr = none ∧ d.1.cachePtr = none
  else
    let mOut := env.outcome.writeOutcome m outDesc materializeInnerStatusInvalid
      (env.policy.rejectOf refusal.reason) refusal.offset
    let d := FusedDeinitDenotes mOut st
    r = .value none d.2 d.1 none materializeInnerStatusInvalid
        (env.policy.rejectOf refusal.reason) refusal.offset ∧
      MaterializeInnerDeinitFacts S mOut st ∧
      d.2.WF ∧
      materializeInnerOutcomeField d.2 outDesc 0 = materializeInnerStatusInvalid ∧
      materializeInnerOutcomeField d.2 outDesc 8 =
        env.policy.rejectOf refusal.reason ∧
      materializeInnerOutcomeField d.2 outDesc 16 = refusal.offset ∧
      d.1.base.refs.stack = [] ∧ d.1.base.refs.root = none ∧
      d.1.base.keyCache = none ∧ d.1.base.scratch = ScratchState.empty ∧
      d.1.stackPtr = none ∧ d.1.cachePtr = none

/-- The parser-run catch switch: `Refused` rechecks UTF-8 precedence and maps
the refusal; `PyError`/`NoMemory`/`BadTape` propagate; success runs
`snk.finishValue()`; every exit runs the deferred `snk.deinit()`. -/
def materializeInnerParserExit {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    (outDesc : PtrDesc) : MaterializeInnerResult :=
  let pbytes := materializeInnerDocumentBytes doc m
  let s0 := materializeInnerBaseState env m doc n
  match parserRunSourceInv env.ops s0 with
  | .outOfFuel _ => .fail .badTape
  | .error t err =>
      match err with
      | .refused =>
          if t.sawHigh = true ∨ env.policy.isAscii pbytes n = false then
            match validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
            | .ok true mU _ =>
                materializeInnerRefusalMapping env t.snk mU outDesc t.refusal
            | .ok false mU _ =>
                materializeInnerExitBadUtf8 env t.snk mU outDesc n
            | .noMemory _ => .fail .noMemory
            | .overflow mU => materializeInnerOverflowResult t.snk mU
          else
            materializeInnerRefusalMapping env t.snk t.mem outDesc t.refusal
      | .pyError => .fail .pyError
      | .noMemory => .fail .noMemory
      | .badTape => .fail .badTape
      | .other e => .fail (.other e)
  | .ok t =>
      let fin := materializeInnerFinishValue t.snk t.mem
      let stF := fin.1
      match fin.2.1 with
      | .ok root =>
          let bytes := materializeInnerDocBytes doc m n
          let val? :=
            (ModelFused.fusedParseWith bytes (ModelFused.docFuel bytes)).value?
          let d := FusedDeinitDenotes fin.2.2 stF
          .value root d.2 stF val? materializeInnerStatusOk
            materializeInnerRejectNone 0
      | .error e => .fail e

/-- Denotation of the parser branch, including the `Fused` setup facts, the
fused-model agreement and accepted-value `ParserValueDenotes`, the
`Refused` UTF-8 recheck and refusal mapping, the failure propagation, and the
`finishValue`/deferred-`deinit` ownership facts. -/
def MaterializeInnerParserDenotes {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    (outDesc : PtrDesc) (r : MaterializeInnerResult) : Prop :=
  let pbytes := materializeInnerDocumentBytes doc m
  let bytes := materializeInnerDocBytes doc m n
  let s0 := materializeInnerBaseState env m doc n
  FusedInitDenotes env.inv0 n = (materializeInnerSnkStart env.inv0 n).base ∧
  FusedBuilderValid S Mem.empty (FusedInitDenotes env.inv0 n) ∧
  (∀ t, parserRunSourceInv env.ops s0 ≠ .outOfFuel t) ∧
  match parserRunSourceInv env.ops s0 with
  | .outOfFuel _ => False
  | .ok t =>
      let fin := materializeInnerFinishValue t.snk t.mem
      (∀ (root : Option ObjId) (stF : FusedDomState) (mF : Mem),
        fin = (stF, .ok root, mF) →
          let val? :=
            (ModelFused.fusedParseWith bytes (ModelFused.docFuel bytes)).value?
          let d := FusedDeinitDenotes mF stF
          r = .value root d.2 stF val? materializeInnerStatusOk
              materializeInnerRejectNone 0 ∧
          MaterializeInnerDeinitFacts S mF stF ∧
          d.2.WF ∧
          (∃ p : ModelFused.Parsed 0,
            ModelFused.fusedParseWith bytes (ModelFused.docFuel bytes) =
              .ok p.value ∧
            ∃ slot : Option ObjId,
              ParserRootSlot t.snk slot ∧
              ParserValueDenotes S t.mem t.snk slot p.value ∧
              root = slot) ∧
          materializeInnerOutcomeField d.2 outDesc 0 = materializeInnerStatusOk ∧
          materializeInnerOutcomeField d.2 outDesc 8 = materializeInnerRejectNone ∧
          materializeInnerOutcomeField d.2 outDesc 16 = 0 ∧
          d.1.base.refs.stack = [] ∧ d.1.base.refs.root = none ∧
          d.1.base.keyCache = none ∧ d.1.base.scratch = ScratchState.empty ∧
          d.1.stackPtr = none ∧ d.1.cachePtr = none) ∧
      (∀ (e : Fail) (stF : FusedDomState) (mF : Mem),
        fin = (stF, .error e, mF) →
          r = .fail e ∧
          (e = .badTape ∨ e = .noMemory ∨ e = .pyError ∨
            ∃ err : PyErr, e = .other err) ∧
          MaterializeInnerDeinitFacts S mF stF ∧
          let d := FusedDeinitDenotes mF stF
          d.2.WF ∧ d.1.base.refs.stack = [] ∧ d.1.base.refs.root = none ∧
          d.1.base.keyCache = none ∧ d.1.stackPtr = none ∧ d.1.cachePtr = none)
  | .error t err =>
      match err with
      | .refused =>
          (t.sawHigh = true ∨ env.policy.isAscii pbytes n = false →
            match validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
            | .ok true mU _ =>
                MaterializeInnerRefusalDenotes env t.snk mU outDesc t.refusal r
            | .ok false mU _ =>
                let mOut := env.outcome.writeOutcome mU outDesc
                  materializeInnerStatusInvalid materializeInnerReasonBadUtf8 n
                let d := FusedDeinitDenotes mOut t.snk
                r = .value none d.2 d.1 none materializeInnerStatusInvalid
                    materializeInnerReasonBadUtf8 n ∧
                MaterializeInnerDeinitFacts S mOut t.snk ∧
                materializeInnerOutcomeField d.2 outDesc 0 =
                  materializeInnerStatusInvalid ∧
                materializeInnerOutcomeField d.2 outDesc 8 =
                  materializeInnerReasonBadUtf8 ∧
                materializeInnerOutcomeField d.2 outDesc 16 = n ∧
                d.2.WF ∧ d.1.base.refs.stack = [] ∧ d.1.base.refs.root = none ∧
                d.1.base.keyCache = none ∧ d.1.stackPtr = none ∧
                d.1.cachePtr = none
            | .noMemory mU =>
                r = .fail .noMemory ∧ MaterializeInnerDeinitFacts S mU t.snk
            | .overflow mU =>
                MaterializeInnerOverflowUb r t.snk mU ∧
                  MaterializeInnerDeinitFacts S mU t.snk) ∧
          (¬ (t.sawHigh = true ∨ env.policy.isAscii pbytes n = false) →
            MaterializeInnerRefusalDenotes env t.snk t.mem outDesc t.refusal r)
      | .pyError =>
          r = .fail .pyError ∧ MaterializeInnerDeinitFacts S t.mem t.snk
      | .noMemory =>
          r = .fail .noMemory ∧ MaterializeInnerDeinitFacts S t.mem t.snk
      | .badTape =>
          r = .fail .badTape ∧ MaterializeInnerDeinitFacts S t.mem t.snk
      | .other e =>
          r = .fail (.other e) ∧ MaterializeInnerDeinitFacts S t.mem t.snk

/-! ## Source model and denotation -/

/-- Complete source model of `materializeInner`
(`python/src/zigolean_fused_ext.zig:1490-1575`) over the bundled environment.
The branch order is exact: initial outcome writes, BOM check, bounded exact-form
pre-scan, bounded tiny-builder offer, `Fused` setup and parser run with the
catch switch, whole-document UTF-8 recheck precedence, depth/ordinary refusal
mapping, `finishValue`, and deferred `snk.deinit()` on every post-setup exit. -/
def materializeInnerSourceEnv {S : Singletons} {A : AllocOp} {E : Env}
    (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr) (n : Nat)
    (outDesc : PtrDesc) : MaterializeInnerResult :=
  let m0 := env.outcome.writeOutcome m outDesc materializeInnerStatusOk
    materializeInnerRejectNone 0
  let pbytes := materializeInnerDocumentBytes doc m
  if n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF then
    let m1 := env.outcome.writeField m0 outDesc 0 materializeInnerStatusInvalid
    let m2 := env.outcome.writeField m1 outDesc 8
      materializeInnerRejectByteOrderMark
    .value none m2 (materializeInnerSnkStart env.inv0 n) none
      materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0
  else
    match materializeInnerExactForm? pbytes n with
    | some form => materializeInnerExactFormExit env m0 doc n form
    | none =>
        let tinyRes := MaterializeInnerTinyCall env.tiny m0 doc n
        match tinyRes.1 with
        | some v =>
            .value (some v.prov.id) tinyRes.2
              (materializeInnerSnkStart env.inv0 n) none
              materializeInnerStatusOk materializeInnerRejectNone 0
        | none => materializeInnerParserExit env tinyRes.2 doc n outDesc

/-- Complete source model of `materializeInner` over the C19 arguments. -/
noncomputable def materializeInnerSource (S : Singletons) (A : AllocOp)
    (E : Env) (ops : ParserInvOps S) (tiny : TinyMaterializeOps)
    (u : Utf8CheckOp) (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc) :
    MaterializeInnerResult :=
  materializeInnerSourceEnv (materializeInnerEnvOf S A E ops tiny u)
    m doc n outDesc

/-- Denotation predicate of `materializeInnerSource`: exact equality with the
source model together with the outcome-cell writes, BOM refusal, exact-form
pre-scan and six DOM constructor denotations, tiny-call guard and result
facts, `Fused` setup and parser catch-switch denotation, whole-document UTF-8
recheck precedence, depth/ordinary refusal mapping, and `finishValue`/deferred
`deinit` memory and ownership facts. -/
def MaterializeInnerDenotes (S : Singletons) (A : AllocOp) (E : Env)
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : MaterializeInnerResult) : Prop :=
  let env := materializeInnerEnvOf S A E ops tiny u
  let pbytes := materializeInnerDocumentBytes doc m
  let m0 := env.outcome.writeOutcome m outDesc materializeInnerStatusOk
    materializeInnerRejectNone 0
  let s0 := materializeInnerBaseState env m0 doc n
  let tinyRes := MaterializeInnerTinyCall tiny m0 doc n
  r = materializeInnerSource S A E ops tiny u m doc n outDesc ∧
  -- initial `Outcome` writes: status 0, reason 0, offset 0
  MaterializeInnerOutcomeWriteSpec m m0 outDesc materializeInnerStatusOk
    materializeInnerRejectNone 0 ∧
  -- byte-order mark precedes every other document verdict
  (n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF →
    let m1 := env.outcome.writeField m0 outDesc 0 materializeInnerStatusInvalid
    let m2 := env.outcome.writeField m1 outDesc 8
      materializeInnerRejectByteOrderMark
    r = .value none m2 (materializeInnerSnkStart env.inv0 n) none
        materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0 ∧
    m2.WF ∧
    materializeInnerOutcomeField m2 outDesc 0 = materializeInnerStatusInvalid ∧
    materializeInnerOutcomeField m2 outDesc 8 =
      materializeInnerRejectByteOrderMark ∧
    materializeInnerOutcomeField m2 outDesc 16 = 0) ∧
  -- bounded exact-form pre-scan and the six DOM constructors
  (∀ form : MaterializeInnerExactForm,
    materializeInnerExactForm? pbytes n = some form →
      materializeInnerExactFormValue? pbytes n = some form.value ∧
      r = materializeInnerExactFormExit env m0 doc n form ∧
      (∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
         (val : Option LeanLLVM.JSON.Value)
         (status reason offset : Nat),
        r = .value (some o) m' snk val status reason offset →
          status = materializeInnerStatusOk ∧ reason = materializeInnerRejectNone ∧
          offset = 0 ∧ val = some form.value ∧
          -- the empty-string constructor writes the fresh string cell; every
          -- other exact form leaves parser memory unchanged
          (form ≠ .emptyString → m' = m0) ∧
          (∀ id : AllocId, id ≠ o → m'.cells id = m0.cells id) ∧
          m'.cells doc.prov.id = m0.cells doc.prov.id ∧
          materializeInnerOutcomeField m' outDesc 0 = materializeInnerStatusOk ∧
          materializeInnerOutcomeField m' outDesc 8 = materializeInnerRejectNone ∧
          materializeInnerOutcomeField m' outDesc 16 = 0 ∧
          ParserValueDenotes S m' snk (some o) form.value ∧
          MaterializeInnerExactDomCall env form s0
            { s0 with snk := snk, mem := m' }
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds pbytes n).1 + 1)) (.ok o)) ∧
      (∀ e : Fail, r = .fail e → e = .pyError)) ∧
  -- exact-form agreement with the fused model pre-scan
  (∀ (bytes : Bytes), bytes = materializeInnerDocBytes doc m n →
    materializeInnerExactFormValue? pbytes n =
      ModelFused.exactForm bytes) ∧
  -- bounded tiny-builder offer guard and result
  ((materializeInnerExactForm? pbytes n = none) →
    (¬ (n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF)) →
    (MaterializeInnerTinyCall tiny m0 doc n = tinyRes ∧
      (∀ (v : Ptr) (mT : Mem),
        tinyRes = (some v, mT) →
          r = .value (some v.prov.id) mT
              (materializeInnerSnkStart env.inv0 n) none
              materializeInnerStatusOk materializeInnerRejectNone 0 ∧
          mT.WF ∧
          (∀ c : Cell, m.cells doc.prov.id = some c →
            mT.cells doc.prov.id = some c) ∧
          v.prov.id ≠ doc.prov.id ∧
          ∃ c : Cell, mT.cells v.prov.id = some c ∧ c.gen = v.prov.gen) ∧
      (∀ (mT : Mem), tinyRes = (none, mT) →
        r = materializeInnerParserExit env mT doc n outDesc ∧
        (n > 0 ∧ n ≤ materializeInnerTinyBound →
          MaterializeInnerParserDenotes env mT doc n outDesc r) ∧
        (¬ (n > 0 ∧ n ≤ materializeInnerTinyBound) →
          tinyRes = (none, m0) ∧
            MaterializeInnerParserDenotes env m0 doc n outDesc r)) ∧
      (∀ (v : Ptr),
        tinyRes.1 = some v → n > 0 ∧ n ≤ materializeInnerTinyBound))) ∧
  -- parser branch when the pre-scan and tiny offer did not return
  ((materializeInnerExactForm? pbytes n = none) →
    (¬ (n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF)) →
      match tinyRes.1 with
      | some _ => True
      | none => MaterializeInnerParserDenotes env tinyRes.2 doc n outDesc r)

/-- Accepted-path denotation: a successful `value` return has well-formed
memory; a valued result carries the exact `ParserValueDenotes` relation
`ParserValueDenotes S m' snk (some root) v` for its actual receiver state,
root and value (including the R1 `.null` object constructor for a JSON null),
while a tiny-builder accept carries no model value and requires a live `.zig`
allocation cell at the returned root. -/
def MaterializeInnerAcceptedDenotes (S : Singletons) (A : AllocOp) (E : Env)
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : MaterializeInnerResult) : Prop :=
  match r with
  | .value (some root) m' snk (some v) status _ _ =>
      status = materializeInnerStatusOk →
        m'.WF ∧ ParserValueDenotes S m' snk (some root) v
  | .value (some root) m' _ none status _ _ =>
      status = materializeInnerStatusOk →
        m'.WF ∧ (∃ c : Cell, m'.cells root = some c)
  | .value none _ _ _ status _ _ =>
      status = materializeInnerStatusOk → True
  | .fail _ => True

/-- Deferred `snk.deinit()` ownership and lifetime facts from
`Fused_deinit_contract`: every tracked stack/root/key-cache occurrence is
released, the receiver is reset to the empty state, and heap stack, key-cache
and scratch cells are freed. -/
def MaterializeInnerDeinitOwnership (S : Singletons) : Prop :=
  ∀ (st : FusedDomState) (m : Mem),
    FusedDomInv S m st →
    (∀ o ∈ st.deinitIds, o ∉ st.base.refs.inv.errRefs) →
    (∀ o ∈ st.deinitIds, ∀ c : HeapObject,
      st.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c) →
    let out := FusedDeinitDenotes m st
    out.2.WF ∧
    out.1.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
    Invocation.MultiSafe S out.1.base.refs.inv ∧
    (∀ o, out.1.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o - st.deinitIds.occurs o) ∧
    out.1.base.refs.stack = [] ∧ out.1.base.refs.root = none ∧
    out.1.base.stackCap = 0 ∧ out.1.base.onHeap = false ∧
    out.1.base.keyCache = none ∧ out.1.base.scratch = ScratchState.empty ∧
    out.1.stackPtr = none ∧ out.1.cachePtr = none ∧
    (∀ p : Ptr, st.base.onHeap = true → st.stackPtr = some p →
      out.2.cells p.prov.id = none) ∧
    (∀ p : Ptr, st.base.keyCache ≠ none → st.cachePtr = some p →
      out.2.cells p.prov.id = none) ∧
    (∀ q : Ptr, st.base.scratch.ptr = some q →
      out.2.cells q.prov.id = none)

theorem materializeInnerDeinitFacts_holds (S : Singletons) :
    ∀ (m : Mem) (st : FusedDomState),
      MaterializeInnerDeinitFacts S m st := by
  intro m st hdom hrel hword
  obtain ⟨h1, h2, h3, h4, h5, h6, hcache, h7, h8, h9, h10, h11, h12,
    hframes, hpending, hcacheEn, hfreeP, hfreeC, hfreeS, -, hvalid,
    hdom'⟩ :=
    Fused_deinit_contract (S := S) (m := m) (st := st) hdom hrel hword
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hframes,
    hpending, hcacheEn, hcache, hfreeP, hfreeC, hfreeS, hvalid, hdom'⟩

theorem materializeInnerDeinitOwnership_holds (S : Singletons) :
    MaterializeInnerDeinitOwnership S := by
  intro st m hdom hrel hword
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h7, h8, h9, h10, h11, h12, -,
    -, -, hfreeP, hfreeC, hfreeS, -, hvalid, hdom'⟩ :=
    Fused_deinit_contract (S := S) (m := m) (st := st) hdom hrel hword
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    hfreeP, hfreeC, hfreeS⟩

private theorem materializeInnerDefaultDomOps_spec
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    (materializeInnerDefaultDomOps S E
      (sourceFullInvOps S A E hA hL hU)).Spec S E := by
  unfold MaterializeInnerDomOps.Spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hinv
    have h := (sourceFullInvOps S A E hA hL hU).newEmptyList_spec
      s ((sourceFullInvOps S A E hA hL hU).ops.newEmptyList s).1
      ((sourceFullInvOps S A E hA hL hU).ops.newEmptyList s).2 hinv rfl
    simpa [materializeInnerDefaultDomOps, sourceFullInvOps] using h
  · intro s hinv
    have h := (sourceFullInvOps S A E hA hL hU).newEmptyDict_spec
      s ((sourceFullInvOps S A E hA hL hU).ops.newEmptyDict s).1
      ((sourceFullInvOps S A E hA hL hU).ops.newEmptyDict s).2 hinv rfl
    simpa [materializeInnerDefaultDomOps, sourceFullInvOps] using h
  · intro s src len hinv hread
    unfold materializeInnerDefaultDomOps
    dsimp only
    by_cases hok : ∃ p : ParserState × ObjId,
        MaterializeInnerNewAsciiCall S E s p.1 src len (.ok p.2)
    · obtain ⟨q, hqeq, hqcall⟩ :=
        materializeInnerChooseNewAscii_ok_of_exists hok
      change MaterializeInnerNewAsciiCall S E s
        (materializeInnerChooseNewAscii S E s src len).1 src len
        (materializeInnerChooseNewAscii S E s src len).2
      rw [hqeq]
      exact hqcall
    · have hfail : materializeInnerChooseNewAscii S E s src len =
          (materializeInnerNewAsciiFailureState s, .error .pyError) := by
        unfold materializeInnerChooseNewAscii
        rw [dif_neg hok]
      change MaterializeInnerNewAsciiCall S E s
        (materializeInnerChooseNewAscii S E s src len).1 src len
        (materializeInnerChooseNewAscii S E s src len).2
      rw [hfail]
      dsimp only
      refine ⟨?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
      exact
        { doc_eq := rfl, n_eq := rfl, i_eq := rfl,
          sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
          keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
          stack_eq := rfl, cache_eq := rfl }
  · intro s hinv
    unfold materializeInnerDefaultDomOps MaterializeInnerNewTrueCall
      materializeInnerRetainSingleton newTrueDenotes
    dsimp only
    refine ⟨?_, rfl, rfl⟩
    exact
      { doc_eq := rfl, n_eq := rfl, i_eq := rfl, mem_eq := rfl,
        sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
        keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
        stack_eq := rfl, cache_eq := rfl }
  · intro s hinv
    unfold materializeInnerDefaultDomOps MaterializeInnerNewFalseCall
      materializeInnerRetainSingleton newFalseDenotes
    dsimp only
    refine ⟨?_, rfl, rfl⟩
    exact
      { doc_eq := rfl, n_eq := rfl, i_eq := rfl, mem_eq := rfl,
        sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
        keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
        stack_eq := rfl, cache_eq := rfl }
  · intro s hinv
    unfold materializeInnerDefaultDomOps MaterializeInnerNewNoneCall
      materializeInnerRetainSingleton newNoneDenotes
    dsimp only
    refine ⟨?_, rfl, rfl⟩
    exact
      { doc_eq := rfl, n_eq := rfl, i_eq := rfl, mem_eq := rfl,
        sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
        keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
        stack_eq := rfl, cache_eq := rfl }

private theorem materializeInnerWriteOutcome_cells_other (m : Mem)
    (outDesc : PtrDesc) (status reason offset : Nat) {id : AllocId}
    (hid : id ≠ outDesc.alloc) :
    (materializeInnerWriteOutcome m outDesc status reason offset).cells id =
      m.cells id := by
  unfold materializeInnerWriteOutcome
  rw [materializeInnerOutcomeFieldWrite_cells_other
        (materializeInnerOutcomeFieldWrite
          (materializeInnerOutcomeFieldWrite m outDesc 0 status)
          outDesc 8 reason) outDesc 16 offset hid,
      materializeInnerOutcomeFieldWrite_cells_other
        (materializeInnerOutcomeFieldWrite m outDesc 0 status)
        outDesc 8 reason hid,
      materializeInnerOutcomeFieldWrite_cells_other
        m outDesc 0 status hid]

private theorem materializeInnerDocumentBytes_writeOutcome (doc : Ptr) (m : Mem)
    (outDesc : PtrDesc) (status reason offset : Nat)
    (hdisjoint : outDesc.alloc ≠ doc.prov.id) :
    materializeInnerDocumentBytes doc
        (materializeInnerWriteOutcome m outDesc status reason offset) =
      materializeInnerDocumentBytes doc m := by
  funext i
  unfold materializeInnerDocumentBytes
  rw [materializeInnerWriteOutcome_cells_other m outDesc status reason offset
        (id := doc.prov.id) hdisjoint.symm]

private theorem materializeInnerBOM_readbacks {m : Mem} {outDesc : PtrDesc}
    (hwf : m.WF) (hout : MaterializeInnerOutcomeWritable m outDesc) :
    let m0 := materializeInnerWriteOutcome m outDesc 0 0 0
    let m1 := materializeInnerOutcomeFieldWrite m0 outDesc 0
      materializeInnerStatusInvalid
    let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 8
      materializeInnerRejectByteOrderMark
    m2.WF ∧
      materializeInnerOutcomeField m2 outDesc 0 =
        materializeInnerStatusInvalid ∧
      materializeInnerOutcomeField m2 outDesc 8 =
        materializeInnerRejectByteOrderMark ∧
      materializeInnerOutcomeField m2 outDesc 16 = 0 := by
  intro m0 m1 m2
  obtain ⟨-, c, hc, -⟩ := hout
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hwf outDesc 0 0 0
  have h0ne : m0.cells outDesc.alloc ≠ none := by
    have h := materializeInnerWriteOutcome_cells_ne_none (m := m)
      (outDesc := outDesc) (status := 0) (reason := 0) (offset := 0) hc
    simpa [m0] using h
  obtain ⟨c0, hc0⟩ : ∃ c0 : Cell, m0.cells outDesc.alloc = some c0 := by
    cases hstate : m0.cells outDesc.alloc with
    | none => exact absurd hstate h0ne
    | some c0 => exact ⟨c0, rfl⟩
  have hm1wf : m1.WF :=
    materializeInnerOutcomeFieldWrite_wf hm0wf outDesc 0
      materializeInnerStatusInvalid
  have hm2wf : m2.WF :=
    materializeInnerOutcomeFieldWrite_wf hm1wf outDesc 8
      materializeInnerRejectByteOrderMark
  have h1cell : m1.cells outDesc.alloc =
      some (c0.writeBytes (outDesc.offset + 0)
        materializeInnerStatusInvalid 8) :=
    materializeInnerOutcomeFieldWrite_cells m0 outDesc 0
      materializeInnerStatusInvalid hc0
  have hrb := materializeInnerWriteOutcome_readbacks_of_lt (m := m)
    (outDesc := outDesc) (status := 0) (reason := 0) (offset := 0) hc
    (by decide) (by decide) (by decide)
  refine ⟨hm2wf, ?_, ?_, ?_⟩
  · rw [materializeInnerOutcomeFieldWrite_other _ _ 8
      materializeInnerRejectByteOrderMark 0 (by omega)]
    have h := materializeInnerOutcomeFieldWrite_same m0 outDesc 0
      materializeInnerStatusInvalid hc0
    have hlt : materializeInnerStatusInvalid < 2 ^ 64 := by decide
    simpa [Nat.mod_eq_of_lt hlt] using h
  · have h := materializeInnerOutcomeFieldWrite_same m1 outDesc 8
      materializeInnerRejectByteOrderMark h1cell
    have hlt : materializeInnerRejectByteOrderMark < 2 ^ 64 := by decide
    simpa [Nat.mod_eq_of_lt hlt] using h
  · rw [materializeInnerOutcomeFieldWrite_other _ _ 8
      materializeInnerRejectByteOrderMark 16 (by omega)]
    rw [materializeInnerOutcomeFieldWrite_other _ _ 0
      materializeInnerStatusInvalid 16 (by omega)]
    exact hrb.2.2

private theorem materializeInnerDocBytes_getElem?
    (doc : Ptr) (m : Mem) (n i : Nat) (b : UInt8)
    (h : (materializeInnerDocBytes doc m n)[i]? = some b) :
    i < n ∧ materializeInnerDocumentBytes doc m i = b := by
  unfold materializeInnerDocBytes at h
  rw [ByteString.getElem?_literal] at h
  by_cases hi : i < n
  · have hget : ((List.range n).map
        (fun i => materializeInnerDocumentBytes doc m i))[i]? =
        some (materializeInnerDocumentBytes doc m i) := by
      simp [List.getElem?_map, List.getElem?_range, hi]
    rw [hget] at h
    injection h with hEq
    exact ⟨hi, hEq⟩
  · have hnone : ((List.range n).map
        (fun i => materializeInnerDocumentBytes doc m i))[i]? = none := by
      simp [List.getElem?_map, List.getElem?_range, hi]
    rw [hnone] at h
    cases h

private theorem materializeInnerHasBOMB_false_of_guard
    (doc : Ptr) (m : Mem) (n : Nat)
    (hguard : ¬ (n ≥ 3 ∧
      materializeInnerDocumentBytes doc m 0 = 0xEF ∧
      materializeInnerDocumentBytes doc m 1 = 0xBB ∧
      materializeInnerDocumentBytes doc m 2 = 0xBF)) :
    ¬ HasBOMB (materializeInnerDocBytes doc m n) := by
  intro hb
  have hreads := (hasBOMB_reads (bs := materializeInnerDocBytes doc m n)).1 hb
  obtain ⟨h0, h1, h2⟩ := hreads
  obtain ⟨-, hb0⟩ := materializeInnerDocBytes_getElem? doc m n 0 0xEF h0
  obtain ⟨-, hb1⟩ := materializeInnerDocBytes_getElem? doc m n 1 0xBB h1
  obtain ⟨h2lt, hb2⟩ := materializeInnerDocBytes_getElem? doc m n 2 0xBF h2
  exact hguard ⟨by omega, hb0, hb1, hb2⟩

private theorem materializeInnerExactForm?_none_of_bom
    (pbytes : Nat → UInt8) (n : Nat)
    (hbom : n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧
      pbytes 2 = 0xBF) :
    materializeInnerExactForm? pbytes n = none := by
  have hlead0 : ModelFused.leadSpaces ((List.range n).map pbytes) = 0 := by
    cases n with
    | zero => omega
    | succ k =>
        rw [show (List.range (k + 1)).map pbytes =
            pbytes 0 :: ((List.range k).map (fun j => pbytes (j + 1))) from
          map_range_succ_cons (f := pbytes) k]
        have hnsp : IsSpaceB (pbytes 0) = false := by
          rw [hbom.2.1]
          decide
        simp [ModelFused.leadSpaces, hnsp]
  have hs0 : (materializeInnerTrimBounds pbytes n).1 = 0 := by
    unfold materializeInnerTrimBounds
    change materializeInnerScanFront pbytes n n 0 = 0
    rw [materializeInnerScanFront_eq_leadSpaces pbytes n n 0
      (Nat.zero_le n) (by omega)]
    simp [hlead0]
  have hmList : materializeInnerMatchAt pbytes 0 [0x5B, 0x5D] = false := by
    simp [materializeInnerMatchAt, hbom.2.1]
  have hmDict : materializeInnerMatchAt pbytes 0 [0x7B, 0x7D] = false := by
    simp [materializeInnerMatchAt, hbom.2.1]
  have hmStr : materializeInnerMatchAt pbytes 0 [0x22, 0x22] = false := by
    simp [materializeInnerMatchAt, hbom.2.1]
  have hmTrue :
      materializeInnerMatchAt pbytes 0 [0x74, 0x72, 0x75, 0x65] = false := by
    simp [materializeInnerMatchAt, hbom.2.1]
  have hmFalse :
      materializeInnerMatchAt pbytes 0 [0x66, 0x61, 0x6C, 0x73, 0x65] = false := by
    simp [materializeInnerMatchAt, hbom.2.1]
  have hmNull :
      materializeInnerMatchAt pbytes 0 [0x6E, 0x75, 0x6C, 0x6C] = false := by
    simp [materializeInnerMatchAt, hbom.2.1]
  unfold materializeInnerExactForm?
  by_cases hb : n ≤ materializeInnerTinyBound
  · rw [if_pos hb]
    dsimp only
    simp only [hs0]
    split <;> simp [hmList, hmDict, hmStr, hmTrue, hmFalse, hmNull]
  · rw [if_neg hb]

private theorem FusedDeinitDenotes_shape (m : Mem) (st : FusedDomState) :
    let d := FusedDeinitDenotes m st
    d.1.base.refs.stack = [] ∧ d.1.base.refs.root = none ∧
      d.1.base.keyCache = none ∧ d.1.base.scratch = ScratchState.empty ∧
      d.1.stackPtr = none ∧ d.1.cachePtr = none := by
  dsimp only
  unfold FusedDeinitDenotes
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  unfold scratchDeinit
  cases st.base.scratch.ptr <;> rfl

private theorem materializeInnerParserState_eq_of_fields {s s' : ParserState}
    (hdoc : s'.doc = s.doc) (hn : s'.n = s.n) (hi : s'.i = s.i)
    (hsnk : s'.snk = s.snk) (hmem : s'.mem = s.mem)
    (hsaw : s'.sawHigh = s.sawHigh) (href : s'.refusal = s.refusal)
    (hco : s'.cacheOn = s.cacheOn) (hkc : s'.keyCache = s.keyCache) :
    s' = s := by
  cases s
  cases s'
  simp_all

private theorem materializeInnerRetainSingleton_cell {S : Singletons}
    {inv : Invocation} (hs : Invocation.MultiSafe S inv) :
    CellIs (newTrueDenotes S inv).2 S.true (.bool true) ∧
    CellIs (newFalseDenotes S inv).2 S.false (.bool false) ∧
    CellIs (newNoneDenotes S inv).2 S.none .none := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, hl, hk, him⟩ :=
      Heap.singletonShape_some hs.1.singleton_true
    refine ⟨e, ?_, hk⟩
    unfold newTrueDenotes Invocation.retainCachedModel
    dsimp only
    rw [hl]
    simp [him, hl]
  · obtain ⟨e, hl, hk, him⟩ :=
      Heap.singletonShape_some hs.1.singleton_false
    refine ⟨e, ?_, hk⟩
    unfold newFalseDenotes Invocation.retainCachedModel
    dsimp only
    rw [hl]
    simp [him, hl]
  · obtain ⟨e, hl, hk, him⟩ :=
      Heap.singletonShape_some hs.1.singleton_none
    refine ⟨e, ?_, hk⟩
    unfold newNoneDenotes Invocation.retainCachedModel
    dsimp only
    rw [hl]
    simp [him, hl]

private theorem validUtf8Source_wf {A : AllocOp} (hA : A.Admissible)
    {E : Utf8CheckOp} {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    (hwf : m.WF) (hn : n < 2 ^ 64) :
    (match validUtf8Source A E pbytes n m with
     | .ok _ m' _ => m'.WF
     | .noMemory m' => m'.WF
     | .overflow m' => m'.WF) := by
  rcases validUtf8_source_branch_complete A E pbytes n m hn with
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, hgt, hnoov, hlarge, p, m1, halloc, h⟩
  · rw [h]; exact hwf
  · rw [h]; exact hwf
  · rw [h]; exact hwf
  · rw [h]; exact hwf
  · obtain ⟨-, -, -, hrawWF, -, -, -, -⟩ :=
      validUtf8_heap_success (A := A) (E := E) (pbytes := pbytes)
        (n := n) (m := m) hA hwf hgt hnoov hlarge halloc
    rw [h]
    exact hrawWF

private theorem materializeInnerParserRunCellContent
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s)
    {outDesc : PtrDesc} {c : Cell}
    (hcell : s.mem.cells outDesc.alloc = some c)
    (hprot : M1ProtectedCell outDesc.alloc s.mem s.snk)
    {r : ScanOutcome ParserState}
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s = r) :
    r.state.mem.cells outDesc.alloc = some c :=
  parserRunSourceInv_cell_content_eq (S := S) (A := A) (E := E)
    hA hL hU hinv hcell hprot h

private theorem materializeInnerExactForm?_some_ge_two
    (pbytes : Nat → UInt8) {n : Nat} {form : MaterializeInnerExactForm}
    (h : materializeInnerExactForm? pbytes n = some form) : 2 ≤ n := by
  by_cases hn2 : 2 ≤ n
  · exact hn2
  · exfalso
    have hb := materializeInnerTrimBounds_bounds pbytes n
    have hsle : (materializeInnerTrimBounds pbytes n).1 ≤
        (materializeInnerTrimBounds pbytes n).2 := hb.1
    have hele : (materializeInnerTrimBounds pbytes n).2 ≤ n := hb.2
    have hne2 : (materializeInnerTrimBounds pbytes n).2 -
        (materializeInnerTrimBounds pbytes n).1 ≠ 2 := by omega
    have hne4 : (materializeInnerTrimBounds pbytes n).2 -
        (materializeInnerTrimBounds pbytes n).1 ≠ 4 := by omega
    have hne5 : (materializeInnerTrimBounds pbytes n).2 -
        (materializeInnerTrimBounds pbytes n).1 ≠ 5 := by omega
    unfold materializeInnerExactForm? at h
    by_cases hn : n ≤ materializeInnerTinyBound
    · rw [if_pos hn] at h
      dsimp only at h
      rw [if_neg hne2] at h
      rw [if_neg (by intro hc; exact hne4 hc.1)] at h
      rw [if_neg (by intro hc; exact hne5 hc.1)] at h
      rw [if_neg (by intro hc; exact hne4 hc.1)] at h
      cases h
    · rw [if_neg hn] at h
      cases h

private theorem materializeInnerOutcomeField_eq_of_cells (m m' : Mem)
    (outDesc : PtrDesc) (fieldOff : Nat)
    (h : m'.cells outDesc.alloc = m.cells outDesc.alloc) :
    materializeInnerOutcomeField m' outDesc fieldOff =
      materializeInnerOutcomeField m outDesc fieldOff := by
  unfold materializeInnerOutcomeField
  rw [h]

private theorem rejectOfModel_lt_two_pow_64 (r : Nat) :
    rejectOfModel r < 2 ^ 64 := by
  unfold rejectOfModel
  by_cases h16 : r = 16
  · rw [if_pos h16]; omega
  · rw [if_neg h16]
    by_cases h1 : 1 ≤ r ∧ r ≤ 8
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : 9 ≤ r ∧ r ≤ 15
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega

private theorem materializeInnerFinishValue_mem (st : FusedDomState) (m : Mem) :
    (materializeInnerFinishValue st m).2.2 = m := by
  unfold materializeInnerFinishValue
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private theorem materializeInnerFinishValue_ok_shape {st : FusedDomState}
    {m : Mem} {stF : FusedDomState} {root : Option ObjId} {mF : Mem}
    (h : materializeInnerFinishValue st m = (stF, .ok root, mF)) :
    ∃ r : ObjId, st.base.frames = [] ∧ st.base.pending = none ∧
      st.base.refs.root = some r ∧ root = some r ∧ mF = m ∧
      stF = { st with base := { st.base with
        refs := { st.base.refs with root := none } } } := by
  unfold materializeInnerFinishValue at h
  by_cases hf : st.base.frames.length ≠ 0
  · rw [if_pos hf] at h
    have hbad := congrArg
      (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.2.1) h
    cases hbad
  · rw [if_neg hf] at h
    have hflen : st.base.frames = [] :=
      List.length_eq_zero_iff.mp (by omega)
    cases hp : st.base.pending with
    | some e =>
        rw [hp] at h
        have hbad := congrArg
          (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.2.1) h
        cases hbad
    | none =>
        rw [hp] at h
        cases hr : st.base.refs.root with
        | none =>
            rw [hr] at h
            have hbad := congrArg
              (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.2.1) h
            cases hbad
        | some r =>
            rw [hr] at h
            have hstF : stF = { st with base := { st.base with
                refs := { st.base.refs with root := none } } } := by
              have h1 := congrArg
                (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.1) h
              exact h1.symm
            have hroot : root = some r := by
              have h2 := congrArg
                (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.2.1) h
              injection h2 with hEq
              exact hEq.symm
            have hmF : mF = m := by
              have h3 := congrArg
                (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.2.2) h
              exact h3.symm
            exact ⟨r, hflen, rfl, rfl, hroot, hmF, hstF⟩

private theorem materializeInnerFinishValue_error_mem {st : FusedDomState}
    {m : Mem} {stF : FusedDomState} {e : Fail} {mF : Mem}
    (h : materializeInnerFinishValue st m = (stF, .error e, mF)) : mF = m := by
  have hm := congrArg
    (fun x : FusedDomState × Except Fail (Option ObjId) × Mem => x.2.2) h
  have hf := materializeInnerFinishValue_mem st m
  exact hm.symm.trans hf

private theorem materializeInnerRefusalDenotes_of_mapping
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    {st : FusedDomState} {m : Mem} {outDesc : PtrDesc}
    {refusal : ParserRefusal} {r : MaterializeInnerResult}
    (hmwf : m.WF) (hprot : M1ProtectedCell outDesc.alloc m st)
    (hoff : refusal.offset < 2 ^ 64)
    (hzero8 : materializeInnerOutcomeField m outDesc 8 = 0)
    (hr : r = materializeInnerRefusalMapping
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      st m outDesc refusal) :
    MaterializeInnerRefusalDenotes
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      st m outDesc refusal r := by
  let env := materializeInnerEnvOf S A E
    (sourceFullInvOps S A E hA hL hU) tiny u
  unfold MaterializeInnerRefusalDenotes
  by_cases hd : refusal.depth = true
  · rw [if_pos hd]
    dsimp only
    let m2d := materializeInnerOutcomeFieldWrite
      (materializeInnerOutcomeFieldWrite m outDesc 0
        materializeInnerStatusDepthExceeded)
      outDesc 16 refusal.offset
    have hreq : r = .value none (FusedDeinitDenotes m2d st).2
        (FusedDeinitDenotes m2d st).1 none
        materializeInnerStatusDepthExceeded 0 refusal.offset := by
      rw [hr]
      unfold materializeInnerRefusalMapping materializeInnerExitDepthRefusal
      rw [if_pos hd]
      dsimp only [env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps]
    have hread := materializeInnerDepthExit_readbacks hmwf hprot hoff hzero8
    dsimp only at hread
    obtain ⟨hdwf, hf0, hf8, hf16⟩ := hread
    have hshape := FusedDeinitDenotes_shape m2d st
    obtain ⟨hstack, hroot, hkey, hscratch, hsp, hcp⟩ := hshape
    refine ⟨?_, materializeInnerDeinitFacts_holds S m2d st,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hreq
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hdwf
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hf0
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hf8
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hf16
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hstack
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hroot
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hkey
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hscratch
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hsp
    · simpa [m2d, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps] using hcp
  · have hdf : refusal.depth = false := by
      cases h : refusal.depth <;> simp_all
    have hnotd : ¬ refusal.depth = true := by simp [hdf]
    rw [if_neg hnotd]
    dsimp only
    let mOut := materializeInnerWriteOutcome m outDesc
      materializeInnerStatusInvalid (rejectOfModel refusal.reason)
      refusal.offset
    have hreq : r = .value none (FusedDeinitDenotes mOut st).2
        (FusedDeinitDenotes mOut st).1 none
        materializeInnerStatusInvalid (rejectOfModel refusal.reason)
        refusal.offset := by
      rw [hr]
      unfold materializeInnerRefusalMapping materializeInnerExitRefusal
      rw [if_neg hnotd]
      dsimp only [env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
    have hrejectBound : rejectOfModel refusal.reason < 2 ^ 64 :=
      rejectOfModel_lt_two_pow_64 refusal.reason
    have hstatusBound : materializeInnerStatusInvalid < 2 ^ 64 := by decide
    have hread := materializeInnerRefusalExit_readbacks (m := m)
      (st := st) (outDesc := outDesc) hmwf hprot
      (status := materializeInnerStatusInvalid)
      (reason := rejectOfModel refusal.reason)
      (offset := refusal.offset) hstatusBound hrejectBound hoff
    dsimp only at hread
    obtain ⟨hdwf, hf0, hf8, hf16⟩ := hread
    have hshape := FusedDeinitDenotes_shape mOut st
    obtain ⟨hstack, hroot, hkey, hscratch, hsp, hcp⟩ := hshape
    refine ⟨?_, materializeInnerDeinitFacts_holds S mOut st,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hreq
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hdwf
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hf0
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hf8
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hf16
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hstack
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hroot
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hkey
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hscratch
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hsp
    · simpa [mOut, env, materializeInnerEnvOf,
        materializeInnerDefaultOutcomeOps, materializeInnerDefaultPolicyOps]
        using hcp

private theorem materializeInnerDomNewCallFrame_state_eq {s s' : ParserState}
    {t : Invocation} (hframe : DomNewCallFrame s s' t) :
    s' = { s with snk := s'.snk, mem := s'.mem } :=
  materializeInnerParserState_eq_of_fields
    (s := { s with snk := s'.snk, mem := s'.mem }) (s' := s')
    hframe.doc_eq hframe.n_eq hframe.i_eq rfl rfl
    hframe.sawHigh_eq hframe.refusal_eq hframe.cacheOn_eq hframe.keyCache_eq

private theorem materializeInnerExactFormResult_value_eq
    {form : MaterializeInnerExactForm} {o1 o : ObjId}
    {m1 m' : Mem} {snk1 snk : FusedDomState}
    {val : Option LeanLLVM.JSON.Value} {status reason offset : Nat}
    (h : (.value (some o1) m1 snk1 (some form.value)
          materializeInnerStatusOk materializeInnerRejectNone 0 :
            MaterializeInnerResult) =
        .value (some o) m' snk val status reason offset) :
    o = o1 ∧ m' = m1 ∧ snk = snk1 ∧ val = some form.value ∧
      status = materializeInnerStatusOk ∧ reason = materializeInnerRejectNone ∧
      offset = 0 := by
  injection h with hroot hm hsnk hval hstat hreas hoff
  injection hroot with ho
  exact ⟨ho.symm, hm.symm, hsnk.symm, hval.symm, hstat.symm, hreas.symm,
    hoff.symm⟩

private theorem materializeInnerNewAsciiCall_ok_wf
    {S : Singletons} {E : Env} {s s' : ParserState} {src : Ptr}
    {len : Nat} {o : ObjId}
    (h : MaterializeInnerNewAsciiCall S E s s' src len (.ok o)) :
    s'.mem.WF := by
  rcases h with ⟨-, hliftOrFail⟩
  cases hliftOrFail with
  | inl hlift =>
      rcases hlift with ⟨o', hbuilt, hok⟩
      injection hbuilt with ho
      subst o'
      obtain ⟨r, out, st, hsucc, hr', hkind, hlen, hcps, hbound, hcell,
        hms, hwrite, hinvS', hi', href', hsaw', hkey', hco', hframes',
        hrecv⟩ := hok
      rcases hwrite with ⟨cellW, hfresh, hmemEq, hmemWF, hotherMem, hdocW,
        hnW, hstorage, hcontent⟩
      exact hmemWF
  | inr hfail =>
      obtain ⟨hbuilt, -⟩ := hfail
      cases hbuilt

private theorem materializeInnerExactFormDomCall_ok_wf
    {S : Singletons} {A : AllocOp} {E : Env}
    {env : MaterializeInnerEnv S A E} {form : MaterializeInnerExactForm}
    {s0 s' : ParserState} {src : Ptr} {o : ObjId}
    (hcall : MaterializeInnerExactDomCall env form s0 s' src (.ok o))
    (hmem : s0.mem.WF) : s'.mem.WF := by
  cases form with
  | emptyList =>
      rcases hcall with ⟨-, hrel⟩
      rcases hrel with ⟨hframe, -⟩
      exact hframe.mem_eq.symm ▸ hmem
  | emptyDict =>
      rcases hcall with ⟨-, hrel⟩
      rcases hrel with ⟨hframe, -⟩
      exact hframe.mem_eq.symm ▸ hmem
  | emptyString =>
      rcases hcall with ⟨hchoose, hrel⟩
      exact materializeInnerNewAsciiCall_ok_wf hrel
  | trueLit =>
      rcases hcall with ⟨-, hrel⟩
      rcases hrel with ⟨hframe, -, -⟩
      exact hframe.mem_eq.symm ▸ hmem
  | falseLit =>
      rcases hcall with ⟨-, hrel⟩
      rcases hrel with ⟨hframe, -, -⟩
      exact hframe.mem_eq.symm ▸ hmem
  | nullLit =>
      rcases hcall with ⟨-, hrel⟩
      rcases hrel with ⟨hframe, -, -⟩
      exact hframe.mem_eq.symm ▸ hmem

private theorem materializeInnerParserExit_denotes
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : MaterializeInnerResult)
    (hm : m.WF) (hn : n < 2 ^ 64)
    (hvalidInit : FusedBuilderValid S Mem.empty
      (FusedInitDenotes (materializeInnerInitialInvocation S) n))
    (hinv : ParserInv S (materializeInnerBaseState
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      m doc n))
    (hprot : M1ProtectedCell outDesc.alloc m
      (materializeInnerSnkStart (materializeInnerInitialInvocation S) n))
    (hzero0 : materializeInnerOutcomeField m outDesc 0 = 0)
    (hzero8 : materializeInnerOutcomeField m outDesc 8 = 0)
    (hzero16 : materializeInnerOutcomeField m outDesc 16 = 0)
    (hbom : ¬ HasBOMB (materializeInnerDocBytes doc m n))
    (hutf : ModelFused.strictUtf8 (materializeInnerDocBytes doc m n) = true)
    (hr : r = materializeInnerParserExit
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      m doc n outDesc) :
    MaterializeInnerParserDenotes
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      m doc n outDesc r := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let s0 := materializeInnerBaseState env m doc n
  let pbytes := materializeInnerDocumentBytes doc m
  let bytes := materializeInnerDocBytes doc m n
  change MaterializeInnerParserDenotes env m doc n outDesc r
  have hEnvOps : env.ops = H := rfl
  have hEnvA : env.ops.A = A := rfl
  have hEnvOutW : env.outcome.writeOutcome =
      materializeInnerWriteOutcome := rfl
  have hEnvInv0 : env.inv0 = materializeInnerInitialInvocation S := rfl
  have hs0_doc : s0.doc = bytes := rfl
  have hs0_n : s0.n = n := rfl
  have hs0_i : s0.i = 0 := rfl
  have hs0_mem : s0.mem = m := rfl
  have hinv0 : ParserInv S s0 := by simpa [s0, env, H] using hinv
  have hcache0 : ParserKeyCacheContent s0 := by
    apply parserKeyCacheContent_initial
    · rfl
    · simp [s0, materializeInnerBaseState, materializeInnerSnkStart, FusedInitDenotes]
  have hcont := parserRunSourceInv_contract (S := S) H hA hinv0
  have hnotfuel : ∀ t, parserRunSourceInv H s0 ≠ .outOfFuel t := by
    intro t ht
    have hno := hcont.2.2.2
    unfold ParserOutcomeNotOutOfFuel at hno
    rw [ht] at hno
    exact hno
  unfold MaterializeInnerParserDenotes
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simpa only [hEnvInv0] using hvalidInit
  · intro t ht
    exact hnotfuel t (by simpa only [hEnvOps] using ht)
  · cases hrun : parserRunSourceInv env.ops s0 with
    | outOfFuel t =>
        exfalso
        exact hnotfuel t (by simpa only [hEnvOps] using hrun)
    | error t err =>
        have hrunH : parserRunSourceInv H s0 = .error t err := by
          simpa only [hEnvOps] using hrun
        have hrunBase : parserRunSourceInv env.ops
            (materializeInnerBaseState env m doc n) = .error t err := by
          simpa only [s0] using hrun
        have hinvT : ParserInv S t := by
          have h := hcont.1.inv
          rw [hrunH] at h
          simpa only [ScanOutcome.state] using h
        have htWF : t.mem.WF := hinvT.dom.wf
        have hprotT : M1ProtectedCell outDesc.alloc t.mem t.snk := by
          have h := parserRunSourceInv_preserves_cell (S := S) (A := A)
            (E := E) hA hL hU (s := s0) (id := outDesc.alloc) hinv0 hprot
          rw [hrunH] at h
          simpa only [ScanOutcome.state] using h
        have hcellEqT : t.mem.cells outDesc.alloc =
            m.cells outDesc.alloc := by
          have h := parserRunSourceInv_cell_content (S := S) (A := A)
            (E := E) hA hL hU hinv0 hprot (r := .error t err) hrunH
          simpa only [ScanOutcome.state, hs0_mem] using h
        have hzeroT8 : materializeInnerOutcomeField t.mem outDesc 8 = 0 := by
          rw [materializeInnerOutcomeField_eq_of_cells (m := m) (m' := t.mem)
            outDesc 8 hcellEqT]
          exact hzero8
        have hoff : t.refusal.offset < 2 ^ 64 := by
          have h1 := hinvT.refusal_offset_le
          have h2 : t.n = n := by
            have h := hcont.1.n_frame
            rw [hrunH] at h
            simpa only [ScanOutcome.state, hs0_n] using h
          omega
        cases err with
        | refused =>
            refine ⟨?_, ?_⟩
            · intro hcond
              have hrex : r =
                  (match validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
                   | .ok true mU _ =>
                       materializeInnerRefusalMapping env t.snk mU outDesc
                         t.refusal
                   | .ok false mU _ =>
                       materializeInnerExitBadUtf8 env t.snk mU outDesc n
                   | .noMemory _ => .fail .noMemory
                   | .overflow mU =>
                       materializeInnerOverflowResult t.snk mU) := by
                rw [hr]
                unfold materializeInnerParserExit
                dsimp only
                rw [hrunBase]
                dsimp only
                rw [if_pos hcond]
              cases hv : validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
              | ok b mU free =>
                  cases b with
                  | true =>
                      have hvA : validUtf8Source A env.utf8 pbytes n t.mem =
                          .ok true mU free := by
                        simpa only [hEnvA] using hv
                      rw [hv] at hrex
                      dsimp only at hrex
                      have huf := validUtf8Source_wf (A := A)
                        (E := env.utf8) (pbytes := pbytes) (n := n)
                        (m := t.mem) hA htWF hn
                      have hmUwf : mU.WF := by
                        simpa only [hvA] using huf
                      have hprotU : M1ProtectedCell outDesc.alloc mU t.snk := by
                        have h := M1ProtectedCell.validUtf8Source_preserves
                          (A := A) (E := env.utf8) (pbytes := pbytes)
                          (n := n) (m := t.mem) (st := t.snk)
                          (id := outDesc.alloc) hA htWF hprotT
                        simpa only [hvA] using h
                      have hcellU : mU.cells outDesc.alloc =
                          t.mem.cells outDesc.alloc := by
                        have h := validUtf8Source_preserves_cell (A := A)
                          (E := env.utf8) (pbytes := pbytes) (n := n)
                          (m := t.mem) (id := outDesc.alloc)
                          hA htWF (M1ProtectedCell.cells hprotT)
                        simpa only [hvA] using h
                      have hzeroU8 :
                          materializeInnerOutcomeField mU outDesc 8 = 0 := by
                        rw [materializeInnerOutcomeField_eq_of_cells
                          (m := t.mem) (m' := mU) outDesc 8
                          (by rw [hcellU])]
                        exact hzeroT8
                      exact materializeInnerRefusalDenotes_of_mapping
                        hA hL hU tiny u hmUwf hprotU hoff hzeroU8 hrex
                  | false =>
                      have hvA : validUtf8Source A env.utf8 pbytes n t.mem =
                          .ok false mU free := by
                        simpa only [hEnvA] using hv
                      rw [hv] at hrex
                      dsimp only at hrex
                      have huf := validUtf8Source_wf (A := A)
                        (E := env.utf8) (pbytes := pbytes) (n := n)
                        (m := t.mem) hA htWF hn
                      have hmUwf : mU.WF := by
                        simpa only [hvA] using huf
                      have hprotU : M1ProtectedCell outDesc.alloc mU t.snk := by
                        have h := M1ProtectedCell.validUtf8Source_preserves
                          (A := A) (E := env.utf8) (pbytes := pbytes)
                          (n := n) (m := t.mem) (st := t.snk)
                          (id := outDesc.alloc) hA htWF hprotT
                        simpa only [hvA] using h
                      let mOut := materializeInnerWriteOutcome mU outDesc
                        materializeInnerStatusInvalid
                        materializeInnerReasonBadUtf8 n
                      have hreq : r = .value none
                          (FusedDeinitDenotes mOut t.snk).2
                          (FusedDeinitDenotes mOut t.snk).1 none
                          materializeInnerStatusInvalid
                          materializeInnerReasonBadUtf8 n := by
                        rw [hrex]
                        unfold materializeInnerExitBadUtf8
                        dsimp only
                        simp only [hEnvOutW]
                        rfl
                      have hread := materializeInnerRefusalExit_readbacks
                        (m := mU) (st := t.snk) (outDesc := outDesc)
                        hmUwf hprotU
                        (status := materializeInnerStatusInvalid)
                        (reason := materializeInnerReasonBadUtf8)
                        (offset := n) (by decide) (by decide) hn
                      dsimp only at hread
                      obtain ⟨hdwf, hf0, hf8, hf16⟩ := hread
                      have hshape := FusedDeinitDenotes_shape mOut t.snk
                      obtain ⟨hstack, hroot, hkey, hscratch, hsp, hcp⟩ := hshape
                      simp only [hEnvOutW]
                      refine ⟨?_, materializeInnerDeinitFacts_holds S mOut t.snk,
                        hf0, hf8, hf16, hdwf, hstack, hroot, hkey, hsp, hcp⟩
                      simpa only [mOut, hEnvOutW] using hreq
              | noMemory mU =>
                  rw [hv] at hrex
                  dsimp only at hrex
                  exact ⟨hrex, materializeInnerDeinitFacts_holds S mU t.snk⟩
              | overflow mU =>
                  rw [hv] at hrex
                  dsimp only at hrex
                  exact ⟨hrex, materializeInnerDeinitFacts_holds S mU t.snk⟩
            · intro hcond
              have hrex : r = materializeInnerRefusalMapping env t.snk
                  t.mem outDesc t.refusal := by
                rw [hr]
                unfold materializeInnerParserExit
                dsimp only
                rw [hrunBase]
                dsimp only
                rw [if_neg hcond]
              exact materializeInnerRefusalDenotes_of_mapping
                hA hL hU tiny u htWF hprotT hoff hzeroT8 hrex
        | pyError =>
            have hrex : r = .fail .pyError := by
              rw [hr]
              unfold materializeInnerParserExit
              dsimp only
              rw [hrunBase]
            exact ⟨hrex, materializeInnerDeinitFacts_holds S t.mem t.snk⟩
        | noMemory =>
            have hrex : r = .fail .noMemory := by
              rw [hr]
              unfold materializeInnerParserExit
              dsimp only
              rw [hrunBase]
            exact ⟨hrex, materializeInnerDeinitFacts_holds S t.mem t.snk⟩
        | badTape =>
            have hrex : r = .fail .badTape := by
              rw [hr]
              unfold materializeInnerParserExit
              dsimp only
              rw [hrunBase]
            exact ⟨hrex, materializeInnerDeinitFacts_holds S t.mem t.snk⟩
        | other e =>
            have hrex : r = .fail (.other e) := by
              rw [hr]
              unfold materializeInnerParserExit
              dsimp only
              rw [hrunBase]
            exact ⟨hrex, materializeInnerDeinitFacts_holds S t.mem t.snk⟩
    | ok t =>
        have hrunH : parserRunSourceInv H s0 = .ok t := by
          simpa only [hEnvOps] using hrun
        have hrunBase : parserRunSourceInv env.ops
            (materializeInnerBaseState env m doc n) = .ok t := by
          simpa only [s0] using hrun
        have hinvT : ParserInv S t := by
          have h := hcont.1.inv
          rw [hrunH] at h
          simpa only [ScanOutcome.state] using h
        have htWF : t.mem.WF := hinvT.dom.wf
        have hprotT : M1ProtectedCell outDesc.alloc t.mem t.snk := by
          have h := parserRunSourceInv_preserves_cell (S := S) (A := A)
            (E := E) hA hL hU (s := s0) (id := outDesc.alloc) hinv0 hprot
          rw [hrunH] at h
          simpa only [ScanOutcome.state] using h
        have hcellEqT : t.mem.cells outDesc.alloc =
            m.cells outDesc.alloc := by
          have h := parserRunSourceInv_cell_content (S := S) (A := A)
            (E := E) hA hL hU hinv0 hprot (r := .ok t) hrunH
          simpa only [ScanOutcome.state, hs0_mem] using h
        have hsz : s0.n = s0.doc.size := hinv0.docShape
        have hpos : s0.i = 0 := rfl
        obtain ⟨p, hfp, slot, hrootSlot, hvalOrNull⟩ :=
          parserRun_fusedModel_agreement (S := S) (A := A) (E := E)
            hA hL hU (s0 := s0) hinv0 hcache0 hsz hpos hbom hutf (.ok t) hrunH
        constructor
        · intro root stF mF hfinEq
          obtain ⟨rr, hframes, hpending, hrootT, hrootEq, hmF, hstEq⟩ :=
            materializeInnerFinishValue_ok_shape hfinEq
          have hrex : r = .value root (FusedDeinitDenotes mF stF).2 stF
              (ModelFused.fusedParseWith bytes
                (ModelFused.docFuel bytes)).value?
              materializeInnerStatusOk materializeInnerRejectNone 0 := by
            rw [hr]
            unfold materializeInnerParserExit
            dsimp only
            rw [hrunBase]
            dsimp only
            rw [hfinEq]
          have hprotStF : M1ProtectedCell outDesc.alloc mF stF := by
            rw [hmF, hstEq]
            exact M1ProtectedCell.of_ptrs hprotT rfl rfl rfl
          have hcellD : (FusedDeinitDenotes mF stF).2.cells outDesc.alloc =
              m.cells outDesc.alloc := by
            have h1 := FusedDeinitDenotes_preserves_protected
              (st := stF) (m := mF) (id := outDesc.alloc) hprotStF
            rw [h1]
            rw [hmF]
            exact hcellEqT
          have hfd0 : materializeInnerOutcomeField
              (FusedDeinitDenotes mF stF).2 outDesc 0 = 0 := by
            rw [materializeInnerOutcomeField_eq_of_cells (m := m)
              (m' := (FusedDeinitDenotes mF stF).2) outDesc 0 hcellD]
            exact hzero0
          have hfd8 : materializeInnerOutcomeField
              (FusedDeinitDenotes mF stF).2 outDesc 8 = 0 := by
            rw [materializeInnerOutcomeField_eq_of_cells (m := m)
              (m' := (FusedDeinitDenotes mF stF).2) outDesc 8 hcellD]
            exact hzero8
          have hfd16 : materializeInnerOutcomeField
              (FusedDeinitDenotes mF stF).2 outDesc 16 = 0 := by
            rw [materializeInnerOutcomeField_eq_of_cells (m := m)
              (m' := (FusedDeinitDenotes mF stF).2) outDesc 16 hcellD]
            exact hzero16
          have hdwf : (FusedDeinitDenotes mF stF).2.WF := by
            rw [hmF]
            exact FusedDeinitDenotes_wf htWF
          have hslotEq : t.snk.base.refs.root = slot :=
            (ParserRootSlot.root hframes).mp hrootSlot
          have hslotSome : slot = some rr := hslotEq.symm.trans hrootT
          have hrootSlotEq : root = slot :=
            hrootEq.trans hslotSome.symm
          have hvalue : ParserValueDenotes S t.mem t.snk slot p.value := by
            cases hvalOrNull with
            | inl hv => exact hv
            | inr hp =>
                have hnone : slot = none := hp.1
                rw [hslotSome] at hnone
                cases hnone
          have hshape := FusedDeinitDenotes_shape mF stF
          obtain ⟨hstack, hroot, hkey, hscratch, hsp, hcp⟩ := hshape
          exact ⟨hrex, materializeInnerDeinitFacts_holds S mF stF, hdwf,
            ⟨p, hfp, slot, hrootSlot, hvalue, hrootSlotEq⟩,
            hfd0, hfd8, hfd16, hstack, hroot, hkey, hscratch, hsp, hcp⟩
        · intro e stF mF hfinEq
          have hmF : mF = t.mem :=
            materializeInnerFinishValue_error_mem (st := t.snk) (m := t.mem)
              (stF := stF) (e := e) (mF := mF) hfinEq
          have hrex : r = .fail e := by
            rw [hr]
            unfold materializeInnerParserExit
            dsimp only
            rw [hrunBase]
            dsimp only
            rw [hfinEq]
          have hcls : e = .badTape ∨ e = .noMemory ∨ e = .pyError ∨
              ∃ err : PyErr, e = .other err := by
            cases e with
            | badTape => exact Or.inl rfl
            | noMemory => exact Or.inr (Or.inl rfl)
            | pyError => exact Or.inr (Or.inr (Or.inl rfl))
            | other err => exact Or.inr (Or.inr (Or.inr ⟨err, rfl⟩))
          have hdwf : (FusedDeinitDenotes mF stF).2.WF := by
            rw [hmF]
            exact FusedDeinitDenotes_wf htWF
          have hshape := FusedDeinitDenotes_shape mF stF
          obtain ⟨hstack, hroot, hkey, hscratch, hsp, hcp⟩ := hshape
          refine ⟨hrex, hcls, materializeInnerDeinitFacts_holds S mF stF,
            hdwf, hstack, hroot, hkey, hsp, hcp⟩

private theorem materializeInnerParserExit_accepted
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : MaterializeInnerResult)
    (hinv : ParserInv S (materializeInnerBaseState
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      m doc n))
    (hbom : ¬ HasBOMB (materializeInnerDocBytes doc m n))
    (hutf : ModelFused.strictUtf8 (materializeInnerDocBytes doc m n) = true)
    (hr : r = materializeInnerParserExit
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      m doc n outDesc) :
    MaterializeInnerAcceptedDenotes S A E
      (sourceFullInvOps S A E hA hL hU) tiny u m doc n outDesc r := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let s0 := materializeInnerBaseState env m doc n
  let pbytes := materializeInnerDocumentBytes doc m
  let bytes := materializeInnerDocBytes doc m n
  have hEnvOps : env.ops = H := rfl
  have hEnvA : env.ops.A = A := rfl
  have hs0_mem : s0.mem = m := rfl
  have hinv0 : ParserInv S s0 := by simpa [s0, env, H] using hinv
  have hcache0 : ParserKeyCacheContent s0 := by
    apply parserKeyCacheContent_initial
    · rfl
    · simp [s0, materializeInnerBaseState, materializeInnerSnkStart, FusedInitDenotes]
  have hcont := parserRunSourceInv_contract (S := S) H hA hinv0
  have hnotfuel : ∀ t, parserRunSourceInv H s0 ≠ .outOfFuel t := by
    intro t ht
    have hno := hcont.2.2.2
    unfold ParserOutcomeNotOutOfFuel at hno
    rw [ht] at hno
    exact hno
  have hpos : s0.i = 0 := rfl
  have hsz : s0.n = s0.doc.size := hinv0.docShape
  change MaterializeInnerAcceptedDenotes S A E H tiny u m doc n outDesc r
  unfold MaterializeInnerAcceptedDenotes
  cases r with
  | fail e =>
      exact trivial
  | value root m' snk val status reason offset =>
      cases root with
      | none =>
          intro _
          exact trivial
      | some root =>
          cases val with
          | none =>
              intro hst
              exfalso
              cases hrun : parserRunSourceInv env.ops s0 with
              | outOfFuel t =>
                  exfalso
                  exact hnotfuel t (by simpa only [hEnvOps] using hrun)
              | error t err =>
                  have hpE : materializeInnerParserExit env m doc n outDesc =
                      .value (some root) m' snk none status reason offset :=
                    hr.symm
                  have hrunBase : parserRunSourceInv env.ops
                      (materializeInnerBaseState env m doc n) =
                      .error t err := by simpa only [s0] using hrun
                  unfold materializeInnerParserExit at hpE
                  try dsimp only at hpE
                  rw [hrunBase] at hpE
                  try dsimp only at hpE
                  cases err with
                  | pyError => cases hpE
                  | noMemory => cases hpE
                  | badTape => cases hpE
                  | other e => cases hpE
                  | refused =>
                      by_cases hcond : t.sawHigh = true ∨
                          env.policy.isAscii pbytes n = false
                      · rw [if_pos hcond] at hpE
                        cases hv : validUtf8Source env.ops.A env.utf8 pbytes n
                            t.mem with
                        | ok b mU free =>
                            cases b with
                            | true =>
                                rw [hv] at hpE
                                try dsimp only at hpE
                                unfold materializeInnerRefusalMapping at hpE
                                by_cases hd : t.refusal.depth = true
                                · rw [if_pos hd] at hpE
                                  unfold materializeInnerExitDepthRefusal at hpE
                                  try dsimp only at hpE
                                  injection hpE with hroot
                                  cases hroot
                                · rw [if_neg hd] at hpE
                                  unfold materializeInnerExitRefusal at hpE
                                  try dsimp only at hpE
                                  injection hpE with hroot
                                  cases hroot
                            | false =>
                                rw [hv] at hpE
                                try dsimp only at hpE
                                unfold materializeInnerExitBadUtf8 at hpE
                                try dsimp only at hpE
                                injection hpE with hroot
                                cases hroot
                        | noMemory mU =>
                            rw [hv] at hpE; try dsimp only at hpE; cases hpE
                        | overflow mU =>
                            rw [hv] at hpE
                            try dsimp only at hpE
                            unfold materializeInnerOverflowResult at hpE
                            try dsimp only at hpE
                            injection hpE with hroot
                            cases hroot
                      · rw [if_neg hcond] at hpE
                        unfold materializeInnerRefusalMapping at hpE
                        by_cases hd : t.refusal.depth = true
                        · rw [if_pos hd] at hpE
                          unfold materializeInnerExitDepthRefusal at hpE
                          try dsimp only at hpE
                          injection hpE with hroot
                          cases hroot
                        · rw [if_neg hd] at hpE
                          unfold materializeInnerExitRefusal at hpE
                          try dsimp only at hpE
                          injection hpE with hroot
                          cases hroot
              | ok t =>
                  have hrunBase : parserRunSourceInv env.ops
                      (materializeInnerBaseState env m doc n) = .ok t := by
                    simpa only [s0] using hrun
                  cases hfin : materializeInnerFinishValue t.snk t.mem with
                  | mk stF rest =>
                      cases rest with
                      | mk ex mF =>
                          cases ex with
                          | error e =>
                              exfalso
                              have hpE : materializeInnerParserExit env m doc n
                                  outDesc =
                                  .value (some root) m' snk none status reason
                                    offset := hr.symm
                              unfold materializeInnerParserExit at hpE
                              try dsimp only at hpE
                              rw [hrunBase] at hpE
                              try dsimp only at hpE
                              rw [hfin] at hpE
                              try dsimp only at hpE
                              cases hpE
                          | ok rootFin =>
                              exfalso
                              obtain ⟨rr, hframes, hpending, hrootT,
                                hrootEq, hmF, hstEq⟩ :=
                                materializeInnerFinishValue_ok_shape hfin
                              have hpE : materializeInnerParserExit env m doc n
                                  outDesc =
                                  .value (some root) m' snk none status reason
                                    offset := hr.symm
                              unfold materializeInnerParserExit at hpE
                              try dsimp only at hpE
                              rw [hrunBase] at hpE
                              try dsimp only at hpE
                              rw [hfin] at hpE
                              try dsimp only at hpE
                              have hrunH : parserRunSourceInv H s0 = .ok t := by
                                simpa only [hEnvOps] using hrun
                              obtain ⟨p, hfp, slot, hrootSlot, hvalOrNull⟩ :=
                                parserRun_fusedModel_agreement (S := S)
                                  (A := A) (E := E) hA hL hU (s0 := s0)
                                  hinv0 hcache0 hsz hpos hbom hutf (.ok t) hrunH
                              have hvalSome :
                                  (ModelFused.fusedParseWith bytes
                                    (ModelFused.docFuel bytes)).value? =
                                    some p.value := by
                                change (ModelFused.fusedParseWith s0.doc
                                  (ModelFused.docFuel s0.doc)).value? =
                                  some p.value
                                rw [hfp]
                                rfl
                              rw [hvalSome] at hpE
                              simp at hpE
          | some v =>
              intro hst
              cases hrun : parserRunSourceInv env.ops s0 with
              | outOfFuel t =>
                  exfalso
                  exact hnotfuel t (by simpa only [hEnvOps] using hrun)
              | error t err =>
                  exfalso
                  have hpE : materializeInnerParserExit env m doc n outDesc =
                      .value (some root) m' snk (some v) status reason offset :=
                    hr.symm
                  have hrunBase : parserRunSourceInv env.ops
                      (materializeInnerBaseState env m doc n) =
                      .error t err := by simpa only [s0] using hrun
                  unfold materializeInnerParserExit at hpE
                  try dsimp only at hpE
                  rw [hrunBase] at hpE
                  try dsimp only at hpE
                  cases err with
                  | pyError => cases hpE
                  | noMemory => cases hpE
                  | badTape => cases hpE
                  | other e => cases hpE
                  | refused =>
                      by_cases hcond : t.sawHigh = true ∨
                          env.policy.isAscii pbytes n = false
                      · rw [if_pos hcond] at hpE
                        cases hv : validUtf8Source env.ops.A env.utf8 pbytes n
                            t.mem with
                        | ok b mU free =>
                            cases b with
                            | true =>
                                rw [hv] at hpE
                                try dsimp only at hpE
                                unfold materializeInnerRefusalMapping at hpE
                                by_cases hd : t.refusal.depth = true
                                · rw [if_pos hd] at hpE
                                  unfold materializeInnerExitDepthRefusal at hpE
                                  try dsimp only at hpE
                                  injection hpE with hroot
                                  cases hroot
                                · rw [if_neg hd] at hpE
                                  unfold materializeInnerExitRefusal at hpE
                                  try dsimp only at hpE
                                  injection hpE with hroot
                                  cases hroot
                            | false =>
                                rw [hv] at hpE
                                try dsimp only at hpE
                                unfold materializeInnerExitBadUtf8 at hpE
                                try dsimp only at hpE
                                injection hpE with hroot
                                cases hroot
                        | noMemory mU =>
                            rw [hv] at hpE; try dsimp only at hpE; cases hpE
                        | overflow mU =>
                            rw [hv] at hpE
                            try dsimp only at hpE
                            unfold materializeInnerOverflowResult at hpE
                            try dsimp only at hpE
                            injection hpE with hroot
                            cases hroot
                      · rw [if_neg hcond] at hpE
                        unfold materializeInnerRefusalMapping at hpE
                        by_cases hd : t.refusal.depth = true
                        · rw [if_pos hd] at hpE
                          unfold materializeInnerExitDepthRefusal at hpE
                          try dsimp only at hpE
                          injection hpE with hroot
                          cases hroot
                        · rw [if_neg hd] at hpE
                          unfold materializeInnerExitRefusal at hpE
                          try dsimp only at hpE
                          injection hpE with hroot
                          cases hroot
              | ok t =>
                  have hrunH : parserRunSourceInv H s0 = .ok t := by
                    simpa only [hEnvOps] using hrun
                  have hrunBase : parserRunSourceInv env.ops
                      (materializeInnerBaseState env m doc n) = .ok t := by
                    simpa only [s0] using hrun
                  have hinvT : ParserInv S t := by
                    have h := hcont.1.inv
                    rw [hrunH] at h
                    simpa only [ScanOutcome.state] using h
                  have htWF : t.mem.WF := hinvT.dom.wf
                  obtain ⟨p, hfp, slot, hrootSlot, hvalOrNull⟩ :=
                    parserRun_fusedModel_agreement (S := S) (A := A) (E := E)
                      hA hL hU (s0 := s0) hinv0 hcache0 hsz hpos hbom hutf (.ok t)
                      hrunH
                  have hvalSome :
                      (ModelFused.fusedParseWith bytes
                        (ModelFused.docFuel bytes)).value? =
                        some p.value := by
                    change (ModelFused.fusedParseWith s0.doc
                      (ModelFused.docFuel s0.doc)).value? =
                      some p.value
                    rw [hfp]
                    rfl
                  cases hfin : materializeInnerFinishValue t.snk t.mem with
                  | mk stF rest =>
                      cases rest with
                      | mk ex mF =>
                          cases ex with
                          | error e =>
                              exfalso
                              have hpE : materializeInnerParserExit env m doc n
                                  outDesc =
                                  .value (some root) m' snk (some v) status
                                    reason offset := hr.symm
                              unfold materializeInnerParserExit at hpE
                              try dsimp only at hpE
                              rw [hrunBase] at hpE
                              try dsimp only at hpE
                              rw [hfin] at hpE
                              try dsimp only at hpE
                              cases hpE
                          | ok rootFin =>
                              obtain ⟨rr, hframes, hpending, hrootT,
                                hrootEq, hmF, hstEq⟩ :=
                                materializeInnerFinishValue_ok_shape hfin
                              have hpE : materializeInnerParserExit env m doc n
                                  outDesc =
                                  .value (some root) m' snk (some v) status
                                    reason offset := hr.symm
                              unfold materializeInnerParserExit at hpE
                              try dsimp only at hpE
                              rw [hrunBase] at hpE
                              try dsimp only at hpE
                              rw [hfin] at hpE
                              try dsimp only at hpE
                              rw [hvalSome] at hpE
                              injection hpE with hroot hm' hsnk hval hstat
                                hreason hoff
                              have hmEq : m' =
                                  (FusedDeinitDenotes mF stF).2 := hm'.symm
                              have hsnkEq : snk = stF := hsnk.symm
                              have hvalEq : v = p.value :=
                                (Option.some.inj hval).symm
                              have hrootRes : root = rr :=
                                Option.some.inj (hroot.symm.trans hrootEq)
                              have hdwf : (FusedDeinitDenotes mF stF).2.WF := by
                                rw [hmF]
                                exact FusedDeinitDenotes_wf htWF
                              have hslotEq : t.snk.base.refs.root = slot :=
                                (ParserRootSlot.root hframes).mp hrootSlot
                              have hslotSome : slot = some rr :=
                                hslotEq.symm.trans hrootT
                              have hvalue : ParserValueDenotes S t.mem t.snk slot
                                  p.value := by
                                cases hvalOrNull with
                                | inl hv => exact hv
                                | inr hp =>
                                    have hnone : slot = none := hp.1
                                    rw [hslotSome] at hnone
                                    cases hnone
                              obtain ⟨l, hfresh, -, -⟩ :=
                                exists_fresh_objId t.snk.base.refs.inv
                              have hmiss : t.snk.base.refs.inv.heap.lookup l =
                                  none :=
                                Heap.lookup_eq_none_of_not_mem_objects hfresh
                              have hlook : ∀ x, x ≠ l →
                                  stF.base.refs.inv.heap.lookup x =
                                    t.snk.base.refs.inv.heap.lookup x := by
                                intro x hx
                                simp only [hstEq]
                              have hpend : stF.base.pending =
                                  t.snk.base.pending := by
                                simp only [hstEq]
                              have hvalPost : ParserValueDenotes S
                                  (FusedDeinitDenotes mF stF).2 stF
                                  (some rr) p.value := by
                                have h := ParserValueDenotes.transport_of_ne
                                  (S := S) (m := t.mem)
                                  (m' := (FusedDeinitDenotes mF stF).2)
                                  (st := t.snk) (st' := stF) (l := l)
                                  hmiss hlook hpend hvalue
                                simpa [hslotSome] using h
                              rw [hmEq, hsnkEq, hvalEq, hrootRes]
                              exact ⟨hdwf, hvalPost⟩

private theorem materializeInnerExactForm_denotes
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : MaterializeInnerResult)
    (hwf : m.WF) (hdoc : ∀ i, i < n → doc.Readable m i)
    (hout : MaterializeInnerOutcomeWritable m outDesc)
    (hdisjoint : outDesc.alloc ≠ doc.prov.id)
    (form : MaterializeInnerExactForm)
    (hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes doc m) n = some form)
    (hr : r = materializeInnerExactFormExit
      (materializeInnerEnvOf S A E
        (sourceFullInvOps S A E hA hL hU) tiny u)
      (materializeInnerWriteOutcome m outDesc 0 0 0) doc n form) :
    materializeInnerExactFormValue?
        (materializeInnerDocumentBytes doc m) n = some form.value ∧
      (∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
         (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
        r = .value (some o) m' snk val status reason offset →
          status = materializeInnerStatusOk ∧
          reason = materializeInnerRejectNone ∧ offset = 0 ∧
          val = some form.value ∧
          (form ≠ .emptyString →
            m' = materializeInnerWriteOutcome m outDesc 0 0 0) ∧
          (∀ id : AllocId, id ≠ o →
            m'.cells id =
              (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
          m'.cells doc.prov.id =
            (materializeInnerWriteOutcome m outDesc 0 0 0).cells
              doc.prov.id ∧
          materializeInnerOutcomeField m' outDesc 0 =
            materializeInnerStatusOk ∧
          materializeInnerOutcomeField m' outDesc 8 =
            materializeInnerRejectNone ∧
          materializeInnerOutcomeField m' outDesc 16 = 0 ∧
          ParserValueDenotes S m' snk (some o) form.value ∧
          MaterializeInnerExactDomCall
            (materializeInnerEnvOf S A E
              (sourceFullInvOps S A E hA hL hU) tiny u)
            form
            (materializeInnerBaseState
              (materializeInnerEnvOf S A E
                (sourceFullInvOps S A E hA hL hU) tiny u)
              (materializeInnerWriteOutcome m outDesc 0 0 0) doc n)
            { (materializeInnerBaseState
                (materializeInnerEnvOf S A E
                  (sourceFullInvOps S A E hA hL hU) tiny u)
                (materializeInnerWriteOutcome m outDesc 0 0 0) doc n)
                with snk := snk, mem := m' }
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds
                (materializeInnerDocumentBytes doc m) n).1 + 1))
            (.ok o)) ∧
      (∀ e : Fail, r = .fail e → e = .pyError) ∧
      (∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
         (v : LeanLLVM.JSON.Value) (status reason offset : Nat),
        r = .value (some o) m' snk (some v) status reason offset →
          status = materializeInnerStatusOk →
          m'.WF ∧ ParserValueDenotes S m' snk (some o) v) := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let pbytes := materializeInnerDocumentBytes doc m
  let m0 := materializeInnerWriteOutcome m outDesc 0 0 0
  let s0 := materializeInnerBaseState env m0 doc n
  let src0 := materializeInnerDocPtrAt doc
    ((materializeInnerTrimBounds pbytes n).1 + 1)
  have hformP : materializeInnerExactForm? pbytes n = some form := by
    change materializeInnerExactForm? (materializeInnerDocumentBytes doc m) n =
      some form
    exact hform
  have hrE : r = materializeInnerExactFormExit env m0 doc n form := by
    change r = materializeInnerExactFormExit
      (materializeInnerEnvOf S A E (sourceFullInvOps S A E hA hL hU) tiny u)
      (materializeInnerWriteOutcome m outDesc 0 0 0) doc n form
    exact hr
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hwf outDesc 0 0 0
  have houtParts := hout
  obtain ⟨houtConst, cOut, hcOut, houtExt⟩ := houtParts
  have hm0ne : m0.cells outDesc.alloc ≠ none := by
    have h := materializeInnerWriteOutcome_cells_ne_none (m := m) outDesc
      (status := 0) (reason := 0) (offset := 0) hcOut
    simpa only [m0] using h
  have hrb := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hcOut
  have hm0f0 : materializeInnerOutcomeField m0 outDesc 0 = 0 := by
    simpa only [m0] using hrb.1
  have hm0f8 : materializeInnerOutcomeField m0 outDesc 8 = 0 := by
    simpa only [m0] using hrb.2.1
  have hm0f16 : materializeInnerOutcomeField m0 outDesc 16 = 0 := by
    simpa only [m0] using hrb.2.2
  have hm0doc : materializeInnerDocumentBytes doc m0 = pbytes := by
    simpa only [m0, pbytes] using
      materializeInnerDocumentBytes_writeOutcome doc m outDesc 0 0 0 hdisjoint
  have hm0docCell : m0.cells doc.prov.id = m.cells doc.prov.id := by
    simpa only [m0] using
      materializeInnerWriteOutcome_cells_other m outDesc 0 0 0
        (id := doc.prov.id) (Ne.symm hdisjoint)
  have hdoc0 : ∀ i, i < n → doc.Readable m0 i := by
    intro i hi
    obtain ⟨c, hc, hg, hb, hin⟩ := hdoc i hi
    exact ⟨c, hm0docCell.symm ▸ hc, hg, hb, hin⟩
  have hsrcEq : materializeInnerDocPtrAt doc
      ((materializeInnerTrimBounds
        (materializeInnerDocumentBytes doc m0) n).1 + 1) = src0 := by
    simp only [src0, hm0doc]
  have hinv0 : ParserInv S s0 := by
    have h := materializeInnerBaseState_parserInv (S := S) (A := A) (E := E)
      H tiny u hInit hm0wf doc n
    simpa only [s0, env] using h
  have hdomSpec := materializeInnerDefaultDomOps_spec (S := S) (A := A)
    (E := E) hA hL hU
  have hDomE : env.dom = materializeInnerDefaultDomOps S E
      (sourceFullInvOps S A E hA hL hU) := rfl
  have hvalForm : materializeInnerExactFormValue? pbytes n = some form.value := by
    simp [materializeInnerExactFormValue?, hformP]
  have hwfS0 : s0.mem.WF := by
    simpa only [s0, materializeInnerBaseState] using hm0wf
  cases form with
  | emptyList =>
      rcases hcall : env.dom.newEmptyList s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E
          (sourceFullInvOps S A E hA hL hU)).newEmptyList s0 =
          (s1, built) := by
        simpa only [hDomE] using hcall
      have hcallRel : NewEmptyListCall E s0 s1 built := by
        have hs := hdomSpec.1 s0 hinv0
        simpa only [hcallD] using hs
      cases built with
      | error e0 =>
          have hcallBase : env.dom.newEmptyList
              (materializeInnerBaseState env m0 doc n) =
              (s1, .error e0) := by
            simpa only [s0] using hcall
          have hrex : r = .fail e0 := by
            simpa only [materializeInnerExactFormExit, hcallBase] using hrE
          obtain ⟨-, -, -, -, -, -, -, -, -, herrFacts⟩ :=
            NewEmptyListCall.inv_and_facts hcallRel hinv0
          refine ⟨?_, ?_, ?_, ?_⟩
          · change materializeInnerExactFormValue?
              (materializeInnerDocumentBytes doc m) n =
              some (MaterializeInnerExactForm.emptyList).value
            exact hvalForm
          · intro o m' snk val status reason offset hres
            exfalso
            have hbad : (.fail e0 : MaterializeInnerResult) =
                .value (some o) m' snk val status reason offset :=
              hrex.symm.trans hres
            cases hbad
          · intro e he
            have hEq : (.fail e0 : MaterializeInnerResult) = .fail e :=
              hrex.symm.trans he
            injection hEq with hEq'
            exact hEq'.symm.trans (herrFacts e0 rfl).1
          · intro o m' snk v status reason offset hres hst
            exfalso
            have hbad : (.fail e0 : MaterializeInnerResult) =
                .value (some o) m' snk (some v) status reason offset :=
              hrex.symm.trans hres
            cases hbad
      | ok o1 =>
          have hcallBase : env.dom.newEmptyList
              (materializeInnerBaseState env m0 doc n) =
              (s1, .ok o1) := by
            simpa only [s0] using hcall
          have hrex : r = .value (some o1) s1.mem s1.snk
              (some (MaterializeInnerExactForm.emptyList).value)
              materializeInnerStatusOk materializeInnerRejectNone 0 := by
            simpa only [materializeInnerExactFormExit, hcallBase] using hrE
          have hframe := hcallRel.1
          have hs1mem : s1.mem = m0 := hframe.mem_eq
          have hs1eq := materializeInnerDomNewCallFrame_state_eq hframe
          obtain ⟨-, -, -, -, -, -, -, -, hokFacts, -⟩ :=
            NewEmptyListCall.inv_and_facts hcallRel hinv0
          obtain ⟨-, -, -, -, -, -, hcellIs, -⟩ := hokFacts o1 rfl
          have hspecRes : ∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
              (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
              r = .value (some o) m' snk val status reason offset →
              status = materializeInnerStatusOk ∧
              reason = materializeInnerRejectNone ∧ offset = 0 ∧
              val = some (MaterializeInnerExactForm.emptyList).value ∧
              (MaterializeInnerExactForm.emptyList ≠ .emptyString →
                m' = materializeInnerWriteOutcome m outDesc 0 0 0) ∧
              (∀ id : AllocId, id ≠ o →
                m'.cells id =
                  (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
              m'.cells doc.prov.id =
                (materializeInnerWriteOutcome m outDesc 0 0 0).cells
                  doc.prov.id ∧
              materializeInnerOutcomeField m' outDesc 0 =
                materializeInnerStatusOk ∧
              materializeInnerOutcomeField m' outDesc 8 =
                materializeInnerRejectNone ∧
              materializeInnerOutcomeField m' outDesc 16 = 0 ∧
              ParserValueDenotes S m' snk (some o)
                (MaterializeInnerExactForm.emptyList).value ∧
              MaterializeInnerExactDomCall env .emptyList s0
                { s0 with snk := snk, mem := m' } src0 (.ok o) := by
            intro o m' snk val status reason offset hres
            have hEq := hrex.symm.trans hres
            obtain ⟨ho, hm', hsnk, hval', hstat, hreas, hoff⟩ :=
              materializeInnerExactFormResult_value_eq hEq
            subst o; subst m'; subst snk; subst val; subst status
            subst reason; subst offset
            have hcallEq := hcall
            have hcallRelEq := hcallRel
            rw [hs1eq] at hcallEq hcallRelEq
            refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro _; exact hs1mem
            · intro id hid; simp only [hs1mem, m0]
            · simp only [hs1mem, m0]
            · rw [hs1mem]; exact hm0f0
            · rw [hs1mem]; exact hm0f8
            · rw [hs1mem]; exact hm0f16
            · exact ParserValueDenotes.array (S := S) (m := s1.mem)
                (st := s1.snk) (o := o1) (ids := []) (vs := []) hcellIs
                ParserValuesDenote.nil
            · change env.dom.newEmptyList s0 =
                  ({ s0 with snk := s1.snk, mem := s1.mem }, .ok o1) ∧
                NewEmptyListCall E s0
                  { s0 with snk := s1.snk, mem := s1.mem } (.ok o1)
              exact ⟨hcallEq, hcallRelEq⟩
          refine ⟨?_, hspecRes, ?_, ?_⟩
          · change materializeInnerExactFormValue?
              (materializeInnerDocumentBytes doc m) n =
              some (MaterializeInnerExactForm.emptyList).value
            exact hvalForm
          · intro e he
            have hbad : (.value (some o1) s1.mem s1.snk
                (some (MaterializeInnerExactForm.emptyList).value)
                materializeInnerStatusOk materializeInnerRejectNone 0 :
                  MaterializeInnerResult) = .fail e := hrex.symm.trans he
            cases hbad
          · intro o m' snk v status reason offset hres hst
            have hs := hspecRes o m' snk (some v) status reason offset hres
            obtain ⟨-, -, -, hvalEq, -, -, -, -, -, -, hpvd, hdomCall⟩ := hs
            have hvEq : v = (MaterializeInnerExactForm.emptyList).value :=
              Option.some.inj hvalEq
            have hwf' : m'.WF :=
              materializeInnerExactFormDomCall_ok_wf hdomCall hwfS0
            exact ⟨hwf', by simpa only [hvEq] using hpvd⟩
  | emptyDict =>
      rcases hcall : env.dom.newEmptyDict s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E
          (sourceFullInvOps S A E hA hL hU)).newEmptyDict s0 =
          (s1, built) := by
        simpa only [hDomE] using hcall
      have hcallRel : NewEmptyDictCall E s0 s1 built := by
        have hs := hdomSpec.2.1 s0 hinv0
        simpa only [hcallD] using hs
      cases built with
      | error e0 =>
          have hcallBase : env.dom.newEmptyDict
              (materializeInnerBaseState env m0 doc n) =
              (s1, .error e0) := by
            simpa only [s0] using hcall
          have hrex : r = .fail e0 := by
            simpa only [materializeInnerExactFormExit, hcallBase] using hrE
          obtain ⟨-, -, -, -, -, -, -, -, -, herrFacts⟩ :=
            NewEmptyDictCall.inv_and_facts hcallRel hinv0
          refine ⟨?_, ?_, ?_, ?_⟩
          · change materializeInnerExactFormValue?
              (materializeInnerDocumentBytes doc m) n =
              some (MaterializeInnerExactForm.emptyDict).value
            exact hvalForm
          · intro o m' snk val status reason offset hres
            exfalso
            have hbad : (.fail e0 : MaterializeInnerResult) =
                .value (some o) m' snk val status reason offset :=
              hrex.symm.trans hres
            cases hbad
          · intro e he
            have hEq : (.fail e0 : MaterializeInnerResult) = .fail e :=
              hrex.symm.trans he
            injection hEq with hEq'
            exact hEq'.symm.trans (herrFacts e0 rfl).1
          · intro o m' snk v status reason offset hres hst
            exfalso
            have hbad : (.fail e0 : MaterializeInnerResult) =
                .value (some o) m' snk (some v) status reason offset :=
              hrex.symm.trans hres
            cases hbad
      | ok o1 =>
          have hcallBase : env.dom.newEmptyDict
              (materializeInnerBaseState env m0 doc n) =
              (s1, .ok o1) := by
            simpa only [s0] using hcall
          have hrex : r = .value (some o1) s1.mem s1.snk
              (some (MaterializeInnerExactForm.emptyDict).value)
              materializeInnerStatusOk materializeInnerRejectNone 0 := by
            simpa only [materializeInnerExactFormExit, hcallBase] using hrE
          have hframe := hcallRel.1
          have hs1mem : s1.mem = m0 := hframe.mem_eq
          have hs1eq := materializeInnerDomNewCallFrame_state_eq hframe
          obtain ⟨-, -, -, -, -, -, -, -, hokFacts, -⟩ :=
            NewEmptyDictCall.inv_and_facts hcallRel hinv0
          obtain ⟨-, -, -, -, -, -, hcellIs, -⟩ := hokFacts o1 rfl
          have hspecRes : ∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
              (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
              r = .value (some o) m' snk val status reason offset →
              status = materializeInnerStatusOk ∧
              reason = materializeInnerRejectNone ∧ offset = 0 ∧
              val = some (MaterializeInnerExactForm.emptyDict).value ∧
              (MaterializeInnerExactForm.emptyDict ≠ .emptyString →
                m' = materializeInnerWriteOutcome m outDesc 0 0 0) ∧
              (∀ id : AllocId, id ≠ o →
                m'.cells id =
                  (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
              m'.cells doc.prov.id =
                (materializeInnerWriteOutcome m outDesc 0 0 0).cells
                  doc.prov.id ∧
              materializeInnerOutcomeField m' outDesc 0 =
                materializeInnerStatusOk ∧
              materializeInnerOutcomeField m' outDesc 8 =
                materializeInnerRejectNone ∧
              materializeInnerOutcomeField m' outDesc 16 = 0 ∧
              ParserValueDenotes S m' snk (some o)
                (MaterializeInnerExactForm.emptyDict).value ∧
              MaterializeInnerExactDomCall env .emptyDict s0
                { s0 with snk := snk, mem := m' } src0 (.ok o) := by
            intro o m' snk val status reason offset hres
            have hEq := hrex.symm.trans hres
            obtain ⟨ho, hm', hsnk, hval', hstat, hreas, hoff⟩ :=
              materializeInnerExactFormResult_value_eq hEq
            subst o; subst m'; subst snk; subst val; subst status
            subst reason; subst offset
            have hcallEq := hcall
            have hcallRelEq := hcallRel
            rw [hs1eq] at hcallEq hcallRelEq
            refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro _; exact hs1mem
            · intro id hid; simp only [hs1mem, m0]
            · simp only [hs1mem, m0]
            · rw [hs1mem]; exact hm0f0
            · rw [hs1mem]; exact hm0f8
            · rw [hs1mem]; exact hm0f16
            · exact ParserValueDenotes.object (S := S) (m := s1.mem)
                (st := s1.snk) (o := o1) (entries := []) (ms := []) hcellIs
                (by simpa [dedupObjectMembers] using
                  (ParserObjectEntriesDenote.nil (S := S) (m := s1.mem)
                    (st := s1.snk)))
            · change env.dom.newEmptyDict s0 =
                  ({ s0 with snk := s1.snk, mem := s1.mem }, .ok o1) ∧
                NewEmptyDictCall E s0
                  { s0 with snk := s1.snk, mem := s1.mem } (.ok o1)
              exact ⟨hcallEq, hcallRelEq⟩
          refine ⟨?_, hspecRes, ?_, ?_⟩
          · change materializeInnerExactFormValue?
              (materializeInnerDocumentBytes doc m) n =
              some (MaterializeInnerExactForm.emptyDict).value
            exact hvalForm
          · intro e he
            have hbad : (.value (some o1) s1.mem s1.snk
                (some (MaterializeInnerExactForm.emptyDict).value)
                materializeInnerStatusOk materializeInnerRejectNone 0 :
                  MaterializeInnerResult) = .fail e := hrex.symm.trans he
            cases hbad
          · intro o m' snk v status reason offset hres hst
            have hs := hspecRes o m' snk (some v) status reason offset hres
            obtain ⟨-, -, -, hvalEq, -, -, -, -, -, -, hpvd, hdomCall⟩ := hs
            have hvEq : v = (MaterializeInnerExactForm.emptyDict).value :=
              Option.some.inj hvalEq
            have hwf' : m'.WF :=
              materializeInnerExactFormDomCall_ok_wf hdomCall hwfS0
            exact ⟨hwf', by simpa only [hvEq] using hpvd⟩
  | trueLit =>
      let stT := (materializeInnerRetainSingleton s0
        (newTrueDenotes S s0.snk.base.refs.inv)).1
      have hcallRed : env.dom.newTrue s0 = (stT, .ok S.true) := by
        rw [hDomE]
        simp [materializeInnerDefaultDomOps, materializeInnerRetainSingleton,
          newTrueDenotes, stT]
      have hcallRedBase : env.dom.newTrue
          (materializeInnerBaseState env m0 doc n) =
          (stT, .ok S.true) := by
        simpa only [s0] using hcallRed
      have hrex : r = .value (some S.true) stT.mem stT.snk
          (some (MaterializeInnerExactForm.trueLit).value)
          materializeInnerStatusOk materializeInnerRejectNone 0 := by
        simpa only [materializeInnerExactFormExit, hcallRedBase,
          newTrueDenotes] using hrE
      have hsTmem : stT.mem = m0 := rfl
      have hsTeq : stT = { s0 with snk := stT.snk, mem := stT.mem } := rfl
      obtain ⟨hcellTrue, -, -⟩ :=
        materializeInnerRetainSingleton_cell (S := S) hinv0.dom.valid.1.1
      have hframeT : MaterializeInnerDomFrame s0 stT :=
        { doc_eq := rfl, n_eq := rfl, i_eq := rfl, mem_eq := rfl,
          sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
          keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
          stack_eq := rfl, cache_eq := rfl }
      have htrueCall : MaterializeInnerNewTrueCall S s0 stT (.ok S.true) :=
        ⟨hframeT, rfl, rfl⟩
      have hspecRes : ∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
          (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
          r = .value (some o) m' snk val status reason offset →
          status = materializeInnerStatusOk ∧
          reason = materializeInnerRejectNone ∧ offset = 0 ∧
          val = some (MaterializeInnerExactForm.trueLit).value ∧
          (MaterializeInnerExactForm.trueLit ≠ .emptyString →
            m' = materializeInnerWriteOutcome m outDesc 0 0 0) ∧
          (∀ id : AllocId, id ≠ o →
            m'.cells id =
              (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
          m'.cells doc.prov.id =
            (materializeInnerWriteOutcome m outDesc 0 0 0).cells
              doc.prov.id ∧
          materializeInnerOutcomeField m' outDesc 0 =
            materializeInnerStatusOk ∧
          materializeInnerOutcomeField m' outDesc 8 =
            materializeInnerRejectNone ∧
          materializeInnerOutcomeField m' outDesc 16 = 0 ∧
          ParserValueDenotes S m' snk (some o)
            (MaterializeInnerExactForm.trueLit).value ∧
          MaterializeInnerExactDomCall env .trueLit s0
            { s0 with snk := snk, mem := m' } src0 (.ok o) := by
        intro o m' snk val status reason offset hres
        have hEq := hrex.symm.trans hres
        obtain ⟨ho, hm', hsnk, hval', hstat, hreas, hoff⟩ :=
          materializeInnerExactFormResult_value_eq hEq
        subst o; subst m'; subst snk; subst val; subst status
        subst reason; subst offset
        have hcallEq := hcallRed
        have hcallRelEq := htrueCall
        rw [hsTeq] at hcallEq hcallRelEq
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact hsTmem
        · intro id hid; simp only [hsTmem, m0]
        · simp only [hsTmem, m0]
        · rw [hsTmem]; exact hm0f0
        · rw [hsTmem]; exact hm0f8
        · rw [hsTmem]; exact hm0f16
        · exact ParserValueDenotes.bool (S := S) (m := stT.mem)
            (st := stT.snk) (o := S.true) (b := true) rfl hcellTrue
        · change env.dom.newTrue s0 =
              ({ s0 with snk := stT.snk, mem := stT.mem }, .ok S.true) ∧
            MaterializeInnerNewTrueCall S s0
              { s0 with snk := stT.snk, mem := stT.mem } (.ok S.true)
          exact ⟨hcallEq, hcallRelEq⟩
      refine ⟨?_, hspecRes, ?_, ?_⟩
      · change materializeInnerExactFormValue?
          (materializeInnerDocumentBytes doc m) n =
          some (MaterializeInnerExactForm.trueLit).value
        exact hvalForm
      · intro e he
        have hbad : (.value (some S.true) stT.mem stT.snk
            (some (MaterializeInnerExactForm.trueLit).value)
            materializeInnerStatusOk materializeInnerRejectNone 0 :
              MaterializeInnerResult) = .fail e := hrex.symm.trans he
        cases hbad
      · intro o m' snk v status reason offset hres hst
        have hs := hspecRes o m' snk (some v) status reason offset hres
        obtain ⟨-, -, -, hvalEq, -, -, -, -, -, -, hpvd, hdomCall⟩ := hs
        have hvEq : v = (MaterializeInnerExactForm.trueLit).value :=
          Option.some.inj hvalEq
        have hwf' : m'.WF :=
          materializeInnerExactFormDomCall_ok_wf hdomCall hwfS0
        exact ⟨hwf', by simpa only [hvEq] using hpvd⟩
  | falseLit =>
      let stF := (materializeInnerRetainSingleton s0
        (newFalseDenotes S s0.snk.base.refs.inv)).1
      have hcallRed : env.dom.newFalse s0 = (stF, .ok S.false) := by
        rw [hDomE]
        simp [materializeInnerDefaultDomOps, materializeInnerRetainSingleton,
          newFalseDenotes, stF]
      have hcallRedBase : env.dom.newFalse
          (materializeInnerBaseState env m0 doc n) =
          (stF, .ok S.false) := by
        simpa only [s0] using hcallRed
      have hrex : r = .value (some S.false) stF.mem stF.snk
          (some (MaterializeInnerExactForm.falseLit).value)
          materializeInnerStatusOk materializeInnerRejectNone 0 := by
        simpa only [materializeInnerExactFormExit, hcallRedBase,
          newFalseDenotes] using hrE
      have hsFmem : stF.mem = m0 := rfl
      have hsFeq : stF = { s0 with snk := stF.snk, mem := stF.mem } := rfl
      obtain ⟨-, hcellFalse, -⟩ :=
        materializeInnerRetainSingleton_cell (S := S) hinv0.dom.valid.1.1
      have hframeF : MaterializeInnerDomFrame s0 stF :=
        { doc_eq := rfl, n_eq := rfl, i_eq := rfl, mem_eq := rfl,
          sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
          keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
          stack_eq := rfl, cache_eq := rfl }
      have hfalseCall : MaterializeInnerNewFalseCall S s0 stF (.ok S.false) :=
        ⟨hframeF, rfl, rfl⟩
      have hspecRes : ∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
          (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
          r = .value (some o) m' snk val status reason offset →
          status = materializeInnerStatusOk ∧
          reason = materializeInnerRejectNone ∧ offset = 0 ∧
          val = some (MaterializeInnerExactForm.falseLit).value ∧
          (MaterializeInnerExactForm.falseLit ≠ .emptyString →
            m' = materializeInnerWriteOutcome m outDesc 0 0 0) ∧
          (∀ id : AllocId, id ≠ o →
            m'.cells id =
              (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
          m'.cells doc.prov.id =
            (materializeInnerWriteOutcome m outDesc 0 0 0).cells
              doc.prov.id ∧
          materializeInnerOutcomeField m' outDesc 0 =
            materializeInnerStatusOk ∧
          materializeInnerOutcomeField m' outDesc 8 =
            materializeInnerRejectNone ∧
          materializeInnerOutcomeField m' outDesc 16 = 0 ∧
          ParserValueDenotes S m' snk (some o)
            (MaterializeInnerExactForm.falseLit).value ∧
          MaterializeInnerExactDomCall env .falseLit s0
            { s0 with snk := snk, mem := m' } src0 (.ok o) := by
        intro o m' snk val status reason offset hres
        have hEq := hrex.symm.trans hres
        obtain ⟨ho, hm', hsnk, hval', hstat, hreas, hoff⟩ :=
          materializeInnerExactFormResult_value_eq hEq
        subst o; subst m'; subst snk; subst val; subst status
        subst reason; subst offset
        have hcallEq := hcallRed
        have hcallRelEq := hfalseCall
        rw [hsFeq] at hcallEq hcallRelEq
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact hsFmem
        · intro id hid; simp only [hsFmem, m0]
        · simp only [hsFmem, m0]
        · rw [hsFmem]; exact hm0f0
        · rw [hsFmem]; exact hm0f8
        · rw [hsFmem]; exact hm0f16
        · exact ParserValueDenotes.bool (S := S) (m := stF.mem)
            (st := stF.snk) (o := S.false) (b := false) rfl hcellFalse
        · change env.dom.newFalse s0 =
              ({ s0 with snk := stF.snk, mem := stF.mem }, .ok S.false) ∧
            MaterializeInnerNewFalseCall S s0
              { s0 with snk := stF.snk, mem := stF.mem } (.ok S.false)
          exact ⟨hcallEq, hcallRelEq⟩
      refine ⟨?_, hspecRes, ?_, ?_⟩
      · change materializeInnerExactFormValue?
          (materializeInnerDocumentBytes doc m) n =
          some (MaterializeInnerExactForm.falseLit).value
        exact hvalForm
      · intro e he
        have hbad : (.value (some S.false) stF.mem stF.snk
            (some (MaterializeInnerExactForm.falseLit).value)
            materializeInnerStatusOk materializeInnerRejectNone 0 :
              MaterializeInnerResult) = .fail e := hrex.symm.trans he
        cases hbad
      · intro o m' snk v status reason offset hres hst
        have hs := hspecRes o m' snk (some v) status reason offset hres
        obtain ⟨-, -, -, hvalEq, -, -, -, -, -, -, hpvd, hdomCall⟩ := hs
        have hvEq : v = (MaterializeInnerExactForm.falseLit).value :=
          Option.some.inj hvalEq
        have hwf' : m'.WF :=
          materializeInnerExactFormDomCall_ok_wf hdomCall hwfS0
        exact ⟨hwf', by simpa only [hvEq] using hpvd⟩
  | nullLit =>
      let stN := (materializeInnerRetainSingleton s0
        (newNoneDenotes S s0.snk.base.refs.inv)).1
      have hcallRed : env.dom.newNone s0 = (stN, .ok S.none) := by
        rw [hDomE]
        simp [materializeInnerDefaultDomOps, materializeInnerRetainSingleton,
          newNoneDenotes, stN]
      have hcallRedBase : env.dom.newNone
          (materializeInnerBaseState env m0 doc n) =
          (stN, .ok S.none) := by
        simpa only [s0] using hcallRed
      have hrex : r = .value (some S.none) stN.mem stN.snk
          (some (MaterializeInnerExactForm.nullLit).value)
          materializeInnerStatusOk materializeInnerRejectNone 0 := by
        simpa only [materializeInnerExactFormExit, hcallRedBase,
          newNoneDenotes] using hrE
      have hsNmem : stN.mem = m0 := rfl
      have hsNeq : stN = { s0 with snk := stN.snk, mem := stN.mem } := rfl
      obtain ⟨-, -, hcellNone⟩ :=
        materializeInnerRetainSingleton_cell (S := S) hinv0.dom.valid.1.1
      have hframeN : MaterializeInnerDomFrame s0 stN :=
        { doc_eq := rfl, n_eq := rfl, i_eq := rfl, mem_eq := rfl,
          sawHigh_eq := rfl, refusal_eq := rfl, cacheOn_eq := rfl,
          keyCache_eq := rfl, frames_eq := rfl, root_eq := rfl,
          stack_eq := rfl, cache_eq := rfl }
      have hnoneCall : MaterializeInnerNewNoneCall S s0 stN (.ok S.none) :=
        ⟨hframeN, rfl, rfl⟩
      have hspecRes : ∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
          (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
          r = .value (some o) m' snk val status reason offset →
          status = materializeInnerStatusOk ∧
          reason = materializeInnerRejectNone ∧ offset = 0 ∧
          val = some (MaterializeInnerExactForm.nullLit).value ∧
          (MaterializeInnerExactForm.nullLit ≠ .emptyString →
            m' = materializeInnerWriteOutcome m outDesc 0 0 0) ∧
          (∀ id : AllocId, id ≠ o →
            m'.cells id =
              (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
          m'.cells doc.prov.id =
            (materializeInnerWriteOutcome m outDesc 0 0 0).cells
              doc.prov.id ∧
          materializeInnerOutcomeField m' outDesc 0 =
            materializeInnerStatusOk ∧
          materializeInnerOutcomeField m' outDesc 8 =
            materializeInnerRejectNone ∧
          materializeInnerOutcomeField m' outDesc 16 = 0 ∧
          ParserValueDenotes S m' snk (some o)
            (MaterializeInnerExactForm.nullLit).value ∧
          MaterializeInnerExactDomCall env .nullLit s0
            { s0 with snk := snk, mem := m' } src0 (.ok o) := by
        intro o m' snk val status reason offset hres
        have hEq := hrex.symm.trans hres
        obtain ⟨ho, hm', hsnk, hval', hstat, hreas, hoff⟩ :=
          materializeInnerExactFormResult_value_eq hEq
        subst o; subst m'; subst snk; subst val; subst status
        subst reason; subst offset
        have hcallEq := hcallRed
        have hcallRelEq := hnoneCall
        rw [hsNeq] at hcallEq hcallRelEq
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact hsNmem
        · intro id hid; simp only [hsNmem, m0]
        · simp only [hsNmem, m0]
        · rw [hsNmem]; exact hm0f0
        · rw [hsNmem]; exact hm0f8
        · rw [hsNmem]; exact hm0f16
        · exact ParserValueDenotes.nullObject (S := S) (m := stN.mem)
            (st := stN.snk) (o := S.none) rfl hcellNone
        · change env.dom.newNone s0 =
              ({ s0 with snk := stN.snk, mem := stN.mem }, .ok S.none) ∧
            MaterializeInnerNewNoneCall S s0
              { s0 with snk := stN.snk, mem := stN.mem } (.ok S.none)
          exact ⟨hcallEq, hcallRelEq⟩
      refine ⟨?_, hspecRes, ?_, ?_⟩
      · change materializeInnerExactFormValue?
          (materializeInnerDocumentBytes doc m) n =
          some (MaterializeInnerExactForm.nullLit).value
        exact hvalForm
      · intro e he
        have hbad : (.value (some S.none) stN.mem stN.snk
            (some (MaterializeInnerExactForm.nullLit).value)
            materializeInnerStatusOk materializeInnerRejectNone 0 :
              MaterializeInnerResult) = .fail e := hrex.symm.trans he
        cases hbad
      · intro o m' snk v status reason offset hres hst
        have hs := hspecRes o m' snk (some v) status reason offset hres
        obtain ⟨-, -, -, hvalEq, -, -, -, -, -, -, hpvd, hdomCall⟩ := hs
        have hvEq : v = (MaterializeInnerExactForm.nullLit).value :=
          Option.some.inj hvalEq
        have hwf' : m'.WF :=
          materializeInnerExactFormDomCall_ok_wf hdomCall hwfS0
        exact ⟨hwf', by simpa only [hvEq] using hpvd⟩
  | emptyString =>
      have hn2 : 2 ≤ n := materializeInnerExactForm?_some_ge_two pbytes hformP
      have hnpos : 0 < n := by omega
      have hdocCellNe : m0.cells doc.prov.id ≠ none := by
        obtain ⟨c, hc, -⟩ := hdoc0 0 hnpos
        rw [hc]
        exact Option.some_ne_none c
      rcases hcall : env.dom.newAsciiString s0 src0 0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E
          (sourceFullInvOps S A E hA hL hU)).newAsciiString s0 src0 0 =
          (s1, built) := by
        simpa only [hDomE] using hcall
      have hchooseEq : materializeInnerChooseNewAscii S E s0 src0 0 =
          (s1, built) := by
        simp only [materializeInnerDefaultDomOps] at hcallD
        exact hcallD
      cases built with
      | error e0 =>
          have hcallBase : env.dom.newAsciiString
              (materializeInnerBaseState env m0 doc n) src0 0 =
              (s1, .error e0) := by
            simpa only [s0] using hcall
          have hrex : r = .fail e0 := by
            simpa only [materializeInnerExactFormExit, hsrcEq, hcallBase] using hrE
          have he0 : e0 = .pyError := by
            unfold materializeInnerChooseNewAscii at hchooseEq
            by_cases hok : ∃ p : ParserState × ObjId,
                MaterializeInnerNewAsciiCall S E s0 p.1 src0 0 (.ok p.2)
            · rw [dif_pos hok] at hchooseEq
              have hp := congrArg Prod.snd hchooseEq
              cases hp
            · rw [dif_neg hok] at hchooseEq
              have hp := congrArg Prod.snd hchooseEq
              injection hp with heq
              exact heq.symm
          refine ⟨?_, ?_, ?_, ?_⟩
          · change materializeInnerExactFormValue?
              (materializeInnerDocumentBytes doc m) n =
              some (MaterializeInnerExactForm.emptyString).value
            exact hvalForm
          · intro o m' snk val status reason offset hres
            exfalso
            have hbad : (.fail e0 : MaterializeInnerResult) =
                .value (some o) m' snk val status reason offset :=
              hrex.symm.trans hres
            cases hbad
          · intro e he
            have hEq : (.fail e0 : MaterializeInnerResult) = .fail e :=
              hrex.symm.trans he
            injection hEq with hEq'
            exact hEq'.symm.trans he0
          · intro o m' snk v status reason offset hres hst
            exfalso
            have hbad : (.fail e0 : MaterializeInnerResult) =
                .value (some o) m' snk (some v) status reason offset :=
              hrex.symm.trans hres
            cases hbad
      | ok o1 =>
          have hokExists : ∃ p : ParserState × ObjId,
              MaterializeInnerNewAsciiCall S E s0 p.1 src0 0 (.ok p.2) := by
            by_cases h : ∃ p : ParserState × ObjId,
                MaterializeInnerNewAsciiCall S E s0 p.1 src0 0 (.ok p.2)
            · exact h
            · exfalso
              unfold materializeInnerChooseNewAscii at hchooseEq
              rw [dif_neg h] at hchooseEq
              have hp := congrArg Prod.snd hchooseEq
              cases hp
          let p := Classical.choose hokExists
          have hpSpec : MaterializeInnerNewAsciiCall S E s0 p.1 src0 0
              (.ok p.2) := Classical.choose_spec hokExists
          have hpairEq :
              (p.1, (Except.ok p.2 : Except Fail ObjId)) =
                (s1, (Except.ok o1 : Except Fail ObjId)) := by
            unfold materializeInnerChooseNewAscii at hchooseEq
            rw [dif_pos hokExists] at hchooseEq
            exact hchooseEq
          injection hpairEq with hps hpo
          injection hpo with hpo'
          have hcallRel : MaterializeInnerNewAsciiCall S E s0 s1 src0 0
              (.ok o1) := by
            have hpSpec' := hpSpec
            rw [hps, hpo'] at hpSpec'
            exact hpSpec'
          have hcallBase : env.dom.newAsciiString
              (materializeInnerBaseState env m0 doc n) src0 0 =
              (s1, .ok o1) := by
            simpa only [s0] using hcall
          have hrex : r = .value (some o1) s1.mem s1.snk
              (some (MaterializeInnerExactForm.emptyString).value)
              materializeInnerStatusOk materializeInnerRejectNone 0 := by
            simpa only [materializeInnerExactFormExit, hsrcEq, hcallBase] using hrE
          have hcallRelParts := hcallRel
          rcases hcallRelParts with ⟨hframeAscii, hliftOrFail⟩
          have hnew : ParserNewAsciiStringOk S E s0 s1
              (materializeInnerSourceSpanBytes s0.mem src0 0) o1 := by
            cases hliftOrFail with
            | inl hlift =>
                rcases hlift with ⟨o', hbuilt, hok⟩
                injection hbuilt with ho
                subst o'
                exact hok
            | inr hfail =>
                obtain ⟨hbuilt, -⟩ := hfail
                cases hbuilt
          have hspan : materializeInnerSourceSpanBytes s0.mem src0 0 = [] := by
            simp [materializeInnerSourceSpanBytes]
          have hnewOk : ParserNewAsciiStringOk S E s0 s1 [] o1 := by
            simpa only [hspan] using hnew
          obtain ⟨rArg, outArg, st, hsucc, hrarg, hkind, hlen, hcps, hbound,
            hcellStr, hms, hwriteImg, hinvS1, hi1, href1, hsaw1, hkey1,
            hco1, hframes1, hrecv⟩ := hnewOk
          rcases hwriteImg with ⟨cellW, hfreshCell, hmemEq, hmemWF,
            hotherMem, hdocW, hnW, hstorageW, hcontentW⟩
          have ho1_ne_out : o1 ≠ outDesc.alloc := by
            intro heq
            have hnone : m0.cells outDesc.alloc = none := by
              rw [← heq]
              exact hfreshCell
            exact hm0ne hnone
          have ho1_ne_doc : o1 ≠ doc.prov.id := by
            intro heq
            have hnone : m0.cells doc.prov.id = none := by
              rw [← heq]
              exact hfreshCell
            exact hdocCellNe hnone
          have hspecRes : ∀ (o : ObjId) (m' : Mem) (snk : FusedDomState)
              (val : Option LeanLLVM.JSON.Value) (status reason offset : Nat),
              r = .value (some o) m' snk val status reason offset →
              status = materializeInnerStatusOk ∧
              reason = materializeInnerRejectNone ∧ offset = 0 ∧
              val = some (MaterializeInnerExactForm.emptyString).value ∧
              (MaterializeInnerExactForm.emptyString ≠ .emptyString →
                m' =
                  materializeInnerWriteOutcome m outDesc 0 0 0) ∧
              (∀ id : AllocId, id ≠ o →
                m'.cells id =
                  (materializeInnerWriteOutcome m outDesc 0 0 0).cells id) ∧
              m'.cells doc.prov.id =
                (materializeInnerWriteOutcome m outDesc 0 0 0).cells
                  doc.prov.id ∧
              materializeInnerOutcomeField m' outDesc 0 =
                materializeInnerStatusOk ∧
              materializeInnerOutcomeField m' outDesc 8 =
                materializeInnerRejectNone ∧
              materializeInnerOutcomeField m' outDesc 16 = 0 ∧
              ParserValueDenotes S m' snk (some o)
                (MaterializeInnerExactForm.emptyString).value ∧
              MaterializeInnerExactDomCall env .emptyString s0
                { s0 with snk := snk, mem := m' } src0 (.ok o) := by
            intro o m' snk val status reason offset hres
            have hEq := hrex.symm.trans hres
            obtain ⟨ho, hm', hsnk, hval', hstat, hreas, hoff⟩ :=
              materializeInnerExactFormResult_value_eq hEq
            subst o; subst m'; subst snk; subst val; subst status
            subst reason; subst offset
            have hs1eq : s1 = { s0 with snk := s1.snk, mem := s1.mem } :=
              materializeInnerParserState_eq_of_fields
                (s := { s0 with snk := s1.snk, mem := s1.mem }) (s' := s1)
                hframeAscii.doc_eq hframeAscii.n_eq hframeAscii.i_eq
                rfl rfl hframeAscii.sawHigh_eq hframeAscii.refusal_eq
                hframeAscii.cacheOn_eq hframeAscii.keyCache_eq
            have hcallEq := hcall
            have hcallRelEq := hcallRel
            rw [hs1eq] at hcallEq hcallRelEq
            have hs1doc : s1.mem.cells doc.prov.id =
                m0.cells doc.prov.id := by
              rw [hotherMem doc.prov.id (Ne.symm ho1_ne_doc)]
              rfl
            have hs1out : s1.mem.cells outDesc.alloc =
                m0.cells outDesc.alloc := by
              rw [hotherMem outDesc.alloc (Ne.symm ho1_ne_out)]
              rfl
            have hzero0s : materializeInnerOutcomeField s1.mem outDesc 0 =
                materializeInnerStatusOk := by
              rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
                (m' := s1.mem) outDesc 0 hs1out]
              exact hm0f0
            have hzero8s : materializeInnerOutcomeField s1.mem outDesc 8 =
                materializeInnerRejectNone := by
              rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
                (m' := s1.mem) outDesc 8 hs1out]
              exact hm0f8
            have hzero16s : materializeInnerOutcomeField s1.mem outDesc 16 =
                0 := by
              rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
                (m' := s1.mem) outDesc 16 hs1out]
              exact hm0f16
            have hcp : st.codePoints = [] := by simpa using hcps
            refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro hne; exact absurd rfl hne
            · intro id hid
              rw [hotherMem id hid]
              rfl
            · exact hs1doc
            · exact hzero0s
            · exact hzero8s
            · exact hzero16s
            · exact ParserValueDenotes.string (S := S) (m := s1.mem)
                (st := s1.snk) (o := o1) (ps := st) (cs := [])
                hcellStr hcp
            · change env.dom.newAsciiString s0 src0 0 =
                  ({ s0 with snk := s1.snk, mem := s1.mem }, .ok o1) ∧
                MaterializeInnerNewAsciiCall S E s0
                  { s0 with snk := s1.snk, mem := s1.mem } src0 0 (.ok o1)
              exact ⟨hcallEq, hcallRelEq⟩
          refine ⟨?_, hspecRes, ?_, ?_⟩
          · change materializeInnerExactFormValue?
              (materializeInnerDocumentBytes doc m) n =
              some (MaterializeInnerExactForm.emptyString).value
            exact hvalForm
          · intro e he
            have hbad : (.value (some o1) s1.mem s1.snk
                (some (MaterializeInnerExactForm.emptyString).value)
                materializeInnerStatusOk materializeInnerRejectNone 0 :
                  MaterializeInnerResult) = .fail e := hrex.symm.trans he
            cases hbad
          · intro o m' snk v status reason offset hres hst
            have hs := hspecRes o m' snk (some v) status reason offset hres
            obtain ⟨-, -, -, hvalEq, -, -, -, -, -, -, hpvd, hdomCall⟩ := hs
            have hvEq : v = (MaterializeInnerExactForm.emptyString).value :=
              Option.some.inj hvalEq
            have hwf' : m'.WF :=
              materializeInnerExactFormDomCall_ok_wf hdomCall hwfS0
            exact ⟨hwf', by simpa only [hvEq] using hpvd⟩

/-! ## C19: source denotation and ownership/lifetime -/

/-- C19: under allocator admissibility, sequence-layout assumptions, tiny
admissibility, UTF-8 oracle read-boundedness, a well-formed memory, a readable
document of length `n` and a writable 24-byte `Outcome` cell, the complete
`materializeInner` source model satisfies `MaterializeInnerDenotes`, the
accepted-path `ParserValueDenotes` denotation and the deferred-deinit
`Fused_deinit_contract` ownership facts. -/
theorem materializeInner_source_denotation {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (htiny : tiny.Admissible)
    (u : Utf8CheckOp)
    (hu : ∀ (f g : Int → UInt8) (n : Nat),
      (∀ k : Int, -3 ≤ k ∧ k < ((n + 64 : Nat) : Int) → f k = g k) →
        u.check f n = u.check g n)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (htinyNoneFrame : ∀ (m : Mem) (doc : Ptr) (n : Nat), m.WF →
      (∀ i, i < n → doc.Readable m i) → n ≤ 64 →
      (tiny.call m doc n).1 = none →
      (tiny.call m doc n).2.cells outDesc.alloc = m.cells outDesc.alloc)
    (hn : n < 2 ^ 64)
    (hwf : m.WF) (hdoc : ∀ i, i < n → doc.Readable m i)
    (hout : MaterializeInnerOutcomeWritable m outDesc)
    (hdisjoint : outDesc.alloc ≠ doc.prov.id)
    (hutf : ModelFused.strictUtf8 (materializeInnerDocBytes doc m n) = true)
    {r : MaterializeInnerResult}
    (h : materializeInnerSource S A E (sourceFullInvOps S A E hA hL hU)
      tiny u m doc n outDesc = r) :
    MaterializeInnerDenotes S A E (sourceFullInvOps S A E hA hL hU)
        tiny u m doc n outDesc r ∧
      MaterializeInnerAcceptedDenotes S A E
        (sourceFullInvOps S A E hA hL hU) tiny u m doc n outDesc r ∧
      MaterializeInnerDeinitOwnership S := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let pbytes := materializeInnerDocumentBytes doc m
  let m0 := materializeInnerWriteOutcome m outDesc 0 0 0
  let s0 := materializeInnerBaseState env m0 doc n
  let tinyRes := MaterializeInnerTinyCall tiny m0 doc n
  have hOutW : (materializeInnerEnvOf S A E H tiny u).outcome.writeOutcome =
      materializeInnerWriteOutcome := rfl
  have hOutF : (materializeInnerEnvOf S A E H tiny u).outcome.writeField =
      materializeInnerOutcomeFieldWrite := rfl
  have hS : materializeInnerSource S A E H tiny u m doc n outDesc = r := by
    change materializeInnerSource S A E
      (sourceFullInvOps S A E hA hL hU) tiny u m doc n outDesc = r
    exact h
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hwf outDesc 0 0 0
  have houtParts := hout
  obtain ⟨houtConst, cOut, hcOut, houtExt⟩ := houtParts
  have hm0ne : m0.cells outDesc.alloc ≠ none := by
    have h := materializeInnerWriteOutcome_cells_ne_none (m := m) outDesc
      (status := 0) (reason := 0) (offset := 0) hcOut
    simpa only [m0] using h
  have hm0docCell : m0.cells doc.prov.id = m.cells doc.prov.id := by
    simpa only [m0] using
      materializeInnerWriteOutcome_cells_other m outDesc 0 0 0
        (id := doc.prov.id) (Ne.symm hdisjoint)
  have hm0docBytes : materializeInnerDocumentBytes doc m0 = pbytes := by
    simpa only [m0, pbytes] using
      materializeInnerDocumentBytes_writeOutcome doc m outDesc 0 0 0 hdisjoint
  have hm0f0 : materializeInnerOutcomeField m0 outDesc 0 = 0 := by
    have h := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hcOut
    simpa only [m0] using h.1
  have hm0f8 : materializeInnerOutcomeField m0 outDesc 8 = 0 := by
    have h := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hcOut
    simpa only [m0] using h.2.1
  have hm0f16 : materializeInnerOutcomeField m0 outDesc 16 = 0 := by
    have h := materializeInnerWriteOutcome_readbacks m outDesc 0 0 0 hcOut
    simpa only [m0] using h.2.2
  have hdoc0 : ∀ i, i < n → doc.Readable m0 i := by
    intro i hi
    obtain ⟨c, hc, hg, hb, hin⟩ := hdoc i hi
    exact ⟨c, hm0docCell.symm ▸ hc, hg, hb, hin⟩
  have hinv0 : ParserInv S s0 := by
    have h := materializeInnerBaseState_parserInv (S := S) (A := A) (E := E)
      H tiny u hInit hm0wf doc n
    simpa only [s0, env] using h
  have hprot0 : M1ProtectedCell outDesc.alloc m0
      (materializeInnerSnkStart (materializeInnerInitialInvocation S) n) := by
    refine ⟨hm0ne, ?_, ?_, ?_⟩
    · intro p hp
      rw [show (materializeInnerSnkStart
        (materializeInnerInitialInvocation S) n).stackPtr = none from rfl] at hp
      cases hp
    · intro p hp
      rw [show (materializeInnerSnkStart
        (materializeInnerInitialInvocation S) n).cachePtr = none from rfl] at hp
      cases hp
    · intro p hp
      change ScratchState.empty.ptr = some p at hp
      cases hp
  have hvalidInit : FusedBuilderValid S Mem.empty
      (FusedInitDenotes (materializeInnerInitialInvocation S) n) := by
    rcases Fused_init_contract (S := S)
      (s := materializeInnerInitialInvocation S) (doc_len := n) hInit with
      ⟨-, -, -, -, -, -, -, -, -, -, -, hvalid⟩
    exact hvalid
  have hBomGuardFrom : (n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧
      pbytes 2 = 0xBF) ↔
      (n ≥ 3 ∧ materializeInnerDocumentBytes doc m 0 = 0xEF ∧
        materializeInnerDocumentBytes doc m 1 = 0xBB ∧
        materializeInnerDocumentBytes doc m 2 = 0xBF) := Iff.rfl
  have hdocBytesM0 : materializeInnerDocBytes doc m0 n =
      materializeInnerDocBytes doc m n := by
    simp only [materializeInnerDocBytes, hm0docBytes, pbytes]
  have htiniNoneFrameM0 := htinyNoneFrame
  have hden : MaterializeInnerDenotes S A E H tiny u m doc n outDesc r := by
    unfold MaterializeInnerDenotes
    dsimp only
    refine ⟨hS.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact materializeInnerWriteOutcome_spec_zero hwf hout
    · intro hbom
      have hbomFull : n ≥ 3 ∧
          materializeInnerDocumentBytes doc m 0 = 0xEF ∧
          materializeInnerDocumentBytes doc m 1 = 0xBB ∧
          materializeInnerDocumentBytes doc m 2 = 0xBF := hbom
      have hbomRead := materializeInnerBOM_readbacks (m := m)
        (outDesc := outDesc) hwf hout
      dsimp only at hbomRead
      have hrexBom : r = .value none
          (materializeInnerOutcomeFieldWrite
            (materializeInnerOutcomeFieldWrite m0 outDesc 0
              materializeInnerStatusInvalid)
            outDesc 8 materializeInnerRejectByteOrderMark)
          (materializeInnerSnkStart env.inv0 n) none
          materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0 := by
        rw [← hS]
        unfold materializeInnerSource materializeInnerSourceEnv
        dsimp only
        rw [if_pos hbomFull]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hOutF, hOutW, materializeInnerStatusOk,
          materializeInnerRejectNone, m0] using hrexBom
      · simpa only [hOutF, hOutW, materializeInnerStatusOk,
          materializeInnerRejectNone, m0] using hbomRead.1
      · simpa only [hOutF, hOutW, materializeInnerStatusOk,
          materializeInnerRejectNone, m0] using hbomRead.2.1
      · simpa only [hOutF, hOutW, materializeInnerStatusOk,
          materializeInnerRejectNone, m0] using hbomRead.2.2.1
      · simpa only [hOutF, hOutW, materializeInnerStatusOk,
          materializeInnerRejectNone, m0] using hbomRead.2.2.2
    · intro form hform
      have hformFull : materializeInnerExactForm?
          (materializeInnerDocumentBytes doc m) n = some form := hform
      have hnotbom : ¬ (n ≥ 3 ∧
          materializeInnerDocumentBytes doc m 0 = 0xEF ∧
          materializeInnerDocumentBytes doc m 1 = 0xBB ∧
          materializeInnerDocumentBytes doc m 2 = 0xBF) := by
        intro hb
        have hn := materializeInnerExactForm?_none_of_bom
          (materializeInnerDocumentBytes doc m) n hb
        rw [hformFull] at hn
        cases hn
      have hrexF : r = materializeInnerExactFormExit env m0 doc n form := by
        rw [← hS]
        unfold materializeInnerSource materializeInnerSourceEnv
        dsimp only
        rw [if_neg hnotbom]
        try dsimp only
        rw [show materializeInnerExactForm?
          (materializeInnerDocumentBytes doc m) n = some form from hformFull]
        rfl
      obtain ⟨hvalF, hspecF, hfailF, _⟩ :=
        materializeInnerExactForm_denotes (S := S) (A := A) (E := E)
          hA hL hU hInit tiny u m doc n outDesc r hwf hdoc hout
          hdisjoint form hformFull hrexF
      refine ⟨hvalF, hrexF, ?_, hfailF⟩
      intro o m' snk val status reason offset hres
      obtain ⟨hstat, hreas, hoff, hval', hneForm, hcells, hdocCell, hf0,
        hf8, hf16, hpvd, hdomCall⟩ :=
        hspecF o m' snk val status reason offset hres
      exact ⟨hstat, hreas, hoff, hval', hneForm, hcells, hdocCell, hf0,
        hf8, hf16, hpvd, hdomCall⟩
    · intro bytes hbytes
      have ha := materializeInnerExactFormValue?_agreement pbytes n
      have hEqBytes : ByteString.literal ((List.range n).map pbytes) =
          materializeInnerDocBytes doc m n := by
        simp only [pbytes, materializeInnerDocBytes]
      have hEqA := congrArg ModelFused.exactForm
        (show materializeInnerDocBytes doc m n =
          ByteString.literal ((List.range n).map pbytes) from hEqBytes.symm)
      rw [hbytes]
      exact ha.trans hEqA
    · -- tiny clause
      intro hformNone hbomFalse
      have hBomGuard : ¬ (n ≥ 3 ∧
          materializeInnerDocumentBytes doc m 0 = 0xEF ∧
          materializeInnerDocumentBytes doc m 1 = 0xBB ∧
          materializeInnerDocumentBytes doc m 2 = 0xBF) := hbomFalse
      have hFormNone : materializeInnerExactForm?
          (materializeInnerDocumentBytes doc m) n = none := hformNone
      have hbomM : ¬ HasBOMB (materializeInnerDocBytes doc m n) :=
        materializeInnerHasBOMB_false_of_guard doc m n hBomGuard
      have hTinyCallEq : MaterializeInnerTinyCall tiny m0 doc n = tinyRes := rfl
      refine ⟨hTinyCallEq, ?_, ?_, ?_⟩
      · intro v mT hsome
        have hguard : n > 0 ∧ n ≤ materializeInnerTinyBound := by
          by_cases hg : n > 0 ∧ n ≤ materializeInnerTinyBound
          · exact hg
          · exfalso
            have hgDoc : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes) := by
              intro hc
              exact hg (by
                simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                  using hc)
            have hres : tinyRes = (none, m0) := by
              unfold tinyRes MaterializeInnerTinyCall materializeInnerTinyCall
              simp [hgDoc]
            have hp : (none, m0) = (some v, mT) := by
              rw [← hres]
              exact hsome
            cases hp
        have hgDoc : n > 0 ∧ n ≤ tinyDocumentBytes := by
          simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
            using hguard
        have hcall : tiny.call m0 doc n = (some v, mT) := by
          have hs := hsome
          unfold tinyRes MaterializeInnerTinyCall materializeInnerTinyCall at hs
          rw [if_pos hgDoc] at hs
          exact hs
        have hadm := htiny.2 m0 doc n hm0wf hdoc0
          (by simpa only [tinyDocumentBytes] using hgDoc.2)
        obtain ⟨hmTwf, hdocPres, hvFresh⟩ := hadm
        have hmTwf' : mT.WF := by simpa only [hcall] using hmTwf
        have hdocPres' : ∀ c : Cell, m.cells doc.prov.id = some c →
            mT.cells doc.prov.id = some c := by
          intro c hc
          have hm0c : m0.cells doc.prov.id = some c := by
            rw [hm0docCell]; exact hc
          have h := hdocPres c hm0c
          simpa only [hcall] using h
        obtain ⟨hvne, c, hcell, hgen⟩ : v.prov.id ≠ doc.prov.id ∧
            ∃ c : Cell, mT.cells v.prov.id = some c ∧ c.gen = v.prov.gen := by
          have h := hvFresh v (by rw [hcall])
          simpa only [hcall] using h
        have hsomeW : MaterializeInnerTinyCall tiny
            (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
            doc n = (some v, mT) := by
          simpa only [env, materializeInnerEnvOf,
            materializeInnerStatusOk, materializeInnerRejectNone] using hsome
        have hreq : r = .value (some v.prov.id) mT
            (materializeInnerSnkStart env.inv0 n) none
            materializeInnerStatusOk materializeInnerRejectNone 0 := by
          rw [← hS]
          unfold materializeInnerSource materializeInnerSourceEnv
          dsimp only
          rw [if_neg hBomGuard]
          try dsimp only
          rw [hFormNone]
          try dsimp only
          simp only [env, materializeInnerEnvOf, hOutW,
            materializeInnerStatusOk, materializeInnerRejectNone]
          rw [hsomeW]
        exact ⟨hreq, hmTwf', hdocPres', hvne, ⟨c, hcell, hgen⟩⟩
      · intro mT hnoneT
        have hcallNoneEq : MaterializeInnerTinyCall tiny m0 doc n =
            (none, mT) := hnoneT
        have hcallNoneW : MaterializeInnerTinyCall tiny
            (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
            doc n = (none, mT) := by
          simpa only [m0, materializeInnerDefaultOutcomeOps] using hcallNoneEq
        have hrexT : r = materializeInnerParserExit env mT doc n outDesc := by
          rw [← hS]
          unfold materializeInnerSource materializeInnerSourceEnv
          dsimp only
          rw [if_neg hBomGuard]
          try dsimp only
          rw [hFormNone]
          try dsimp only
          simp only [env, materializeInnerEnvOf, hOutW,
            materializeInnerStatusOk, materializeInnerRejectNone]
          rw [hcallNoneW]
        refine ⟨hrexT, ?_, ?_⟩
        · intro hg
          have hgDoc : n > 0 ∧ n ≤ tinyDocumentBytes := by
            simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
              using hg
          have hcallNone : tiny.call m0 doc n = (none, mT) := by
            have hs := hcallNoneEq
            unfold MaterializeInnerTinyCall materializeInnerTinyCall at hs
            rw [if_pos hgDoc] at hs
            exact hs
          have hadm := htiny.2 m0 doc n hm0wf hdoc0
            (by simpa only [tinyDocumentBytes] using hgDoc.2)
          obtain ⟨hmTwf, hdocPres, -⟩ := hadm
          have hmTwf' : mT.WF := by simpa only [hcallNone] using hmTwf
          have hdocCellEqT : mT.cells doc.prov.id =
              m.cells doc.prov.id := by
            obtain ⟨c, hc, -⟩ := hdoc 0 hgDoc.1
            have hm0c : m0.cells doc.prov.id = some c := by
              rw [hm0docCell]; exact hc
            have hTc : mT.cells doc.prov.id = some c := by
              have h := hdocPres c hm0c
              simpa only [hcallNone] using h
            rw [hTc, hc]
          have hdocFnT : materializeInnerDocumentBytes doc mT =
              materializeInnerDocumentBytes doc m := by
            funext i
            unfold materializeInnerDocumentBytes
            rw [hdocCellEqT]
          have hdocBytesT : materializeInnerDocBytes doc mT n =
              materializeInnerDocBytes doc m n := by
            simp only [materializeInnerDocBytes, hdocFnT]
          have hbomT : ¬ HasBOMB (materializeInnerDocBytes doc mT n) := by
            simpa only [hdocBytesT] using hbomM
          have hutfT : ModelFused.strictUtf8
              (materializeInnerDocBytes doc mT n) = true := by
            simpa only [hdocBytesT] using hutf
          have hcellOutT : mT.cells outDesc.alloc =
              m0.cells outDesc.alloc := by
            have h := htiniNoneFrameM0 m0 doc n hm0wf hdoc0
              (by simpa only [tinyDocumentBytes] using hgDoc.2)
              (by rw [hcallNone])
            simpa only [hcallNone] using h
          have hzeroT0 : materializeInnerOutcomeField mT outDesc 0 = 0 := by
            rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
              (m' := mT) outDesc 0 hcellOutT]
            exact hm0f0
          have hzeroT8 : materializeInnerOutcomeField mT outDesc 8 = 0 := by
            rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
              (m' := mT) outDesc 8 hcellOutT]
            exact hm0f8
          have hzeroT16 : materializeInnerOutcomeField mT outDesc 16 = 0 := by
            rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
              (m' := mT) outDesc 16 hcellOutT]
            exact hm0f16
          have hprotT : M1ProtectedCell outDesc.alloc mT
              (materializeInnerSnkStart
                (materializeInnerInitialInvocation S) n) := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · have hne : mT.cells outDesc.alloc ≠ none := by
                rw [hcellOutT]; exact hm0ne
              exact hne
            · intro p hp
              rw [show (materializeInnerSnkStart
                (materializeInnerInitialInvocation S) n).stackPtr =
                  none from rfl] at hp
              cases hp
            · intro p hp
              rw [show (materializeInnerSnkStart
                (materializeInnerInitialInvocation S) n).cachePtr =
                  none from rfl] at hp
              cases hp
            · intro p hp
              change ScratchState.empty.ptr = some p at hp
              cases hp
          have hinvT : ParserInv S (materializeInnerBaseState env mT doc n) :=
            materializeInnerBaseState_parserInv (S := S) (A := A) (E := E)
              H tiny u hInit hmTwf' doc n
          exact materializeInnerParserExit_denotes (S := S) (A := A) (E := E)
            hA hL hU tiny u mT doc n outDesc r hmTwf' hn hvalidInit
            hinvT hprotT hzeroT0 hzeroT8 hzeroT16 hbomT hutfT hrexT
        · intro hng
          have hres0 : tinyRes = (none, m0) := by
            have hgDoc : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes) := by
              intro hc
              exact hng (by
                simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                  using hc)
            unfold tinyRes MaterializeInnerTinyCall materializeInnerTinyCall
            simp [hgDoc]
          have hmT0 : mT = m0 := by
            have hp : (none, m0) = (none, mT) :=
              hres0.symm.trans hnoneT
            injection hp with _ hmEq
            exact hmEq.symm
          have hrex0 : r = materializeInnerParserExit env m0 doc n outDesc := by
            simpa only [hmT0] using hrexT
          have hbomM0 : ¬ HasBOMB (materializeInnerDocBytes doc m0 n) := by
            simpa only [hdocBytesM0] using hbomM
          have hutfM0 : ModelFused.strictUtf8
              (materializeInnerDocBytes doc m0 n) = true := by
            simpa only [hdocBytesM0] using hutf
          have hpd0 : MaterializeInnerParserDenotes env m0 doc n outDesc r :=
            materializeInnerParserExit_denotes (S := S) (A := A) (E := E)
              hA hL hU tiny u m0 doc n outDesc r hm0wf hn hvalidInit
              hinv0 hprot0 hm0f0 hm0f8 hm0f16 hbomM0 hutfM0 hrex0
          exact ⟨hres0, hpd0⟩
      · intro v hv
        by_cases hg : n > 0 ∧ n ≤ materializeInnerTinyBound
        · exact hg
        · exfalso
          have hgDoc : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes) := by
            intro hc
            exact hg (by
              simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                using hc)
          have hres0 : tinyRes = (none, m0) := by
            unfold tinyRes MaterializeInnerTinyCall materializeInnerTinyCall
            simp [hgDoc]
          have hvNorm : (MaterializeInnerTinyCall tiny
              (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
              doc n).fst = some v := by
            simpa only [env, materializeInnerEnvOf,
              materializeInnerStatusOk, materializeInnerRejectNone] using hv
          have hres0W : MaterializeInnerTinyCall tiny
              (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
              doc n = (none, m0) := by
            simpa only [tinyRes, m0, materializeInnerDefaultOutcomeOps] using hres0
          have hvBad : (none : Option Ptr) = some v := by
            simpa only [hres0W] using hvNorm
          cases hvBad
    · -- parser branch
      intro hformNone hbomFalse
      have hBomGuard : ¬ (n ≥ 3 ∧
          materializeInnerDocumentBytes doc m 0 = 0xEF ∧
          materializeInnerDocumentBytes doc m 1 = 0xBB ∧
          materializeInnerDocumentBytes doc m 2 = 0xBF) := hbomFalse
      have hFormNone : materializeInnerExactForm?
          (materializeInnerDocumentBytes doc m) n = none := hformNone
      have hbomM : ¬ HasBOMB (materializeInnerDocBytes doc m n) :=
        materializeInnerHasBOMB_false_of_guard doc m n hBomGuard
      cases htinyResEq : tinyRes with
      | mk opt mT =>
        have htinyResEqW : MaterializeInnerTinyCall tiny
            (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
            doc n = (opt, mT) := by
          simpa only [tinyRes, m0, materializeInnerDefaultOutcomeOps]
            using htinyResEq
        simp only [env, materializeInnerEnvOf, materializeInnerStatusOk,
          materializeInnerRejectNone]
        rw [htinyResEqW]
        cases opt with
        | some v =>
            exact trivial
        | none =>
            have hnoneT : tinyRes = (none, mT) := htinyResEq
            have hcallNoneEq : MaterializeInnerTinyCall tiny m0 doc n =
                (none, mT) := hnoneT
            have hcallNoneW : MaterializeInnerTinyCall tiny
                (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
                doc n = (none, mT) := by
              simpa only [m0, materializeInnerDefaultOutcomeOps]
                using hcallNoneEq
            by_cases hg : n > 0 ∧ n ≤ materializeInnerTinyBound
            · have hgDoc : n > 0 ∧ n ≤ tinyDocumentBytes := by
                simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                  using hg
              have hcallNone : tiny.call m0 doc n = (none, mT) := by
                have hs := hcallNoneEq
                unfold MaterializeInnerTinyCall materializeInnerTinyCall at hs
                rw [if_pos hgDoc] at hs
                exact hs
              have hadm := htiny.2 m0 doc n hm0wf hdoc0
                (by simpa only [tinyDocumentBytes] using hgDoc.2)
              obtain ⟨hmTwf, hdocPres, -⟩ := hadm
              have hmTwf' : mT.WF := by simpa only [hcallNone] using hmTwf
              have hdocCellEqT : mT.cells doc.prov.id =
                  m.cells doc.prov.id := by
                obtain ⟨c, hc, -⟩ := hdoc 0 hgDoc.1
                have hm0c : m0.cells doc.prov.id = some c := by
                  rw [hm0docCell]; exact hc
                have hTc : mT.cells doc.prov.id = some c := by
                  have h := hdocPres c hm0c
                  simpa only [hcallNone] using h
                rw [hTc, hc]
              have hdocFnT : materializeInnerDocumentBytes doc mT =
                  materializeInnerDocumentBytes doc m := by
                funext i
                unfold materializeInnerDocumentBytes
                rw [hdocCellEqT]
              have hdocBytesT : materializeInnerDocBytes doc mT n =
                  materializeInnerDocBytes doc m n := by
                simp only [materializeInnerDocBytes, hdocFnT]
              have hbomT : ¬ HasBOMB (materializeInnerDocBytes doc mT n) := by
                simpa only [hdocBytesT] using hbomM
              have hutfT : ModelFused.strictUtf8
                  (materializeInnerDocBytes doc mT n) = true := by
                simpa only [hdocBytesT] using hutf
              have hcellOutT : mT.cells outDesc.alloc =
                  m0.cells outDesc.alloc := by
                have h := htiniNoneFrameM0 m0 doc n hm0wf hdoc0
                  (by simpa only [tinyDocumentBytes] using hgDoc.2)
                  (by rw [hcallNone])
                simpa only [hcallNone] using h
              have hzeroT0 : materializeInnerOutcomeField mT outDesc 0 = 0 := by
                rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
                  (m' := mT) outDesc 0 hcellOutT]
                exact hm0f0
              have hzeroT8 : materializeInnerOutcomeField mT outDesc 8 = 0 := by
                rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
                  (m' := mT) outDesc 8 hcellOutT]
                exact hm0f8
              have hzeroT16 : materializeInnerOutcomeField mT outDesc 16 = 0 := by
                rw [materializeInnerOutcomeField_eq_of_cells (m := m0)
                  (m' := mT) outDesc 16 hcellOutT]
                exact hm0f16
              have hprotT : M1ProtectedCell outDesc.alloc mT
                  (materializeInnerSnkStart
                    (materializeInnerInitialInvocation S) n) := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · have hne : mT.cells outDesc.alloc ≠ none := by
                    rw [hcellOutT]; exact hm0ne
                  exact hne
                · intro p hp
                  rw [show (materializeInnerSnkStart
                    (materializeInnerInitialInvocation S) n).stackPtr =
                      none from rfl] at hp
                  cases hp
                · intro p hp
                  rw [show (materializeInnerSnkStart
                    (materializeInnerInitialInvocation S) n).cachePtr =
                      none from rfl] at hp
                  cases hp
                · intro p hp
                  change ScratchState.empty.ptr = some p at hp
                  cases hp
              have hinvT : ParserInv S (materializeInnerBaseState env mT doc n) :=
                materializeInnerBaseState_parserInv (S := S) (A := A) (E := E)
                  H tiny u hInit hmTwf' doc n
              have hrexT : r = materializeInnerParserExit env mT doc n outDesc := by
                rw [← hS]
                unfold materializeInnerSource materializeInnerSourceEnv
                dsimp only
                rw [if_neg hBomGuard]
                try dsimp only
                rw [hFormNone]
                try dsimp only
                simp only [env, materializeInnerEnvOf, materializeInnerStatusOk,
                  materializeInnerRejectNone]
                rw [hcallNoneW]
              exact materializeInnerParserExit_denotes (S := S) (A := A)
                (E := E) hA hL hU tiny u mT doc n outDesc r hmTwf' hn
                hvalidInit hinvT hprotT hzeroT0 hzeroT8 hzeroT16 hbomT hutfT
                hrexT
            · have hgDoc : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes) := by
                intro hc
                exact hg (by
                  simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                    using hc)
              have hres0 : tinyRes = (none, m0) := by
                unfold tinyRes MaterializeInnerTinyCall materializeInnerTinyCall
                simp [hgDoc]
              have hmT0 : mT = m0 := by
                have hp : (none, m0) = (none, mT) :=
                  hres0.symm.trans hnoneT
                injection hp with _ hmEq
                exact hmEq.symm
              have hrex0 : r = materializeInnerParserExit env m0 doc n outDesc := by
                rw [← hS]
                unfold materializeInnerSource materializeInnerSourceEnv
                dsimp only
                rw [if_neg hBomGuard]
                try dsimp only
                rw [hFormNone]
                try dsimp only
                simp only [env, materializeInnerEnvOf, materializeInnerStatusOk,
                  materializeInnerRejectNone]
                rw [show MaterializeInnerTinyCall tiny
                  (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
                  doc n = (none, m0) from by
                    simpa only [tinyRes, m0, materializeInnerDefaultOutcomeOps]
                      using hres0]
              have hbomM0 : ¬ HasBOMB (materializeInnerDocBytes doc m0 n) := by
                simpa only [hdocBytesM0] using hbomM
              have hutfM0 : ModelFused.strictUtf8
                  (materializeInnerDocBytes doc m0 n) = true := by
                simpa only [hdocBytesM0] using hutf
              have hpd0 : MaterializeInnerParserDenotes env m0 doc n outDesc r :=
                materializeInnerParserExit_denotes (S := S) (A := A) (E := E)
                  hA hL hU tiny u m0 doc n outDesc r hm0wf hn hvalidInit
                  hinv0 hprot0 hm0f0 hm0f8 hm0f16 hbomM0 hutfM0 hrex0
              simpa only [hmT0, env, materializeInnerEnvOf] using hpd0
  have hacc : MaterializeInnerAcceptedDenotes S A E H tiny u m doc n outDesc r := by
    have hBomFull : (n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧
        pbytes 2 = 0xBF) ↔
        (n ≥ 3 ∧ materializeInnerDocumentBytes doc m 0 = 0xEF ∧
          materializeInnerDocumentBytes doc m 1 = 0xBB ∧
          materializeInnerDocumentBytes doc m 2 = 0xBF) := Iff.rfl
    by_cases hbom : n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧
        pbytes 2 = 0xBF
    · have hbomFull : n ≥ 3 ∧
          materializeInnerDocumentBytes doc m 0 = 0xEF ∧
          materializeInnerDocumentBytes doc m 1 = 0xBB ∧
          materializeInnerDocumentBytes doc m 2 = 0xBF := hbom
      have hrBom : r = .value none
          (materializeInnerOutcomeFieldWrite
            (materializeInnerOutcomeFieldWrite m0 outDesc 0
              materializeInnerStatusInvalid)
            outDesc 8 materializeInnerRejectByteOrderMark)
          (materializeInnerSnkStart env.inv0 n) none
          materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0 := by
        rw [← hS]
        unfold materializeInnerSource materializeInnerSourceEnv
        dsimp only
        rw [if_pos hbomFull]
        rfl
      rw [hrBom]
      unfold MaterializeInnerAcceptedDenotes
      dsimp only
      intro _
      exact trivial
    · by_cases hformSome : ∃ form : MaterializeInnerExactForm,
          materializeInnerExactForm? pbytes n = some form
      · rcases hformSome with ⟨form, hform⟩
        have hformFull : materializeInnerExactForm?
            (materializeInnerDocumentBytes doc m) n = some form := hform
        have hnotbom : ¬ (n ≥ 3 ∧
            materializeInnerDocumentBytes doc m 0 = 0xEF ∧
            materializeInnerDocumentBytes doc m 1 = 0xBB ∧
            materializeInnerDocumentBytes doc m 2 = 0xBF) := by
          intro hb
          have hn := materializeInnerExactForm?_none_of_bom
            (materializeInnerDocumentBytes doc m) n hb
          rw [hformFull] at hn
          cases hn
        have hrF : r = materializeInnerExactFormExit env m0 doc n form := by
          rw [← hS]
          unfold materializeInnerSource materializeInnerSourceEnv
          dsimp only
          rw [if_neg hnotbom]
          try dsimp only
          rw [hformFull]
          rfl
        obtain ⟨_, hspecF, _, haccF⟩ :=
          materializeInnerExactForm_denotes (S := S) (A := A) (E := E)
            hA hL hU hInit tiny u m doc n outDesc r hwf hdoc hout
            hdisjoint form hformFull hrF
        unfold MaterializeInnerAcceptedDenotes
        cases r with
        | fail e => exact trivial
        | value root m' snk val status reason offset =>
            cases root with
            | none => intro _; exact trivial
            | some root =>
                cases val with
                | none =>
                    intro hst
                    exfalso
                    have hs := hspecF root m' snk none status reason offset rfl
                    have hbad := hs.2.2.2.1
                    cases hbad
                | some v =>
                    intro hst
                    exact haccF root m' snk v status reason offset rfl hst
      · have hformNone : materializeInnerExactForm? pbytes n = none := by
          cases hv : materializeInnerExactForm? pbytes n with
          | none => rfl
          | some f => exact absurd ⟨f, hv⟩ hformSome
        have hBomGuard : ¬ (n ≥ 3 ∧
            materializeInnerDocumentBytes doc m 0 = 0xEF ∧
            materializeInnerDocumentBytes doc m 1 = 0xBB ∧
            materializeInnerDocumentBytes doc m 2 = 0xBF) := hbom
        have hFormNone : materializeInnerExactForm?
            (materializeInnerDocumentBytes doc m) n = none := hformNone
        have hbomM : ¬ HasBOMB (materializeInnerDocBytes doc m n) :=
          materializeInnerHasBOMB_false_of_guard doc m n hBomGuard
        cases htinyRes : tinyRes with
        | mk opt mT =>
          cases opt with
          | some v =>
              have hsome : tinyRes = (some v, mT) := htinyRes
              have hguard : n > 0 ∧ n ≤ materializeInnerTinyBound := by
                by_cases hg : n > 0 ∧ n ≤ materializeInnerTinyBound
                · exact hg
                · exfalso
                  have hgDoc : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes) := by
                    intro hc
                    exact hg (by
                      simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                        using hc)
                  have hres : tinyRes = (none, m0) := by
                    unfold tinyRes MaterializeInnerTinyCall
                      materializeInnerTinyCall
                    simp [hgDoc]
                  have hp : (none, m0) = (some v, mT) := by
                    rw [← hres]
                    exact hsome
                  cases hp
              have hgDoc : n > 0 ∧ n ≤ tinyDocumentBytes := by
                simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                  using hguard
              have hcall : tiny.call m0 doc n = (some v, mT) := by
                have hs := hsome
                unfold tinyRes MaterializeInnerTinyCall
                  materializeInnerTinyCall at hs
                rw [if_pos hgDoc] at hs
                exact hs
              have hadm := htiny.2 m0 doc n hm0wf hdoc0
                (by simpa only [tinyDocumentBytes] using hgDoc.2)
              obtain ⟨hmTwf, hdocPres, hvFresh⟩ := hadm
              have hmTwf' : mT.WF := by simpa only [hcall] using hmTwf
              obtain ⟨c, hcell⟩ :
                  ∃ c : Cell, mT.cells v.prov.id = some c := by
                have h := hvFresh v (by rw [hcall])
                have h' : v.prov.id ≠ doc.prov.id ∧
                    ∃ c : Cell, mT.cells v.prov.id = some c ∧
                      c.gen = v.prov.gen := by
                  simpa only [hcall] using h
                obtain ⟨c, hc, -⟩ := h'.2
                exact ⟨c, hc⟩
              have hsomeW : MaterializeInnerTinyCall tiny
                  (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
                  doc n = (some v, mT) := by
                simpa only [tinyRes, m0, materializeInnerDefaultOutcomeOps,
                  materializeInnerStatusOk, materializeInnerRejectNone] using hsome
              have hrSome : r = .value (some v.prov.id) mT
                  (materializeInnerSnkStart env.inv0 n) none
                  materializeInnerStatusOk materializeInnerRejectNone 0 := by
                rw [← hS]
                unfold materializeInnerSource materializeInnerSourceEnv
                dsimp only
                rw [if_neg hBomGuard]
                try dsimp only
                rw [hFormNone]
                try dsimp only
                simp only [env, materializeInnerEnvOf, hOutW,
                  materializeInnerStatusOk, materializeInnerRejectNone]
                rw [hsomeW]
              rw [hrSome]
              unfold MaterializeInnerAcceptedDenotes
              dsimp only
              intro _
              exact ⟨hmTwf', c, hcell⟩
          | none =>
              have hnoneT : tinyRes = (none, mT) := htinyRes
              have hcallNoneEq : MaterializeInnerTinyCall tiny m0 doc n =
                  (none, mT) := hnoneT
              have hcallNoneW : MaterializeInnerTinyCall tiny
                  (materializeInnerDefaultOutcomeOps.writeOutcome m outDesc 0 0 0)
                  doc n = (none, mT) := by
                simpa only [m0, materializeInnerDefaultOutcomeOps]
                  using hcallNoneEq
              have hrP : r = materializeInnerParserExit env mT doc n outDesc := by
                rw [← hS]
                unfold materializeInnerSource materializeInnerSourceEnv
                dsimp only
                rw [if_neg hBomGuard]
                try dsimp only
                rw [hFormNone]
                try dsimp only
                simp only [env, materializeInnerEnvOf, hOutW,
                  materializeInnerStatusOk, materializeInnerRejectNone]
                rw [hcallNoneW]
              by_cases hg : n > 0 ∧ n ≤ materializeInnerTinyBound
              · have hgDoc : n > 0 ∧ n ≤ tinyDocumentBytes := by
                  simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                    using hg
                have hcallNone : tiny.call m0 doc n = (none, mT) := by
                  have hs : MaterializeInnerTinyCall tiny m0 doc n =
                      (none, mT) := hnoneT
                  unfold MaterializeInnerTinyCall materializeInnerTinyCall at hs
                  rw [if_pos hgDoc] at hs
                  exact hs
                have hadm := htiny.2 m0 doc n hm0wf hdoc0
                  (by simpa only [tinyDocumentBytes] using hgDoc.2)
                obtain ⟨hmTwf, hdocPres, -⟩ := hadm
                have hmTwf' : mT.WF := by simpa only [hcallNone] using hmTwf
                have hdocCellEqT : mT.cells doc.prov.id =
                    m.cells doc.prov.id := by
                  obtain ⟨c, hc, -⟩ := hdoc 0 hgDoc.1
                  have hm0c : m0.cells doc.prov.id = some c := by
                    rw [hm0docCell]; exact hc
                  have hTc : mT.cells doc.prov.id = some c := by
                    have h := hdocPres c hm0c
                    simpa only [hcallNone] using h
                  rw [hTc, hc]
                have hdocFnT : materializeInnerDocumentBytes doc mT =
                    materializeInnerDocumentBytes doc m := by
                  funext i
                  unfold materializeInnerDocumentBytes
                  rw [hdocCellEqT]
                have hdocBytesT : materializeInnerDocBytes doc mT n =
                    materializeInnerDocBytes doc m n := by
                  simp only [materializeInnerDocBytes, hdocFnT]
                have hbomT : ¬ HasBOMB (materializeInnerDocBytes doc mT n) := by
                  simpa only [hdocBytesT] using hbomM
                have hutfT : ModelFused.strictUtf8
                    (materializeInnerDocBytes doc mT n) = true := by
                  simpa only [hdocBytesT] using hutf
                have hinvT : ParserInv S
                    (materializeInnerBaseState env mT doc n) :=
                  materializeInnerBaseState_parserInv (S := S) (A := A)
                    (E := E) H tiny u hInit hmTwf' doc n
                exact materializeInnerParserExit_accepted (S := S) (A := A)
                  (E := E) hA hL hU tiny u mT doc n outDesc r hinvT hbomT
                  hutfT hrP
              · have hgDoc : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes) := by
                  intro hc
                  exact hg (by
                    simpa only [materializeInnerTinyBound_eq_tinyDocumentBytes]
                      using hc)
                have hres0 : tinyRes = (none, m0) := by
                  unfold tinyRes MaterializeInnerTinyCall
                    materializeInnerTinyCall
                  simp [hgDoc]
                have hmT0 : mT = m0 := by
                  have hp : (none, m0) = (none, mT) :=
                    hres0.symm.trans hnoneT
                  injection hp with _ hmEq
                  exact hmEq.symm
                have hrP0 : r = materializeInnerParserExit env m0 doc n outDesc := by
                  simpa only [hmT0] using hrP
                have hbomM0 : ¬ HasBOMB (materializeInnerDocBytes doc m0 n) := by
                  simpa only [hdocBytesM0] using hbomM
                have hutfM0 : ModelFused.strictUtf8
                    (materializeInnerDocBytes doc m0 n) = true := by
                  simpa only [hdocBytesM0] using hutf
                exact materializeInnerParserExit_accepted (S := S) (A := A)
                  (E := E) hA hL hU tiny u m0 doc n outDesc r hinv0 hbomM0
                  hutfM0 hrP0
  exact ⟨hden, hacc, materializeInnerDeinitOwnership_holds S⟩

/-! ## C20: concrete non-vacuity witnesses -/

/-- The pinned CPython environment imported for concrete witnesses. -/
def materializeInnerWitnessEnv : Env := Zjson.CPython.pinnedEnv

/-- A failing allocator: every allocation returns `none`. -/
def materializeInnerWitnessNoAlloc : AllocOp := { alloc := fun _ _ => none }

theorem materializeInnerWitnessNoAlloc_admissible :
    materializeInnerWitnessNoAlloc.Admissible := by
  intro m n p m' hwf h
  have hnone : materializeInnerWitnessNoAlloc.alloc m n = none := rfl
  rw [hnone] at h
  cases h

/-- The concrete full source operations instance used by the parser accept
witnesses. -/
noncomputable def materializeInnerWitnessFullOps :
    ParserInvOps sampleSingletons :=
  sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)

/-- The full source operations instance over the failing allocator, used for
the `NoMemory` propagation witness. -/
noncomputable def materializeInnerWitnessNoAllocOps :
    ParserInvOps sampleSingletons :=
  sourceFullInvOps sampleSingletons materializeInnerWitnessNoAlloc dictEnv
    materializeInnerWitnessNoAlloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)

/-- A tiny-builder witness op that succeeds on a one-byte document by
allocating a live `.zig` cell in M1 memory, and falls back otherwise. -/
def materializeInnerWitnessTinyAcceptOps : TinyMaterializeOps where
  call := fun m _ n =>
    if n = 1 then
      match m1Alloc.alloc m 8 with
      | some (p, m') => (some p, m')
      | none => (none, m)
    else (none, m)

theorem materializeInnerWitnessTinyAcceptOps_admissible :
    materializeInnerWitnessTinyAcceptOps.Admissible := by
  constructor
  · intro m doc n hn
    have hn1 : n ≠ 1 := by omega
    simp [materializeInnerWitnessTinyAcceptOps, hn1]
  · intro m doc n hwf hread hnle
    by_cases h1 : n = 1
    · subst n
      have hcall : materializeInnerWitnessTinyAcceptOps.call m doc 1 =
          (some (m.alloc 8 .zig).1, (m.alloc 8 .zig).2) := by
        simp [materializeInnerWitnessTinyAcceptOps, m1Alloc]
      rw [hcall]
      have hadm := m1Alloc_admissible m 8 (m.alloc 8 .zig).1
        (m.alloc 8 .zig).2 hwf (by simp [m1Alloc])
      obtain ⟨hwf', -, -, -, -, hfresh, hcell, hother, -, -⟩ := hadm
      obtain ⟨c, hc, hgen, -, -, -, -⟩ := hcell
      refine ⟨hwf', ?_, ?_⟩
      · intro c0 hc0
        have hne : doc.prov.id ≠ (m.alloc 8 .zig).1.prov.id := by
          intro heq
          have hsome : m.cells (m.alloc 8 .zig).1.prov.id = some c0 := by
            rw [← heq]; exact hc0
          rw [hfresh] at hsome
          cases hsome
        rw [hother doc.prov.id hne]
        exact hc0
      · intro v hv
        injection hv with hv
        subst v
        refine ⟨?_, c, hc, hgen⟩
        intro heq
        have hrd := hread 0 (by decide)
        unfold Ptr.Readable at hrd
        rcases hrd with ⟨cdoc, hcdoc, _⟩
        have hnone : m.cells doc.prov.id = none := by
          rw [← heq]
          exact hfresh
        rw [hnone] at hcdoc
        cases hcdoc
    · have hcall : materializeInnerWitnessTinyAcceptOps.call m doc n =
          (none, m) := by
        simp [materializeInnerWitnessTinyAcceptOps, h1]
      rw [hcall]
      exact ⟨hwf, fun c hc => hc, fun v hv => by cases hv⟩

/-- The passing UTF-8 check oracle (`leanllvm_json_utf8` returns zero). -/
def materializeInnerWitnessUtf8Accept : Utf8CheckOp where
  check := fun _ _ => 0
  read_bounded := fun _ _ _ _ => rfl

/-- The failing UTF-8 check oracle (`leanllvm_json_utf8` returns nonzero). -/
def materializeInnerWitnessUtf8Reject : Utf8CheckOp where
  check := fun _ _ => 1
  read_bounded := fun _ _ _ _ => rfl

def materializeInnerWitnessOutcomeCell : Cell :=
  { gen := 0
    extent := 24
    bytes := fun _ => 0
    init := fun j => decide (j < 24)
    refs := 0
    borrows := 0
    owner := .cpython }

def materializeInnerWitnessDocCell (bs : Bytes) : Cell :=
  { gen := 0
    extent := bs.size
    bytes := fun j => (bs[j]?).getD 0
    init := fun j => decide (j < bs.size)
    refs := 0
    borrows := 0
    owner := .borrowed }

def materializeInnerWitnessMem (bs : Bytes) : Mem :=
  { cells := fun id =>
      if id = 0 then some (materializeInnerWitnessDocCell bs)
      else if id = 1 then some materializeInnerWitnessOutcomeCell
      else none
    gens := fun _ => 0
    nextId := 2
    freeList := [] }

def materializeInnerWitnessDoc : Ptr :=
  { prov := { id := 0, gen := 0 }
    offset := 0
    width := 1
    isConst := true
    borrowed := true }

def materializeInnerWitnessOutDesc : PtrDesc :=
  { alloc := 1
    offset := 0
    elem := .u8
    isConst := false
    many := false }

/-- The witness memory is well formed: both live cells (the borrowed document
cell, including its zero-extent empty-document case, and the 24-byte outcome
cell) are below `nextId`, at generation zero, with an empty free list. -/
theorem materializeInnerWitnessMem_wf (bs : Bytes) :
    (materializeInnerWitnessMem bs).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [materializeInnerWitnessMem]
  · intro id hid
    simp [materializeInnerWitnessMem] at hid
  · intro id c hc
    by_cases h0 : id = 0
    · subst id
      have hc' : some (materializeInnerWitnessDocCell bs) = some c := by
        simpa [materializeInnerWitnessMem] using hc
      have hEq : materializeInnerWitnessDocCell bs = c := Option.some.inj hc'
      subst c
      rfl
    · by_cases h1 : id = 1
      · subst id
        have hc' : some materializeInnerWitnessOutcomeCell = some c := by
          simpa [materializeInnerWitnessMem] using hc
        have hEq : materializeInnerWitnessOutcomeCell = c := Option.some.inj hc'
        subst c
        rfl
      · simp [materializeInnerWitnessMem, h0, h1] at hc
  · intro id hid
    simp [materializeInnerWitnessMem] at hid
  · intro id hne
    by_cases h0 : id = 0
    · subst id
      simp [materializeInnerWitnessMem]
    · by_cases h1 : id = 1
      · subst id
        simp [materializeInnerWitnessMem]
      · exfalso
        apply hne
        simp [materializeInnerWitnessMem, h0, h1]
  · intro id hid
    simp [materializeInnerWitnessMem] at hid
    have h0 : id ≠ 0 := by omega
    have h1 : id ≠ 1 := by omega
    simp [materializeInnerWitnessMem, h0, h1]

/-- The witness document cell is readable at every in-document byte; a
zero-extent empty document has no readable index. -/
theorem materializeInnerWitnessDoc_readable (bs : Bytes) {i : Nat}
    (hi : i < bs.size) :
    materializeInnerWitnessDoc.Readable (materializeInnerWitnessMem bs) i := by
  unfold Ptr.Readable
  refine ⟨materializeInnerWitnessDocCell bs, ?_, rfl, ?_, ?_⟩
  · simp [materializeInnerWitnessDoc, materializeInnerWitnessMem]
  · simpa [materializeInnerWitnessDoc, materializeInnerWitnessDocCell]
      using Nat.succ_le_of_lt hi
  · intro k hk
    have hk0 : k = 0 := by
      simp [materializeInnerWitnessDoc] at hk
      omega
    subst k
    simp [materializeInnerWitnessDoc, materializeInnerWitnessDocCell, hi]

/-- The witness outcome cell is writable over the 24-byte `Outcome` extent. -/
theorem materializeInnerWitnessOutcomeWritable (bs : Bytes) :
    MaterializeInnerOutcomeWritable (materializeInnerWitnessMem bs)
      materializeInnerWitnessOutDesc := by
  refine ⟨rfl, materializeInnerWitnessOutcomeCell, ?_, ?_⟩
  · simp [materializeInnerWitnessOutDesc, materializeInnerWitnessMem]
  · decide

theorem materializeInnerWitness_exactForm_emptyList :
    materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x5B, 0x5D]))) 2 =
      some MaterializeInnerExactForm.emptyList := by
  decide

theorem materializeInnerWitness_exactForm_emptyDict :
    materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x7B, 0x7D]))) 2 =
      some MaterializeInnerExactForm.emptyDict := by
  decide

theorem materializeInnerWitness_exactForm_emptyString :
    materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x22, 0x22]))) 2 =
      some MaterializeInnerExactForm.emptyString := by
  decide

theorem materializeInnerWitness_exactForm_true :
    materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) 4 =
      some MaterializeInnerExactForm.trueLit := by
  decide

theorem materializeInnerWitness_exactForm_false :
    materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]))) 5 =
      some MaterializeInnerExactForm.falseLit := by
  decide

theorem materializeInnerWitness_exactForm_null :
    materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]))) 4 =
      some MaterializeInnerExactForm.nullLit := by
  decide

theorem materializeInnerWitness_rejectOf_unexpectedByte :
    rejectOfModel sinkReasonUnexpectedByte = 2 := by
  decide

theorem materializeInnerWitness_validUtf8_overflow :
    validUtf8Total (2 ^ 64 - 67) = 2 ^ 64 ∧
      validUtf8Source m1Alloc materializeInnerWitnessUtf8Accept
          (fun _ => 0) (2 ^ 64 - 67) Mem.empty =
        .overflow Mem.empty := by
  refine ⟨by decide, ?_⟩
  unfold validUtf8Source
  have h64 : ¬ (2 ^ 64 - 67 ≤ 64) := by decide
  have hov : 2 ^ 64 ≤ validUtf8Total (2 ^ 64 - 67) := by decide
  simp [h64, hov]

/-- Run the source model on a concrete document over the sample singleton set,
the `m1Alloc` allocator and `dictEnv`. -/
noncomputable def materializeInnerWitnessDefault (bs : Bytes)
    (ops : ParserInvOps sampleSingletons) (tiny : TinyMaterializeOps)
    (u : Utf8CheckOp) : MaterializeInnerResult :=
  materializeInnerSource sampleSingletons m1Alloc dictEnv ops tiny u
    (materializeInnerWitnessMem bs) materializeInnerWitnessDoc bs.size
    materializeInnerWitnessOutDesc

theorem materializeInnerWitnessDefault_exact
    (bs : Bytes) (ops : ParserInvOps sampleSingletons)
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (form : MaterializeInnerExactForm)
    (hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF))
    (hform : materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem bs)) bs.size = some form) :
    materializeInnerWitnessDefault bs ops tiny u =
      materializeInnerExactFormExit
        (materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops tiny u)
        (materializeInnerWriteOutcome (materializeInnerWitnessMem bs)
          materializeInnerWitnessOutDesc 0 0 0)
        materializeInnerWitnessDoc bs.size form := by
  unfold materializeInnerWitnessDefault materializeInnerSource
    materializeInnerSourceEnv materializeInnerEnvOf
    materializeInnerDefaultOutcomeOps
  dsimp only
  rw [if_neg hbom]
  simp only [hform]
  rfl

/-- A witness value result with the exact `Outcome` fields and `m'.WF`. -/
def materializeInnerWitnessValueResult (r : MaterializeInnerResult)
    (status reason offset : Nat) : Prop :=
  match r with
  | .value root m' _ _ s rs off =>
      s = status ∧ rs = reason ∧ off = offset ∧ m'.WF ∧
      materializeInnerOutcomeField m' materializeInnerWitnessOutDesc 0 = status ∧
      materializeInnerOutcomeField m' materializeInnerWitnessOutDesc 8 = reason ∧
      materializeInnerOutcomeField m' materializeInnerWitnessOutDesc 16 = offset ∧
      (status = materializeInnerStatusOk → root ≠ none) ∧
      (status ≠ materializeInnerStatusOk → root = none)
  | .fail _ => False

/-- A witness `Fail` propagation result. -/
def materializeInnerWitnessFailResult (r : MaterializeInnerResult)
    (e : Fail) : Prop :=
  match r with
  | .fail e' => e' = e
  | .value _ _ _ _ _ _ _ => False

/-- A witness tiny-builder accept result: a status-ok value whose root is a
live `.zig` allocation in M1 memory. -/
def materializeInnerWitnessTinyAcceptResult (r : MaterializeInnerResult) : Prop :=
  match r with
  | .value (some root) m' _ _ status reason offset =>
      status = materializeInnerStatusOk ∧ reason = materializeInnerRejectNone ∧
      offset = 0 ∧ m'.WF ∧
      ∃ c : Cell, m'.cells root = some c ∧ c.owner = .zig
  | _ => False

theorem materializeInnerWitness_emptyList_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x5D])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x5B, 0x5D]
  let ops := materializeInnerWitnessFullOps
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have hsize : bs.size = 2 := by simp [bs, ByteString.size_literal]
    omega
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = some MaterializeInnerExactForm.emptyList := by
    simpa [bs] using materializeInnerWitness_exactForm_emptyList
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .emptyList hbom hform
  have hdom : env.dom.newEmptyList s0 = sourceEmptyListAdapter dictEnv s0 := rfl
  have hfresh : (3 : ObjId) ∉ s0.snk.base.refs.inv.heap.objects := by
    change (3 : ObjId) ∉
      (materializeInnerInitialInvocation sampleSingletons).heap.objects
    decide
  have hown : (3 : ObjId) ∉ s0.snk.base.refs.inv.owned := by
    change (3 : ObjId) ∉ (materializeInnerInitialInvocation sampleSingletons).owned
    decide
  have hbor : (3 : ObjId) ∉ s0.snk.base.refs.inv.borrowed := by
    change (3 : ObjId) ∉ (materializeInnerInitialInvocation sampleSingletons).borrowed
    decide
  obtain ⟨s', hcall⟩ :=
    newEmptyListCall_exists_of_fresh (E := dictEnv) (s := s0) (o := 3)
      hfresh hown hbor
  obtain ⟨sAd, oAd, hadapt, hcallAd⟩ := sourceEmptyListAdapter_ok_of_call hcall
  have hadapters : env.dom.newEmptyList s0 = (sAd, .ok oAd) := by
    rw [hdom]
    exact hadapt
  have hexit := materializeInnerExactFormExit_emptyList_eq
    env m0 materializeInnerWitnessDoc 2 hadapters
  have hexit' := hexit
  dsimp only [env, m0] at hexit'
  have hmem : sAd.mem = m0 := by
    simpa [s0, materializeInnerBaseState] using hcallAd.1.mem_eq
  have hm0wf := materializeInnerWriteOutcome_wf (materializeInnerWitnessMem_wf bs)
    out 0 0 0
  have hc0 : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hrb := materializeInnerWriteOutcome_readbacks m out 0 0 0 hc0
  have h0mod : (0 : Nat) % 2 ^ 64 = 0 := by decide
  have hbsize : bs.size = 2 := by simp [bs, ByteString.size_literal]
  have hf0' : materializeInnerOutcomeField
      (materializeInnerWriteOutcome (materializeInnerWitnessMem bs) out 0 0 0)
      materializeInnerWitnessOutDesc 0 = 0 := by
    simpa [m, out, h0mod] using hrb.1
  have hf8' : materializeInnerOutcomeField
      (materializeInnerWriteOutcome (materializeInnerWitnessMem bs) out 0 0 0)
      materializeInnerWitnessOutDesc 8 = 0 := by
    simpa [m, out, h0mod] using hrb.2.1
  have hf16' : materializeInnerOutcomeField
      (materializeInnerWriteOutcome (materializeInnerWitnessMem bs) out 0 0 0)
      materializeInnerWitnessOutDesc 16 = 0 := by
    simpa [m, out, h0mod] using hrb.2.2
  rw [hdef, hbsize, hexit']
  simp [m, m0, materializeInnerWitnessValueResult, materializeInnerStatusOk,
    materializeInnerRejectNone, MaterializeInnerExactForm.value, hmem,
    hm0wf, hf0', hf8', hf16']

theorem materializeInnerWitnessValueResult_m0 {bs : Bytes} {o : ObjId}
    {snk : FusedDomState} {v : LeanLLVM.JSON.Value}
    {r : MaterializeInnerResult}
    (hr : r = .value (some o)
      (materializeInnerWriteOutcome (materializeInnerWitnessMem bs)
        materializeInnerWitnessOutDesc 0 0 0) snk (some v) 0 0 0) :
    materializeInnerWitnessValueResult r materializeInnerStatusOk 0 0 := by
  subst r
  unfold materializeInnerWitnessValueResult
  have hmwf := materializeInnerWriteOutcome_wf
    (materializeInnerWitnessMem_wf bs) materializeInnerWitnessOutDesc 0 0 0
  have hc0 : (materializeInnerWitnessMem bs).cells
      materializeInnerWitnessOutDesc.alloc =
      some materializeInnerWitnessOutcomeCell := by
    simp [materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hrb := materializeInnerWriteOutcome_readbacks
    (materializeInnerWitnessMem bs) materializeInnerWitnessOutDesc 0 0 0 hc0
  simp [materializeInnerWitnessValueResult, materializeInnerStatusOk,
    materializeInnerRejectNone, hmwf, hrb.1, hrb.2.1, hrb.2.2]

theorem materializeInnerWitness_emptyDict_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault (ByteString.literal [0x7B, 0x7D])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x7B, 0x7D]
  let ops := materializeInnerWitnessFullOps
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have hsize : bs.size = 2 := by simp [bs, ByteString.size_literal]
    omega
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = some MaterializeInnerExactForm.emptyDict := by
    simpa [bs] using materializeInnerWitness_exactForm_emptyDict
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .emptyDict hbom hform
  have hdom : env.dom.newEmptyDict s0 = sourceEmptyDictAdapter dictEnv s0 := rfl
  have hfresh : (3 : ObjId) ∉ s0.snk.base.refs.inv.heap.objects := by
    change (3 : ObjId) ∉
      (materializeInnerInitialInvocation sampleSingletons).heap.objects
    decide
  have hown : (3 : ObjId) ∉ s0.snk.base.refs.inv.owned := by
    change (3 : ObjId) ∉ (materializeInnerInitialInvocation sampleSingletons).owned
    decide
  have hbor : (3 : ObjId) ∉ s0.snk.base.refs.inv.borrowed := by
    change (3 : ObjId) ∉ (materializeInnerInitialInvocation sampleSingletons).borrowed
    decide
  obtain ⟨s', hcall⟩ :=
    newEmptyDictCall_exists_of_fresh (E := dictEnv) (s := s0) (o := 3)
      hfresh hown hbor
  obtain ⟨sAd, oAd, hadapt, hcallAd⟩ := sourceEmptyDictAdapter_ok_of_call hcall
  have hadapters : env.dom.newEmptyDict s0 = (sAd, .ok oAd) := by
    rw [hdom]
    exact hadapt
  have hexit := materializeInnerExactFormExit_emptyDict_eq
    env m0 materializeInnerWitnessDoc 2 hadapters
  have hexit' := hexit
  dsimp only [env, m0] at hexit'
  have hmem : sAd.mem = m0 := by
    simpa [s0, materializeInnerBaseState] using hcallAd.1.mem_eq
  have hbsize : bs.size = 2 := by simp [bs, ByteString.size_literal]
  rw [hdef, hbsize, hexit', hmem]
  exact materializeInnerWitnessValueResult_m0 (bs := bs) (o := oAd)
    (snk := sAd.snk) (v := .object []) rfl

private theorem materializeInnerDefaultDom_newTrue
    {S : Singletons} {A : AllocOp} {E : Env}
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (s : ParserState) :
    ((materializeInnerEnvOf S A E ops tiny u).dom.newTrue s).1 =
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with
                inv := (newTrueDenotes S s.snk.base.refs.inv).2 } } } } ∧
    ((materializeInnerEnvOf S A E ops tiny u).dom.newTrue s).2 = .ok S.true := by
  exact ⟨rfl, rfl⟩

private theorem materializeInnerDefaultDom_newFalse
    {S : Singletons} {A : AllocOp} {E : Env}
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (s : ParserState) :
    ((materializeInnerEnvOf S A E ops tiny u).dom.newFalse s).1 =
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with
                inv := (newFalseDenotes S s.snk.base.refs.inv).2 } } } } ∧
    ((materializeInnerEnvOf S A E ops tiny u).dom.newFalse s).2 = .ok S.false := by
  exact ⟨rfl, rfl⟩

private theorem materializeInnerDefaultDom_newNone
    {S : Singletons} {A : AllocOp} {E : Env}
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (s : ParserState) :
    ((materializeInnerEnvOf S A E ops tiny u).dom.newNone s).1 =
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with
                inv := (newNoneDenotes S s.snk.base.refs.inv).2 } } } } ∧
    ((materializeInnerEnvOf S A E ops tiny u).dom.newNone s).2 = .ok S.none := by
  exact ⟨rfl, rfl⟩

theorem materializeInnerWitness_true_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault (ByteString.literal [0x74, 0x72, 0x75, 0x65])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x74, 0x72, 0x75, 0x65]
  let ops := materializeInnerWitnessFullOps
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 4
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have hsize : bs.size = 4 := by simp [bs, ByteString.size_literal]
    have hbyte0 : materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0x74 := by decide
    rw [hbyte0] at h
    exact absurd h.2.1 (by decide)
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = some MaterializeInnerExactForm.trueLit := by
    simpa [bs] using materializeInnerWitness_exactForm_true
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .trueLit hbom hform
  let sT := (materializeInnerRetainSingleton s0
    (newTrueDenotes sampleSingletons s0.snk.base.refs.inv)).1
  have hcall : env.dom.newTrue s0 = (sT, .ok sampleSingletons.true) := rfl
  have hexit := materializeInnerExactFormExit_trueLit_eq env m0
    materializeInnerWitnessDoc 4 hcall
  have hexit' := hexit
  dsimp only [env, m0] at hexit'
  have hbsize : bs.size = 4 := by simp [bs, ByteString.size_literal]
  rw [hdef, hbsize, hexit']
  exact materializeInnerWitnessValueResult_m0 (bs := bs)
    (o := sampleSingletons.true) (snk := sT.snk) (v := .bool true) rfl

theorem materializeInnerWitness_false_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault
        (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]
  let ops := materializeInnerWitnessFullOps
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 5
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have hbyte0 : materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0x66 := by decide
    rw [hbyte0] at h
    exact absurd h.2.1 (by decide)
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = some MaterializeInnerExactForm.falseLit := by
    simpa [bs] using materializeInnerWitness_exactForm_false
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .falseLit hbom hform
  let sT := (materializeInnerRetainSingleton s0
    (newFalseDenotes sampleSingletons s0.snk.base.refs.inv)).1
  have hcall : env.dom.newFalse s0 = (sT, .ok sampleSingletons.false) := rfl
  have hexit := materializeInnerExactFormExit_falseLit_eq env m0
    materializeInnerWitnessDoc 5 hcall
  have hexit' := hexit
  dsimp only [env, m0] at hexit'
  have hbsize : bs.size = 5 := by simp [bs, ByteString.size_literal]
  rw [hdef, hbsize, hexit']
  exact materializeInnerWitnessValueResult_m0 (bs := bs)
    (o := sampleSingletons.false) (snk := sT.snk) (v := .bool false) rfl

theorem materializeInnerWitness_null_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault
        (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]
  let ops := materializeInnerWitnessFullOps
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 4
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have hbyte0 : materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0x6E := by decide
    rw [hbyte0] at h
    exact absurd h.2.1 (by decide)
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = some MaterializeInnerExactForm.nullLit := by
    simpa [bs] using materializeInnerWitness_exactForm_null
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .nullLit hbom hform
  let sT := (materializeInnerRetainSingleton s0
    (newNoneDenotes sampleSingletons s0.snk.base.refs.inv)).1
  have hcall : env.dom.newNone s0 = (sT, .ok sampleSingletons.none) := rfl
  have hexit := materializeInnerExactFormExit_nullLit_eq env m0
    materializeInnerWitnessDoc 4 hcall
  have hexit' := hexit
  dsimp only [env, m0] at hexit'
  have hbsize : bs.size = 4 := by simp [bs, ByteString.size_literal]
  rw [hdef, hbsize, hexit']
  exact materializeInnerWitnessValueResult_m0 (bs := bs)
    (o := sampleSingletons.none) (snk := sT.snk) (v := .null) rfl

theorem materializeInnerWitnessValueResult_of_fields {o : ObjId}
    {snk : FusedDomState} {v : LeanLLVM.JSON.Value} {m' : Mem}
    {r : MaterializeInnerResult}
    (hr : r = .value (some o) m' snk (some v) 0 0 0)
    (hmwf : m'.WF)
    (h0 : materializeInnerOutcomeField m' materializeInnerWitnessOutDesc 0 = 0)
    (h8 : materializeInnerOutcomeField m' materializeInnerWitnessOutDesc 8 = 0)
    (h16 : materializeInnerOutcomeField m' materializeInnerWitnessOutDesc 16 = 0) :
    materializeInnerWitnessValueResult r materializeInnerStatusOk 0 0 := by
  subst r
  simp [materializeInnerWitnessValueResult, materializeInnerStatusOk,
    materializeInnerRejectNone, hmwf, h0, h8, h16]

theorem materializeInnerWitness_emptyString_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault (ByteString.literal [0x22, 0x22])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x22, 0x22]
  let ops := materializeInnerWitnessFullOps
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2
  have hsize2 : bs.size = 2 := by
    simp [bs, ByteString.size_literal]
  have hbom : ¬ (bs.size ≥ 3 ∧
    materializeInnerDocumentBytes materializeInnerWitnessDoc
      (materializeInnerWitnessMem bs) 0 = 0xEF ∧
    materializeInnerDocumentBytes materializeInnerWitnessDoc
      (materializeInnerWitnessMem bs) 1 = 0xBB ∧
    materializeInnerDocumentBytes materializeInnerWitnessDoc
      (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have := hsize2
    omega
  have hform := materializeInnerWitness_exactForm_emptyString
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .emptyString hbom hform
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF :=
    materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hfreshM : m0.cells 3 = none := by
    simp [m0, m, out, materializeInnerWriteOutcome,
      materializeInnerOutcomeFieldWrite, materializeInnerWitnessMem,
      materializeInnerWitnessOutDesc, Mem.setCell]
  obtain ⟨s', o, hnewOk⟩ := materializeInnerWitness_emptyString_newAscii
    ops witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    hm0wf materializeInnerWitnessDoc 2 hfreshM
  have hokKeep := hnewOk
  rcases hnewOk with ⟨r, outArg, st, hnew, hr, hkind, hlen, hcps, hbound,
    hcell, hmulti, hwrite, hinv, hi, href, hsaw, hkc, hcacheOn, hframes, hframe⟩
  rcases hwrite with ⟨wcell, hwfresh, hwoverlay, hwwf, hwother, hwdoc, hwn,
    hwstor, hwcontent⟩
  rcases hframe with ⟨_, _, _, _, _, _, _, hroot, hstack, hcache, _, _⟩
  let src := materializeInnerDocPtrAt materializeInnerWitnessDoc
    ((materializeInnerTrimBounds
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m) 2).1 + 1)
  have hframeA : MaterializeInnerNewAsciiFrame s0 s' :=
    { doc_eq := hwdoc, n_eq := hwn, i_eq := hi, sawHigh_eq := hsaw,
      refusal_eq := href, cacheOn_eq := hcacheOn, keyCache_eq := hkc,
      frames_eq := hframes, root_eq := hroot, stack_eq := hstack,
      cache_eq := hcache }
  have hlift : MaterializeInnerNewAsciiLifted sampleSingletons dictEnv
      s0 s' src 0 (.ok o) := by
    refine ⟨o, rfl, ?_⟩
    simpa [materializeInnerSourceSpanBytes] using hokKeep
  have hcallNew : MaterializeInnerNewAsciiCall sampleSingletons dictEnv
      s0 s' src 0 (.ok o) := ⟨hframeA, Or.inl hlift⟩
  have hexists : ∃ p : ParserState × ObjId,
      MaterializeInnerNewAsciiCall sampleSingletons dictEnv s0 p.1 src 0
        (.ok p.2) := ⟨(s', o), hcallNew⟩
  obtain ⟨q, hqeq, hqcall⟩ :=
    materializeInnerChooseNewAscii_ok_of_exists hexists
  have hdomEq : env.dom.newAsciiString s0 src 0 = (q.1, .ok q.2) := by
    simpa [env, materializeInnerEnvOf, materializeInnerDefaultDomOps] using hqeq
  have hexit := materializeInnerExactFormExit_emptyString_eq env m0
    materializeInnerWitnessDoc 2 hdomEq
  have hexit' := hexit
  dsimp only [env, m0] at hexit'
  have hqok : ∃ o', ParserNewAsciiStringOk sampleSingletons dictEnv
      s0 q.1 [] o' := by
    rcases hqcall with ⟨_, hqrel⟩
    rcases hqrel with hl | ⟨hEq, _⟩
    · rcases hl with ⟨o', hb, hpo⟩
      injection hb with hbo
      subst o'
      refine ⟨q.2, ?_⟩
      simpa [materializeInnerSourceSpanBytes] using hpo
    · cases hEq
  obtain ⟨o', hqokp⟩ := hqok
  rcases hqokp with ⟨rq, outq, stq, hnewq, hrq, hkindq, hlenq, hcpsq,
    hboundq, hcellq, hmultiq, hqw, hinvq, hiq, hrefq, hsawq, hkcq,
    hcacheOnq, hframesq, hframeq⟩
  have hqwKeep := hqw
  rcases hqw with ⟨wcellq, hqfresh, hqoverlay, hqwf, hqother, hqdoc, hqn,
    hqwstor, hqwcontent⟩
  have hc0 : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have h1 := materializeInnerOutcomeFieldWrite_cells m out 0 0 hc0
  have h2 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite m out 0 0) out 8 0 h1
  have h3 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite
      (materializeInnerOutcomeFieldWrite m out 0 0) out 8 0) out 16 0 h2
  have hliveOut : s0.mem.cells out.alloc ≠ none := by
    show m0.cells out.alloc ≠ none
    unfold m0 materializeInnerWriteOutcome
    rw [h3]
    simp
  have hpres := materializeInnerStringWrite_preserves_cell hqwKeep hliveOut
  have hfield (off : Nat) :
      materializeInnerOutcomeField q.1.mem out off =
        materializeInnerOutcomeField m0 out off := by
    unfold materializeInnerOutcomeField
    rw [show q.1.mem.cells out.alloc = m0.cells out.alloc from by
      simpa [s0, materializeInnerBaseState] using hpres]
  have hrb := materializeInnerWriteOutcome_readbacks m out 0 0 0 hc0
  rw [hdef, hsize2, hexit']
  refine materializeInnerWitnessValueResult_of_fields
    (o := q.2) (snk := q.1.snk) (v := .string []) (m' := q.1.mem)
    ?_ hqwf ?_ ?_ ?_
  · simp [MaterializeInnerExactForm.value, materializeInnerStatusOk,
      materializeInnerRejectNone]
  · rw [hfield 0]
    simpa using hrb.1
  · rw [hfield 8]
    simpa using hrb.2.1
  · rw [hfield 16]
    simpa using hrb.2.2

theorem materializeInnerWitness_deinit_release :
    let st : FusedDomState :=
      { witnessRootSink with
          base := { witnessRootSink.base with
            refs := { witnessRootSink.base.refs with root := some 3 } } };
    let out : FusedDomState × Mem := FusedDeinitDenotes Mem.empty st;
    FusedDomInv sampleSingletons Mem.empty st ∧
      MaterializeInnerDeinitFacts sampleSingletons Mem.empty st ∧
      st.trackedOccurs 3 = 1 ∧
      st.deinitIds.occurs 3 = 1 ∧
      out.2.WF ∧
      out.1.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
      out.1.base.refs.inv.owned.occurs 3 =
        st.base.refs.inv.owned.occurs 3 - st.deinitIds.occurs 3 ∧
      out.1.base.refs.root = none ∧ out.1.base.refs.stack = [] ∧
      out.1.base.keyCache = none ∧ out.1.stackPtr = none ∧
      out.1.cachePtr = none := by
  intro st out
  have hdom : FusedDomInv sampleSingletons Mem.empty st := by
    have hvalid : FusedBuilderValid sampleSingletons Mem.empty st.base := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨witness_sampleInvocation_multiSafe, ?_⟩
        intro o
        by_cases ho : o = 3
        · subst ho
          simp [st, witnessRootSink, witnessSink, FusedRefs.OwnedBound,
            FusedRefs.stackIds, rootOccurs, Option.toList_some,
            List.occurs, sampleInvocation]
        · simp [st, witnessRootSink, witnessSink, FusedRefs.OwnedBound,
            FusedRefs.stackIds, rootOccurs, Option.toList_some,
            List.occurs, sampleInvocation, ho]
      · simp [st, witnessRootSink, witnessSink]
      · exact (by decide : fusedInlineNodes ≤ maxUsize)
      · simp [st, witnessRootSink, witnessSink]
      · intro f hf
        simp [st, witnessRootSink, witnessSink] at hf
      · simp [st, witnessRootSink, witnessSink, ScratchState.WF,
          ScratchState.empty]
      · intro kc hkc
        simp [st, witnessRootSink, witnessSink] at hkc
    refine ⟨Mem.empty_WF, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [st, witnessRootSink, witnessSink, List.Pairwise]
    · intro hon
      simp [st, witnessRootSink, witnessSink] at hon
    · intro _
      exact ⟨rfl, Or.inr rfl⟩
    · refine ⟨?_, ?_⟩
      · simp [st, witnessRootSink, witnessSink]
      · intro kc hkc
        simp [st, witnessRootSink, witnessSink] at hkc
    · rfl
    · intro o
      rw [parserDom_trackedOccurs_eq_components]
      by_cases ho : o = 3
      · subst ho
        simp [st, witnessRootSink, witnessSink, FusedRefs.stackIds,
          rootOccurs, Option.toList_some, List.occurs, sampleInvocation]
      · simp [st, witnessRootSink, witnessSink, FusedRefs.stackIds,
          rootOccurs, Option.toList_some, List.occurs, sampleInvocation, ho]
    · intro sp cp hsp _
      simp [st, witnessRootSink, witnessSink] at hsp
    · intro sp q hsp _
      simp [st, witnessRootSink, witnessSink] at hsp
    · intro cp q hcp _
      simp [st, witnessRootSink, witnessSink] at hcp
  have hrel : ∀ o ∈ st.deinitIds, o ∉ st.base.refs.inv.errRefs := by
    intro o ho
    simp [st, witnessRootSink, witnessSink, FusedDomState.deinitIds,
      FusedDomState.trackedIds, FusedRefs.stackIds] at ho
    have ho3 : o = 3 := by
      simpa using ho
    subst o
    simp [st, witnessRootSink, witnessSink, sampleInvocation,
      Invocation.errRefs, List.occurs]
  have hword : ∀ o ∈ st.deinitIds, ∀ c : HeapObject,
      st.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c := by
    intro o ho c hc
    simp [st, witnessRootSink, witnessSink, FusedDomState.deinitIds,
      FusedDomState.trackedIds, FusedRefs.stackIds] at ho
    have ho3 : o = 3 := by
      simpa using ho
    subst o
    have hlook : st.base.refs.inv.heap.lookup 3 =
        some { obj := .list [1, 7], refcnt := 1, immortal := false } := by
      simp [st, witnessRootSink, witnessSink, sampleInvocation,
        sampleHeap, Heap.lookup]
    rw [hlook] at hc
    injection hc with hcEq
    subst c
    refine ⟨{ low := 1, high := 0 }, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · decide
      · decide
      · intro h
        simp at h
      · intro _
        exact ⟨rfl, by decide, rfl⟩
    · intro _
      decide
  obtain ⟨hwf, hinvEq, hms, hownEq, hstackEq, hrootEq, -, -, -, hkeyEq,
    -, hstackPtrEq, hcachePtrEq, -, -, -, -, -, -, -, -, -⟩ :=
    Fused_deinit_contract (S := sampleSingletons)
      (m := Mem.empty) (st := st) hdom hrel hword
  refine ⟨hdom, materializeInnerDeinitFacts_holds sampleSingletons Mem.empty st,
    ?_, ?_, hwf, hinvEq, hownEq 3, hrootEq, hstackEq, hkeyEq,
    hstackPtrEq, hcachePtrEq⟩
  · simp [st, witnessRootSink, witnessSink, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs, List.occurs]
  · simp [st, witnessRootSink, witnessSink, FusedDomState.deinitIds,
      FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs, List.occurs]

theorem materializeInnerWitness_tinyAccept_result :
    materializeInnerWitnessTinyAcceptOps.Admissible ∧
      materializeInnerWitnessTinyAcceptResult
        (materializeInnerWitnessDefault (ByteString.literal [0x31])
          materializeInnerWitnessFullOps materializeInnerWitnessTinyAcceptOps
          materializeInnerWitnessUtf8Accept) := by
  refine ⟨materializeInnerWitnessTinyAcceptOps_admissible, ?_⟩
  let bs : Bytes := ByteString.literal [0x31]
  let ops := materializeInnerWitnessFullOps
  let tiny := materializeInnerWitnessTinyAcceptOps
  let u := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops tiny u
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  have hm0wf : m0.WF :=
    materializeInnerWriteOutcome_wf (materializeInnerWitnessMem_wf bs) out 0 0 0
  have hsize : bs.size = 1 := by
    simp [bs, ByteString.size_literal]
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have := hsize
    omega
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = none := by
    decide
  have hdef : materializeInnerWitnessDefault bs ops tiny u =
      .value (some (m0.alloc 8 .zig).1.prov.id) (m0.alloc 8 .zig).2
        (materializeInnerSnkStart env.inv0 1) none 0 0 0 := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom]
    rw [hform]
    dsimp only
    simp [MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, tiny, materializeInnerWitnessTinyAcceptOps,
      m1Alloc, hsize, m0, m, out, materializeInnerStatusOk,
      materializeInnerRejectNone, env, materializeInnerEnvOf]
  have hadm := m1Alloc_admissible m0 8 (m0.alloc 8 .zig).1
    (m0.alloc 8 .zig).2 hm0wf (by simp [m1Alloc])
  obtain ⟨hwf', -, -, -, -, -, hcell, -, -, -⟩ := hadm
  obtain ⟨c, hc, -, howner, -, -, -⟩ := hcell
  have hm0alloc : m0.alloc 8 .zig =
      ((m0.alloc 8 .zig).1, (m0.alloc 8 .zig).2) := rfl
  rw [show materializeInnerWitnessDefault (ByteString.literal [0x31])
      materializeInnerWitnessFullOps materializeInnerWitnessTinyAcceptOps
      materializeInnerWitnessUtf8Accept = materializeInnerWitnessDefault bs ops tiny u from rfl]
  rw [hdef]
  unfold materializeInnerWitnessTinyAcceptResult
  simp only [materializeInnerStatusOk, materializeInnerRejectNone]
  exact ⟨trivial, trivial, trivial, hwf', c, hc, howner⟩

theorem materializeInnerWitness_bom_refusal :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault (ByteString.literal [0xEF, 0xBB, 0xBF])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0 := by
  let bs : Bytes := ByteString.literal [0xEF, 0xBB, 0xBF]
  let ops := materializeInnerWitnessFullOps
  have hsize : bs.size = 3 := by simp [bs, ByteString.size_literal]
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let m1 := materializeInnerOutcomeFieldWrite m0 out 0 materializeInnerStatusInvalid
  let m2 := materializeInnerOutcomeFieldWrite m1 out 8
    materializeInnerRejectByteOrderMark
  have hbom : bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF := by
    decide
  have hdef : materializeInnerWitnessDefault bs ops
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept =
      .value none m2 (materializeInnerSnkStart env.inv0 3) none
        materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0 := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_pos hbom]
    simp [env, materializeInnerEnvOf, materializeInnerDefaultOutcomeOps,
      materializeInnerStatusOk, materializeInnerRejectNone, hsize,
      m0, m1, m2, m, out]
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF :=
    materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hm1wf : m1.WF :=
    materializeInnerOutcomeFieldWrite_wf hm0wf out 0
      materializeInnerStatusInvalid
  have hm2wf : m2.WF :=
    materializeInnerOutcomeFieldWrite_wf hm1wf out 8
      materializeInnerRejectByteOrderMark
  have hc0 : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hm0cell1 := materializeInnerOutcomeFieldWrite_cells m out 0 0 hc0
  have hm0cell2 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite m out 0 0) out 8 0 hm0cell1
  have hm0cell3 := materializeInnerOutcomeFieldWrite_cells
    (materializeInnerOutcomeFieldWrite
      (materializeInnerOutcomeFieldWrite m out 0 0) out 8 0)
    out 16 0 hm0cell2
  let c0 : Cell :=
    (((materializeInnerWitnessOutcomeCell.writeBytes (out.offset + 0) 0 8).writeBytes
      (out.offset + 8) 0 8).writeBytes (out.offset + 16) 0 8)
  have hm0cell : m0.cells out.alloc = some c0 := by
    unfold m0 materializeInnerWriteOutcome
    exact hm0cell3
  have h1cell := materializeInnerOutcomeFieldWrite_cells m0 out 0
    materializeInnerStatusInvalid hm0cell
  have h2cell := materializeInnerOutcomeFieldWrite_cells m1 out 8
    materializeInnerRejectByteOrderMark h1cell
  have hf0 : materializeInnerOutcomeField m2 out 0 =
      materializeInnerStatusInvalid := by
    rw [materializeInnerOutcomeFieldWrite_other _ _ 8
      materializeInnerRejectByteOrderMark 0 (by omega)]
    exact materializeInnerOutcomeFieldWrite_same m0 out 0
      materializeInnerStatusInvalid hm0cell
  have hf8 : materializeInnerOutcomeField m2 out 8 =
      materializeInnerRejectByteOrderMark :=
    materializeInnerOutcomeFieldWrite_same m1 out 8
      materializeInnerRejectByteOrderMark h1cell
  have hrb := materializeInnerWriteOutcome_readbacks m out 0 0 0 hc0
  have hf16 : materializeInnerOutcomeField m2 out 16 = 0 := by
    rw [materializeInnerOutcomeFieldWrite_other _ _ 8
      materializeInnerRejectByteOrderMark 16 (by omega)]
    rw [materializeInnerOutcomeFieldWrite_other _ _ 0
      materializeInnerStatusInvalid 16 (by omega)]
    simpa using hrb.2.2
  have hf0' : materializeInnerOutcomeField m2
      materializeInnerWitnessOutDesc 0 = materializeInnerStatusInvalid := by
    simpa [out] using hf0
  have hf8' : materializeInnerOutcomeField m2
      materializeInnerWitnessOutDesc 8 = materializeInnerRejectByteOrderMark := by
    simpa [out] using hf8
  have hf16' : materializeInnerOutcomeField m2
      materializeInnerWitnessOutDesc 16 = 0 := by
    simpa [out] using hf16
  simp [bs, ops, hdef, materializeInnerWitnessValueResult,
    materializeInnerStatusOk, materializeInnerStatusInvalid,
    materializeInnerRejectByteOrderMark, hm2wf, hf0', hf8', hf16']

theorem materializeInnerWitness_pyError :
    materializeInnerWitnessFailResult
      (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x5D])
        witnessInvOps witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept)
      .pyError := by
  let bs : Bytes := ByteString.literal [0x5B, 0x5D]
  let ops := witnessInvOps
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have hsize : bs.size = 2 := by
      simp [bs, ByteString.size_literal]
    omega
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = some MaterializeInnerExactForm.emptyList := by
    simpa [bs] using materializeInnerWitness_exactForm_emptyList
  have hdef := materializeInnerWitnessDefault_exact bs ops
    witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept
    .emptyList hbom hform
  change materializeInnerWitnessFailResult
    (materializeInnerWitnessDefault bs ops witnessesFallbackTinyOps
      materializeInnerWitnessUtf8Accept) .pyError
  rw [hdef]
  unfold materializeInnerWitnessFailResult
  simp [materializeInnerExactFormExit, materializeInnerEnvOf,
    materializeInnerDefaultDomOps, ops, bs, witnessInvOps, witnessOps,
    witnessNewEmptyListImpl]

theorem selectNewSigned_eq_ok_of_exists {S : Singletons} {E : Env}
    {s : ParserState} {v : Int}
    (h : ∃ p : ParserState × ObjId, ParserNewSignedOk S E s p.1 p.2 v) :
    ∃ p : ParserState × ObjId,
      selectNewSigned S E s v = .ok (p.1, p.2) ∧
      ParserNewSignedOk S E s p.1 p.2 v := by
  classical
  let hok := h
  let p := Classical.choose hok
  refine ⟨p, ?_, Classical.choose_spec hok⟩
  unfold selectNewSigned
  rw [dif_pos hok]

theorem selectNewUnsigned_eq_ok_of_exists {S : Singletons} {E : Env}
    {s : ParserState} {v : Nat}
    (h : ∃ p : ParserState × ObjId, ParserNewUnsignedOk S E s p.1 p.2 v) :
    ∃ p : ParserState × ObjId,
      selectNewUnsigned S E s v = .ok (p.1, p.2) ∧
      ParserNewUnsignedOk S E s p.1 p.2 v := by
  classical
  let hok := h
  let p := Classical.choose hok
  refine ⟨p, ?_, Classical.choose_spec hok⟩
  unfold selectNewUnsigned
  rw [dif_pos hok]

theorem selectNewFloat_eq_ok_of_exists {S : Singletons} {E : Env}
    {s : ParserState} {bits : UInt64}
    (h : ∃ p : ParserState × ObjId, ParserNewFloatOk S E s p.1 p.2 bits) :
    ∃ p : ParserState × ObjId,
      selectNewFloat S E s bits = .ok (p.1, p.2) ∧
      ParserNewFloatOk S E s p.1 p.2 bits := by
  classical
  let hok := h
  let p := Classical.choose hok
  refine ⟨p, ?_, Classical.choose_spec hok⟩
  unfold selectNewFloat
  rw [dif_pos hok]

theorem selectNewBigInt_eq_ok_of_exists {S : Singletons} {E : Env}
    {s : ParserState} {bytes : List UInt8}
    (h : ∃ p : ParserState × ObjId, ParserNewBigIntOk S E s p.1 bytes p.2) :
    ∃ p : ParserState × ObjId,
      selectNewBigInt S E s bytes = .ok (p.1, p.2) ∧
      ParserNewBigIntOk S E s p.1 bytes p.2 := by
  classical
  let hok := h
  let p := Classical.choose hok
  refine ⟨p, ?_, Classical.choose_spec hok⟩
  unfold selectNewBigInt
  rw [dif_pos hok]

theorem selectNewFloatLexeme_eq_ok_of_exists {S : Singletons} {E : Env}
    {s : ParserState} {bytes : List UInt8}
    (h : ∃ p : ParserState × ObjId, ParserNewFloatLexemeOk S E s p.1 bytes p.2) :
    ∃ p : ParserState × ObjId,
      selectNewFloatLexeme S E s bytes = .ok (p.1, p.2) ∧
      ParserNewFloatLexemeOk S E s p.1 bytes p.2 := by
  classical
  let hok := h
  let p := Classical.choose hok
  refine ⟨p, ?_, Classical.choose_spec hok⟩
  unfold selectNewFloatLexeme
  rw [dif_pos hok]

theorem materializeInnerWitness_badUtf8 :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault
        (ByteString.literal [0x22, 0x80, 0x22])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Reject)
      materializeInnerStatusInvalid materializeInnerReasonBadUtf8 3 := by
  let bs : Bytes := ByteString.literal [0x22, 0x80, 0x22]
  let ops := materializeInnerWitnessFullOps
  let fallback := witnessesFallbackTinyOps
  let utf8bad := materializeInnerWitnessUtf8Reject
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8bad
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 3
  let mOut := materializeInnerWriteOutcome m0 out
    materializeInnerStatusInvalid materializeInnerReasonBadUtf8 3
  let d := FusedDeinitDenotes mOut s0.snk
  have hres : materializeInnerWitnessDefault bs ops fallback utf8bad =
      .value none d.2 d.1 none
        materializeInnerStatusInvalid materializeInnerReasonBadUtf8 3 := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    rfl
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF :=
    materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hc0 : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hprot0 : M1ProtectedCell out.alloc m0 s0.snk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hne := materializeInnerWriteOutcome_cells_ne_none
        (m := m) (outDesc := out) (status := 0) (reason := 0)
        (offset := 0) hc0
      simpa [m0] using hne
    · intro p hp
      have hp0 : s0.snk.stackPtr = none := rfl
      rw [hp0] at hp
      cases hp
    · intro p hp
      have hp0 : s0.snk.cachePtr = none := rfl
      rw [hp0] at hp
      cases hp
    · intro p hp
      have hp0 : s0.snk.base.scratch.ptr = none := rfl
      rw [hp0] at hp
      cases hp
  have hread := materializeInnerRefusalExit_readbacks hm0wf hprot0
    (status := materializeInnerStatusInvalid)
    (reason := materializeInnerReasonBadUtf8) (offset := 3)
    (by decide) (by decide) (by decide)
  change d.2.WF ∧
    materializeInnerOutcomeField d.2 out 0 = materializeInnerStatusInvalid ∧
    materializeInnerOutcomeField d.2 out 8 = materializeInnerReasonBadUtf8 ∧
    materializeInnerOutcomeField d.2 out 16 = 3 at hread
  obtain ⟨hdwf, hf0, hf8, hf16⟩ := hread
  rw [show materializeInnerWitnessDefault (ByteString.literal [0x22, 0x80, 0x22])
      materializeInnerWitnessFullOps witnessesFallbackTinyOps
      materializeInnerWitnessUtf8Reject = materializeInnerWitnessDefault bs ops fallback utf8bad from rfl]
  rw [hres]
  unfold materializeInnerWitnessValueResult
  refine ⟨rfl, rfl, rfl, hdwf, hf0, hf8, hf16, ?_, ?_⟩
  · intro h
    exact absurd h (by decide)
  · intro _
    rfl

theorem materializeInnerWitness_noMemory :
    materializeInnerWitnessFailResult
      (materializeInnerWitnessDefault
        (ByteString.literal (0x80 :: List.replicate 449 0x20))
        materializeInnerWitnessNoAllocOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      .noMemory := by
  let bs : Bytes := ByteString.literal (0x80 :: List.replicate 449 0x20)
  let ops := materializeInnerWitnessNoAllocOps
  let fallback := witnessesFallbackTinyOps
  let utf8ok := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8ok
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 450
  have hsize : bs.size = 450 := by
    simp [bs, ByteString.size_literal]
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h
    have h0 := h.2.1
    have hp0 : materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0x80 := by
      simp [materializeInnerDocumentBytes, materializeInnerWitnessDoc,
        materializeInnerWitnessMem, materializeInnerWitnessDocCell, bs]
    rw [hp0] at h0
    exact absurd h0 (by decide)
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = none := by
    simp [materializeInnerExactForm?, materializeInnerTinyBound, hsize]
  have htiny : MaterializeInnerTinyCall fallback m0
      materializeInnerWitnessDoc 450 = (none, m0) := by
    unfold MaterializeInnerTinyCall materializeInnerTinyCall
    simp [fallback, witnessesFallbackTinyOps, hsize, tinyDocumentBytes]
  have hdef : materializeInnerWitnessDefault bs ops fallback utf8ok =
      materializeInnerParserExit env m0 materializeInnerWitnessDoc 450 out := by
    unfold materializeInnerWitnessDefault materializeInnerSource materializeInnerSourceEnv
      materializeInnerEnvOf materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom, hform]
    dsimp only
    simp [MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, fallback, witnessesFallbackTinyOps, hsize, m0, m, out,
      materializeInnerStatusOk, materializeInnerRejectNone, env,
      materializeInnerEnvOf, materializeInnerDefaultOutcomeOps]
  have hi : s0.i = 0 := rfl
  have hpos : 0 < s0.n := by decide
  have hshape : s0.n = s0.doc.size := by
    show 450 = (materializeInnerDocBytes materializeInnerWitnessDoc m0 450).size
    simp [materializeInnerDocBytes, ByteString.size_literal, List.length_map]
  have hb0 : s0.doc[0]? = some 0x80 := by decide
  have hnw : Zjson.ParserProof.Core.isWsSpace ((0x80 : UInt8)).toNat = false := by decide
  have hne : (0x80 : UInt8) ≠ 0x7B ∧ (0x80 : UInt8) ≠ 0x5B ∧
      (0x80 : UInt8) ≠ 0x22 ∧ (0x80 : UInt8) ≠ 0x2D ∧
      ¬ (0x30 ≤ (0x80 : UInt8) ∧ (0x80 : UInt8) ≤ 0x39) ∧
      (0x80 : UInt8) ≠ 0x74 ∧ (0x80 : UInt8) ≠ 0x66 ∧
      (0x80 : UInt8) ≠ 0x6E := by decide
  have hrun := parserRunSourceInv_firstByteRefusal (H := ops) (s := s0)
    (b := 0x80) hi hpos hshape hb0 hnw hne
  let s3 := { { s0 with cacheOn := parserCacheUsable s0 } with
    keyCache := keyCacheBegin s0.keyCache s0.n }
  let t := { s3 with refusal :=
    { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }
  have hrun' : parserRunSourceInv ops s0 = .error t .refused := by
    simpa [t, s3] using hrun
  have hsaw : t.sawHigh = false := rfl
  have hascii : env.policy.isAscii
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 450 = false := by
    decide
  have hcond : t.sawHigh = true ∨ env.policy.isAscii
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 450 =
      false := Or.inr hascii
  have hv : validUtf8Source ops.A env.utf8
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 450 t.mem =
      .noMemory t.mem := by
    unfold validUtf8Source
    have h64 : ¬ (450 ≤ 64) := by decide
    have hov : ¬ (2 ^ 64 ≤ validUtf8Total 450) := by decide
    have hstack : ¬ (validUtf8Total 450 ≤ 512) := by decide
    rw [if_neg h64, if_neg hov, if_neg hstack]
    have hAalloc : ops.A.alloc t.mem (validUtf8Total 450) = none := by
      change materializeInnerWitnessNoAlloc.alloc t.mem (validUtf8Total 450) = none
      rfl
    rw [hAalloc]
  have hval : materializeInnerParserExit env m0
      materializeInnerWitnessDoc 450 out = .fail .noMemory := by
    unfold materializeInnerParserExit
    dsimp only
    have hrunE : parserRunSourceInv ops
        (materializeInnerBaseState env m0 materializeInnerWitnessDoc 450) =
        .error t .refused := by
      simpa [s0] using hrun'
    rw [show env.ops = ops from rfl]
    rw [hrunE]
    dsimp only
    rw [if_pos hcond, hv]
  have hres : materializeInnerWitnessDefault (ByteString.literal
      (0x80 :: List.replicate 449 0x20)) materializeInnerWitnessNoAllocOps
      witnessesFallbackTinyOps materializeInnerWitnessUtf8Accept =
      materializeInnerWitnessDefault bs ops fallback utf8ok := rfl
  rw [hres, hdef, hval]
  unfold materializeInnerWitnessFailResult
  rfl

theorem materializeInnerWitness_ordinaryRefusal :
    rejectOfModel sinkReasonUnexpectedByte = 2 ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x5D])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusInvalid 2 0 := by
  refine ⟨materializeInnerWitness_rejectOf_unexpectedByte, ?_⟩
  let bs : Bytes := ByteString.literal [0x5D]
  let ops := materializeInnerWitnessFullOps
  let fallback := witnessesFallbackTinyOps
  let utf8ok := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8ok
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 1
  have hsize : bs.size = 1 := by simp [bs, ByteString.size_literal]
  have hbom : ¬ (bs.size ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    intro h; have := hsize; omega
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) bs.size = none := by decide
  have htiny : MaterializeInnerTinyCall fallback m0
      materializeInnerWitnessDoc 1 = (none, m0) := by
    unfold MaterializeInnerTinyCall materializeInnerTinyCall
    simp [fallback, witnessesFallbackTinyOps, hsize, tinyDocumentBytes]
  have hdef : materializeInnerWitnessDefault bs ops fallback utf8ok =
      materializeInnerParserExit env m0 materializeInnerWitnessDoc 1 out := by
    unfold materializeInnerWitnessDefault materializeInnerSource materializeInnerSourceEnv
      materializeInnerEnvOf materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom, hform]
    dsimp only
    simp [MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, fallback, witnessesFallbackTinyOps, hsize, m0, m, out,
      materializeInnerStatusOk, materializeInnerRejectNone, env,
      materializeInnerEnvOf, materializeInnerDefaultOutcomeOps]
  have hi : s0.i = 0 := rfl
  have hpos : 0 < s0.n := by decide
  have hshape : s0.n = s0.doc.size := by
    show 1 = (materializeInnerDocBytes materializeInnerWitnessDoc m0 1).size
    simp [materializeInnerDocBytes, ByteString.size_literal, List.length_map]
  have hb0 : s0.doc[0]? = some 0x5D := by decide
  have hnw : Zjson.ParserProof.Core.isWsSpace ((0x5D : UInt8)).toNat = false := by decide
  have hne : (0x5D : UInt8) ≠ 0x7B ∧ (0x5D : UInt8) ≠ 0x5B ∧
      (0x5D : UInt8) ≠ 0x22 ∧ (0x5D : UInt8) ≠ 0x2D ∧
      ¬ (0x30 ≤ (0x5D : UInt8) ∧ (0x5D : UInt8) ≤ 0x39) ∧
      (0x5D : UInt8) ≠ 0x74 ∧ (0x5D : UInt8) ≠ 0x66 ∧
      (0x5D : UInt8) ≠ 0x6E := by decide
  have hrun := parserRunSourceInv_firstByteRefusal (H := ops) (s := s0)
    (b := 0x5D) hi hpos hshape hb0 hnw hne
  let s3 := { { s0 with cacheOn := parserCacheUsable s0 } with
    keyCache := keyCacheBegin s0.keyCache s0.n }
  let t := { s3 with refusal :=
    { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }
  have hrun' : parserRunSourceInv ops s0 = .error t .refused := by
    simpa [t, s3] using hrun
  have hsaw : t.sawHigh = false := rfl
  have hisascii : env.policy.isAscii
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 1 = true := by
    decide
  have hcond : ¬ (t.sawHigh = true ∨
      env.policy.isAscii
        (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 1 =
        false) := by simp [hsaw, hisascii]
  let mOut := materializeInnerWriteOutcome m0 out
    materializeInnerStatusInvalid 2 0
  let d := FusedDeinitDenotes mOut t.snk
  have hval : materializeInnerParserExit env m0
      materializeInnerWitnessDoc 1 out =
      .value none d.2 d.1 none materializeInnerStatusInvalid 2 0 := by
    unfold materializeInnerParserExit
    dsimp only
    have hrunE : parserRunSourceInv ops
        (materializeInnerBaseState env m0 materializeInnerWitnessDoc 1) =
        .error t .refused := by
      simpa [s0] using hrun'
    rw [show env.ops = ops from rfl]
    rw [hrunE]
    dsimp only
    simp only [hcond, if_false]
    unfold materializeInnerRefusalMapping
    rw [if_neg (by decide : ¬ t.refusal.depth = true)]
    unfold materializeInnerExitRefusal
    simp [env, materializeInnerEnvOf, materializeInnerDefaultPolicyOps,
      materializeInnerDefaultOutcomeOps, materializeInnerBaseState,
      materializeInnerWitness_rejectOf_unexpectedByte, t, s3, s0, m0, mOut, d]
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF :=
    materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hc0 : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hprot0 : M1ProtectedCell out.alloc m0 t.snk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hne := materializeInnerWriteOutcome_cells_ne_none
        (m := m) (outDesc := out) (status := 0) (reason := 0)
        (offset := 0) hc0
      simpa [m0] using hne
    · intro p hp
      have hp0 : t.snk.stackPtr = none := rfl
      rw [hp0] at hp
      cases hp
    · intro p hp
      have hp0 : t.snk.cachePtr = none := rfl
      rw [hp0] at hp
      cases hp
    · intro p hp
      have hp0 : t.snk.base.scratch.ptr = none := rfl
      rw [hp0] at hp
      cases hp
  have hread := materializeInnerRefusalExit_readbacks hm0wf hprot0
    (status := materializeInnerStatusInvalid) (reason := 2) (offset := 0)
    (by decide) (by decide) (by decide)
  change d.2.WF ∧
    materializeInnerOutcomeField d.2 out 0 = materializeInnerStatusInvalid ∧
    materializeInnerOutcomeField d.2 out 8 = 2 ∧
    materializeInnerOutcomeField d.2 out 16 = 0 at hread
  obtain ⟨hdwf, hf0, hf8, hf16⟩ := hread
  rw [show materializeInnerWitnessDefault (ByteString.literal [0x5D])
      materializeInnerWitnessFullOps witnessesFallbackTinyOps
      materializeInnerWitnessUtf8Accept = materializeInnerWitnessDefault bs ops fallback utf8ok from rfl]
  rw [hdef, hval]
  unfold materializeInnerWitnessValueResult
  refine ⟨rfl, rfl, rfl, hdwf, hf0, hf8, hf16, ?_, ?_⟩
  · intro h
    exact absurd h (by decide)
  · intro _
    rfl

private theorem parserSkipWs_snk_eq (s : ParserState) :
    (parserSkipWs s).snk = s.snk := (parserSkipWs_frame s).2.2.1

private theorem parserSkipWs_mem_eq (s : ParserState) :
    (parserSkipWs s).mem = s.mem := (parserSkipWs_frame s).2.2.2.1

private theorem parserSkipWs_sawHigh_eq (s : ParserState) :
    (parserSkipWs s).sawHigh = s.sawHigh := (parserSkipWs_frame s).2.2.2.2.1

private theorem materializeInnerWitness_docByte (bs : Bytes) (i : Nat) :
    materializeInnerDocumentBytes materializeInnerWitnessDoc
      (materializeInnerWriteOutcome (materializeInnerWitnessMem bs)
        materializeInnerWitnessOutDesc 0 0 0) i = (bs[i]?).getD 0 := by
  simp [materializeInnerDocumentBytes, materializeInnerWriteOutcome,
    materializeInnerOutcomeFieldWrite, materializeInnerWitnessMem,
    materializeInnerWitnessDocCell, materializeInnerWitnessDoc,
    materializeInnerWitnessOutDesc, Mem.setCell]

private theorem materializeInnerWitness_nestedDoc_prefix (i : Nat) (hi : i < 1026) :
    materializeInnerDocumentBytes materializeInnerWitnessDoc
      (materializeInnerWriteOutcome
        (materializeInnerWitnessMem (ModelFused.nestedDoc 1025))
        materializeInnerWitnessOutDesc 0 0 0) i = 0x5B := by
  rw [materializeInnerWitness_docByte]
  have h := ModelFused.tower_get_open 1026 i 1026 (by omega)
  rw [show ModelFused.nestedDoc 1025 = ModelFused.tower 1026 1026 from
    ModelFused.nestedDoc_eq_tower 1025, h]
  rfl

private theorem isAsciiRange_eq_true_of_bound (pbytes : Nat → UInt8)
    (start len : Nat)
    (h : ∀ j, j < len -> (pbytes (start + j)).toNat < 0x80) :
    isAsciiRange pbytes start len = true := by
  unfold isAsciiRange
  rw [List.all_eq_true]
  intro j hj
  have hjlt : j < len := by simpa using hj
  simp [isAsciiByte, h j hjlt]

private theorem materializeInnerWitness_nestedDoc_isAscii :
    let bs := ModelFused.nestedDoc 1025
    let m0 := materializeInnerWriteOutcome
      (materializeInnerWitnessMem bs)
      materializeInnerWitnessOutDesc 0 0 0
    isAsciiModel (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 2052 = true := by
  intro bs m0
  unfold isAsciiModel
  apply isAsciiRange_eq_true_of_bound
  intro j hj
  have hj2052 : j < 2052 := by simpa using hj
  have hdoc : materializeInnerDocumentBytes materializeInnerWitnessDoc m0 j =
      (bs[j]?).getD 0 := by
    simpa [bs, m0] using materializeInnerWitness_docByte bs j
  rw [show (0 : Nat) + j = j by omega, hdoc]
  by_cases hopen : j < 1026
  · have hbyte : bs[j]? = some 0x5B := by
      have h := ModelFused.tower_get_open 1026 j 1026 (by omega)
      simpa [bs, ModelFused.nestedDoc_eq_tower 1025] using h
    rw [hbyte]
    decide
  · have hbyte : bs[j]? = some 0x5D := by
      have h := ModelFused.tower_get_close 1026 (j - 1026) 1026 (by omega)
      have hidx : 1026 + (j - 1026) = j := by omega
      simpa [bs, ModelFused.nestedDoc_eq_tower 1025, hidx] using h
    rw [hbyte]
    decide

private theorem materializeInnerWitness_depth_parserRun
    (s : ParserState)
    (hbyte : ∀ i, i < 1026 -> s.doc[i]? = some 0x5B)
    (hn : s.n = 2052) (hsize : s.doc.size = 2052)
    (hi : s.i = 0)
    (hstack : s.snk.base.refs.stack = [])
    (hframes : s.snk.base.frames = []) :
    parserRunSourceInv materializeInnerWitnessFullOps s =
      .error (c18DepthErr
        { s with
          cacheOn := parserCacheUsable s
          keyCache := keyCacheBegin s.keyCache s.n }) .refused := by
  let s1 : ParserState :=
    { s with
      cacheOn := parserCacheUsable s
      keyCache := keyCacheBegin s.keyCache s.n }
  have hnw0 : Zjson.ParserProof.Core.isWsSpace ((s1.doc[s1.i]?).getD 0).toNat = false := by
    have hb0 : s1.doc[s1.i]? = some 0x5B := by
      simpa [s1, hi] using hbyte 0 (by decide)
    rw [hb0]
    decide
  have hs1 : parserRunInitInv s = s1 := by
    unfold parserRunInitInv
    dsimp only
    exact parserSkipWs_eq_of_nonws_state (s := s1)
      (by simp [s1, hi, hn])
      (by simp [s1, hn, hsize])
      hnw0
  have hbyte1 : ∀ i, i < 1026 -> s1.doc[i]? = some 0x5B := by
    simpa [s1] using hbyte
  have hn1 : s1.n = 2052 := by simpa [s1] using hn
  have hsize1 : s1.doc.size = 2052 := by simpa [s1] using hsize
  have hi1 : s1.i = 0 := by simpa [s1] using hi
  have hstack1 : s1.snk.base.refs.stack = [] := by simpa [s1] using hstack
  have hframes1 : s1.snk.base.frames = [] := by simpa [s1] using hframes
  have hbase0 : c18DepthState s1 0 = s1 :=
    c18DepthState_zero_eq (base := s1) hi1 hframes1
  have haux := c18DepthAuxRefuse (base := s1) hbyte1 hn1 hsize1 hstack1 hbase0
  have haux' : parseArrayAuxInv materializeInnerWitnessFullOps 4106 0 s1 =
      .error (c18DepthErr s1) .refused := by
    simpa [materializeInnerWitnessFullOps] using haux
  have hb0 : s1.doc[0]? = some 0x5B := by
    simpa [s1] using hbyte 0 (by decide)
  have hb1 : s1.doc[1]? = some 0x5B := by
    simpa [s1] using hbyte 1 (by decide)
  have hval : parseValueHereSourceInv materializeInnerWitnessFullOps 0 s1 =
      .error (c18DepthErr s1) .refused := by
    simp [parseValueHereSourceInv, parseValueHereAuxInv, hi1, hn1,
      hb0, hb1, sinkMaxDepth, haux']
  simp [parserRunSourceInv, hs1, hval, s1]

private theorem materializeInnerWitness_depth_parserRun_at
    (env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv) (m0 : Mem)
    (hpref : ∀ i, i < 1026 ->
      materializeInnerDocumentBytes materializeInnerWitnessDoc m0 i = 0x5B) :
    let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2052
    parserRunSourceInv materializeInnerWitnessFullOps s0 =
      .error (c18DepthErr (parserRunInitInv s0)) .refused := by
  intro s0
  have hbyte : ∀ i, i < 1026 -> s0.doc[i]? = some 0x5B := by
    intro i hi
    have hi2052 : i < 2052 := by omega
    have hb := hpref i hi
    have hdoc : s0.doc = ByteString.literal
        ((List.range 2052).map (fun j =>
          materializeInnerDocumentBytes materializeInnerWitnessDoc m0 j)) := rfl
    rw [hdoc, ByteString.getElem?_literal]
    simp [List.getElem?_map, List.getElem?_range, hi2052, hb]
  have hn : s0.n = 2052 := rfl
  have hsize : s0.doc.size = 2052 := by
    simp [s0, materializeInnerBaseState, materializeInnerDocBytes,
      ByteString.size_literal]
  have hi0 : s0.i = 0 := rfl
  have hstack : s0.snk.base.refs.stack = [] := by
    simp [s0, materializeInnerBaseState, materializeInnerSnkStart,
      FusedInitDenotes]
  have hframes : s0.snk.base.frames = [] := by
    simp [s0, materializeInnerBaseState, materializeInnerSnkStart,
      FusedInitDenotes]
  exact materializeInnerWitness_depth_parserRun s0 hbyte hn hsize hi0
    hstack hframes

private theorem materializeInnerWitness_depth_parserRun_materialized :
    let bs := ModelFused.nestedDoc 1025
    let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
      materializeInnerEnvOf sampleSingletons m1Alloc dictEnv
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept
    let m0 := materializeInnerWriteOutcome
      (materializeInnerWitnessMem bs) materializeInnerWitnessOutDesc 0 0 0
    let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2052
    parserRunSourceInv materializeInnerWitnessFullOps s0 =
      .error (c18DepthErr (parserRunInitInv s0)) .refused := by
  intro bs env m0 s0
  have hpref : ∀ i, i < 1026 ->
      materializeInnerDocumentBytes materializeInnerWitnessDoc m0 i = 0x5B := by
    intro i hi
    simpa [bs, m0] using materializeInnerWitness_nestedDoc_prefix i hi
  simpa [bs, env, m0, s0]
    using materializeInnerWitness_depth_parserRun_at env m0 hpref

private theorem materializeInnerWitness_depth_protected
    (env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv)
    (m0 : Mem)
    (hne : m0.cells materializeInnerWitnessOutDesc.alloc ≠ none) :
    M1ProtectedCell materializeInnerWitnessOutDesc.alloc m0
      (c18DepthErr (parserRunInitInv
        (materializeInnerBaseState env m0 materializeInnerWitnessDoc 2052))).snk := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [c18DepthErr, c18DepthState, parserRunInitInv, materializeInnerBaseState,
      materializeInnerSnkStart, FusedInitDenotes, parserSkipWs_snk_eq,
      parserSkipWs_mem_eq] using hne
  · intro p hp
    simp [c18DepthErr, c18DepthState, parserRunInitInv, materializeInnerBaseState,
      materializeInnerSnkStart, FusedInitDenotes, parserSkipWs_snk_eq] at hp
  · intro p hp
    simp [c18DepthErr, c18DepthState, parserRunInitInv, materializeInnerBaseState,
      materializeInnerSnkStart, FusedInitDenotes, parserSkipWs_snk_eq] at hp
  · intro p hp
    simp [c18DepthErr, c18DepthState, parserRunInitInv, materializeInnerBaseState,
      materializeInnerSnkStart, FusedInitDenotes, parserSkipWs_snk_eq,
      ScratchState.empty] at hp

private theorem materializeInnerWitness_depth_parserExit
    (m0 : Mem)
    (hpref : ∀ i, i < 1026 ->
      materializeInnerDocumentBytes materializeInnerWitnessDoc m0 i = 0x5B)
    (hascii : isAsciiModel
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 2052 = true) :
    let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
      materializeInnerEnvOf sampleSingletons m1Alloc dictEnv
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept
    let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2052
    let t := c18DepthErr (parserRunInitInv s0)
    let m1 := materializeInnerOutcomeFieldWrite m0
      materializeInnerWitnessOutDesc 0 materializeInnerStatusDepthExceeded
    let m2 := materializeInnerOutcomeFieldWrite m1
      materializeInnerWitnessOutDesc 16 1024
    let d := FusedDeinitDenotes m2 t.snk
    materializeInnerParserExit env m0 materializeInnerWitnessDoc 2052
        materializeInnerWitnessOutDesc =
      .value none d.2 d.1 none materializeInnerStatusDepthExceeded 0 1024 := by
  intro env s0 t m1 m2 d
  have hrun0 := materializeInnerWitness_depth_parserRun_at env m0 hpref
  have hrun : parserRunSourceInv env.ops s0 = .error t .refused := by
    simpa [env, s0, t, materializeInnerEnvOf] using hrun0
  have hrun' : parserRunSourceInv env.ops
      (materializeInnerBaseState env m0 materializeInnerWitnessDoc 2052) =
      .error t .refused := by
    simpa [s0] using hrun
  have hsaw : t.sawHigh = false := by
    simp [t, c18DepthErr, c18DepthState, parserRunInitInv,
      s0, materializeInnerBaseState, materializeInnerSnkStart,
      FusedInitDenotes, parserSkipWs_sawHigh_eq]
  have hmem : t.mem = m0 := by
    simp [t, c18DepthErr, c18DepthState, parserRunInitInv,
      s0, materializeInnerBaseState, parserSkipWs_mem_eq]
  have hascii' : env.policy.isAscii
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 2052 = true := by
    simpa [env, materializeInnerEnvOf, materializeInnerDefaultPolicyOps] using hascii
  have hcond : ¬ (t.sawHigh = true ∨
      env.policy.isAscii
        (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 2052 = false) := by
    simp [hsaw, hascii']
  have hdepth : t.refusal.depth = true := by
    simp [t, c18DepthErr]
  have hoff : t.refusal.offset = 1024 := by
    simp [t, c18DepthErr]
  unfold materializeInnerParserExit
  dsimp only
  rw [hrun']
  dsimp only
  rw [if_neg hcond]
  unfold materializeInnerRefusalMapping
  rw [if_pos hdepth]
  unfold materializeInnerExitDepthRefusal
  rw [hmem, hoff]
  simp [env, materializeInnerEnvOf, materializeInnerDefaultOutcomeOps,
    m1, m2, d]

private theorem FusedPushDenotes_opened_inline {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {o : ObjId}
    (hfr : st.base.frames ≠ [])
    (hcap : ¬ st.base.refs.stack.length < st.base.stackCap)
    (hon : st.base.onHeap = false)
    (hneed : st.base.refs.stack.length + 1 ≤ fusedInlineNodes) :
    FusedPushDenotes A E m st (some o) =
      .ok ((ensureInlineState st).pushStack (some o))
        (writeStackSlotMem (ensureInlineState st) m st.base.refs.stack.length) := by
  unfold FusedPushDenotes
  rw [if_neg hfr, if_neg hcap]
  unfold FusedEnsureDenotes
  have hnot : ¬ (st.base.refs.stack.length + 1 ≤ st.base.stackCap) := by omega
  rw [if_neg hnot, if_pos ⟨hon, hneed⟩]

private theorem materializeInnerOccursLeCons (a x : ObjId) (l : List ObjId) :
    l.occurs x ≤ (a :: l).occurs x := by
  rw [List.occurs_cons]
  by_cases h : a = x <;> simp [h]

private theorem materializeInnerErrRefsAlloc (s : Invocation) (o : ObjId)
    (obj : PyObject) :
    (s.alloc o obj).errRefs = s.errRefs := by
  simp [Invocation.alloc, Invocation.errRefs]

private theorem materializeInnerNotMemErrRefs {S : Singletons}
    {inv : Invocation} (hms : Invocation.MultiSafe S inv) {o : ObjId}
    (hfresh : o ∉ inv.heap.objects) : o ∉ inv.errRefs := by
  intro hmem
  have hlive := Invocation.errRefs_live_of_exceptionRefsLive hms.2.1 o hmem
  unfold Heap.live at hlive
  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
  simp at hlive

private theorem materializeInnerNotMemKeyCache {S : Singletons}
    {inv : Invocation} {kc : GlobalKeyCache} (hv : KeyCacheValid S kc inv)
    {o : ObjId} (hfresh : o ∉ inv.heap.objects) : o ∉ kc.ids := by
  intro hmem
  have hlive := hv.live o hmem
  unfold Heap.live at hlive
  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
  simp at hlive

private theorem parserNewSignedOk_exists_of_base {s : ParserState} {v : Int}
    (hinv : ParserInv sampleSingletons s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false) :
    ∃ s' o, ParserNewSignedOk sampleSingletons dictEnv s s' o v := by
  obtain ⟨o, hfresh, hown, hbor⟩ := exists_fresh_objId s.snk.base.refs.inv
  let obj : PyObject := .int (PyLong.ofInt v)
  let inv' : Invocation := s.snk.base.refs.inv.alloc o obj
  let s' : ParserState :=
    { s with
      snk := { s.snk with
        base := { s.snk.base with
          refs := { s.snk.base.refs with inv := inv' } } } }
  have hden : newSignedDenotes dictEnv s.snk.base.refs.inv v (.newRef o) inv' := by
    left
    refine ⟨[], ?_⟩
    unfold longFromLongLong
    refine ⟨?_, rfl⟩
    exact ⟨o, rfl, hfresh, hown, hbor, rfl⟩
  have hm := newSigned_denotation_multiSafe (S := sampleSingletons)
    (E := dictEnv) hinv.dom.valid.1.1 hden
  have hms : Invocation.MultiSafe sampleSingletons inv' := hm.1
  have hcell : CellIs inv' o (.int (PyLong.ofInt v)) := by
    refine ⟨{ obj := obj, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact materializeInnerAllocLookupSelf hfresh
  have hownedEq : inv'.owned = o :: s.snk.base.refs.inv.owned := rfl
  have herr : o ∉ inv'.errRefs := by
    rw [materializeInnerErrRefsAlloc]
    exact materializeInnerNotMemErrRefs hinv.dom.valid.1.1 hfresh
  have hkFresh : o ∉ s.keyCache.ids :=
    materializeInnerNotMemKeyCache hinv.keyCacheValid hfresh
  have hkFresh' : o ∉ s'.keyCache.ids := by
    simpa [s'] using hkFresh
  have hslack : s'.snk.trackedOccurs o + 1 ≤ inv'.owned.occurs o := by
    have htr : s'.snk.trackedOccurs o = s.snk.trackedOccurs o := by
      exact parserDom_trackedOccurs_eq_of_stack_root_key rfl rfl rfl
    have hzero := List.occurs_eq_zero_of_not_mem hkFresh
    have hcomb := hinv.combinedOwned o
    change s.snk.trackedOccurs o + 1 ≤
      (o :: s.snk.base.refs.inv.owned).occurs o
    rw [List.occurs_cons, if_pos rfl]
    omega
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_only (S := sampleSingletons) (s := s) (o := o)
      (obj := obj) hinv hscratch hkcNone honHeap hms
  have hframe : DomNewCallFrame s s' inv' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hheapPres : ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv := by
    intro x c hx
    refine ⟨c, ?_, rfl⟩
    change inv'.heap.lookup x = some c
    unfold inv' Invocation.alloc
    exact Heap.lookup_append_of_some hx _
  refine ⟨s', o, ?_⟩
  exact ⟨hden, hms, hcell, hownedEq, herr, by simpa [s'] using hslack,
    hkFresh', hinv', hframe, hfresh, hheapPres⟩

private theorem materializeInnerWitness_badTape_parserRun
    (s : ParserState)
    (hdoc : s.doc = ByteString.literal [0x5B, 0x31, 0x5D])
    (hn : s.n = 3) (hi : s.i = 0)
    (hframes : s.snk.base.frames = []) :
    ∃ t, parserRunSourceInv witnessInvOps s = .error t .badTape := by
  have hb0 : (ByteString.literal [0x5B, 0x31, 0x5D])[0] = 0x5B := by
    decide
  have hb1 : (ByteString.literal [0x5B, 0x31, 0x5D])[1] = 0x31 := by
    decide
  have hb2 : (ByteString.literal [0x5B, 0x31, 0x5D])[2] = 0x5D := by
    decide
  have hnw91 : Zjson.ParserProof.Core.isWsSpace 91 = false := by
    decide
  have hnw49 : Zjson.ParserProof.Core.isWsSpace 49 = false := by
    decide
  let s1 : ParserState :=
    { s with
      cacheOn := parserCacheUsable s
      keyCache := keyCacheBegin s.keyCache s.n }
  let sOpen : ParserState := { s1 with i := 1 }
  let base' : FusedBuilderState :=
    { s.snk.base with
      frames := s.snk.base.frames ++
        [{ isObject := false
           start := s.snk.base.refs.stack.length
           failed := false }] }
  let sBegin : ParserState :=
    { sOpen with snk := { s.snk with base := base' } }
  let sNum : ParserState := { sBegin with i := 2 }
  let t : ParserState := { sBegin with i := 3 }
  have hs1 : parserRunInitInv s = s1 := by
    unfold parserRunInitInv
    dsimp only
    exact parserSkipWs_eq_of_nonws_state (s := s1)
      (by simp [s1, hi, hn])
      (by simp [s1, hn, hdoc, ByteString.size_literal])
      (by simp [s1, hdoc, hi, hb0, ByteString.getElem?_literal, hnw91])
  have hopen : openState s1 = sOpen := by
    unfold openState sOpen
    rw [show s1.i = 0 from by simp [s1, hi]]
    exact parserSkipWs_eq_of_nonws_state (s := { s1 with i := 1 })
      (by simp [s1, hn])
      (by simp [s1, hn, hdoc, ByteString.size_literal])
      (by simp [s1, hdoc, hi, hb1, ByteString.getElem?_literal, hnw49])
  have hnotempty : ¬ (sOpen.i < sOpen.n ∧
      sOpen.doc[sOpen.i]? = some 0x5D) := by
    simp [sOpen, s1, hn, hdoc, ByteString.getElem?_literal, hb1]
  have hbegin : sinkBeginCall false sOpen = (sBegin, .ok ()) := by
    simp [sinkBeginCall, FusedBeginDenotes, sBegin, sOpen, s1, base',
      hframes, maxFrames]
  have hval : parseValueHereSourceInv witnessInvOps 0 s1 =
      parseArrayAuxInv witnessInvOps 8 0 s1 := by
    simp [parseValueHereSourceInv, parseValueHereAuxInv, s1, hi, hn,
      hdoc, ByteString.getElem?_literal, hb0, hb1, hb2, sinkMaxDepth]
  have hstepA : parseArrayAuxInv witnessInvOps 8 0 s1 =
      parseArrayLoopInv witnessInvOps 7 0 sBegin := by
    exact parseArrayAuxInv_step (H := witnessInvOps) (f := 7) (depth := 0)
      (s := s1) (s1 := sOpen) (s2 := sBegin) hopen hnotempty hbegin
  have hafter : arrayAfterValueInv witnessInvOps 6 0 sBegin 0x31 =
      .ok sNum := by
    simp [arrayAfterValueInv, witnessInvOps, witnessOps, witnessStep,
      sNum, sBegin, sOpen, s1, hi, hn]
  have htail : arrayTailChoiceInv witnessInvOps sNum =
      .finish (.error t .badTape) := by
    simp [arrayTailChoiceInv, witnessInvOps, witnessOps, applyEndResult,
      ScanError.ofFail, t, sNum, sBegin, sOpen, s1, base', hdoc, hn, hi,
      hframes, ByteString.getElem?_literal, hb2]
  have hloop : parseArrayLoopInv witnessInvOps 7 0 sBegin =
      .error t .badTape := by
    rw [parseArrayLoopInv_step (H := witnessInvOps) (f := 6) (depth := 0)
      (s := sBegin) (lead := 0x31) (by simp [sBegin, sOpen, s1, hi, hn])
      (by simp [sBegin, sOpen, s1, hdoc, hi, hb1, ByteString.getElem?_literal])]
    rw [hafter]
    dsimp only
    rw [htail]
  refine ⟨t, ?_⟩
  rw [parserRunSourceInv, hs1, hval, hstepA, hloop]

theorem materializeInnerWitness_badTape :
    materializeInnerWitnessFailResult
      (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x31, 0x5D])
        witnessInvOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      .badTape := by
  let bs : Bytes := ByteString.literal [0x5B, 0x31, 0x5D]
  let ops := witnessInvOps
  let fallback := witnessesFallbackTinyOps
  let utf8ok := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8ok
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 3
  have hdoc : s0.doc = ByteString.literal [0x5B, 0x31, 0x5D] := by
    decide
  have hn : s0.n = 3 := rfl
  have hi : s0.i = 0 := rfl
  have hframes : s0.snk.base.frames = [] := rfl
  obtain ⟨t, hrun⟩ :=
    materializeInnerWitness_badTape_parserRun s0 hdoc hn hi hframes
  have hbom : ¬ (ByteArray.size bs ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    decide
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) (ByteArray.size bs) = none := by
    decide
  have hdef : materializeInnerWitnessDefault bs ops fallback utf8ok =
      materializeInnerParserExit env m0 materializeInnerWitnessDoc 3 out := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom, hform]
    dsimp only
    simp [bs, MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, fallback, witnessesFallbackTinyOps,
      env, materializeInnerEnvOf, m, out, m0, materializeInnerStatusOk,
      materializeInnerRejectNone, materializeInnerWitnessMem,
      materializeInnerWitnessOutDesc, materializeInnerDefaultOutcomeOps]
  have hval : materializeInnerParserExit env m0
      materializeInnerWitnessDoc 3 out = .fail .badTape := by
    unfold materializeInnerParserExit
    dsimp only
    have hrun' : parserRunSourceInv env.ops
        (materializeInnerBaseState env m0 materializeInnerWitnessDoc 3) =
        .error t .badTape := by
      simpa [env, materializeInnerEnvOf, ops, s0, m0, m, out, bs]
        using hrun
    rw [hrun']
  unfold materializeInnerWitnessFailResult
  rw [hdef, hval]

private theorem materializeInnerWitness_numberOne_numDen :
    ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31])) (.int (PyLong.ofInt 1)) := by
  refine ParserNumberObjectDenotes.signed
    (lex := ByteString.literal [0x31]) (v := 1) ?_ ?_ ?_
  · intro hEq
    have hlen : (ByteString.literal [0x31]).length = 1 := by decide
    rw [hEq] at hlen
    have hzero : (ByteString.empty : Bytes).length = 0 := rfl
    rw [hzero] at hlen
    omega
  · have hparse : parseDecimalLong ([0x31] ++ [0]) = .ok 1 := by decide
    simpa [ByteString.literal_toList] using hparse
  · decide

/-- Self-contained materialized fast-signed-number construction and push: on a
state with the empty scratch/key-cache/on-heap inline receiver shape and an
open frame whose inline stack needs one slot, a fast integer token constructs
the source `PyLong` through the base-invocation signed constructor and pushes
it inline. -/
private theorem materializeInnerWitness_fastSignedNumber_ok
    {s : ParserState} {lex : Bytes} {v : Int} {stop : Nat}
    (hinv : ParserInv sampleSingletons s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hstackPtr : s.snk.stackPtr = none)
    (hcachePtr : s.snk.cachePtr = none)
    (hframes : s.snk.base.frames ≠ [])
    (hcap : ¬ s.snk.base.refs.stack.length < s.snk.base.stackCap)
    (hneed : s.snk.base.refs.stack.length + 1 ≤ fusedInlineNodes)
    (hfastKind : (fastNumberAtSource s.doc s.n s.i).kind = .integer)
    (hfastEnd : (fastNumberAtSource s.doc s.n s.i).end = stop)
    (hfastVal : (fastNumberAtSource s.doc s.n s.i).ival = v)
    (hstop : stop ≤ s.n)
    (hnum : ParserNumberObjectDenotes (.number lex) (.int (PyLong.ofInt v))) :
    ∃ (t : ParserState) (o : ObjId),
      (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
          .ok t ∧
      ParserInv sampleSingletons t ∧
      t.i = stop ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.refusal = s.refusal ∧
      t.snk.base.pending = s.snk.base.pending ∧
      t.snk.base.frames = s.snk.base.frames ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.refs.stack = s.snk.base.refs.stack ++ [some o] ∧
      t.snk.base.stackCap = fusedInlineNodes ∧
      t.mem = s.mem ∧
      t.snk.stackPtr = s.snk.stackPtr ∧
      t.snk.cachePtr = s.snk.cachePtr ∧
      t.snk.base.scratch = s.snk.base.scratch ∧
      t.snk.base.keyCache = s.snk.base.keyCache ∧
      t.snk.base.onHeap = s.snk.base.onHeap ∧
      ParserRootSlot t.snk (some o) ∧
      ParserValueDenotes sampleSingletons t.mem t.snk (some o) (.number lex) := by
  let st1 : ParserState := { s with i := stop }
  have hinv1 : ParserInv sampleSingletons st1 :=
    parserInv_of_set_i (S := sampleSingletons) (s := s) (i := stop) hinv hstop
  have hscratch1 : st1.snk.base.scratch = ScratchState.empty := by
    simpa [st1] using hscratch
  have hkc1 : st1.snk.base.keyCache = none := by
    simpa [st1] using hkcNone
  have hon1 : st1.snk.base.onHeap = false := by
    simpa [st1] using honHeap
  obtain ⟨s0, o0, hOk⟩ :=
    parserNewSignedOk_exists_of_base (s := st1) (v := v) hinv1 hscratch1 hkc1 hon1
  have hex : ∃ p : ParserState × ObjId,
      ParserNewSignedOk sampleSingletons dictEnv st1 p.1 p.2 v :=
    ⟨(s0, o0), hOk⟩
  obtain ⟨p, hsel, hp⟩ :=
    selectNewSigned_eq_ok_of_exists (S := sampleSingletons) (E := dictEnv)
      (s := st1) (v := v) hex
  rcases hp with ⟨hden, hms, hcell, howned, herrO, hslackO, hkcO, hinvP,
    hframe, _, _⟩
  have hpStackPtr : p.1.snk.stackPtr = none := by
    rw [hframe.stackPtr_eq]
    simpa [st1] using hstackPtr
  have hpCachePtr : p.1.snk.cachePtr = none := by
    rw [hframe.cachePtr_eq]
    simpa [st1] using hcachePtr
  have hpFramesNe : p.1.snk.base.frames ≠ [] := by
    rw [hframe.frames_eq]
    simpa [st1] using hframes
  have hpCap : ¬ p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rw [hframe.refsStack_eq, hframe.stackCap_eq]
    simpa [st1] using hcap
  have hpOn : p.1.snk.base.onHeap = false := by
    rw [hframe.onHeap_eq]
    simpa [st1] using honHeap
  have hpNeed : p.1.snk.base.refs.stack.length + 1 ≤ fusedInlineNodes := by
    rw [hframe.refsStack_eq]
    simpa [st1] using hneed
  have hpush := FusedPushDenotes_opened_inline
    (A := m1Alloc) (E := dictEnv)
    (m := p.1.mem) (st := p.1.snk) (o := p.2)
    hpFramesNe hpCap hpOn hpNeed
  have hestack : (ensureInlineState p.1.snk).stackPtr = none := by
    simpa [ensureInlineState] using hpStackPtr
  have hwrite : writeStackSlotMem (ensureInlineState p.1.snk) p.1.mem
      p.1.snk.base.refs.stack.length = p.1.mem := by
    simp [writeStackSlotMem, hestack]
  have hpushB : FusedPushBuiltDenotes m1Alloc dictEnv p.1.mem p.1.snk (.ok p.2) =
      .ok ((ensureInlineState p.1.snk).pushStack (some p.2)) p.1.mem := by
    simpa [FusedPushBuiltDenotes, hwrite] using hpush
  have hcall' : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) =
      ({ p.1 with
          snk := (ensureInlineState p.1.snk).pushStack (some p.2)
          mem := p.1.mem }, .ok ()) := by
    simp [sinkPushBuiltCall, hpushB]
  let t : ParserState :=
    { p.1 with
        snk := (ensureInlineState p.1.snk).pushStack (some p.2)
        mem := p.1.mem }
  have hcall : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) = (t, .ok ()) := by
    simpa [t] using hcall'
  have hsel' : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
      { s with i := stop } v = .ok (p.1, p.2) := by
    simpa [sourceNumberEffects, st1] using hsel
  have hparse : (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
      .ok t := by
    simp only [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter]
    unfold parseNumberSource
    dsimp only
    rw [hfastKind]
    dsimp only
    rw [hfastEnd, hfastVal]
    change parserNumberFinishConstruction
      (sourceNumberEffects sampleSingletons m1Alloc dictEnv)
      { s with i := stop }
      ((sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
        { s with i := stop } v) = .ok t
    rw [hsel']
    simp [parserNumberFinishConstruction, parserNumberPushBuiltOutcome,
      sourceNumberEffects, hcall]
  have ht_i : t.i = stop := by
    show p.1.i = stop
    rw [hframe.i_eq]
  have ht_doc : t.doc = s.doc := by
    show p.1.doc = s.doc
    rw [hframe.doc_eq]
  have ht_n : t.n = s.n := by
    show p.1.n = s.n
    rw [hframe.n_eq]
  have ht_ref : t.refusal = s.refusal := by
    show p.1.refusal = s.refusal
    rw [hframe.refusal_eq]
  have ht_pend : t.snk.base.pending = s.snk.base.pending := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.pending_eq, st1]
  have ht_frames : t.snk.base.frames = s.snk.base.frames := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.frames_eq, st1]
  have ht_root : t.snk.base.refs.root = s.snk.base.refs.root := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.refsRoot_eq, st1]
  have ht_stack : t.snk.base.refs.stack = s.snk.base.refs.stack ++ [some p.2] := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.refsStack_eq, st1]
  have ht_cap : t.snk.base.stackCap = fusedInlineNodes := by
    simp [t, ensureInlineState, FusedDomState.pushStack]
  have ht_mem : t.mem = s.mem := by
    show p.1.mem = s.mem
    rw [hframe.mem_eq]
  have ht_stackPtr : t.snk.stackPtr = s.snk.stackPtr := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.stackPtr_eq, st1]
  have ht_cachePtr : t.snk.cachePtr = s.snk.cachePtr := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.cachePtr_eq, st1]
  have ht_scratch : t.snk.base.scratch = s.snk.base.scratch := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.scratch_eq, st1]
  have ht_key : t.snk.base.keyCache = s.snk.base.keyCache := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.keyCacheSlot_eq, st1]
  have ht_onHeap : t.snk.base.onHeap = s.snk.base.onHeap := by
    simp [t, ensureInlineState, FusedDomState.pushStack,
      hframe.onHeap_eq, st1]
  have herr' : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      x ∉ p.1.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact herrO
  have hslack' : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      p.1.snk.trackedOccurs x + 1 ≤
        p.1.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hslackO
  have hkc' : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      x ∉ p.1.keyCache.ids := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hkcO
  have hpushInv := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinvP (.ok p.2)
    herr' hslack' hkc'
  have hinvT : ParserInv sampleSingletons t := by
    have h := hpushInv.1
    rw [hcall] at h
    exact h
  have ht_framesNe : t.snk.base.frames ≠ [] := by
    rw [ht_frames]
    exact hframes
  have ht_rootSlot : ParserRootSlot t.snk (some p.2) := by
    rw [ParserRootSlot.stack ht_framesNe]
    rw [ht_stack]
    have hlast : (s.snk.base.refs.stack ++ [some p.2]).getLast? =
        some (some p.2) := by
      simp [List.getLast?_append]
    rw [hlast]
  have hcellT : CellIs t.snk.base.refs.inv p.2 (.int (PyLong.ofInt v)) := by
    have hinvEq : t.snk.base.refs.inv = p.1.snk.base.refs.inv := by
      simp [t, ensureInlineState, FusedDomState.pushStack]
    rw [hinvEq]
    exact hcell
  have hvalT : ParserValueDenotes sampleSingletons t.mem t.snk (some p.2)
      (.number lex) :=
    ParserValueDenotes.number (S := sampleSingletons) (m := t.mem)
      (st := t.snk) (o := p.2) (lex := lex) (py := .int (PyLong.ofInt v))
      hcellT hnum
  refine ⟨t, p.2, hparse, hinvT, ht_i, ht_doc, ht_n, ht_ref, ht_pend,
    ht_frames, ht_root, ht_stack, ht_cap, ht_mem, ht_stackPtr, ht_cachePtr,
    ht_scratch, ht_key, ht_onHeap, ht_rootSlot, hvalT⟩

/-- Successful array close on a single-frame array with no remaining rest
frames: returns the chosen close outcome, the emptied frame/stack state, the
rooted list id, and the unchanged memory/receiver pointers. -/
private theorem materializeInnerWitness_endArray_ok_state
    {m : Mem} {st : FusedDomState} {out : FusedEndResult}
    {rest : List FusedFrame} {f : FusedFrame}
    (hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv m st false out)
    (hsucc : FusedEndSuccessResult out)
    (hf : st.base.frames = rest ++ [f])
    (hobj : f.isObject = false) (hfailed : f.failed = false)
    (hstart : f.start = 0) (hrest : rest = [])
    (hpend : st.base.pending = none) (hroot : st.base.refs.root = none)
    (hcap : 0 < st.base.stackCap) :
    ∃ (st' : FusedDomState) (m' : Mem) (l : ObjId),
      out = .ok st' m' ∧
      st'.base.frames = [] ∧
      st'.base.refs.stack = [] ∧
      st'.base.refs.root = some l ∧
      st'.base.pending = none ∧
      st'.base.stackCap = st.base.stackCap ∧
      m' = m ∧
      st'.stackPtr = st.stackPtr ∧
      st'.cachePtr = st.cachePtr ∧
      st'.base.scratch = st.base.scratch ∧
      st'.base.keyCache = st.base.keyCache ∧
      st'.base.onHeap = st.base.onHeap := by
  classical
  cases hden with
  | depthBad hf0 =>
      have hlen := congrArg List.length (hf0.symm.trans hf)
      simp only [List.length_nil, List.length_append, List.length_singleton]
        at hlen
      omega
  | frameMismatch rest' f' hf' hne =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      exact (hne hobj).elim
  | oddObject rest' f' hf' hmatch hisObj hfailed' hodd =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hisObj
      cases hisObj
  | frameFailed rest' f' hf' hmatch hfailed' hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hfailed] at hfailed'
      cases hfailed'
  | listOk rest' f' l t hf' hobj' hisObj' hfailed' hbuild =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      let pre := fusedBuildPre (popLastFrame st) t f.start
      have hpre_frames : pre.base.frames = [] := by
        change (fusedBuildPre (popLastFrame st) t f.start).base.frames = []
        rw [fusedBuildPre_frames, popLastFrame_of_split hf, hrest]
      have hpush : FusedPushDenotes m1Alloc dictEnv m pre (some l) =
          .ok (pre.setRoot (some l)) m := by
        unfold FusedPushDenotes
        rw [if_pos hpre_frames]
      refine ⟨pre.setRoot (some l), m, l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · have h := congrArg FusedEndResult.ofPush hpush
        simpa [FusedEndResult.ofPush, pre] using h
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf, hrest,
          FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf, hstart,
          FusedDomState.setRoot]
      · simp [FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf, hpend,
          FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf,
          FusedDomState.setRoot]
      · rfl
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf,
          FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf,
          FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf,
          FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf,
          FusedDomState.setRoot]
      · simp [pre, fusedBuildPre, popLastFrame_of_split hf,
          FusedDomState.setRoot]
  | listFail rest' f' t hf' hobj' hisObj' hfailed' hbuild hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      exfalso
      let preFail := fusedReleaseTruncate (fusedListFailNote st t) f.start
        (st.base.refs.stack.length - f.start)
      have hpre_frames : preFail.base.frames = [] := by
        unfold preFail
        rw [fusedReleaseTruncate_frames, fusedListFailNote_frames,
          popLastFrame_of_split hf, hrest]
      have hpre_stack : preFail.base.refs.stack = [] := by
        simp [preFail, fusedReleaseTruncate, FusedDomState.releaseRangeDom,
          FusedDomState.truncateStackDom, fusedListFailNote,
          FusedDomState.noteInvDom, FusedDomState.setInvDom, popLastFrame,
          hstart]
      have hpushFail : FusedPushDenotes m1Alloc dictEnv m preFail none =
          .ok (preFail.setRoot none) m := by
        unfold FusedPushDenotes
        rw [if_pos hpre_frames]
      have hsucc' : FusedEndSuccessResult
          (FusedEndResult.ofPush
            (FusedPushDenotes m1Alloc dictEnv m preFail none)) := by
        simpa [preFail, FusedEndResult.ofPush] using hsucc
      have hs : FusedEndSuccessResult (.ok (preFail.setRoot none) m) := by
        simpa [FusedEndResult.ofPush, hpushFail] using hsucc'
      have hs' : (preFail.setRoot none).base.pending = none ∧
          ∃ o : ObjId,
            (preFail.setRoot none).base.refs.root = some o ∨
              ∃ preSlots : List (Option ObjId),
                (preFail.setRoot none).base.refs.stack =
                  preSlots ++ [some o] := by
        simpa [FusedEndSuccessResult] using hs
      obtain ⟨-, o, hor | ⟨preSlots, hslots⟩⟩ := hs'
      · have hrootSet : (preFail.setRoot none).base.refs.root = none := rfl
        rw [hrootSet] at hor
        cases hor
      · have hstackSet : (preFail.setRoot none).base.refs.stack = [] := by
          simp [FusedDomState.setRoot, hpre_stack]
        rw [hstackSet] at hslots
        have hlen : 0 = preSlots.length + 1 := by
          simpa [List.length_append] using congrArg List.length hslots
        omega
  | dictOk rest' f' d t outSlots hf' hobj' hisObj' hfailed' heven hden' houtlen =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'
  | dictFail rest' f' t outSlots hf' hobj' hisObj' hfailed' heven hden'
      houtlen hready =>
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf)
      subst rest'
      subst f'
      rw [hobj] at hobj'
      cases hobj'

/-- Concrete `[1]` full-parser accept trace on a materialized initial parser
state: the array opens, the fast-signed number `1` constructs and pushes the
integer inline, the array close builds the source list, and the trailing-data
skip ends at the document boundary with an empty frame stack, no pending
failure, and the list as root. -/
private theorem materializeInnerWitness_arrayOne_parserRun
    (s : ParserState)
    (hdoc : s.doc = ByteString.literal [0x5B, 0x31, 0x5D])
    (hn : s.n = 3) (hi : s.i = 0)
    (hinv : ParserInv sampleSingletons s)
    (hstackPtr : s.snk.stackPtr = none)
    (hcachePtr : s.snk.cachePtr = none)
    (hframes0 : s.snk.base.frames = [])
    (hstack0 : s.snk.base.refs.stack = [])
    (hroot0 : s.snk.base.refs.root = none)
    (hpend0 : s.snk.base.pending = none)
    (honHeap : s.snk.base.onHeap = false)
    (hcap0 : s.snk.base.stackCap = 0)
    (hscratch0 : s.snk.base.scratch = ScratchState.empty)
    (hkey0 : s.snk.base.keyCache = none) :
    ∃ (t : ParserState) (r : ObjId),
      parserRunSourceInv materializeInnerWitnessFullOps s = .ok t ∧
      t.snk.base.frames = [] ∧
      t.snk.base.pending = none ∧
      t.snk.base.refs.root = some r ∧
      t.mem = s.mem ∧
      t.snk.stackPtr = none ∧
      t.snk.cachePtr = none ∧
      t.snk.base.scratch = ScratchState.empty ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk (some r) ∧
      ParserValueDenotes sampleSingletons t.mem t.snk (some r)
        (.array [.number (ByteString.literal [0x31])]) := by
  let H := materializeInnerWitnessFullOps
  have hb0 : (ByteString.literal [0x5B, 0x31, 0x5D])[0] = 0x5B := by
    decide
  have hb1 : (ByteString.literal [0x5B, 0x31, 0x5D])[1] = 0x31 := by
    decide
  have hb2 : (ByteString.literal [0x5B, 0x31, 0x5D])[2] = 0x5D := by
    decide
  have hnw91 : Zjson.ParserProof.Core.isWsSpace 91 = false := by
    decide
  have hnw49 : Zjson.ParserProof.Core.isWsSpace 49 = false := by
    decide
  let s1 : ParserState :=
    { s with
      cacheOn := parserCacheUsable s
      keyCache := keyCacheBegin s.keyCache s.n }
  let sOpen : ParserState := { s1 with i := 1 }
  let base' : FusedBuilderState :=
    { s.snk.base with
      frames := s.snk.base.frames ++
        [{ isObject := false
           start := s.snk.base.refs.stack.length
           failed := false }] }
  let sBegin : ParserState :=
    { sOpen with snk := { s.snk with base := base' } }
  have hs1 : parserRunInitInv s = s1 := by
    unfold parserRunInitInv
    dsimp only
    exact parserSkipWs_eq_of_nonws_state (s := s1)
      (by simp [s1, hi, hn])
      (by simp [s1, hn, hdoc, ByteString.size_literal])
      (by simp [s1, hdoc, hi, hb0, ByteString.getElem?_literal, hnw91])
  have hopen : openState s1 = sOpen := by
    unfold openState sOpen
    rw [show s1.i = 0 from by simp [s1, hi]]
    exact parserSkipWs_eq_of_nonws_state (s := { s1 with i := 1 })
      (by simp [s1, hn])
      (by simp [s1, hn, hdoc, ByteString.size_literal])
      (by simp [s1, hdoc, hi, hb1, ByteString.getElem?_literal, hnw49])
  have hnotempty : ¬ (sOpen.i < sOpen.n ∧
      sOpen.doc[sOpen.i]? = some 0x5D) := by
    simp [sOpen, s1, hn, hdoc, ByteString.getElem?_literal, hb1]
  have hbegin : sinkBeginCall false sOpen = (sBegin, .ok ()) := by
    simp [sinkBeginCall, FusedBeginDenotes, sBegin, sOpen, s1, base',
      hframes0, maxFrames]
  have hinv1 : ParserInv sampleSingletons s1 := by
    have h := (parserRunInitInv_parserInv (S := sampleSingletons) hinv).1
    simpa [hs1] using h
  have hs1n : s1.n = 3 := by simp [s1, hn]
  have hinvOpen : ParserInv sampleSingletons sOpen := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s1)
      (i := 1) hinv1 (by rw [hs1n]; decide)
    simpa [sOpen] using h
  have hinvBegin : ParserInv sampleSingletons sBegin := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinvOpen false).1
    rw [hbegin] at h
    exact h
  have hbegin_frames : sBegin.snk.base.frames = [c18ArrayFrame] := by
    simp [sBegin, sOpen, s1, base', c18ArrayFrame, hframes0, hstack0]
  have hsBegin_doc : sBegin.doc = ByteString.literal [0x5B, 0x31, 0x5D] := by
    simp [sBegin, sOpen, s1, hdoc]
  have hsBegin_n : sBegin.n = 3 := by
    simp [sBegin, sOpen, s1, hn]
  have hsBegin_i : sBegin.i = 1 := rfl
  have hsBegin_mem : sBegin.mem = s.mem := rfl
  have hsBegin_pend : sBegin.snk.base.pending = none := by
    simp [sBegin, sOpen, s1, base', hpend0]
  have hsBegin_root : sBegin.snk.base.refs.root = none := by
    simp [sBegin, sOpen, s1, base', hroot0]
  have hsBegin_stack : sBegin.snk.base.refs.stack = [] := by
    simp [sBegin, sOpen, s1, base', hstack0]
  have hsBegin_cap0 : sBegin.snk.base.stackCap = 0 := by
    simp [sBegin, sOpen, s1, base', hcap0]
  have hsBegin_stackPtr : sBegin.snk.stackPtr = none := by
    simp [sBegin, sOpen, s1, base', hstackPtr]
  have hsBegin_cachePtr : sBegin.snk.cachePtr = none := by
    simp [sBegin, sOpen, s1, base', hcachePtr]
  have hsBegin_scratch : sBegin.snk.base.scratch = ScratchState.empty := by
    simp [sBegin, sOpen, s1, base', hscratch0]
  have hsBegin_key : sBegin.snk.base.keyCache = none := by
    simp [sBegin, sOpen, s1, base', hkey0]
  have hsBegin_onHeap : sBegin.snk.base.onHeap = false := by
    simp [sBegin, sOpen, s1, base', honHeap]
  have hb_framesNe : sBegin.snk.base.frames ≠ [] := by
    rw [hbegin_frames]
    simp
  have hb_cap : ¬ sBegin.snk.base.refs.stack.length < sBegin.snk.base.stackCap := by
    rw [hsBegin_stack, hsBegin_cap0]
    decide
  have hb_need : sBegin.snk.base.refs.stack.length + 1 ≤ fusedInlineNodes := by
    rw [hsBegin_stack]
    simp [fusedInlineNodes]
  have hfastKind : (fastNumberAtSource sBegin.doc sBegin.n sBegin.i).kind =
      .integer := by
    rw [hsBegin_doc, hsBegin_n, hsBegin_i]
    decide
  have hfastEnd : (fastNumberAtSource sBegin.doc sBegin.n sBegin.i).end = 2 := by
    rw [hsBegin_doc, hsBegin_n, hsBegin_i]
    decide
  have hfastVal : (fastNumberAtSource sBegin.doc sBegin.n sBegin.i).ival = 1 := by
    rw [hsBegin_doc, hsBegin_n, hsBegin_i]
    decide
  have hstop : 2 ≤ sBegin.n := by
    rw [hsBegin_n]
    decide
  obtain ⟨t, o, hparse, hinvT, hti, htdoc, htn, htref, htpend, htframes,
    htroot, htstack, htcap, htmem, htstackPtr, htcachePtr, htscratch,
    htkey, htonHeap, htrootSlot, hval⟩ :=
    materializeInnerWitness_fastSignedNumber_ok (s := sBegin)
      (lex := ByteString.literal [0x31]) (v := 1) (stop := 2)
      hinvBegin hsBegin_scratch hsBegin_key hsBegin_onHeap
      hsBegin_stackPtr hsBegin_cachePtr hb_framesNe hb_cap hb_need
      hfastKind hfastEnd hfastVal hstop
      materializeInnerWitness_numberOne_numDen
  have hnumH : H.ops.parseNumber sBegin = .ok t := by
    simpa [H, materializeInnerWitnessFullOps] using hparse
  have ht_frames : t.snk.base.frames = [c18ArrayFrame] := by
    rw [htframes, hbegin_frames]
  have ht_pending : t.snk.base.pending = none := by
    rw [htpend, hsBegin_pend]
  have ht_rootT : t.snk.base.refs.root = none := by
    rw [htroot, hsBegin_root]
  have ht_stackT : t.snk.base.refs.stack = [some o] := by
    rw [htstack, hsBegin_stack]
    simp
  have ht_i3 : t.i = 2 := hti
  have ht_n3 : t.n = 3 := by
    rw [htn]
    exact hsBegin_n
  have ht_doc3 : t.doc = ByteString.literal [0x5B, 0x31, 0x5D] := by
    rw [htdoc]
    exact hsBegin_doc
  have ht_memS : t.mem = s.mem := by
    rw [htmem]
  have ht_capF : t.snk.base.stackCap = fusedInlineNodes := htcap
  have ht_stackPtrT : t.snk.stackPtr = none := by
    rw [htstackPtr, hsBegin_stackPtr]
  have ht_cachePtrT : t.snk.cachePtr = none := by
    rw [htcachePtr, hsBegin_cachePtr]
  have ht_scratchT : t.snk.base.scratch = ScratchState.empty := by
    rw [htscratch, hsBegin_scratch]
  let preEnd : ParserState := { t with i := 3 }
  have hHend : H.ops.endArray = sourceEndArrayAdapter sampleSingletons
      m1Alloc dictEnv := by
    simp [H, materializeInnerWitnessFullOps, sourceFullInvOps, sourceFullOps]
  have htail : arrayTailChoiceInv H t =
      .finish (applyEndResult preEnd
        (sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preEnd)) := by
    unfold arrayTailChoiceInv
    dsimp only
    rw [ht_i3, ht_n3, ht_doc3]
    have hb2' : (ByteString.literal [0x5B, 0x31, 0x5D])[2]? = some 0x5D := by
      decide
    have hb2Elem : (ByteString.literal [0x5B, 0x31, 0x5D])[2] = 0x5D := by
      decide
    simp [hb2', hb2Elem, hHend, preEnd, ht_i3, ht_doc3, ht_n3]
  have hafter : arrayAfterValueInv H 6 0 sBegin 0x31 = .ok t := by
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x74 ∨
      (0x31 : UInt8) = 0x66 ∨ (0x31 : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x2D))]
    rw [if_pos (by decide : (0x30 : UInt8) ≤ 0x31 ∧
      (0x31 : UInt8) ≤ 0x39)]
    exact hnumH
  have hchildren : ∀ x ∈ listSlotChildren ([some o] : List (Option ObjId)),
      x ∈ t.snk.base.refs.inv.heap.objects := by
    obtain ⟨o0, py, hslot, hcellV, hnumV⟩ := ParserValueDenotes.number_cell hval
    intro x hx
    rw [hslot] at hx
    have hxEq : x = o0 := by
      simpa [listSlotChildren] using hx
    subst x
    unfold CellIs at hcellV
    obtain ⟨cellV, hlookV, -⟩ := hcellV
    exact List.mem_map_of_mem (f := fun p : ObjId × HeapObject => p.1)
      (Heap.mem_of_lookup hlookV)
  have hpre_frames : preEnd.snk.base.frames = [c18ArrayFrame] := by
    simpa [preEnd] using ht_frames
  have hfEnd : preEnd.snk.base.frames = [] ++ [c18ArrayFrame] := by
    simpa using hpre_frames
  have hpre_stack : preEnd.snk.base.refs.stack = [some o] := by
    simpa [preEnd] using ht_stackT
  have hpre_root : preEnd.snk.base.refs.root = none := by
    simpa [preEnd] using ht_rootT
  have hpre_pend : preEnd.snk.base.pending = none := by
    simpa [preEnd] using ht_pending
  have hpre_cap : preEnd.snk.base.stackCap = fusedInlineNodes := by
    simpa [preEnd] using ht_capF
  have hstartLe : c18ArrayFrame.start ≤ preEnd.snk.base.refs.stack.length := by
    rw [hpre_stack]
    simp [c18ArrayFrame]
  have hslice : (preEnd.snk.base.refs.stack.drop c18ArrayFrame.start).take
      (preEnd.snk.base.refs.stack.length - c18ArrayFrame.start) = [some o] := by
    rw [hpre_stack]
    simp [c18ArrayFrame]
  have hspace : (popLastFrame preEnd.snk).base.frames = [] ∨
      ((popLastFrame preEnd.snk).base.refs.stack.take
          c18ArrayFrame.start).length <
        (popLastFrame preEnd.snk).base.stackCap := by
    left
    unfold popLastFrame
    rw [hpre_frames]
    rfl
  obtain ⟨outSucc, hdenSucc, hsuccSucc⟩ :=
    FusedEndDenotes_listOk_exists (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := preEnd.mem) (st := preEnd.snk)
      (rest := []) (f := c18ArrayFrame) (slots := [some o])
      hfEnd rfl rfl hstartLe hslice hpre_pend hchildren hspace
  have hprio := sourceEndAdapter_success_priority (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) false preEnd ⟨outSucc, hdenSucc, hsuccSucc⟩
  let outEnd := sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv preEnd
  have hdenEnd : FusedEndDenotes sampleSingletons m1Alloc dictEnv preEnd.mem
      preEnd.snk false outEnd := by
    simpa [outEnd, sourceEndArrayAdapter] using hprio.1
  have hsuccEnd : FusedEndSuccessResult outEnd := by
    simpa [outEnd, sourceEndArrayAdapter] using hprio.2
  have hpre_capPos : 0 < preEnd.snk.base.stackCap := by
    rw [hpre_cap]
    decide
  obtain ⟨stE, mE, l, houtEndE, hframesE, hstackE, hrootE, hpendE, hcapE,
    hmemE, hstackPtrE, hcachePtrE, hscratchE, hkeyE, honHeapE⟩ :=
    materializeInnerWitness_endArray_ok_state
      (m := preEnd.mem) (st := preEnd.snk) (out := outEnd)
      (rest := []) (f := c18ArrayFrame)
      hdenEnd hsuccEnd hfEnd rfl rfl rfl rfl hpre_pend hpre_root hpre_capPos
  have houtAdapter : sourceEndArrayAdapter sampleSingletons m1Alloc dictEnv
      preEnd = .ok stE mE := by
    simpa [outEnd] using houtEndE
  let tFinal : ParserState := { preEnd with snk := stE, mem := mE }
  have hloop : parseArrayLoopInv H 7 0 sBegin = .ok tFinal := by
    rw [show (7 : Nat) = 6 + 1 from rfl]
    rw [parseArrayLoopInv_step (H := H) (f := 6) (depth := 0)
      (s := sBegin) (lead := 0x31)
      (by rw [hsBegin_i, hsBegin_n]; omega)
      (by rw [hsBegin_doc, hsBegin_i]; decide)]
    rw [hafter]
    dsimp only
    rw [htail]
    dsimp only
    rw [houtAdapter]
    unfold applyEndResult
    rfl
  have hval9 : parseValueHereSourceInv H 0 s1 =
      parseArrayAuxInv H 8 0 s1 := by
    simp [parseValueHereSourceInv, parseValueHereAuxInv, s1, hi, hn,
      hdoc, ByteString.getElem?_literal, hb0, hb1, hb2, sinkMaxDepth]
  have hstepA : parseArrayAuxInv H 8 0 s1 =
      parseArrayLoopInv H 7 0 sBegin := by
    exact parseArrayAuxInv_step (H := H) (f := 7) (depth := 0)
      (s := s1) (s1 := sOpen) (s2 := sBegin) hopen hnotempty hbegin
  have harr : parseArrayAuxInv H 8 0 s1 = .ok tFinal := by
    have hstep := parseArrayAuxInv_step (H := H) (f := 7) (depth := 0)
      (s := s1) (s1 := sOpen) (s2 := sBegin) hopen hnotempty hbegin
    rw [show (8 : Nat) = 7 + 1 from rfl, hstep, hloop]
  have hvalue : parseValueHereSourceInv H 0 s1 = .ok tFinal := by
    rw [hval9, harr]
  have hvalueInit : parseValueHereSourceInv H 0 (parserRunInitInv s) =
      .ok tFinal := by
    simpa [hs1] using hvalue
  have htFinal_i : tFinal.i = 3 := rfl
  have htFinal_n : tFinal.n = 3 := by
    simpa [tFinal, preEnd] using ht_n3
  have hnotlt : ¬ tFinal.i < tFinal.n := by
    rw [htFinal_i, htFinal_n]
    omega
  have hskip : parserSkipWs tFinal = tFinal := by
    unfold parserSkipWs
    rw [if_neg hnotlt]
  have hnotrail : ¬ (parserSkipWs tFinal).i < (parserSkipWs tFinal).n := by
    rw [hskip]
    exact hnotlt
  have hrun : parserRunSourceInv H s = .ok tFinal := by
    have h := parserRunSourceInv_ok_of_value_ok (H := H) (s := s)
      (s4 := tFinal) hvalueInit hnotrail
    simpa [hskip] using h
  have hrunOut : parserRunSourceInv materializeInnerWitnessFullOps s =
      .ok tFinal := by
    simpa [H] using hrun
  have htFinal_frames : tFinal.snk.base.frames = [] := hframesE
  have htFinal_pend : tFinal.snk.base.pending = none := hpendE
  have htFinal_root : tFinal.snk.base.refs.root = some l := hrootE
  have htFinal_mem : tFinal.mem = s.mem := by
    change mE = s.mem
    rw [hmemE]
    change t.mem = s.mem
    exact ht_memS
  have htFinal_stackPtr : tFinal.snk.stackPtr = none := by
    change stE.stackPtr = none
    rw [hstackPtrE]
    exact ht_stackPtrT
  have htFinal_cachePtr : tFinal.snk.cachePtr = none := by
    change stE.cachePtr = none
    rw [hcachePtrE]
    exact ht_cachePtrT
  have htFinal_scratch : tFinal.snk.base.scratch = ScratchState.empty := by
    change stE.base.scratch = ScratchState.empty
    rw [hscratchE]
    exact ht_scratchT
  have hA : H.A.Admissible := by
    simpa [H, materializeInnerWitnessFullOps, sourceFullInvOps] using m1Alloc_admissible
  have hinvFinal : ParserInv sampleSingletons tFinal := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H hA hinv
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state] using h
  have htFinal_rootSlot : ParserRootSlot tFinal.snk (some l) := by
    rw [ParserRootSlot.root htFinal_frames]
    exact htFinal_root
  have hvalPre : ParserValueDenotes sampleSingletons preEnd.mem preEnd.snk
      (some o) (.number (ByteString.literal [0x31])) := by
    simpa [preEnd] using hval
  have hvs : ParserValuesDenote sampleSingletons preEnd.mem preEnd.snk
      (listSlotChildren ([some o] : List (Option ObjId)))
      [.number (ByteString.literal [0x31])] := by
    rw [show listSlotChildren ([some o] : List (Option ObjId)) = [o] by
      simp [listSlotChildren]]
    exact ParserValuesDenote.cons hvalPre ParserValuesDenote.nil
  obtain ⟨stV, mV, lV, houtV, hrootSlotV, hvalV⟩ :=
    FusedEndDenotes_listOk_value (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) (m := preEnd.mem) (st := preEnd.snk)
      (out := outEnd) (rest := []) (f := c18ArrayFrame)
      (slots := [some o]) (vs := [.number (ByteString.literal [0x31])])
      hdenEnd hsuccEnd hfEnd rfl rfl rfl hpre_stack hpre_root hpre_pend
      hpre_cap hvs
  have hstEqmV : stV = stE ∧ mV = mE := by
    have h := houtV.symm.trans houtEndE
    injection h with hst hm
    exact ⟨hst, hm⟩
  obtain ⟨hstEq, hmEq⟩ := hstEqmV
  have hframesV : stV.base.frames = [] := by
    rw [hstEq]
    exact hframesE
  have hrootV : stV.base.refs.root = some lV :=
    (ParserRootSlot.root hframesV).1 hrootSlotV
  have hlEq : lV = l := by
    have hrootE' : stV.base.refs.root = some l := by
      rw [hstEq]
      exact hrootE
    rw [hrootE'] at hrootV
    injection hrootV with hl
    exact hl.symm
  have hvalFinal : ParserValueDenotes sampleSingletons tFinal.mem tFinal.snk
      (some l) (.array [.number (ByteString.literal [0x31])]) := by
    rw [hstEq, hmEq, hlEq] at hvalV
    simpa [tFinal] using hvalV
  refine ⟨tFinal, l, hrunOut, htFinal_frames, htFinal_pend, htFinal_root,
    htFinal_mem, htFinal_stackPtr, htFinal_cachePtr, htFinal_scratch,
    hinvFinal, htFinal_rootSlot, hvalFinal⟩

/-- Concrete accept witness for the full-parser `[1]` path on the materialized
initial state. -/
theorem materializeInnerWitness_arrayOne_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x31, 0x5D])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal [0x5B, 0x31, 0x5D]
  let ops := materializeInnerWitnessFullOps
  let fallback := witnessesFallbackTinyOps
  let utf8ok := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8ok
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 3
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hInit : Invocation.MultiSafe sampleSingletons
      (materializeInnerInitialInvocation sampleSingletons) :=
    Invocation.Safe.toMultiSafe
      (by decide : Invocation.Safe sampleSingletons
        (materializeInnerInitialInvocation sampleSingletons))
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0, env, ops, fallback, utf8ok, m0, out, m, bs]
      using materializeInnerBaseState_parserInv (S := sampleSingletons)
        (A := m1Alloc) (E := dictEnv) ops fallback utf8ok hInit hm0wf
        materializeInnerWitnessDoc 3
  have hdoc : s0.doc = ByteString.literal [0x5B, 0x31, 0x5D] := by
    decide
  have hn : s0.n = 3 := rfl
  have hi : s0.i = 0 := rfl
  have hstackPtr0 : s0.snk.stackPtr = none := rfl
  have hcachePtr0 : s0.snk.cachePtr = none := rfl
  have hframes0 : s0.snk.base.frames = [] := rfl
  have hstack0 : s0.snk.base.refs.stack = [] := rfl
  have hroot0 : s0.snk.base.refs.root = none := rfl
  have hpend0 : s0.snk.base.pending = none := rfl
  have honHeap0 : s0.snk.base.onHeap = false := rfl
  have hcap00 : s0.snk.base.stackCap = 0 := rfl
  have hscratch0 : s0.snk.base.scratch = ScratchState.empty := rfl
  have hkey0 : s0.snk.base.keyCache = none := rfl
  obtain ⟨t, r, hrun, hframesT, hpendT, hrootT, hmemT, hstackPtrT,
    hcachePtrT, hscratchT, hinvT, hrootSlotT, hvalT⟩ :=
    materializeInnerWitness_arrayOne_parserRun s0 hdoc hn hi hinv0
      hstackPtr0 hcachePtr0 hframes0 hstack0 hroot0 hpend0 honHeap0 hcap00
      hscratch0 hkey0
  let stFin : FusedDomState :=
    { t.snk with
        base := { t.snk.base with
          refs := { t.snk.base.refs with root := none } } }
  have hfin : materializeInnerFinishValue t.snk t.mem =
      (stFin, .ok (some r), t.mem) := by
    unfold materializeInnerFinishValue stFin
    dsimp only
    rw [if_neg (by simp [hframesT])]
    simp [hpendT, hrootT]
  have hmemt : t.mem = m0 := by
    simpa [s0, materializeInnerBaseState] using hmemT
  have hcM : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hc0ne : m0.cells out.alloc ≠ none := by
    have hne := materializeInnerWriteOutcome_cells_ne_none
      (m := m) (outDesc := out) (status := 0) (reason := 0)
      (offset := 0) hcM
    simpa [m0] using hne
  have hprot : M1ProtectedCell out.alloc t.mem stFin := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmemt]
      exact hc0ne
    · intro p hp
      rw [show stFin.stackPtr = t.snk.stackPtr from rfl, hstackPtrT] at hp
      cases hp
    · intro p hp
      rw [show stFin.cachePtr = t.snk.cachePtr from rfl, hcachePtrT] at hp
      cases hp
    · intro p hp
      rw [show stFin.base.scratch = t.snk.base.scratch from rfl, hscratchT] at hp
      rw [show ScratchState.empty.ptr = none from rfl] at hp
      cases hp
  have hmwfT : t.mem.WF := by
    rw [hmemt]
    exact hm0wf
  have hdwf : (FusedDeinitDenotes t.mem stFin).2.WF :=
    FusedDeinitDenotes_wf (m := t.mem) (st := stFin) hmwfT
  have hcellD : (FusedDeinitDenotes t.mem stFin).2.cells out.alloc =
      t.mem.cells out.alloc :=
    FusedDeinitDenotes_preserves_protected (st := stFin) (m := t.mem) hprot
  have hrb := materializeInnerWriteOutcome_readbacks m out 0 0 0 hcM
  have h0mod : (0 : Nat) % 2 ^ 64 = 0 := by decide
  have hf0m : materializeInnerOutcomeField m0 out 0 = 0 := by
    simpa [m0, h0mod] using hrb.1
  have hf8m : materializeInnerOutcomeField m0 out 8 = 0 := by
    simpa [m0, h0mod] using hrb.2.1
  have hf16m : materializeInnerOutcomeField m0 out 16 = 0 := by
    simpa [m0, h0mod] using hrb.2.2
  have hEq0 : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 out 0 =
      materializeInnerOutcomeField t.mem out 0 := by
    unfold materializeInnerOutcomeField
    rw [hcellD]
  have hEq8 : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 out 8 =
      materializeInnerOutcomeField t.mem out 8 := by
    unfold materializeInnerOutcomeField
    rw [hcellD]
  have hEq16 : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 out 16 =
      materializeInnerOutcomeField t.mem out 16 := by
    unfold materializeInnerOutcomeField
    rw [hcellD]
  have hfd0 : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 out 0 = 0 := by
    rw [hEq0]
    rw [show t.mem = m0 from hmemt]
    exact hf0m
  have hfd8 : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 out 8 = 0 := by
    rw [hEq8]
    rw [show t.mem = m0 from hmemt]
    exact hf8m
  have hfd16 : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 out 16 = 0 := by
    rw [hEq16]
    rw [show t.mem = m0 from hmemt]
    exact hf16m
  have hfd0' : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 materializeInnerWitnessOutDesc 0 = 0 := by
    simpa [out] using hfd0
  have hfd8' : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 materializeInnerWitnessOutDesc 8 = 0 := by
    simpa [out] using hfd8
  have hfd16' : materializeInnerOutcomeField
      (FusedDeinitDenotes t.mem stFin).2 materializeInnerWitnessOutDesc 16 = 0 := by
    simpa [out] using hfd16
  have hbom : ¬ (ByteArray.size bs ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    decide
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) (ByteArray.size bs) = none := by
    decide
  have hdef : materializeInnerWitnessDefault bs ops fallback utf8ok =
      materializeInnerParserExit env m0 materializeInnerWitnessDoc 3 out := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom, hform]
    dsimp only
    simp [bs, MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, fallback, witnessesFallbackTinyOps,
      env, materializeInnerEnvOf, m, out, m0, materializeInnerStatusOk,
      materializeInnerRejectNone, materializeInnerWitnessMem,
      materializeInnerWitnessOutDesc, materializeInnerDefaultOutcomeOps]
  rw [hdef]
  unfold materializeInnerParserExit
  dsimp only
  have hrunE : parserRunSourceInv env.ops
      (materializeInnerBaseState env m0 materializeInnerWitnessDoc 3) =
      .ok t := by
    simpa [env, materializeInnerEnvOf, ops, s0] using hrun
  rw [hrunE]
  dsimp only
  rw [hfin]
  dsimp only
  unfold materializeInnerWitnessValueResult
  refine ⟨rfl, rfl, rfl, hdwf, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [materializeInnerStatusOk] using hfd0'
  · simpa using hfd8'
  · simpa using hfd16'
  · intro _
    simp
  · intro h
    exact absurd rfl h

private theorem materializeInnerKeyCacheLookup_initial_a :
    keyCacheLookup initialKeyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) := by
  apply keyCacheLookup_single_miss (kc := initialKeyCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
  · rfl
  · rfl
  · decide
  · unfold initialKeyCache
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [keyCacheSingleLen]

private theorem materializeInnerKeyCacheMiss_initial_enabled :
    (recordKeyCacheMiss initialKeyCache).enabled = true := by
  unfold recordKeyCacheMiss initialKeyCache keyCacheMissBudget
  decide

private theorem materializeInnerKeyCacheLookup_miss_a :
    keyCacheLookup (recordKeyCacheMiss initialKeyCache) [0x61] 1 =
      (none, recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache)) := by
  apply keyCacheLookup_single_miss (kc := recordKeyCacheMiss initialKeyCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
  · exact materializeInnerKeyCacheMiss_initial_enabled
  · rfl
  · decide
  · show (recordKeyCacheMiss initialKeyCache).single.getD 0x61 none = none
    unfold recordKeyCacheMiss initialKeyCache
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [keyCacheSingleLen]

private theorem materializeInnerWitness_keyNewAsciiOk {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hmwf : s.mem.WF)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hfreshCell : s.mem.cells 3 = none)
    (hfreshCP : (3 : ObjId) ∉ s.snk.base.refs.inv.heap.objects) :
    ∃ s' o, ParserNewAsciiStringOk sampleSingletons dictEnv s s' [0x61] o := by
  let st : PyStr := ⟨.ascii, [0x61]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc 3 (.str st)
  let mem' : Mem := parserMemOverlayCell s.mem 3
    (c18AsciiCell dictEnv.layout.unicode 0x61)
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hmemWF : mem'.WF :=
    materializeInnerParserMemOverlayCell_wf s.mem 3
      (c18AsciiCell dictEnv.layout.unicode 0x61) hmwf
  have hlook := materializeInnerAllocLookupSelf
    (s := s.snk.base.refs.inv) (o := 3) (obj := .str st) hfreshCP
  have hcellIs : CellIs inv' 3 (.str st) :=
    ⟨{ obj := .str st, refcnt := 1, immortal := false }, hlook, rfl⟩
  have hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (0x7F : Int)] (.newRef 3) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨3, [0x61], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0x61 := by simpa [st] using hc
      subst hc'
      decide
    · simp [inv', st, StrKind.ofMaxChar]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (0x7F : Int) (.newRef 3) [] 3 st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfreshCP
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, StrKind.ofMaxChar]
      bound := by
        intro c hc
        have hc' : c = 0x61 := by simpa [st] using hc
        subst hc'
        decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew (by decide)
  have hstor : UnicodeStorageAt dictEnv.layout.unicode mem'
      (unicodeAllocPtr 3)
      (unicodeDataOffset dictEnv.layout.unicode .ascii)
      (unicodeUnitSize .ascii) 1 := by
    refine ⟨c18AsciiCell dictEnv.layout.unicode 0x61, ?_,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simp [mem', parserMemOverlayCell, unicodeAllocPtr]
    · simp [c18AsciiCell, unicodeDataOffset, unicodeUnitSize]
  have hcontent : UnicodeStorageContent dictEnv.layout.unicode mem' 3 st := by
    intro i hi
    have hi0 : i = 0 := by simp [st] at hi; omega
    subst hi0
    have hcell : mem'.cells 3 =
        some (c18AsciiCell dictEnv.layout.unicode 0x61) := by
      simp [mem', parserMemOverlayCell]
    have hbytes : ∀ j, j < 1 →
        (c18AsciiCell dictEnv.layout.unicode 0x61).bytes
          (0 + dictEnv.layout.unicode.asciiHeaderSize + 0 * 1 + j) =
          Zjson.Semantics.Model.wordByte 0x61 j := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [c18AsciiCell]
    have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
      (c18AsciiCell dictEnv.layout.unicode 0x61).toAlloc
      (0 + dictEnv.layout.unicode.asciiHeaderSize + 0 * 1) 0x61 1 hbytes
    simpa [st, memNat, hcell, Cell.bytesNat, unicodeAllocPtr,
      unicodeDataOffset, unicodeUnitSize] using hbn
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' 3 st := by
    refine ⟨c18AsciiCell dictEnv.layout.unicode 0x61, hfreshCell, rfl,
      hmemWF, ?_, rfl, rfl, ?_, ?_⟩
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', st] using hstor
    · simpa [s', mem', st] using hcontent
  have hinv' : ParserInv sampleSingletons s' :=
    parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := 3)
      (obj := .str st) (cell := c18AsciiCell dictEnv.layout.unicode 0x61)
      hinv hscratch hkcNone honHeap hmemWF hms
  refine ⟨s', 3, ?_⟩
  refine ⟨.newRef 3, [], st, hnew, rfl, rfl, by simp [st], by simp [st],
    ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro b hb
    have hb' : b = 0x61 := by simpa using hb
    subst hb'
    decide
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## C20 concrete `{"a":1}` object witness helpers -/

private theorem materializeInnerWitness_keyCacheStore_miss (inv : Invocation)
    (obj : ObjId) :
    keyCacheStore (recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache))
    inv [0x61] 1 obj =
  (keyCacheSetSingle
      (recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache))
      97 obj,
    inv.retainCachedModel obj) := by
  have hen : (recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache)).enabled =
      true := by
    unfold recordKeyCacheMiss initialKeyCache keyCacheMissBudget
    decide
  have hold :
      (recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache)).single.getD
          (0x61 : UInt8).toNat none = none := by
    unfold recordKeyCacheMiss initialKeyCache
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [keyCacheSingleLen]
  unfold keyCacheStore
  have hnat : (0x61 : UInt8).toNat = 97 := by decide
  have hold' :
      ((recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache)).single[
          97]?).getD none = none := by
    have h := hold
    rw [List.getD_eq_getElem?_getD] at h
    rw [hnat] at h
    exact h
  have hgate : ¬ ((recordKeyCacheMiss
        (recordKeyCacheMiss initialKeyCache)).enabled = false ∨
      keyCacheMaxLen < 1) := by
    rw [hen]
    unfold keyCacheMaxLen
    decide
  rw [if_neg hgate]
  dsimp only
  have hb : (0x61 : UInt8).toNat < 128 := by decide
  simp [hb, hold']

private theorem materializeInnerRetainCachedModel_err (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  split
  · rfl
  · split <;> rfl

private theorem materializeInnerCellIs_retainCachedModel {inv : Invocation}
    {o : ObjId} {k : PyObject} (h : CellIs inv o k) :
    CellIs (inv.retainCachedModel o) o k := by
  rcases h with ⟨c, hlook, hobj⟩
  unfold Invocation.retainCachedModel
  rw [hlook]
  simp only []
  by_cases himm : c.immortal = true
  · simp [himm]
    exact ⟨c, hlook, hobj⟩
  · simp [himm]
    refine ⟨{ c with refcnt := c.refcnt + 1 }, ?_, hobj⟩
    unfold Invocation.acquire Heap.incRef
    rw [Heap.lookup_modify_self]
    rw [hlook]
    rfl

private theorem materializeInnerCacheStore_fields (S : Singletons)
    (A : AllocOp) (E : Env) (s : ParserState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) :
    let t := (sourceStringEffects S A E).cacheStore s bytes len obj
    t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧ t.sawHigh = s.sawHigh ∧
    t.refusal = s.refusal ∧ t.cacheOn = s.cacheOn ∧
    t.snk.stackPtr = s.snk.stackPtr ∧
    t.snk.cachePtr = s.snk.cachePtr ∧
    t.snk.base.frames = s.snk.base.frames ∧
    t.snk.base.refs.stack = s.snk.base.refs.stack ∧
    t.snk.base.refs.root = s.snk.base.refs.root ∧
    t.snk.base.pending = s.snk.base.pending ∧
    t.snk.base.stackCap = s.snk.base.stackCap ∧
    t.snk.base.scratch = s.snk.base.scratch ∧
    t.snk.base.onHeap = s.snk.base.onHeap ∧
    t.snk.base.keyCache = s.snk.base.keyCache ∧
    t.mem = s.mem := by
  unfold sourceStringEffects
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem materializeInnerNumberObject_not_str {lex : Bytes}
    {py : PyObject} (h : ParserNumberObjectDenotes (.number lex) py) :
    ∀ ps : PyStr, py ≠ .str ps := by
  intro ps hEq
  cases h <;> cases hEq

private theorem materializeInnerOccursPosMem {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · rw [List.occurs_eq_zero_of_not_mem hm] at h
    omega

private theorem materializeInnerStackMemOwned {S : Singletons}
    {st : ParserState} (hinv : ParserInv S st) {o : ObjId}
    (h : some o ∈ st.snk.base.refs.stack) :
    o ∈ st.snk.base.refs.inv.owned := by
  have hbound : st.snk.base.refs.OwnedBound := hinv.dom.valid.1.2
  have hoccpos : 0 < st.snk.base.refs.stackIds.occurs o := by
    apply List.occurs_pos_of_mem
    unfold FusedRefs.stackIds
    exact List.mem_filterMap.mpr ⟨some o, h, rfl⟩
  have hle := hbound o
  apply materializeInnerOccursPosMem
  omega

private theorem materializeInnerLivePairSlots_length
    (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      change (([some a, some b] ++ livePairSlots ps).length) =
        2 * (ps.length + 1)
      rw [List.length_append, ih]
      simp
      omega

private theorem materializeInnerDictSlotSplit_pair_single_slots {k v : ObjId}
    (sp : DictSlotSplit [some k, some v]) :
    sp.pairs = [(k, v)] ∧ sp.tail = [] := by
  rcases sp with ⟨pairs, tail, hsplit, htailLen⟩
  dsimp only
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  rw [materializeInnerLivePairSlots_length] at hlen
  have hpairsLen : pairs.length = 1 := by omega
  have htail0 : tail.length = 0 := by omega
  have htailEq : tail = [] := List.length_eq_zero_iff.mp htail0
  have hpairsExist : ∃ p : ObjId × ObjId, pairs = [p] := by
    cases pairs with
    | nil =>
        have hlen0 : ([] : List (ObjId × ObjId)).length = 1 := by
          simpa using hpairsLen
        simp only [List.length_nil] at hlen0
        exact absurd hlen0 (by decide)
    | cons p ps =>
        cases ps with
        | nil => exact ⟨p, rfl⟩
        | cons q qs =>
            have hlen2 : (p :: q :: qs).length ≥ 2 := by simp
            have hne : (p :: q :: qs).length ≠ 1 := by omega
            exact absurd hpairsLen hne
  obtain ⟨p, hpairs⟩ := hpairsExist
  obtain ⟨pk, pv⟩ := p
  have hsplit' : ([some k, some v] : List (Option ObjId)) =
      [some pk, some pv] := by
    simpa [livePairSlots, hpairs, htailEq] using hsplit
  injection hsplit' with hhead htailList
  injection htailList with hvv _
  injection hhead with hpk
  injection hvv with hpv
  exact ⟨by simp [hpairs, hpk, hpv], htailEq⟩

private theorem materializeInnerParseObjectAuxInv_step
    {H : ParserInvOps sampleSingletons} {f depth : Nat}
    {s s1 s2 : ParserState}
    (hopen : openState s = s1)
    (hnotempty : ¬ (s1.i ≥ s1.n))
    (hnotclose : s1.doc[s1.i]? ≠ some 0x7D)
    (hquote : s1.doc[s1.i]? = some 0x22)
    (hbegin : sinkBeginCall true s1 = (s2, .ok ())) :
    parseObjectAuxInv H (f + 1) depth s = parseObjectLoopInv H f depth s2 := by
  unfold parseObjectAuxInv
  dsimp only
  rw [hopen]
  rw [if_neg hnotempty]
  rw [if_neg hnotclose]
  rw [if_pos hquote]
  simp only [tryFailCall]
  rw [hbegin]

private theorem materializeInnerParseValueHereAuxInv_object_step
    {H : ParserInvOps sampleSingletons} {f depth : Nat} {s : ParserState}
    {out : ScanOutcome ParserState}
    (hi : s.i < s.n) (hb : s.doc[s.i]? = some 0x7B)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D))
    (hdepth : ¬ depth ≥ sinkMaxDepth)
    (hobj : parseObjectAuxInv H f depth s = out) :
    parseValueHereAuxInv H (f + 1) depth s = out := by
  unfold parseValueHereAuxInv
  dsimp only
  rw [if_neg (by omega)]
  rw [hb]
  dsimp only
  rw [if_pos rfl]
  rw [if_neg hdepth, if_neg hnotempty]
  exact hobj

private theorem materializeInnerFusedEndDenotes_dictOk_object_number
    {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {out : FusedEndResult}
    {f : FusedFrame} {k v : ObjId} {key : List Nat} {lex : Bytes}
    (hden : FusedEndDenotes sampleSingletons A E m st true out)
    (hsucc : FusedEndSuccessResult out)
    (hf : st.base.frames = [f]) (hobj : f.isObject = true)
    (hfailed : f.failed = false) (hstart : f.start = 0)
    (hstack : st.base.refs.stack = [some k, some v])
    (hroot : st.base.refs.root = none)
    (hpending : st.base.pending = none)
    (hcap : st.base.stackCap = fusedInlineNodes)
    (hms : Invocation.MultiSafe sampleSingletons st.base.refs.inv)
    (howned : st.base.refs.OwnedBound)
    (hkey : ∃ kps : PyStr,
      CellIs st.base.refs.inv k (.str kps) ∧ kps.codePoints = key)
    (hval : ParserValueDenotes sampleSingletons m st (some v) (.number lex)) :
    ∃ st' m' d, out = .ok st' m' ∧
      st'.base.frames = [] ∧
      st'.base.pending = none ∧
      st'.base.refs.root = some d ∧
      st'.stackPtr = st.stackPtr ∧
      st'.cachePtr = st.cachePtr ∧
      st'.base.scratch = st.base.scratch ∧
      m' = m ∧
      ParserRootSlot st' (some d) ∧
      ParserValueDenotes sampleSingletons m' st' (some d)
        (.object [(key, .number lex)]) := by
  classical
  cases hden with
  | depthBad hf0 =>
      have hlen := congrArg List.length (hf0.symm.trans hf)
      simp only [List.length_nil, List.length_singleton] at hlen
      exact absurd hlen (by decide)
  | frameMismatch rest' f' hf' hne =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      exact (hne hobj).elim
  | oddObject rest' f' hf' hmatch hisObj hfailed' hodd =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      have hcontra : False := by
        simpa [FusedEndSuccessResult] using hsucc
      exact hcontra.elim
  | frameFailed rest' f' hf' hmatch hfailed' hready =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      rw [hfailed] at hfailed'
      cases hfailed'
  | listOk rest' f' l t hf' hobj' hisObj' hfailed' hbuild =>
      cases hisObj'
  | listFail rest' f' t hf' hobj' hisObj' hfailed' hbuild hready =>
      cases hisObj'
  | dictOk rest' f' d t outSlots hf' hobj' hisObj' hfailed' heven hbuild
      houtlen =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      have hbuild' : FusedBuildDictDenotes sampleSingletons E
          (popLastFrame st).base 0 1 (.newRef d) t outSlots := by
        unfold FusedBuildDictDenotes at hbuild ⊢
        obtain ⟨hbnd, hndRaw⟩ := hbuild
        refine ⟨?_, ?_⟩
        · rw [hstart] at hbnd
          rw [hstack] at hbnd
          simpa [popLastFrame, hstack] using hbnd
        · have hsl : (((popLastFrame st).base.refs.stack.drop 0).take (2 * 1)) =
              [some k, some v] := by
            simp [popLastFrame, hstack]
          rw [hsl]
          simpa [popLastFrame, hstack, hstart] using hndRaw
      unfold FusedBuildDictDenotes at hbuild'
      obtain ⟨-, hnd⟩ := hbuild'
      have hnd' : newDictFromRefsDenotes sampleSingletons E
          st.base.refs.inv [some k, some v] (.newRef d) t outSlots := by
        have hsl : (((popLastFrame st).base.refs.stack.drop 0).take (2 * 1)) =
            [some k, some v] := by
          simp [popLastFrame, hstack]
        have hinv : (popLastFrame st).base.refs.inv = st.base.refs.inv := by
          simp [popLastFrame]
        rw [hsl, hinv] at hnd
        exact hnd
      have hcount : ∀ x,
          (dictSlotIds ([some k, some v] : List (Option ObjId))).occurs x ≤
            st.base.refs.inv.owned.occurs x := by
        intro x
        have hb := howned x
        have hstackEq : st.base.refs.stackIds.occurs x =
            (dictSlotIds ([some k, some v] : List (Option ObjId))).occurs x := by
          unfold FusedRefs.stackIds dictSlotIds
          rw [hstack]
        rw [hstackEq] at hb
        omega
      obtain ⟨sp, t0, tf, cf, htMulti, htEq, houtSlotsEq, hlookD, hobjD,
        hneD, hback, hstrings⟩ :=
        newDictFromRefs_success_content (S := sampleSingletons) (E := E)
          (s := st.base.refs.inv) (t := t) (slots := [some k, some v])
          (outSlots := outSlots) (d := d) hms hcount hnd'
      obtain ⟨hpairsEq, htailEq⟩ :=
        materializeInnerDictSlotSplit_pair_single_slots sp
      have htf : tf = t := htEq.symm
      subst tf
      have hobjD' : cf.obj = .dict [(k, v)] := by
        rw [hpairsEq] at hobjD
        simpa [dictEntriesUpsert, upsertDictEntry, List.foldl_cons,
          List.foldl_nil] using hobjD
      have hpIn : (k, v) ∈
          dictEntriesUpsert (fun o => heapKeyCodePoints st.base.refs.inv.heap o)
            sp.pairs := by
        rw [hpairsEq]
        simp [dictEntriesUpsert, upsertDictEntry, List.foldl_cons,
          List.foldl_nil]
      obtain ⟨sk, hcpEq, ck, hlookK, hobjK⟩ := hstrings (k, v) hpIn
      obtain ⟨kps, hkeyCell, hkeyCps⟩ := hkey
      have hcpInput : heapKeyCodePoints st.base.refs.inv.heap k = key := by
        rcases hkeyCell with ⟨cK, hlookK0, hobjK0⟩
        unfold heapKeyCodePoints
        rw [hlookK0]
        dsimp only
        rw [hobjK0]
        dsimp only
        exact hkeyCps
      have hskCps : sk.codePoints = key := hcpEq.symm.trans hcpInput
      obtain ⟨oV, pyV, hslotV, hcellV, hnumV⟩ :=
        ParserValueDenotes.number_cell hval
      have hov : oV = v := (Option.some.inj hslotV).symm
      subst oV
      have hvne : v ≠ d := (hneD (k, v) hpIn).2
      have hmemD : (d, cf) ∈ t.heap := Heap.mem_of_lookup hlookD
      have hdictAll := List.all_eq_true.mp
        (Heap.WellFormed.dict_live htMulti.1) (d, cf) hmemD
      have hdictEntries : ([(k, v)] : List (ObjId × ObjId)).all
          (fun r => t.heap.live r.1 && t.heap.live r.2) = true := by
        simpa [hobjD', PyObject.dictEntries] using hdictAll
      have hliveBoth := List.all_eq_true.mp hdictEntries (k, v) (by simp)
      have hvLiveT : t.heap.live v = true :=
        (Bool.and_eq_true_iff.mp hliveBoth).2
      have hlookVexists : ∃ cv : HeapObject, t.heap.lookup v = some cv := by
        unfold Heap.live at hvLiveT
        cases hv : t.heap.lookup v with
        | none => rw [hv] at hvLiveT; cases hvLiveT
        | some cv => exact ⟨cv, rfl⟩
      obtain ⟨cv, hlookVt⟩ := hlookVexists
      obtain ⟨c0, hlookVst, hobjV0⟩ := hback v hvne cv hlookVt
      rcases hcellV with ⟨cstV, hlookVst', hobjVst⟩
      have hEqCell : c0 = cstV :=
        Option.some.inj (hlookVst.symm.trans hlookVst')
      have hcellVt : CellIs t v pyV :=
        ⟨cv, hlookVt, by rw [hobjV0, hEqCell, hobjVst]⟩
      cases hpush : FusedPushDenotes A E m
          (fusedBuildPre (popLastFrame st) t f.start) (some d) with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hpreFrames :
              (fusedBuildPre (popLastFrame st) t f.start).base.frames = [] := by
            simp [fusedBuildPre, popLastFrame_of_split hf0]
          obtain ⟨hst0, hm0⟩ :=
            FusedPushDenotes_some_of_frames_nil hpush hpreFrames
          have hframes0 : st0.base.frames = [] := by
            rw [hst0]
            simp [FusedDomState.setRoot, hpreFrames]
          have hroot0 : st0.base.refs.root = some d := by
            rw [hst0]
            simp [FusedDomState.setRoot]
          have hrootSlot : ParserRootSlot st0 (some d) :=
            (ParserRootSlot.root hframes0).mpr hroot0
          have hpend0 : st0.base.pending = none := by
            rw [hst0]
            simp [FusedDomState.setRoot, fusedBuildPre, popLastFrame, hpending]
          have hstackPtr0 : st0.stackPtr = st.stackPtr := by
            rw [hst0]
            rfl
          have hcachePtr0 : st0.cachePtr = st.cachePtr := by
            rw [hst0]
            rfl
          have hscratch0 : st0.base.scratch = st.base.scratch := by
            rw [hst0]
            simp [FusedDomState.setRoot, fusedBuildPre, popLastFrame]
          have hinv0 : st0.base.refs.inv = t := by
            rw [hst0]
            simp [FusedDomState.setRoot, fusedBuildPre]
          have hcellD : CellIs st0.base.refs.inv d (.dict [(k, v)]) := by
            rw [hinv0]
            exact ⟨cf, hlookD, hobjD'⟩
          have hkeyT : ∃ kps : PyStr,
              CellIs st0.base.refs.inv k (.str kps) ∧ kps.codePoints = key := by
            refine ⟨sk, ?_, hskCps⟩
            refine ⟨ck, ?_, hobjK⟩
            rw [hinv0]
            exact hlookK
          have hvalT : ParserValueDenotes sampleSingletons m0 st0
              (some v) (.number lex) :=
            ParserValueDenotes.number (S := sampleSingletons) (m := m0)
              (st := st0) (o := v) (lex := lex) (py := pyV)
              (by rw [hinv0]; exact hcellVt) hnumV
          have hdedup :
              dedupObjectMembers [(key, .number lex)] =
                [(key, .number lex)] := by
            apply dedupObjectMembers_unique
            simp
          have hent : ParserObjectEntriesDenote sampleSingletons m0 st0
              [(k, v)] (dedupObjectMembers [(key, .number lex)]) := by
            rw [hdedup]
            exact ParserObjectEntriesDenote.cons hkeyT hvalT
              ParserObjectEntriesDenote.nil
          have hvalObj : ParserValueDenotes sampleSingletons m0 st0
              (some d) (.object [(key, .number lex)]) :=
            ParserValueDenotes.object (S := sampleSingletons) (m := m0)
              (st := st0) (o := d) (entries := [(k, v)])
              (ms := [(key, .number lex)]) hcellD hent
          refine ⟨st0, m0, d, ?_, hframes0, hpend0, hroot0, hstackPtr0,
            hcachePtr0, hscratch0, hm0, hrootSlot, hvalObj⟩
          simp [FusedEndResult.ofPush, hpush]
  | dictFail rest' f' t outSlots hf' hobj' hisObj' hfailed' heven hbuild
      houtlen hready =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      have hrel_stack :
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)).base.refs.stack = [] := by
        rw [hstart]
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom]
      have hrel_root :
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)).base.refs.root = none := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote,
          FusedDomState.noteInvDom, fusedSliceReplace,
          FusedDomState.setInvDom, FusedDomState.setStackDom,
          popLastFrame, popLast, hroot]
      have hrel_cap :
          0 < (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)).base.stackCap := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote,
          FusedDomState.noteInvDom, fusedSliceReplace,
          FusedDomState.setInvDom, FusedDomState.setStackDom,
          popLastFrame, popLast, hcap]
        decide
      cases hpush : FusedPushDenotes A E m
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)) none with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs : FusedEndSuccessResult (.ok st0 m0) := by
            simpa [FusedEndResult.ofPush] using hsucc
          have hnot := FusedPushDenotes_none_ok_not_success'
            (st := fusedReleaseTruncate
              (fusedDictFailNote st t f.start outSlots)
              f.start (st.base.refs.stack.length - f.start))
            hpush hrel_stack hrel_root hrel_cap
          exact (hnot hs).elim

private theorem materializeInnerSourceEndObjectAdapter_ok_number
    {pre : ParserState} {f : FusedFrame} {k v : ObjId} {lex : Bytes}
    (hinv : ParserInv sampleSingletons pre)
    (hf : pre.snk.base.frames = [] ++ [f])
    (hobj : f.isObject = true) (hfailed : f.failed = false)
    (hstart : f.start = 0)
    (hstack : pre.snk.base.refs.stack = [some k, some v])
    (hroot : pre.snk.base.refs.root = none)
    (hpend : pre.snk.base.pending = none)
    (hcap : pre.snk.base.stackCap = fusedInlineNodes)
    (hkey : ∃ kps : PyStr,
      CellIs pre.snk.base.refs.inv k (.str kps) ∧ kps.codePoints = [0x61])
    (hval : ParserValueDenotes sampleSingletons pre.mem pre.snk (some v)
      (.number lex))
    (hne : k ≠ v)
    (hkErr : k ∉ pre.snk.base.refs.inv.errRefs)
    (hvErr : v ∉ pre.snk.base.refs.inv.errRefs)
    (hspace : (popLastFrame pre.snk).base.frames = [] ∨
      ((popLastFrame pre.snk).base.refs.stack.take f.start).length <
        (popLastFrame pre.snk).base.stackCap) :
    ∃ st' m' d,
      sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre = .ok st' m' ∧
      st'.base.frames = [] ∧
      st'.base.pending = none ∧
      st'.base.refs.root = some d ∧
      st'.stackPtr = pre.snk.stackPtr ∧
      st'.cachePtr = pre.snk.cachePtr ∧
      st'.base.scratch = pre.snk.base.scratch ∧
      m' = pre.mem ∧
      ParserRootSlot st' (some d) ∧
      ParserValueDenotes sampleSingletons m' st' (some d)
        (.object [([0x61], .number lex)]) := by
  have hms : Invocation.MultiSafe sampleSingletons pre.snk.base.refs.inv :=
    hinv.dom.valid.1.1
  have howned : pre.snk.base.refs.OwnedBound := hinv.dom.valid.1.2
  have hkOwn : k ∈ pre.snk.base.refs.inv.owned := by
    apply materializeInnerStackMemOwned hinv
    rw [hstack]
    simp
  have hvOwn : v ∈ pre.snk.base.refs.inv.owned := by
    apply materializeInnerStackMemOwned hinv
    rw [hstack]
    simp
  obtain ⟨kps, hkcell, hkcps⟩ := hkey
  have hvalLive : pre.snk.base.refs.inv.heap.live v = true := by
    obtain ⟨oV, pyV, hslotV, hcellV, hnumV⟩ :=
      ParserValueDenotes.number_cell hval
    have hvo : v = oV := Option.some.inj hslotV
    rcases hcellV with ⟨cv, hlookV, hobjV⟩
    simp [Heap.live, hvo, hlookV]
  obtain ⟨d, hfresh, hown, hbor⟩ :=
    exists_fresh_objId pre.snk.base.refs.inv
  obtain ⟨t, hnd⟩ := newDictFromRefsDenotes_one_pair_of_fresh
    (S := sampleSingletons) (E := dictEnv)
    (by decide : dictEnv.layout.unicode.Assumptions) hms hfresh hown hbor
    ⟨kps, hkcell⟩ hvalLive hkOwn hvOwn hkErr hvErr hne
  have hbuild : FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame pre.snk).base f.start
      ((pre.snk.base.refs.stack.length - f.start) / 2) (.newRef d) t
      [none, none] := by
    unfold FusedBuildDictDenotes
    refine ⟨?_, ?_⟩
    · change f.start + 2 *
          ((pre.snk.base.refs.stack.length - f.start) / 2) ≤
        pre.snk.base.refs.stack.length
      rw [hstack, hstart]
      simp only [List.length_cons, List.length_nil]
      decide
    · have hslice : (pre.snk.base.refs.stack.drop f.start).take
          (2 * ((pre.snk.base.refs.stack.length - f.start) / 2)) =
          [some k, some v] := by
        simp [hstack, hstart]
      simpa [popLastFrame, hslice] using hnd
  have heven : (pre.snk.base.refs.stack.length - f.start) % 2 = 0 := by
    rw [hstack, hstart]
    simp only [List.length_cons, List.length_nil]
  have houtlen : ([none, none] : List (Option ObjId)).length =
      pre.snk.base.refs.stack.length - f.start := by
    rw [hstack, hstart]
    simp only [List.length_cons, List.length_nil]
  have hsucc_exist : ∃ out : FusedEndResult,
      FusedEndDenotes sampleSingletons m1Alloc dictEnv pre.mem pre.snk true out ∧
        FusedEndSuccessResult out :=
    FusedEndDenotes_dictOk_exists_of_build (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) (m := pre.mem) (st := pre.snk)
      (rest := []) (f := f) (d := d) (t := t) (outSlots := [none, none])
      hf hobj hfailed heven hpend houtlen hbuild hspace
  have hprio := sourceEndAdapter_success_priority (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) true pre hsucc_exist
  have hdenEnd : FusedEndDenotes sampleSingletons m1Alloc dictEnv pre.mem
      pre.snk true (sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre) := by
    simpa [sourceEndObjectAdapter] using hprio.1
  have hsuccEnd : FusedEndSuccessResult
      (sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre) := by
    simpa [sourceEndObjectAdapter] using hprio.2
  have hf1 : pre.snk.base.frames = [f] := by simpa using hf
  exact materializeInnerFusedEndDenotes_dictOk_object_number (A := m1Alloc)
    (E := dictEnv) (m := pre.mem) (st := pre.snk)
    (out := sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre)
    (f := f) (k := k) (v := v) (key := [0x61]) (lex := lex)
    hdenEnd hsuccEnd hf1 hobj hfailed hstart hstack hroot hpend hcap hms howned
    ⟨kps, hkcell, hkcps⟩ hval

private theorem materializeInnerWitness_parseStringKeyA
    {doc : Bytes} {s : ParserState}
    (hsdoc : s.doc = doc) (hsn : s.n = 7) (hsi : s.i = 1)
    (hdocSize : doc.size = 7)
    (hd1 : doc[1]? = some 0x22) (hd2 : doc[2]? = some 0x61)
    (hd3 : doc[3]? = some 0x22)
    (hbody : parserBodyBytes s 2 3 = [0x61])
    (hframes : s.snk.base.frames = [c18ObjectFrame])
    (hstack : s.snk.base.refs.stack = [])
    (hroot : s.snk.base.refs.root = none)
    (hpend : s.snk.base.pending = none)
    (hcap : s.snk.base.stackCap = 0)
    (hstackPtr : s.snk.stackPtr = none)
    (hcachePtr : s.snk.cachePtr = none)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (honHeap : s.snk.base.onHeap = false)
    (hcacheEn : s.snk.base.cacheEnabled = false)
    (hkeyNone : s.snk.base.keyCache = none)
    (hkc : s.keyCache = recordKeyCacheMiss initialKeyCache)
    (hmwf : s.mem.WF)
    (hfreshCell3 : s.mem.cells 3 = none)
    (hfreshCP3 : (3 : ObjId) ∉ s.snk.base.refs.inv.heap.objects)
    (herrsNone : s.snk.base.refs.inv.err = none)
    (hinv : ParserInv sampleSingletons s) :
    ∃ (t : ParserState) (k : ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        s true = .ok t ∧
      t.i = 4 ∧ t.doc = doc ∧ t.n = 7 ∧
      t.snk.base.frames = [c18ObjectFrame] ∧
      t.snk.base.refs.stack = [some k] ∧
      t.snk.base.refs.root = none ∧
      t.snk.base.pending = none ∧
      t.snk.base.stackCap = fusedInlineNodes ∧
      t.snk.stackPtr = none ∧ t.snk.cachePtr = none ∧
      t.snk.base.scratch = ScratchState.empty ∧
      t.snk.base.onHeap = false ∧
      t.snk.base.keyCache = none ∧
      ParserInv sampleSingletons t ∧
      (∃ kps : PyStr, CellIs t.snk.base.refs.inv k (.str kps) ∧
          kps.codePoints = [0x61]) ∧
      t.snk.base.refs.inv.err = none := by
  let eff := sourceStringEffects sampleSingletons m1Alloc dictEnv
  have hb2 : parserDocByte s 2 = 0x61 := by
    unfold parserDocByte
    rw [hsdoc, hd2]
    rfl
  have hb3 : parserDocByte s 3 = 0x22 := by
    unfold parserDocByte
    rw [hsdoc, hd3]
    rfl
  have hblockStep : parserBlockScan eff 1 (s.n + 1) s 2 false false =
      parserTailScan eff 1 (s.n + 1) s 2 false false := by
    unfold parserBlockScan
    dsimp only
    rw [hsn]
    rw [if_neg (by decide : ¬ (2 + 32 ≤ 7))]
  have htail1 : parserTailScan eff 1 (s.n + 1) s 2 false false =
      parserTailScan eff 1 7 s 3 false false := by
    conv => lhs; unfold parserTailScan; dsimp only
    rw [hsn]
    rw [if_neg (by decide : ¬ (2 ≥ 7))]
    rw [show parserDocByte s 2 = 0x61 from hb2]
    rw [if_neg (by decide : (0x61 : UInt8) ≠ 0x22)]
    rw [if_neg (by decide : (0x61 : UInt8) ≠ 0x5C)]
    have hsp : decide ((0x61 : UInt8) < 0x20) = false := by decide
    have hhi : decide (0x80 ≤ (0x61 : UInt8).toNat) = false := by decide
    simp only [hsp, hhi, Bool.false_or]
  have htail2 : parserTailScan eff 1 7 s 3 false false =
      .done s 3 false false := by
    unfold parserTailScan
    dsimp only
    rw [hsn]
    rw [if_neg (by decide : ¬ (3 ≥ 7))]
    rw [show parserDocByte s 3 = 0x22 from hb3]
    rw [if_pos rfl]
  have hscan : parserStringScanSource eff s 1 =
      .done s 3 false false := by
    unfold parserStringScanSource
    change parserBlockScan eff 1 (s.n + 1) s 2 false false =
      .done s 3 false false
    rw [hblockStep, htail1, htail2]
  have hsource_plain : parseStringSource eff s true =
      parseStringPlainSource eff s true false 3 2 1 [0x61] := by
    unfold parseStringSource
    dsimp only
    rw [hsi, hscan]
    simp only [Bool.not_false, if_true, Nat.reduceAdd, Nat.reduceSub]
    rw [hbody]
    rfl
  have hpu : parserCacheUsable s = false := by
    simp [parserCacheUsable, FusedCacheUsableDenote, hcacheEn]
  have hcacheableFalse :
      (if (true : Bool) then
        decide (1 ≤ keyCacheMaxKey) && parserCacheUsable s else false) =
        false := by
    simp only [if_true]
    rw [hpu]
    simp
  have hcacheableNot : ¬ ((if (true : Bool) then
      decide (1 ≤ keyCacheMaxKey) && parserCacheUsable s else false) =
        true) := by
    rw [hcacheableFalse]
    decide
  let sLookup2 : ParserState :=
    { s with keyCache := recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache) }
  have hlookup : eff.cacheLookup s [0x61] 1 = (none, sLookup2) := by
    change (sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheLookup
      s [0x61] 1 = (none, sLookup2)
    unfold sourceStringEffects keyCacheLookupInv
    dsimp only
    simp [hkc, materializeInnerKeyCacheLookup_miss_a, sLookup2]
  have hlookKey : keyCacheLookupInv s [0x61] 1 = (none, sLookup2) := by
    unfold keyCacheLookupInv
    dsimp only
    simp [hkc, materializeInnerKeyCacheLookup_miss_a, sLookup2]
  have hlkContract := keyCacheLookupInv_contract (S := sampleSingletons)
    (s := s) (bytes := [0x61]) (len := 1) hinv (by decide)
  dsimp only at hlkContract
  rw [hlookKey] at hlkContract
  have hinv_sLookup2 : ParserInv sampleSingletons sLookup2 := hlkContract.1
  have hgate : (true && !false && decide (1 ≤ keyCacheMaxLen)) = true := by
    decide
  have hplain :
      parseStringPlainSource eff s true false 3 2 1 [0x61] =
        parseStringPlainConstruct eff sLookup2 false true false 3 2 1 [0x61] := by
    unfold parseStringPlainSource
    dsimp only
    rw [if_neg hcacheableNot]
    unfold parseStringPlainAfterFind
    dsimp only
    rw [if_pos hgate]
    rw [hlookup]
    dsimp only
    rw [hcacheableFalse]
  obtain ⟨sW, oW, hOkW⟩ := materializeInnerWitness_keyNewAsciiOk (s := sLookup2)
    hinv_sLookup2 (by simpa [sLookup2] using hmwf)
    (by simpa [sLookup2] using hscratch)
    (by simpa [sLookup2] using hkeyNone)
    (by simpa [sLookup2] using honHeap)
    (by simpa [sLookup2] using hfreshCell3)
    (by simpa [sLookup2] using hfreshCP3)
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewAsciiStringOk sampleSingletons dictEnv sLookup2 s' [0x61] o :=
    ⟨sW, oW, hOkW⟩
  let p : ParserState × ObjId :=
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  have hp : ParserNewAsciiStringOk sampleSingletons dictEnv sLookup2 p.1
      [0x61] p.2 := by
    dsimp only [p]
    exact Classical.choose_spec (Classical.choose_spec hex)
  have hnew : eff.newAscii sLookup2 [0x61] = .ok (p.1, p.2) := by
    change (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii
      sLookup2 [0x61] = .ok (p.1, p.2)
    unfold sourceStringEffects
    dsimp only
    change chooseEffectCall
      (fun s' o => ParserNewAsciiStringOk sampleSingletons dictEnv sLookup2 s' [0x61] o)
      sLookup2 = .ok (p.1, p.2)
    unfold chooseEffectCall
    rw [dif_pos hex]
  rcases hp with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound, hcell,
    hms, hwrite, hinvS', hi', href', hsaw', hkeyState', hco', hframes',
    hrecv⟩
  rcases hrecv with ⟨hspP, hcpP, hceP, hscrP, hohP, hcapP, hcenP, hrootP,
    hstackP, hcacheP, hpendP, hkeyP⟩
  rcases hwrite with ⟨cellW, hmemNone, hmemEq, hmemWF, hotherMem, hdocW,
    hnW, hstorageW, hcontentW⟩
  have hcpsK : st.codePoints = [0x61] := by simpa using hcps
  have hp_doc : p.1.doc = doc := by
    have h1 : p.1.doc = sLookup2.doc := hdocW
    have h2 : sLookup2.doc = doc := by rw [show sLookup2.doc = s.doc from rfl, hsdoc]
    exact h1.trans h2
  have hp_n : p.1.n = 7 := by
    have h1 : p.1.n = sLookup2.n := hnW
    have h2 : sLookup2.n = 7 := by rw [show sLookup2.n = s.n from rfl, hsn]
    exact h1.trans h2
  have hp_i : p.1.i = 1 := by
    have h1 : p.1.i = sLookup2.i := hi'
    have h2 : sLookup2.i = 1 := by rw [show sLookup2.i = s.i from rfl, hsi]
    exact h1.trans h2
  have hp_frames : p.1.snk.base.frames = [c18ObjectFrame] := by
    have h1 : p.1.snk.base.frames = sLookup2.snk.base.frames := hframes'
    have h2 : sLookup2.snk.base.frames = [c18ObjectFrame] := by
      simpa [sLookup2] using hframes
    exact h1.trans h2
  have hp_stack : p.1.snk.base.refs.stack = [] := by
    have h1 : p.1.snk.base.refs.stack = sLookup2.snk.base.refs.stack := hstackP
    have h2 : sLookup2.snk.base.refs.stack = [] := by
      simpa [sLookup2] using hstack
    exact h1.trans h2
  have hp_root : p.1.snk.base.refs.root = none := hrootP.trans
    (by simpa [sLookup2] using hroot)
  have hp_pend : p.1.snk.base.pending = none := hpendP.trans
    (by simpa [sLookup2] using hpend)
  have hp_cap0 : p.1.snk.base.stackCap = 0 := hcapP.trans
    (by simpa [sLookup2] using hcap)
  have hp_stackPtr : p.1.snk.stackPtr = none := hspP.trans
    (by simpa [sLookup2] using hstackPtr)
  have hp_cachePtr : p.1.snk.cachePtr = none := hcpP.trans
    (by simpa [sLookup2] using hcachePtr)
  have hp_scratch : p.1.snk.base.scratch = ScratchState.empty := hscrP.trans
    (by simpa [sLookup2] using hscratch)
  have hp_onHeap : p.1.snk.base.onHeap = false := hohP.trans
    (by simpa [sLookup2] using honHeap)
  have hp_baseKey : p.1.snk.base.keyCache = none := hkeyP.trans
    (by simpa [sLookup2] using hkeyNone)
  have hp_kc : p.1.keyCache =
      recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache) := by
    rw [hkeyState']
  have hp_frames_ne : p.1.snk.base.frames ≠ [] := by
    rw [hp_frames]
    decide
  have hp_stack_len : p.1.snk.base.refs.stack.length = 0 := by
    rw [hp_stack]
    rfl
  have hp_capFalse : ¬ p.1.snk.base.refs.stack.length <
      p.1.snk.base.stackCap := by
    rw [hp_stack_len, hp_cap0]
    decide
  have hp_onHeapFalse : p.1.snk.base.onHeap = false := hp_onHeap
  have hp_need : p.1.snk.base.refs.stack.length + 1 ≤ fusedInlineNodes := by
    rw [hp_stack_len]
    decide
  have hpushForm := FusedPushDenotes_opened_inline
    (A := m1Alloc) (E := dictEnv)
    (m := p.1.mem) (st := p.1.snk) (o := p.2)
    hp_frames_ne hp_capFalse hp_onHeapFalse hp_need
  have hestack : (ensureInlineState p.1.snk).stackPtr = none := by
    simpa [ensureInlineState] using hp_stackPtr
  have hwriteMem : writeStackSlotMem (ensureInlineState p.1.snk) p.1.mem
      p.1.snk.base.refs.stack.length = p.1.mem := by
    simp [writeStackSlotMem, hestack]
  have hpushBuilt : FusedPushBuiltDenotes m1Alloc dictEnv p.1.mem p.1.snk
      (.ok p.2) =
      .ok ((ensureInlineState p.1.snk).pushStack (some p.2)) p.1.mem := by
    simpa [FusedPushBuiltDenotes, hwriteMem] using hpushForm
  let sPush : ParserState :=
    { p.1 with
        snk := (ensureInlineState p.1.snk).pushStack (some p.2)
        mem := p.1.mem }
  have hpushCall : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) =
      (sPush, .ok ()) := by
    simp [sinkPushBuiltCall, hpushBuilt, sPush]
  have hsPush_doc : sPush.doc = doc := by simpa [sPush] using hp_doc
  have hsPush_n : sPush.n = 7 := by simpa [sPush] using hp_n
  have hsPush_i : sPush.i = 1 := by simpa [sPush] using hp_i
  have hsPush_frames : sPush.snk.base.frames = [c18ObjectFrame] := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.frames =
      [c18ObjectFrame]
    simp [ensureInlineState, FusedDomState.pushStack, hp_frames]
  have hsPush_stack : sPush.snk.base.refs.stack = [some p.2] := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.refs.stack =
      [some p.2]
    simp [ensureInlineState, FusedDomState.pushStack, hp_stack]
  have hsPush_root : sPush.snk.base.refs.root = none := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.refs.root =
      none
    simp [ensureInlineState, FusedDomState.pushStack, hp_root]
  have hsPush_pend : sPush.snk.base.pending = none := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.pending =
      none
    simp [ensureInlineState, FusedDomState.pushStack, hp_pend]
  have hsPush_cap : sPush.snk.base.stackCap = fusedInlineNodes := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.stackCap =
      fusedInlineNodes
    simp [ensureInlineState, FusedDomState.pushStack]
  have hsPush_stackPtr : sPush.snk.stackPtr = none := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).stackPtr = none
    simp [ensureInlineState, FusedDomState.pushStack, hp_stackPtr]
  have hsPush_cachePtr : sPush.snk.cachePtr = none := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).cachePtr = none
    simp [ensureInlineState, FusedDomState.pushStack, hp_cachePtr]
  have hsPush_scratch : sPush.snk.base.scratch = ScratchState.empty := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.scratch =
      ScratchState.empty
    simp [ensureInlineState, FusedDomState.pushStack, hp_scratch]
  have hsPush_onHeap : sPush.snk.base.onHeap = false := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.onHeap =
      false
    simp [ensureInlineState, FusedDomState.pushStack, hp_onHeap]
  have hsPush_baseKey : sPush.snk.base.keyCache = none := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.keyCache =
      none
    simp [ensureInlineState, FusedDomState.pushStack, hp_baseKey]
  have hsPush_inv : sPush.snk.base.refs.inv = p.1.snk.base.refs.inv := by
    change ((ensureInlineState p.1.snk).pushStack (some p.2)).base.refs.inv =
      p.1.snk.base.refs.inv
    simp [ensureInlineState, FusedDomState.pushStack]
  have hsPush_kc : sPush.keyCache =
      recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache) := by
    change p.1.keyCache = _
    exact hp_kc
  have hnotErrP : p.2 ∉ p.1.snk.base.refs.inv.errRefs := by
    rw [hsucc.state, materializeInnerErrRefsAlloc]
    exact materializeInnerNotMemErrRefs hinv_sLookup2.dom.valid.1.1
      hsucc.freshHeap
  have herrP : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      x ∉ p.1.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hnotErrP
  have hslackP : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      p.1.snk.trackedOccurs x + 1 ≤
        p.1.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    have htr : p.1.snk.trackedOccurs p.2 =
        sLookup2.snk.trackedOccurs p.2 := by
      unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
        FusedRefs.stackIds
      rw [hstackP, hrootP, hkeyP]
    have hownP : p.1.snk.base.refs.inv.owned =
        p.2 :: sLookup2.snk.base.refs.inv.owned := by
      rw [hsucc.state]
      rfl
    have hkFresh2 : p.2 ∉ sLookup2.keyCache.ids :=
      materializeInnerNotMemKeyCache hinv_sLookup2.keyCacheValid
        hsucc.freshHeap
    have hzocc : sLookup2.keyCache.ids.occurs p.2 = 0 :=
      List.occurs_eq_zero_of_not_mem hkFresh2
    have hcomb := hinv_sLookup2.combinedOwned p.2
    have hcomb' : sLookup2.snk.trackedOccurs p.2 + 0 ≤
        sLookup2.snk.base.refs.inv.owned.occurs p.2 := by
      simpa [hzocc] using hcomb
    rw [htr, hownP]
    have hocc : (p.2 :: sLookup2.snk.base.refs.inv.owned).occurs p.2 =
        1 + sLookup2.snk.base.refs.inv.owned.occurs p.2 := by
      rw [List.occurs_cons]
      simp
    rw [hocc]
    omega
  have hkcP : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      x ∉ p.1.keyCache.ids := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    have hkFresh2 : p.2 ∉ sLookup2.keyCache.ids :=
      materializeInnerNotMemKeyCache hinv_sLookup2.keyCacheValid
        hsucc.freshHeap
    have hkEq : p.1.keyCache = sLookup2.keyCache := hkeyState'
    simpa [hkEq] using hkFresh2
  have hpushInv := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinvS' (.ok p.2)
    herrP hslackP hkcP
  have hinvPush : ParserInv sampleSingletons sPush := by
    have h := hpushInv.1
    rw [hpushCall] at h
    exact h
  let tStore : ParserState :=
    (sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheStore
      sPush [0x61] 1 p.2
  let t_key : ParserState := { tStore with i := 4 }
  have hpushCallEff : eff.pushBuilt p.1 (.ok p.2) = (sPush, .ok ()) := by
    change sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) = (sPush, .ok ())
    exact hpushCall
  have hconstruct :
      parseStringPlainConstruct eff sLookup2 false true false 3 2 1 [0x61] =
        .ok t_key := by
    unfold parseStringPlainConstruct
    dsimp only
    rw [if_neg (by decide : ¬ false = true)]
    rw [hnew]
    dsimp only
    rw [hpushCallEff]
    dsimp only
    simp only [if_true, if_false, decide_true, Bool.true_and, Bool.and_true]
    rfl
  have hsource : parseStringSource (sourceStringEffects sampleSingletons
      m1Alloc dictEnv) s true = .ok t_key := by
    rw [hsource_plain, hplain]
    exact hconstruct
  have heff := parseStringEffects_realization (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  have hlivePush : sPush.snk.base.refs.inv.heap.live p.2 = true := by
    rw [hsPush_inv, hsucc.state]
    unfold Heap.live
    rw [materializeInnerAllocLookupSelf hsucc.freshHeap]
    rfl
  have hnotErrPush : p.2 ∉ sPush.snk.base.refs.inv.errRefs := by
    rw [hsPush_inv, hsucc.state, materializeInnerErrRefsAlloc]
    exact materializeInnerNotMemErrRefs hinv_sLookup2.dom.valid.1.1
      hsucc.freshHeap
  have hcacheSpec := heff.cacheStore_spec (s := sPush) (bytes := [0x61])
    (len := 1) (obj := p.2) hinvPush (by simp) hlivePush hnotErrPush
  dsimp only at hcacheSpec
  have hinvStore : ParserInv sampleSingletons tStore := by
    simpa [tStore] using hcacheSpec.1
  have hsStoreFields := materializeInnerCacheStore_fields sampleSingletons
    m1Alloc dictEnv sPush [0x61] 1 p.2
  dsimp only at hsStoreFields
  obtain ⟨hsf_doc, hsf_n, hsf_i, hsf_saw, hsf_ref, hsf_co, hsf_sp,
    hsf_cp, hsf_frames, hsf_stack, hsf_root, hsf_pend, hsf_cap,
    hsf_scr, hsf_oh, hsf_kc, hsf_mem⟩ := hsStoreFields
  have htStore_doc : tStore.doc = doc := hsf_doc.trans hsPush_doc
  have htStore_n : tStore.n = 7 := hsf_n.trans hsPush_n
  have htStore_i : tStore.i = 1 := hsf_i.trans hsPush_i
  have htStore_frames : tStore.snk.base.frames = [c18ObjectFrame] :=
    hsf_frames.trans hsPush_frames
  have htStore_stack : tStore.snk.base.refs.stack = [some p.2] :=
    hsf_stack.trans hsPush_stack
  have htStore_root : tStore.snk.base.refs.root = none :=
    hsf_root.trans hsPush_root
  have htStore_pend : tStore.snk.base.pending = none :=
    hsf_pend.trans hsPush_pend
  have htStore_cap : tStore.snk.base.stackCap = fusedInlineNodes :=
    hsf_cap.trans hsPush_cap
  have htStore_stackPtr : tStore.snk.stackPtr = none :=
    hsf_sp.trans hsPush_stackPtr
  have htStore_cachePtr : tStore.snk.cachePtr = none :=
    hsf_cp.trans hsPush_cachePtr
  have htStore_scratch : tStore.snk.base.scratch = ScratchState.empty :=
    hsf_scr.trans hsPush_scratch
  have htStore_onHeap : tStore.snk.base.onHeap = false :=
    hsf_oh.trans hsPush_onHeap
  have htStore_baseKey : tStore.snk.base.keyCache = none :=
    hsf_kc.trans hsPush_baseKey
  have htStore_inv : tStore.snk.base.refs.inv =
      p.1.snk.base.refs.inv.retainCachedModel p.2 := by
    change ((sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheStore
      sPush [0x61] 1 p.2).snk.base.refs.inv =
      p.1.snk.base.refs.inv.retainCachedModel p.2
    unfold sourceStringEffects
    dsimp only
    rw [hsPush_kc, materializeInnerWitness_keyCacheStore_miss]
    dsimp only
    rw [hsPush_inv]
  have hp1_err : p.1.snk.base.refs.inv.err = none := by
    rw [hsucc.state]
    unfold Invocation.alloc
    have h2 : sLookup2.snk.base.refs.inv.err = none := by
      simpa [sLookup2] using herrsNone
    exact h2
  have htStore_err : tStore.snk.base.refs.inv.err = none := by
    rw [htStore_inv]
    rw [materializeInnerRetainCachedModel_err]
    exact hp1_err
  have hcellStore : CellIs tStore.snk.base.refs.inv p.2 (.str st) := by
    rw [htStore_inv]
    exact materializeInnerCellIs_retainCachedModel hcell
  have hkeyStore : ∃ kps : PyStr,
      CellIs tStore.snk.base.refs.inv p.2 (.str kps) ∧
        kps.codePoints = [0x61] :=
    ⟨st, hcellStore, hcpsK⟩
  have hinv_key : ParserInv sampleSingletons t_key := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := tStore)
      (i := 4) hinvStore (by rw [htStore_n]; decide)
    simpa [t_key] using h
  refine ⟨t_key, p.2, hsource, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact htStore_doc
  · exact htStore_n
  · exact htStore_frames
  · exact htStore_stack
  · exact htStore_root
  · exact htStore_pend
  · exact htStore_cap
  · exact htStore_stackPtr
  · exact htStore_cachePtr
  · exact htStore_scratch
  · exact htStore_onHeap
  · exact htStore_baseKey
  · exact hinv_key
  · exact hkeyStore
  · exact htStore_err

private theorem materializeInnerWitness_fastSignedNumber_ok_room
    {s : ParserState} {lex : Bytes} {v : Int} {stop : Nat}
    (hinv : ParserInv sampleSingletons s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hstackPtr : s.snk.stackPtr = none)
    (hcachePtr : s.snk.cachePtr = none)
    (hframes : s.snk.base.frames ≠ [])
    (hcapEq : s.snk.base.stackCap = fusedInlineNodes)
    (hneed : s.snk.base.refs.stack.length + 1 ≤ fusedInlineNodes)
    (hfastKind : (fastNumberAtSource s.doc s.n s.i).kind = .integer)
    (hfastEnd : (fastNumberAtSource s.doc s.n s.i).end = stop)
    (hfastVal : (fastNumberAtSource s.doc s.n s.i).ival = v)
    (hstop : stop ≤ s.n)
    (hnum : ParserNumberObjectDenotes (.number lex) (.int (PyLong.ofInt v))) :
    ∃ (t : ParserState) (o : ObjId),
      (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
          .ok t ∧
      ParserInv sampleSingletons t ∧
      t.i = stop ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.refusal = s.refusal ∧
      t.snk.base.pending = s.snk.base.pending ∧
      t.snk.base.frames = s.snk.base.frames ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.refs.stack = s.snk.base.refs.stack ++ [some o] ∧
      t.snk.base.stackCap = fusedInlineNodes ∧
      t.mem = s.mem ∧
      t.snk.stackPtr = s.snk.stackPtr ∧
      t.snk.cachePtr = s.snk.cachePtr ∧
      t.snk.base.scratch = s.snk.base.scratch ∧
      t.snk.base.keyCache = s.snk.base.keyCache ∧
      t.snk.base.onHeap = s.snk.base.onHeap ∧
      ParserRootSlot t.snk (some o) ∧
      ParserValueDenotes sampleSingletons t.mem t.snk (some o) (.number lex) ∧
      (∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c', t.snk.base.refs.inv.heap.lookup x = some c' ∧
          c'.obj = c.obj) ∧
      t.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
  let st1 : ParserState := { s with i := stop }
  have hinv1 : ParserInv sampleSingletons st1 :=
    parserInv_of_set_i (S := sampleSingletons) (s := s) (i := stop) hinv hstop
  have hscratch1 : st1.snk.base.scratch = ScratchState.empty := by
    simpa [st1] using hscratch
  have hkc1 : st1.snk.base.keyCache = none := by
    simpa [st1] using hkcNone
  have hon1 : st1.snk.base.onHeap = false := by
    simpa [st1] using honHeap
  obtain ⟨s0, o0, hOk⟩ :=
    parserNewSignedOk_exists_of_base (s := st1) (v := v) hinv1 hscratch1 hkc1 hon1
  have hex : ∃ p : ParserState × ObjId,
      ParserNewSignedOk sampleSingletons dictEnv st1 p.1 p.2 v :=
    ⟨(s0, o0), hOk⟩
  obtain ⟨p, hsel, hp⟩ :=
    selectNewSigned_eq_ok_of_exists (S := sampleSingletons) (E := dictEnv)
      (s := st1) (v := v) hex
  rcases hp with ⟨hden, hms, hcell, howned, herrO, hslackO, hkcO, hinvP,
    hframe, _, _⟩
  have hpStackPtr : p.1.snk.stackPtr = none := by
    rw [hframe.stackPtr_eq]
    simpa [st1] using hstackPtr
  have hpCachePtr : p.1.snk.cachePtr = none := by
    rw [hframe.cachePtr_eq]
    simpa [st1] using hcachePtr
  have hpFramesNe : p.1.snk.base.frames ≠ [] := by
    rw [hframe.frames_eq]
    simpa [st1] using hframes
  have hpCapEq : p.1.snk.base.stackCap = fusedInlineNodes := by
    rw [hframe.stackCap_eq]
    simpa [st1] using hcapEq
  have hpOn : p.1.snk.base.onHeap = false := by
    rw [hframe.onHeap_eq]
    simpa [st1] using honHeap
  have hpNeed : p.1.snk.base.refs.stack.length + 1 ≤ fusedInlineNodes := by
    rw [hframe.refsStack_eq]
    simpa [st1] using hneed
  have hpLt : p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rw [hpCapEq]
    omega
  have hpush : FusedPushDenotes m1Alloc dictEnv p.1.mem p.1.snk (some p.2) =
      .ok (p.1.snk.pushStack (some p.2)) p.1.mem := by
    unfold FusedPushDenotes
    rw [if_neg hpFramesNe, if_pos hpLt]
    simp [writeStackSlotMem, hpStackPtr]
  have hpushB : FusedPushBuiltDenotes m1Alloc dictEnv p.1.mem p.1.snk
      (.ok p.2) = .ok (p.1.snk.pushStack (some p.2)) p.1.mem := by
    simpa [FusedPushBuiltDenotes] using hpush
  have hcall' : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) =
      ({ p.1 with
          snk := p.1.snk.pushStack (some p.2)
          mem := p.1.mem }, .ok ()) := by
    simp [sinkPushBuiltCall, hpushB]
  let t : ParserState :=
    { p.1 with
        snk := p.1.snk.pushStack (some p.2)
        mem := p.1.mem }
  have hcall : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) = (t, .ok ()) := by
    simpa [t] using hcall'
  have hsel' : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
      { s with i := stop } v = .ok (p.1, p.2) := by
    simpa [sourceNumberEffects, st1] using hsel
  have hparse : (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseNumber s =
      .ok t := by
    simp only [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter]
    unfold parseNumberSource
    dsimp only
    rw [hfastKind]
    dsimp only
    rw [hfastEnd, hfastVal]
    change parserNumberFinishConstruction
      (sourceNumberEffects sampleSingletons m1Alloc dictEnv)
      { s with i := stop }
      ((sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
        { s with i := stop } v) = .ok t
    rw [hsel']
    simp [parserNumberFinishConstruction, parserNumberPushBuiltOutcome,
      sourceNumberEffects, hcall]
  have ht_i : t.i = stop := by
    show p.1.i = stop
    rw [hframe.i_eq]
  have ht_doc : t.doc = s.doc := by
    show p.1.doc = s.doc
    rw [hframe.doc_eq]
  have ht_n : t.n = s.n := by
    show p.1.n = s.n
    rw [hframe.n_eq]
  have ht_ref : t.refusal = s.refusal := by
    show p.1.refusal = s.refusal
    rw [hframe.refusal_eq]
  have ht_pend : t.snk.base.pending = s.snk.base.pending := by
    simp [t, FusedDomState.pushStack, hframe.pending_eq, st1]
  have ht_frames : t.snk.base.frames = s.snk.base.frames := by
    simp [t, FusedDomState.pushStack, hframe.frames_eq, st1]
  have ht_root : t.snk.base.refs.root = s.snk.base.refs.root := by
    simp [t, FusedDomState.pushStack, hframe.refsRoot_eq, st1]
  have ht_stack : t.snk.base.refs.stack = s.snk.base.refs.stack ++ [some p.2] := by
    simp [t, FusedDomState.pushStack, hframe.refsStack_eq, st1]
  have ht_cap : t.snk.base.stackCap = fusedInlineNodes := by
    simp [t, FusedDomState.pushStack, hpCapEq]
  have ht_mem : t.mem = s.mem := by
    show p.1.mem = s.mem
    rw [hframe.mem_eq]
  have ht_stackPtr : t.snk.stackPtr = s.snk.stackPtr := by
    simp [t, FusedDomState.pushStack, hframe.stackPtr_eq, st1]
  have ht_cachePtr : t.snk.cachePtr = s.snk.cachePtr := by
    simp [t, FusedDomState.pushStack, hframe.cachePtr_eq, st1]
  have ht_scratch : t.snk.base.scratch = s.snk.base.scratch := by
    simp [t, FusedDomState.pushStack, hframe.scratch_eq, st1]
  have ht_key : t.snk.base.keyCache = s.snk.base.keyCache := by
    simp [t, FusedDomState.pushStack, hframe.keyCacheSlot_eq, st1]
  have ht_onHeap : t.snk.base.onHeap = s.snk.base.onHeap := by
    simp [t, FusedDomState.pushStack, hframe.onHeap_eq, st1]
  have herr' : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      x ∉ p.1.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact herrO
  have hslack' : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      p.1.snk.trackedOccurs x + 1 ≤
        p.1.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hslackO
  have hkc' : ∀ x, (.ok p.2 : Except Fail ObjId) = .ok x →
      x ∉ p.1.keyCache.ids := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hkcO
  have hpushInv := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinvP (.ok p.2)
    herr' hslack' hkc'
  have hinvT : ParserInv sampleSingletons t := by
    have h := hpushInv.1
    rw [hcall] at h
    exact h
  have ht_framesNe : t.snk.base.frames ≠ [] := by
    rw [ht_frames]
    exact hframes
  have ht_rootSlot : ParserRootSlot t.snk (some p.2) := by
    rw [ParserRootSlot.stack ht_framesNe]
    rw [ht_stack]
    have hlast : (s.snk.base.refs.stack ++ [some p.2]).getLast? =
        some (some p.2) := by
      simp [List.getLast?_append]
    rw [hlast]
  have ht_invEq : t.snk.base.refs.inv = p.1.snk.base.refs.inv := by
    simp [t, FusedDomState.pushStack]
  have hcellT : CellIs t.snk.base.refs.inv p.2 (.int (PyLong.ofInt v)) := by
    rw [ht_invEq]
    exact hcell
  have hvalT : ParserValueDenotes sampleSingletons t.mem t.snk (some p.2)
      (.number lex) :=
    ParserValueDenotes.number (S := sampleSingletons) (m := t.mem)
      (st := t.snk) (o := p.2) (lex := lex) (py := .int (PyLong.ofInt v))
      hcellT hnum
  have hpresInv : ∀ x c, st1.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c', p.1.snk.base.refs.inv.heap.lookup x = some c' ∧
        c'.obj = c.obj := by
    intro x c hx
    rcases hden with ⟨out', hpost⟩ | ⟨out', e', hpost⟩
    · unfold longFromLongLong at hpost
      dsimp only at hpost
      obtain ⟨halloc, -⟩ := hpost
      unfold AllocPost at halloc
      rcases halloc with ⟨o, hr, hfresh, hown0, hbor0, ht⟩
      rw [ht]
      unfold Invocation.alloc
      exact ⟨c, Heap.lookup_append_of_some hx _, rfl⟩
    · unfold longFromLongLong at hpost
      dsimp only at hpost
      obtain ⟨hrnull, -⟩ := hpost
      cases hrnull
  have hpresT : ∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c', t.snk.base.refs.inv.heap.lookup x = some c' ∧
        c'.obj = c.obj := by
    intro x c hx
    obtain ⟨c', hc', hobj⟩ := hpresInv x c hx
    refine ⟨c', ?_, hobj⟩
    rw [ht_invEq]
    exact hc'
  have hp1_err : p.1.snk.base.refs.inv.err = st1.snk.base.refs.inv.err := by
    rcases hden with ⟨out', hpost⟩ | ⟨out', e', hpost⟩
    · unfold longFromLongLong at hpost
      dsimp only at hpost
      obtain ⟨halloc, -⟩ := hpost
      unfold AllocPost at halloc
      rcases halloc with ⟨o, hr, hfresh, hown0, hbor0, ht⟩
      rw [ht]
      unfold Invocation.alloc
      rfl
    · unfold longFromLongLong at hpost
      dsimp only at hpost
      obtain ⟨hrnull, -⟩ := hpost
      cases hrnull
  have ht_invErr : t.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
    have h1 : t.snk.base.refs.inv.err = p.1.snk.base.refs.inv.err := by
      rw [ht_invEq]
    rw [h1, hp1_err]
  refine ⟨t, p.2, hparse, hinvT, ht_i, ht_doc, ht_n, ht_ref, ht_pend,
    ht_frames, ht_root, ht_stack, ht_cap, ht_mem, ht_stackPtr, ht_cachePtr,
    ht_scratch, ht_key, ht_onHeap, ht_rootSlot, hvalT, hpresT, ht_invErr⟩

private theorem materializeInnerWitness_objectOne_parserRun
    (s : ParserState)
    (hdoc : s.doc = ByteString.literal
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D])
    (hn : s.n = 7) (hi : s.i = 0)
    (hinv : ParserInv sampleSingletons s)
    (hmemwf : s.mem.WF)
    (hstackPtr : s.snk.stackPtr = none)
    (hcachePtr : s.snk.cachePtr = none)
    (hframes0 : s.snk.base.frames = [])
    (hstack0 : s.snk.base.refs.stack = [])
    (hroot0 : s.snk.base.refs.root = none)
    (hpend0 : s.snk.base.pending = none)
    (honHeap : s.snk.base.onHeap = false)
    (hcap0 : s.snk.base.stackCap = 0)
    (hscratch0 : s.snk.base.scratch = ScratchState.empty)
    (hkey0 : s.snk.base.keyCache = none)
    (hcacheEn0 : s.snk.base.cacheEnabled = false)
    (hcacheOn0 : s.cacheOn = false)
    (hkeyState0 : s.keyCache = initialKeyCache)
    (hfreshCell3 : s.mem.cells 3 = none)
    (hfreshCP3 : (3 : ObjId) ∉ s.snk.base.refs.inv.heap.objects)
    (herrsNone : s.snk.base.refs.inv.err = none) :
    ∃ (t : ParserState) (r : ObjId),
      parserRunSourceInv materializeInnerWitnessFullOps s = .ok t ∧
      t.snk.base.frames = [] ∧
      t.snk.base.pending = none ∧
      t.snk.base.refs.root = some r ∧
      t.snk.stackPtr = none ∧
      t.snk.cachePtr = none ∧
      t.snk.base.scratch = ScratchState.empty ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk (some r) ∧
      ParserValueDenotes sampleSingletons t.mem t.snk (some r)
        (.object [([0x61], .number (ByteString.literal [0x31]))]) := by
  let H := materializeInnerWitnessFullOps
  let doc : Bytes := ByteString.literal
    [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]
  have hdoc' : s.doc = doc := by simpa [doc] using hdoc
  have hdocSize : doc.size = 7 := by simp [doc, ByteString.size_literal]
  let s3 : ParserState :=
    { { s with cacheOn := parserCacheUsable s } with
      keyCache := keyCacheBegin s.keyCache s.n }
  have hpu : parserCacheUsable s = false := by
    simp [parserCacheUsable, FusedCacheUsableDenote, hcacheEn0]
  have hkb : keyCacheBegin s.keyCache s.n = s.keyCache := by
    rw [hkeyState0, hn]
    have htd : initialKeyCache.tornDown = false := rfl
    unfold keyCacheBegin
    rw [if_neg (by rw [htd]; decide)]
    have hen : decide (7 ≤ keyCacheDocLimit) = true := by
      unfold keyCacheDocLimit
      decide
    rw [hen]
    rfl
  have hs3_doc : s3.doc = doc := by simpa [s3] using hdoc'
  have hs3_n : s3.n = 7 := by simpa [s3] using hn
  have hs3_i0 : s3.i = 0 := by simpa [s3] using hi
  have hs3_kc : s3.keyCache = initialKeyCache := by
    change keyCacheBegin s.keyCache s.n = initialKeyCache
    rw [hkb, hkeyState0]
  have hshape3 : s3.n = s3.doc.size := by
    rw [hs3_n, hs3_doc]
    exact hdocSize.symm
  have hskip3 : parserSkipWs s3 = s3 := by
    apply parserSkipWs_eq_of_nonws_state
    · rw [hs3_i0, hs3_n]
      decide
    · exact hshape3
    · rw [hs3_doc, hs3_i0]
      decide
  have hs3init : parserRunInitInv s = s3 := by
    have hdef : parserRunInitInv s = parserSkipWs s3 := rfl
    rw [hdef]
    exact hskip3
  have hinv_s3 : ParserInv sampleSingletons s3 := by
    have h := (parserRunInitInv_parserInv (S := sampleSingletons) hinv).1
    simpa [hs3init] using h
  let sOpen : ParserState := { s3 with i := 1 }
  have hsOpen_i : sOpen.i = 1 := rfl
  have hsOpen_doc : sOpen.doc = doc := by simpa [sOpen] using hs3_doc
  have hsOpen_n : sOpen.n = 7 := by simpa [sOpen] using hs3_n
  have hopen : openState s3 = sOpen := by
    have hpos : s3.i + 1 < s3.n := by
      rw [hs3_i0, hs3_n]
      decide
    have hnw1 : Zjson.ParserProof.Core.isWsSpace
        ((s3.doc[s3.i + 1]?).getD 0).toNat = false := by
      rw [hs3_doc, hs3_i0]
      decide
    have h := openState_nonws_of_sample hshape3 hpos hnw1
    simpa [sOpen, hs3_i0] using h
  have hinvOpen : ParserInv sampleSingletons sOpen := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := s3) (i := 1)
      hinv_s3 (by rw [hs3_n]; decide)
    simpa [sOpen] using h
  have hs3_frames0 : s3.snk.base.frames = [] := by simpa [s3] using hframes0
  have hs3_stack0 : s3.snk.base.refs.stack = [] := by simpa [s3] using hstack0
  have hs3_stackPtr : s3.snk.stackPtr = none := by simpa [s3] using hstackPtr
  have hs3_cachePtr : s3.snk.cachePtr = none := by simpa [s3] using hcachePtr
  have hs3_root0 : s3.snk.base.refs.root = none := by simpa [s3] using hroot0
  have hs3_pend0 : s3.snk.base.pending = none := by simpa [s3] using hpend0
  have hs3_onHeap : s3.snk.base.onHeap = false := by simpa [s3] using honHeap
  have hs3_cap0 : s3.snk.base.stackCap = 0 := by simpa [s3] using hcap0
  have hs3_scratch0 : s3.snk.base.scratch = ScratchState.empty := by
    simpa [s3] using hscratch0
  have hs3_keyNone : s3.snk.base.keyCache = none := by simpa [s3] using hkey0
  have hs3_cacheEn : s3.snk.base.cacheEnabled = false := by
    simpa [s3] using hcacheEn0
  have hs3_errNone : s3.snk.base.refs.inv.err = none := by
    simpa [s3] using herrsNone
  have hs3_mem : s3.mem = s.mem := rfl
  have hs3_memwf : s3.mem.WF := by simpa [hs3_mem] using hmemwf
  have hs3_freshCell3 : s3.mem.cells 3 = none := by
    rw [hs3_mem]
    exact hfreshCell3
  have hs3_freshCP3 : (3 : ObjId) ∉ s3.snk.base.refs.inv.heap.objects := by
    simpa [s3] using hfreshCP3
  let base' : FusedBuilderState :=
    { s3.snk.base with frames := s3.snk.base.frames ++
        [{ isObject := true, start := s3.snk.base.refs.stack.length,
           failed := false }] }
  let sLoop : ParserState :=
    { sOpen with snk := { s3.snk with base := base' } }
  have hbegin : sinkBeginCall true sOpen = (sLoop, .ok ()) := by
    simp [sinkBeginCall, FusedBeginDenotes, sLoop, sOpen, base',
      hs3_frames0, hs3_stack0, maxFrames]
  have hinvLoop : ParserInv sampleSingletons sLoop := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinvOpen true).1
    rw [hbegin] at h
    exact h
  have hsLoop_i : sLoop.i = 1 := rfl
  have hsLoop_doc : sLoop.doc = doc := by simpa [sLoop] using hsOpen_doc
  have hsLoop_n : sLoop.n = 7 := by simpa [sLoop] using hsOpen_n
  have hsLoop_kc : sLoop.keyCache = initialKeyCache := by
    simpa [sLoop, sOpen] using hs3_kc
  have hsLoop_frames : sLoop.snk.base.frames = [c18ObjectFrame] := by
    simp [sLoop, sOpen, base', c18ObjectFrame, hs3_frames0, hs3_stack0]
  have hsLoop_stack : sLoop.snk.base.refs.stack = [] := by
    simpa [sLoop, sOpen, base', hs3_stack0] using hs3_stack0
  have hsLoop_root : sLoop.snk.base.refs.root = none := by
    simpa [sLoop, sOpen, base'] using hs3_root0
  have hsLoop_pend : sLoop.snk.base.pending = none := by
    simpa [sLoop, sOpen, base'] using hs3_pend0
  have hsLoop_cap0 : sLoop.snk.base.stackCap = 0 := by
    simpa [sLoop, sOpen, base'] using hs3_cap0
  have hsLoop_stackPtr : sLoop.snk.stackPtr = none := by
    simpa [sLoop, sOpen, base'] using hs3_stackPtr
  have hsLoop_cachePtr : sLoop.snk.cachePtr = none := by
    simpa [sLoop, sOpen, base'] using hs3_cachePtr
  have hsLoop_scratch : sLoop.snk.base.scratch = ScratchState.empty := by
    simpa [sLoop, sOpen, base'] using hs3_scratch0
  have hsLoop_onHeap : sLoop.snk.base.onHeap = false := by
    simpa [sLoop, sOpen, base'] using hs3_onHeap
  have hsLoop_keyNone : sLoop.snk.base.keyCache = none := by
    simpa [sLoop, sOpen, base'] using hs3_keyNone
  have hsLoop_cacheEn : sLoop.snk.base.cacheEnabled = false := by
    simpa [sLoop, sOpen, base'] using hs3_cacheEn
  have hsLoop_errNone : sLoop.snk.base.refs.inv.err = none := by
    simpa [sLoop, sOpen, base'] using hs3_errNone
  have hsLoop_mem : sLoop.mem = s.mem := by
    simpa [sLoop, sOpen] using hs3_mem
  have hsLoop_memwf : sLoop.mem.WF := by simpa [hsLoop_mem] using hmemwf
  have hsLoop_freshCell3 : sLoop.mem.cells 3 = none := by
    rw [hsLoop_mem]
    exact hfreshCell3
  have hsLoop_freshCP3 : (3 : ObjId) ∉ sLoop.snk.base.refs.inv.heap.objects := by
    simpa [sLoop, sOpen, base'] using hs3_freshCP3
  let sLookup : ParserState :=
    { sLoop with keyCache := recordKeyCacheMiss initialKeyCache }
  have hkeyLookup : keyCacheLookupInv sLoop [0x61] 1 = (none, sLookup) := by
    unfold keyCacheLookupInv
    dsimp only
    simp [hsLoop_kc, materializeInnerKeyCacheLookup_initial_a, sLookup]
  have hlookupContract := keyCacheLookupInv_contract (S := sampleSingletons)
    (s := sLoop) (bytes := [0x61]) (len := 1) hinvLoop (by decide)
  dsimp only at hlookupContract
  rw [hkeyLookup] at hlookupContract
  have hinvLookup : ParserInv sampleSingletons sLookup := hlookupContract.1
  have hsLookup_i : sLookup.i = 1 := rfl
  have hsLookup_doc : sLookup.doc = doc := by simpa [sLookup] using hsLoop_doc
  have hsLookup_n : sLookup.n = 7 := by simpa [sLookup] using hsLoop_n
  have hsLookup_kc : sLookup.keyCache = recordKeyCacheMiss initialKeyCache := rfl
  have hsLookup_frames : sLookup.snk.base.frames = [c18ObjectFrame] := by
    simpa [sLookup] using hsLoop_frames
  have hsLookup_stack : sLookup.snk.base.refs.stack = [] := by
    simpa [sLookup] using hsLoop_stack
  have hsLookup_root : sLookup.snk.base.refs.root = none := by
    simpa [sLookup] using hsLoop_root
  have hsLookup_pend : sLookup.snk.base.pending = none := by
    simpa [sLookup] using hsLoop_pend
  have hsLookup_cap0 : sLookup.snk.base.stackCap = 0 := by
    simpa [sLookup] using hsLoop_cap0
  have hsLookup_stackPtr : sLookup.snk.stackPtr = none := by
    simpa [sLookup] using hsLoop_stackPtr
  have hsLookup_cachePtr : sLookup.snk.cachePtr = none := by
    simpa [sLookup] using hsLoop_cachePtr
  have hsLookup_scratch : sLookup.snk.base.scratch = ScratchState.empty := by
    simpa [sLookup] using hsLoop_scratch
  have hsLookup_onHeap : sLookup.snk.base.onHeap = false := by
    simpa [sLookup] using hsLoop_onHeap
  have hsLookup_keyNone : sLookup.snk.base.keyCache = none := by
    simpa [sLookup] using hsLoop_keyNone
  have hsLookup_cacheEn : sLookup.snk.base.cacheEnabled = false := by
    simpa [sLookup] using hsLoop_cacheEn
  have hsLookup_errNone : sLookup.snk.base.refs.inv.err = none := by
    simpa [sLookup] using hsLoop_errNone
  have hsLookup_memwf : sLookup.mem.WF := by
    simpa [sLookup] using hsLoop_memwf
  have hsLookup_freshCell3 : sLookup.mem.cells 3 = none := by
    simpa [sLookup] using hsLoop_freshCell3
  have hsLookup_freshCP3 :
      (3 : ObjId) ∉ sLookup.snk.base.refs.inv.heap.objects := by
    simpa [sLookup] using hsLoop_freshCP3
  have hsLookup_body : parserBodyBytes sLookup 2 3 = [0x61] := by
    unfold parserBodyBytes
    rw [hsLookup_doc, ByteString.toList_eq_data_toList,
      ByteString.data_toList_take, ByteString.data_toList_drop,
      ByteString.data_toList_literal]
    rfl
  have hd1 : doc[1]? = some 0x22 := by dsimp only [doc]; decide
  have hd2 : doc[2]? = some 0x61 := by dsimp only [doc]; decide
  have hd3 : doc[3]? = some 0x22 := by dsimp only [doc]; decide
  obtain ⟨tKey, k, hsourceKey, htKey_i, htKey_doc, htKey_n,
    htKey_frames, htKey_stack, htKey_root, htKey_pend, htKey_cap,
    htKey_stackPtr, htKey_cachePtr, htKey_scratch, htKey_onHeap,
    htKey_baseKey, hinvKey, hKeyCell, htKey_err⟩ :=
    materializeInnerWitness_parseStringKeyA (doc := doc) (s := sLookup)
      hsLookup_doc hsLookup_n hsLookup_i hdocSize hd1 hd2 hd3 hsLookup_body
      hsLookup_frames hsLookup_stack hsLookup_root hsLookup_pend hsLookup_cap0
      hsLookup_stackPtr hsLookup_cachePtr hsLookup_scratch hsLookup_onHeap
      hsLookup_cacheEn hsLookup_keyNone hsLookup_kc hsLookup_memwf
      hsLookup_freshCell3 hsLookup_freshCP3 hsLookup_errNone hinvLookup
  have hkeyeq : parseObjectKeyInv H sLoop = .ok tKey := by
    unfold parseObjectKeyInv
    dsimp only
    have hcond : sLoop.keyCache.enabled ∧ sLoop.i + 2 < sLoop.n ∧
        sLoop.doc[sLoop.i]? = some 0x22 ∧
        sLoop.doc[sLoop.i + 2]? = some 0x22 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsLoop_kc]
        rfl
      · rw [hsLoop_i, hsLoop_n]
        omega
      · rw [hsLoop_i, hsLoop_doc]
        decide
      · rw [hsLoop_i, hsLoop_doc]
        decide
    rw [if_pos hcond]
    have hkcByte : sLoop.doc[sLoop.i + 1]? = some 0x61 := by
      rw [hsLoop_i, hsLoop_doc]
      decide
    rw [hkcByte]
    dsimp only
    rw [if_pos (by decide : 0x20 ≤ (0x61 : UInt8).toNat ∧
        (0x61 : UInt8).toNat < 0x80 ∧ (0x61 : UInt8) ≠ 0x22 ∧
        (0x61 : UInt8) ≠ 0x5C)]
    rw [show keyCacheLookup sLoop.keyCache [0x61] 1 =
        (none, recordKeyCacheMiss initialKeyCache) by
          rw [hsLoop_kc]
          exact materializeInnerKeyCacheLookup_initial_a]
    dsimp only
    rw [show { sLoop with keyCache := recordKeyCacheMiss initialKeyCache } =
        sLookup from rfl]
    have hsourceH : H.ops.parseString sLookup true = .ok tKey := by
      simpa [H, materializeInnerWitnessFullOps, sourceFullInvOps,
        sourceFullOps, parseStringSourceAdapter] using hsourceKey
    exact hsourceH
  let tColon : ParserState := { tKey with i := 5 }
  have htColon_i : tColon.i = 5 := rfl
  have htColon_doc : tColon.doc = doc := by simpa [tColon] using htKey_doc
  have htColon_n : tColon.n = 7 := by simpa [tColon] using htKey_n
  have htColon_frames : tColon.snk.base.frames = [c18ObjectFrame] := by
    simpa [tColon] using htKey_frames
  have htColon_stack : tColon.snk.base.refs.stack = [some k] := by
    simpa [tColon] using htKey_stack
  have htColon_root : tColon.snk.base.refs.root = none := by
    simpa [tColon] using htKey_root
  have htColon_pend : tColon.snk.base.pending = none := by
    simpa [tColon] using htKey_pend
  have htColon_cap : tColon.snk.base.stackCap = fusedInlineNodes := by
    simpa [tColon] using htKey_cap
  have htColon_stackPtr : tColon.snk.stackPtr = none := by
    simpa [tColon] using htKey_stackPtr
  have htColon_cachePtr : tColon.snk.cachePtr = none := by
    simpa [tColon] using htKey_cachePtr
  have htColon_scratch : tColon.snk.base.scratch = ScratchState.empty := by
    simpa [tColon] using htKey_scratch
  have htColon_onHeap : tColon.snk.base.onHeap = false := by
    simpa [tColon] using htKey_onHeap
  have htColon_baseKey : tColon.snk.base.keyCache = none := by
    simpa [tColon] using htKey_baseKey
  have hinvColon : ParserInv sampleSingletons tColon := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := tKey) (i := 5)
      hinvKey (by rw [htKey_n]; decide)
    simpa [tColon] using h
  have hcolon_eq : parseObjectColon tKey = .ok tColon := by
    unfold parseObjectColon
    dsimp only
    have hcond : tKey.i < tKey.n ∧ tKey.doc[tKey.i]? = some 0x3A := by
      rw [htKey_i, htKey_n, htKey_doc]
      decide
    rw [if_pos hcond]
    simp [tColon, htKey_i]
  have hskip_colon : parserSkipWs tColon = tColon := by
    apply parserSkipWs_eq_of_nonws_state
    · rw [htColon_i, htColon_n]
      omega
    · rw [htColon_n, htColon_doc]
      exact hdocSize.symm
    · rw [htColon_doc, htColon_i]
      decide
  have htColon_need : tColon.snk.base.refs.stack.length + 1 ≤
      fusedInlineNodes := by
    rw [htColon_stack]
    simp [fusedInlineNodes]
  have htColon_framesNe : tColon.snk.base.frames ≠ [] := by
    rw [htColon_frames]
    decide
  have hfastKind :
      (fastNumberAtSource tColon.doc tColon.n tColon.i).kind = .integer := by
    rw [htColon_doc, htColon_n, htColon_i]
    decide
  have hfastEnd :
      (fastNumberAtSource tColon.doc tColon.n tColon.i).end = 6 := by
    rw [htColon_doc, htColon_n, htColon_i]
    decide
  have hfastVal :
      (fastNumberAtSource tColon.doc tColon.n tColon.i).ival = 1 := by
    rw [htColon_doc, htColon_n, htColon_i]
    decide
  have hstop : 6 ≤ tColon.n := by rw [htColon_n]; decide
  obtain ⟨tNum, oNum, hparseNum, hinvTNum, htNum_i, htNum_doc, htNum_n,
    htNum_ref, htNum_pend, htNum_frames, htNum_root, htNum_stack,
    htNum_cap, htNum_mem, htNum_stackPtr, htNum_cachePtr, htNum_scratch,
    htNum_key, htNum_onHeap, htNum_rootSlot, hvalNum, hpresNum,
    hErrNum⟩ :=
    materializeInnerWitness_fastSignedNumber_ok_room (s := tColon)
      (lex := ByteString.literal [0x31]) (v := 1) (stop := 6)
      hinvColon htColon_scratch htColon_baseKey htColon_onHeap
      htColon_stackPtr htColon_cachePtr htColon_framesNe htColon_cap
      htColon_need hfastKind hfastEnd hfastVal hstop
      materializeInnerWitness_numberOne_numDen
  have hnumH : H.ops.parseNumber tColon = .ok tNum := by
    simpa [H, materializeInnerWitnessFullOps] using hparseNum
  have htNum_n7 : tNum.n = 7 := htNum_n.trans htColon_n
  have htNum_docD : tNum.doc = doc := htNum_doc.trans htColon_doc
  let preEnd : ParserState := { tNum with i := 7 }
  have htail_obj : objectTailChoiceInv H tNum =
      .finish (applyEndResult preEnd
        (sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv preEnd)) := by
    unfold objectTailChoiceInv
    dsimp only
    have hcond : tNum.i < tNum.n ∧ tNum.doc[tNum.i]? = some 0x7D := by
      rw [htNum_i, htNum_n7, htNum_docD]
      decide
    rw [if_pos hcond]
    have hs2 : ({ tNum with i := tNum.i + 1 } : ParserState) = preEnd := by
      rw [htNum_i]
    rw [hs2]
    have hHend : H.ops.endObject =
        sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv := by
      simp [H, materializeInnerWitnessFullOps, sourceFullInvOps, sourceFullOps]
    rw [hHend]
  have hpreEnd_i : preEnd.i = 7 := rfl
  have hpreEnd_n : preEnd.n = 7 := by
    simpa [preEnd] using htNum_n.trans htColon_n
  have hpreEnd_doc : preEnd.doc = doc := by
    simpa [preEnd] using htNum_doc.trans htColon_doc
  have hpreEnd_frames : preEnd.snk.base.frames = [c18ObjectFrame] := by
    simpa [preEnd] using htNum_frames.trans htColon_frames
  have hpreEnd_stack : preEnd.snk.base.refs.stack = [some k, some oNum] := by
    have h := htNum_stack
    have h2 : tColon.snk.base.refs.stack = [some k] := htColon_stack
    rw [h2] at h
    simpa [preEnd] using h
  have hpreEnd_root : preEnd.snk.base.refs.root = none := by
    simpa [preEnd] using htNum_root.trans htColon_root
  have hpreEnd_pend : preEnd.snk.base.pending = none := by
    simpa [preEnd] using htNum_pend.trans htColon_pend
  have hpreEnd_cap : preEnd.snk.base.stackCap = fusedInlineNodes := by
    simpa [preEnd] using htNum_cap
  have hpreEnd_stackPtr : preEnd.snk.stackPtr = none := by
    rw [show preEnd.snk.stackPtr = tNum.snk.stackPtr from rfl, htNum_stackPtr]
    exact htColon_stackPtr
  have hpreEnd_cachePtr : preEnd.snk.cachePtr = none := by
    rw [show preEnd.snk.cachePtr = tNum.snk.cachePtr from rfl, htNum_cachePtr]
    exact htColon_cachePtr
  have hpreEnd_scratch : preEnd.snk.base.scratch = ScratchState.empty := by
    rw [show preEnd.snk.base.scratch = tNum.snk.base.scratch from rfl,
      htNum_scratch]
    exact htColon_scratch
  have hinvPreEnd : ParserInv sampleSingletons preEnd := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := tNum) (i := 7)
      hinvTNum (by rw [htNum_n7]; decide)
    simpa [preEnd] using h
  have hkeyPre : ∃ kps : PyStr,
      CellIs preEnd.snk.base.refs.inv k (.str kps) ∧
        kps.codePoints = [0x61] := by
    obtain ⟨kps, hcellK, hcpsK⟩ := hKeyCell
    rcases hcellK with ⟨ck, hlookK, hobjK⟩
    obtain ⟨ck', hlookK', hobjK'⟩ := hpresNum k ck hlookK
    refine ⟨kps, ?_, hcpsK⟩
    exact ⟨ck', hlookK', by rw [hobjK', hobjK]⟩
  have hvalPre : ParserValueDenotes sampleSingletons preEnd.mem preEnd.snk
      (some oNum) (.number (ByteString.literal [0x31])) := by
    simpa [preEnd] using hvalNum
  have herrPreNone : preEnd.snk.base.refs.inv.err = none := by
    have h1 : tNum.snk.base.refs.inv.err = tColon.snk.base.refs.inv.err :=
      hErrNum
    have h2 : tColon.snk.base.refs.inv.err = tKey.snk.base.refs.inv.err := rfl
    have h3 : tKey.snk.base.refs.inv.err = none := htKey_err
    simpa [preEnd] using (h1.trans (h2.trans h3))
  have herrPre : preEnd.snk.base.refs.inv.errRefs = [] := by
    simp [Invocation.errRefs, herrPreNone]
  have hkErr : k ∉ preEnd.snk.base.refs.inv.errRefs := by
    rw [herrPre]
    simp
  have hvErr : oNum ∉ preEnd.snk.base.refs.inv.errRefs := by
    rw [herrPre]
    simp
  have hneKV : k ≠ oNum := by
    intro hkv
    obtain ⟨kps, hcellK, hcpsK⟩ := hkeyPre
    obtain ⟨oV, pyV, hslotV, hcellV, hnumV⟩ :=
      ParserValueDenotes.number_cell hvalPre
    have hov : oV = oNum := (Option.some.inj hslotV).symm
    rcases hcellK with ⟨ck, hlookK, hobjK⟩
    rcases hcellV with ⟨cv, hlookV, hobjV⟩
    have hlookK' : preEnd.snk.base.refs.inv.heap.lookup oV = some ck := by
      rw [hov, ← hkv]
      exact hlookK
    have hEqCell : ck = cv :=
      Option.some.inj (hlookK'.symm.trans hlookV)
    have hEqPy : pyV = .str kps := by
      have hcv : cv.obj = .str kps := by
        rw [← hEqCell]
        exact hobjK
      exact hobjV.symm.trans hcv
    exact materializeInnerNumberObject_not_str hnumV kps hEqPy
  have hfEnd : preEnd.snk.base.frames = [] ++ [c18ObjectFrame] := by
    simpa using hpreEnd_frames
  have hspace : (popLastFrame preEnd.snk).base.frames = [] ∨
      ((popLastFrame preEnd.snk).base.refs.stack.take
          c18ObjectFrame.start).length <
        (popLastFrame preEnd.snk).base.stackCap := by
    left
    rw [popLastFrame_of_split (f := c18ObjectFrame) (rest := []) hfEnd]
  obtain ⟨stObj, mObj, dObj, houtObj, hObjFrames, hObjPend, hObjRoot,
    hObjStackPtr, hObjCachePtr, hObjScratch, hObjMem, hObjRootSlot,
    hObjVal⟩ :=
    materializeInnerSourceEndObjectAdapter_ok_number (pre := preEnd)
      (f := c18ObjectFrame) (k := k) (v := oNum)
      (lex := ByteString.literal [0x31])
      hinvPreEnd hfEnd rfl rfl rfl hpreEnd_stack hpreEnd_root hpreEnd_pend
      hpreEnd_cap hkeyPre hvalPre hneKV hkErr hvErr hspace
  let final : ParserState := { preEnd with snk := stObj, mem := mObj }
  have hloopObj : parseObjectLoopInv H 15 0 sLoop = .ok final := by
    unfold parseObjectLoopInv
    dsimp only
    rw [hkeyeq]
    dsimp only
    rw [hcolon_eq]
    dsimp only
    rw [hskip_colon]
    rw [htColon_i, htColon_n, htColon_doc]
    rw [if_neg (by decide : ¬ (5 ≥ 7))]
    rw [show doc[5]? = some 0x31 by dsimp only [doc]; decide]
    dsimp only
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x22))]
    rw [if_neg (by decide : ¬ ((0x31 : UInt8) = 0x2D))]
    rw [if_pos (by decide : (0x30 : UInt8) ≤ 0x31 ∧
      (0x31 : UInt8) ≤ 0x39)]
    rw [hnumH]
    dsimp only
    rw [htail_obj]
    dsimp only
    rw [houtObj]
    simp [applyEndResult, final]
  have hobjAux : parseObjectAuxInv H 16 0 s3 = .ok final := by
    have hstep := materializeInnerParseObjectAuxInv_step
      (H := H) (f := 15) (depth := 0) (s := s3) (s1 := sOpen) (s2 := sLoop)
      hopen
      (by rw [hsOpen_i, hsOpen_n]; omega)
      (by rw [hsOpen_i, hsOpen_doc]; decide)
      (by rw [hsOpen_i, hsOpen_doc]; decide)
      hbegin
    rw [show (16 : Nat) = 15 + 1 from rfl, hstep]
    exact hloopObj
  have hs3_i : s3.i = 0 := hs3_i0
  have hvalueHere : parseValueHereSourceInv H 0 s3 = .ok final := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 16 + 1 by
      rw [hs3_n, hs3_i]]
    refine materializeInnerParseValueHereAuxInv_object_step
      (H := H) (f := 16) (depth := 0) (s := s3) (out := .ok final)
      ?_ ?_ ?_ ?_ hobjAux
    · rw [hs3_i, hs3_n]
      decide
    · rw [hs3_doc, hs3_i]
      decide
    · rw [hs3_i, hs3_doc, hs3_n]
      decide
    · decide
  have hvalueInit : parseValueHereSourceInv H 0 (parserRunInitInv s) =
      .ok final := by
    rw [hs3init]
    exact hvalueHere
  have hfinal_doc : final.doc = doc := by
    have h1 : tNum.doc = doc := htNum_doc.trans htColon_doc
    simpa [final, preEnd] using h1
  have hfinal_n : final.n = 7 := by
    have h1 : tNum.n = 7 := htNum_n.trans htColon_n
    simpa [final, preEnd] using h1
  have hfinal_i : final.i = 7 := rfl
  have hnot : ¬ final.i < final.n := by
    rw [hfinal_i, hfinal_n]
    omega
  have hskip : parserSkipWs final = final := by
    unfold parserSkipWs
    simp [hnot]
  have hnotrail : ¬ (parserSkipWs final).i < (parserSkipWs final).n := by
    rw [hskip]
    exact hnot
  have hrunH : parserRunSourceInv H s = .ok final := by
    have h := parserRunSourceInv_ok_of_value_ok (H := H) (s := s)
      (s4 := final) hvalueInit hnotrail
    simpa [hskip] using h
  have hrun : parserRunSourceInv materializeInnerWitnessFullOps s =
      .ok final := by
    simpa [H] using hrunH
  have hA : H.A.Admissible := by
    simpa [H, materializeInnerWitnessFullOps, sourceFullInvOps]
      using m1Alloc_admissible
  have hinvFinal : ParserInv sampleSingletons final := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons)
      H hA hinv
    have h := hcontract.1.inv
    simpa [hrunH, ScanOutcome.state, final] using h
  have hfinal_frames : final.snk.base.frames = [] := hObjFrames
  have hfinal_pend : final.snk.base.pending = none := hObjPend
  have hfinal_root : final.snk.base.refs.root = some dObj := hObjRoot
  have hfinal_stackPtr : final.snk.stackPtr = none := by
    rw [show final.snk.stackPtr = stObj.stackPtr from rfl, hObjStackPtr]
    exact hpreEnd_stackPtr
  have hfinal_cachePtr : final.snk.cachePtr = none := by
    rw [show final.snk.cachePtr = stObj.cachePtr from rfl, hObjCachePtr]
    exact hpreEnd_cachePtr
  have hfinal_scratch : final.snk.base.scratch = ScratchState.empty := by
    rw [show final.snk.base.scratch = stObj.base.scratch from rfl, hObjScratch]
    exact hpreEnd_scratch
  have hfinal_rootSlot : ParserRootSlot final.snk (some dObj) := by
    change ParserRootSlot stObj (some dObj)
    exact hObjRootSlot
  have hfinal_val : ParserValueDenotes sampleSingletons final.mem final.snk
      (some dObj) (.object [([0x61],
        .number (ByteString.literal [0x31]))]) := by
    change ParserValueDenotes sampleSingletons mObj stObj (some dObj)
      (.object [([0x61], .number (ByteString.literal [0x31]))])
    exact hObjVal
  refine ⟨final, dObj, hrun, hfinal_frames, hfinal_pend, hfinal_root,
    hfinal_stackPtr, hfinal_cachePtr, hfinal_scratch, hinvFinal,
    hfinal_rootSlot, hfinal_val⟩

/-- Concrete accept witness for the full-parser `{"a":1}` path on the
materialized initial state. -/
theorem materializeInnerWitness_objectOne_value :
    materializeInnerWitnessValueResult
      (materializeInnerWitnessDefault
        (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D])
        materializeInnerWitnessFullOps witnessesFallbackTinyOps
        materializeInnerWitnessUtf8Accept)
      materializeInnerStatusOk 0 0 := by
  let bs : Bytes := ByteString.literal
    [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]
  let ops := materializeInnerWitnessFullOps
  let fallback := witnessesFallbackTinyOps
  let utf8ok := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8ok
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 7
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hInit : Invocation.MultiSafe sampleSingletons
      (materializeInnerInitialInvocation sampleSingletons) :=
    Invocation.Safe.toMultiSafe
      (by decide : Invocation.Safe sampleSingletons
        (materializeInnerInitialInvocation sampleSingletons))
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0, env, ops, fallback, utf8ok, m0, out, m, bs]
      using materializeInnerBaseState_parserInv (S := sampleSingletons)
        (A := m1Alloc) (E := dictEnv) ops fallback utf8ok hInit hm0wf
        materializeInnerWitnessDoc 7
  have hdoc : s0.doc = ByteString.literal
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D] := by
    decide
  have hn : s0.n = 7 := rfl
  have hi : s0.i = 0 := rfl
  have hstackPtr0 : s0.snk.stackPtr = none := rfl
  have hcachePtr0 : s0.snk.cachePtr = none := rfl
  have hframes0 : s0.snk.base.frames = [] := rfl
  have hstack0 : s0.snk.base.refs.stack = [] := rfl
  have hroot0 : s0.snk.base.refs.root = none := rfl
  have hpend0 : s0.snk.base.pending = none := rfl
  have honHeap0 : s0.snk.base.onHeap = false := rfl
  have hcap00 : s0.snk.base.stackCap = 0 := rfl
  have hscratch0 : s0.snk.base.scratch = ScratchState.empty := rfl
  have hkey0 : s0.snk.base.keyCache = none := rfl
  have hcacheEn0 : s0.snk.base.cacheEnabled = false := by
    have h : decide (keyCacheMinDocument ≤ 7) = false := by decide
    simpa [s0, materializeInnerBaseState, materializeInnerSnkStart,
      FusedInitDenotes, env, materializeInnerEnvOf] using h
  have hcacheOn0 : s0.cacheOn = false := rfl
  have hkeyState0 : s0.keyCache = initialKeyCache := rfl
  have hmemwf0 : s0.mem.WF := by
    rw [show s0.mem = m0 from rfl]
    exact hm0wf
  have hm3 : m.cells 3 = none := by
    simp [m, materializeInnerWitnessMem]
  have hm03 : m0.cells 3 = none := by
    have hid3 : (3 : AllocId) ≠ out.alloc := by
      simp [out, materializeInnerWitnessOutDesc]
    have h := materializeInnerWriteOutcome_cells_other m out 0 0 0 hid3
    rw [h]
    exact hm3
  have hfreshCell3 : s0.mem.cells 3 = none := by
    simpa [s0, materializeInnerBaseState] using hm03
  have hfreshCP3 : (3 : ObjId) ∉ s0.snk.base.refs.inv.heap.objects := by
    have h : (3 : ObjId) ∉
        (materializeInnerInitialInvocation sampleSingletons).heap.objects := by
      decide
    simpa [s0, materializeInnerBaseState, materializeInnerSnkStart,
      FusedInitDenotes, env, materializeInnerEnvOf] using h
  have herrsNone : s0.snk.base.refs.inv.err = none := by
    have h : (materializeInnerInitialInvocation sampleSingletons).err = none := rfl
    simpa [s0, materializeInnerBaseState, materializeInnerSnkStart,
      FusedInitDenotes, env, materializeInnerEnvOf] using h
  obtain ⟨t, r, hrun, hframesT, hpendT, hrootT, hstackPtrT, hcachePtrT,
    hscratchT, hinvT, hrootSlotT, hvalT⟩ :=
    materializeInnerWitness_objectOne_parserRun s0 hdoc hn hi hinv0 hmemwf0
      hstackPtr0 hcachePtr0 hframes0 hstack0 hroot0 hpend0 honHeap0 hcap00
      hscratch0 hkey0 hcacheEn0 hcacheOn0 hkeyState0 hfreshCell3 hfreshCP3
      herrsNone
  let stFin : FusedDomState :=
    { t.snk with
        base := { t.snk.base with
          refs := { t.snk.base.refs with root := none } } }
  have hfin : materializeInnerFinishValue t.snk t.mem =
      (stFin, .ok (some r), t.mem) := by
    unfold materializeInnerFinishValue stFin
    dsimp only
    rw [if_neg (by simp [hframesT])]
    simp [hpendT, hrootT]
  have hcM : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hc0ne : m0.cells out.alloc ≠ none := by
    have hne := materializeInnerWriteOutcome_cells_ne_none
      (m := m) (outDesc := out) (status := 0) (reason := 0)
      (offset := 0) hcM
    simpa [m0] using hne
  have hprot0 : M1ProtectedCell out.alloc s0.mem s0.snk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show m0.cells out.alloc ≠ none
      exact hc0ne
    · intro p hp
      have hp0 : s0.snk.stackPtr = none := rfl
      rw [hp0] at hp
      cases hp
    · intro p hp
      have hp0 : s0.snk.cachePtr = none := rfl
      rw [hp0] at hp
      cases hp
    · intro p hp
      have hp0 : s0.snk.base.scratch.ptr = none := rfl
      rw [hp0] at hp
      cases hp
  have hrunCell : parserRunSourceInv (sourceFullInvOps sampleSingletons
      m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)) s0 = .ok t := by
    simpa [ops, materializeInnerWitnessFullOps] using hrun
  have hcellRun0 := parserRunSourceInv_cell_content (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
    hinv0 hprot0 (r := .ok t) hrunCell
  have hcellRun : t.mem.cells out.alloc = s0.mem.cells out.alloc := by
    simpa [ScanOutcome.state] using hcellRun0
  have hcellFM : t.mem.cells out.alloc = m0.cells out.alloc := by
    simpa [s0, materializeInnerBaseState] using hcellRun
  have hmwfT : t.mem.WF := hinvT.dom.wf
  have hdwf : (FusedDeinitDenotes t.mem stFin).2.WF :=
    FusedDeinitDenotes_wf (m := t.mem) (st := stFin) hmwfT
  have htne : t.mem.cells out.alloc ≠ none := by
    rw [hcellFM]
    exact hc0ne
  have hprot : M1ProtectedCell out.alloc t.mem stFin := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact htne
    · intro p hp
      rw [show stFin.stackPtr = t.snk.stackPtr from rfl, hstackPtrT] at hp
      cases hp
    · intro p hp
      rw [show stFin.cachePtr = t.snk.cachePtr from rfl, hcachePtrT] at hp
      cases hp
    · intro p hp
      rw [show stFin.base.scratch = t.snk.base.scratch from rfl, hscratchT] at hp
      rw [show ScratchState.empty.ptr = none from rfl] at hp
      cases hp
  have hcellD : (FusedDeinitDenotes t.mem stFin).2.cells out.alloc =
      t.mem.cells out.alloc :=
    FusedDeinitDenotes_preserves_protected (st := stFin) (m := t.mem) hprot
  have hcellFinal : (FusedDeinitDenotes t.mem stFin).2.cells out.alloc =
      m0.cells out.alloc := hcellD.trans hcellFM
  have hrb := materializeInnerWriteOutcome_readbacks m out 0 0 0 hcM
  have h0mod : (0 : Nat) % 2 ^ 64 = 0 := by decide
  have hf0m : materializeInnerOutcomeField m0 out 0 = 0 := by
    simpa [m0, h0mod] using hrb.1
  have hf8m : materializeInnerOutcomeField m0 out 8 = 0 := by
    simpa [m0, h0mod] using hrb.2.1
  have hf16m : materializeInnerOutcomeField m0 out 16 = 0 := by
    simpa [m0, h0mod] using hrb.2.2
  have hcellVal0 : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) out 0 =
      materializeInnerOutcomeField m0 out 0 := by
    simp [materializeInnerOutcomeField, hcellFinal]
  have hcellVal8 : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) out 8 =
      materializeInnerOutcomeField m0 out 8 := by
    simp [materializeInnerOutcomeField, hcellFinal]
  have hcellVal16 : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) out 16 =
      materializeInnerOutcomeField m0 out 16 := by
    simp [materializeInnerOutcomeField, hcellFinal]
  have hfd0 : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) out 0 = 0 :=
    hcellVal0.trans hf0m
  have hfd8 : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) out 8 = 0 :=
    hcellVal8.trans hf8m
  have hfd16 : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) out 16 = 0 :=
    hcellVal16.trans hf16m
  have hfd0' : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) materializeInnerWitnessOutDesc 0 = 0 := by
    simpa [out] using hfd0
  have hfd8' : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) materializeInnerWitnessOutDesc 8 = 0 := by
    simpa [out] using hfd8
  have hfd16' : materializeInnerOutcomeField
      ((FusedDeinitDenotes t.mem stFin).2) materializeInnerWitnessOutDesc 16 = 0 := by
    simpa [out] using hfd16
  have hbom : ¬ (ByteArray.size bs ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs) 2 = 0xBF) := by
    decide
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc
        (materializeInnerWitnessMem bs)) (ByteArray.size bs) = none := by
    decide
  have hdef : materializeInnerWitnessDefault bs ops fallback utf8ok =
      materializeInnerParserExit env m0 materializeInnerWitnessDoc 7 out := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom, hform]
    dsimp only
    simp [bs, MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, fallback, witnessesFallbackTinyOps,
      env, materializeInnerEnvOf, m, out, m0, materializeInnerStatusOk,
      materializeInnerRejectNone, materializeInnerWitnessMem,
      materializeInnerWitnessOutDesc, materializeInnerDefaultOutcomeOps]
  rw [hdef]
  unfold materializeInnerParserExit
  dsimp only
  have hrunE : parserRunSourceInv env.ops
      (materializeInnerBaseState env m0 materializeInnerWitnessDoc 7) =
      .ok t := by
    simpa [env, materializeInnerEnvOf, ops, s0] using hrun
  rw [hrunE]
  dsimp only
  rw [hfin]
  dsimp only
  unfold materializeInnerWitnessValueResult
  refine ⟨rfl, rfl, rfl, hdwf, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [materializeInnerStatusOk] using hfd0'
  · simpa using hfd8'
  · simpa using hfd16'
  · intro _
    simp
  · intro h
    exact absurd rfl h

private theorem materializeInnerWitness_docByteRaw (bs : Bytes) (i : Nat) :
    materializeInnerDocumentBytes materializeInnerWitnessDoc
      (materializeInnerWitnessMem bs) i = (bs[i]?).getD 0 := by
  simp [materializeInnerDocumentBytes, materializeInnerWitnessMem,
    materializeInnerWitnessDocCell, materializeInnerWitnessDoc]

private theorem materializeInnerWitness_depth :
    ∃ offset : Nat,
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ModelFused.nestedDoc 1025)
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusDepthExceeded 0 offset := by
  refine ⟨1024, ?_⟩
  let bs := ModelFused.nestedDoc 1025
  let ops := materializeInnerWitnessFullOps
  let fallback := witnessesFallbackTinyOps
  let utf8ok := materializeInnerWitnessUtf8Accept
  let env : MaterializeInnerEnv sampleSingletons m1Alloc dictEnv :=
    materializeInnerEnvOf sampleSingletons m1Alloc dictEnv ops fallback utf8ok
  let m := materializeInnerWitnessMem bs
  let out := materializeInnerWitnessOutDesc
  let m0 := materializeInnerWriteOutcome m out 0 0 0
  let s0 := materializeInnerBaseState env m0 materializeInnerWitnessDoc 2052
  let t := c18DepthErr (parserRunInitInv s0)
  let m1 := materializeInnerOutcomeFieldWrite m0 out 0
    materializeInnerStatusDepthExceeded
  let m2 := materializeInnerOutcomeFieldWrite m1 out 16 1024
  let d := FusedDeinitDenotes m2 t.snk
  have hbsize : ByteArray.size bs = 2052 := by
    rw [show bs = ModelFused.tower 1026 1026 from ModelFused.nestedDoc_eq_tower 1025]
    rw [← ByteString.length_eq_size, ModelFused.tower_len]
  have hb0 : (bs[0]?).getD 0 = 0x5B := by
    have h := ModelFused.tower_get_open 1026 0 1026 (by decide)
    rw [show bs = ModelFused.tower 1026 1026 from ModelFused.nestedDoc_eq_tower 1025, h]
    rfl
  have hb1 : (bs[1]?).getD 0 = 0x5B := by
    have h := ModelFused.tower_get_open 1026 1 1026 (by decide)
    rw [show bs = ModelFused.tower 1026 1026 from ModelFused.nestedDoc_eq_tower 1025, h]
    rfl
  have hb2 : (bs[2]?).getD 0 = 0x5B := by
    have h := ModelFused.tower_get_open 1026 2 1026 (by decide)
    rw [show bs = ModelFused.tower 1026 1026 from ModelFused.nestedDoc_eq_tower 1025, h]
    rfl
  have hpref : ∀ i, i < 1026 ->
      materializeInnerDocumentBytes materializeInnerWitnessDoc m0 i = 0x5B := by
    intro i hi
    simpa [bs, m0, m, out] using materializeInnerWitness_nestedDoc_prefix i hi
  have hascii : isAsciiModel
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m0) 2052 = true := by
    simpa [bs, m0, m, out] using materializeInnerWitness_nestedDoc_isAscii
  have hpexit := materializeInnerWitness_depth_parserExit m0 hpref hascii
  have hpexit' : materializeInnerParserExit env m0 materializeInnerWitnessDoc 2052 out =
      .value none d.2 d.1 none materializeInnerStatusDepthExceeded 0 1024 := by
    simpa [env, ops, fallback, utf8ok, s0, t, m1, m2, d] using hpexit
  have hbom : ¬ (ByteArray.size bs ≥ 3 ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc m 0 = 0xEF ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc m 1 = 0xBB ∧
      materializeInnerDocumentBytes materializeInnerWitnessDoc m 2 = 0xBF) := by
    rw [show materializeInnerDocumentBytes materializeInnerWitnessDoc m 0 = 0x5B from by
      simpa [m, hb0] using materializeInnerWitness_docByteRaw bs 0]
    simp
  have hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes materializeInnerWitnessDoc m) (ByteArray.size bs) = none := by
    rw [hbsize]
    simp [materializeInnerExactForm?, materializeInnerTinyBound]
  have hdef : materializeInnerWitnessDefault bs ops fallback utf8ok =
      materializeInnerParserExit env m0 materializeInnerWitnessDoc 2052 out := by
    unfold materializeInnerWitnessDefault materializeInnerSource
      materializeInnerSourceEnv materializeInnerEnvOf
      materializeInnerDefaultOutcomeOps
    dsimp only
    rw [if_neg hbom, hform]
    dsimp only
    simp [MaterializeInnerTinyCall, materializeInnerTinyCall,
      tinyDocumentBytes, fallback, witnessesFallbackTinyOps,
      env, materializeInnerEnvOf, m, out, m0, materializeInnerStatusOk,
      materializeInnerRejectNone, materializeInnerWitnessMem,
      materializeInnerWitnessOutDesc, materializeInnerDefaultOutcomeOps,
      bs, hbsize]
  have hmwf : m.WF := materializeInnerWitnessMem_wf bs
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hmwf out 0 0 0
  have hc0 : m.cells out.alloc = some materializeInnerWitnessOutcomeCell := by
    simp [m, out, materializeInnerWitnessMem, materializeInnerWitnessOutDesc]
  have hne : m0.cells out.alloc ≠ none := by
    have h := materializeInnerWriteOutcome_cells_ne_none (outDesc := out)
      (status := 0) (reason := 0) (offset := 0) hc0
    simpa [m0] using h
  have hprot : M1ProtectedCell out.alloc m0 t.snk := by
    simpa [s0, env, ops, fallback, utf8ok, t] using
      materializeInnerWitness_depth_protected env m0 hne
  have hzeroMod : (0 : Nat) % 2 ^ 64 = 0 := by decide
  have hzero : materializeInnerOutcomeField m0 out 8 = 0 := by
    have h := (materializeInnerWriteOutcome_readbacks m out 0 0 0 hc0).2.1
    simpa [m0, hzeroMod] using h
  have hread := materializeInnerDepthExit_readbacks hm0wf hprot
    (offset := 1024) (by decide) hzero
  change d.2.WF ∧
    materializeInnerOutcomeField d.2 out 0 = materializeInnerStatusDepthExceeded ∧
    materializeInnerOutcomeField d.2 out 8 = 0 ∧
    materializeInnerOutcomeField d.2 out 16 = 1024 at hread
  obtain ⟨hdwf, hf0, hf8, hf16⟩ := hread
  rw [show materializeInnerWitnessDefault (ModelFused.nestedDoc 1025)
      materializeInnerWitnessFullOps witnessesFallbackTinyOps
      materializeInnerWitnessUtf8Accept =
      materializeInnerWitnessDefault bs ops fallback utf8ok from rfl]
  rw [hdef, hpexit']
  unfold materializeInnerWitnessValueResult
  refine ⟨rfl, rfl, rfl, hdwf, hf0, hf8, hf16, ?_, ?_⟩
  · intro h
    exact absurd h (by decide)
  · intro _
    rfl

theorem materializeInnerWitness_exact_forms :
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x5B, 0x5D]))) 2 =
        some MaterializeInnerExactForm.emptyList ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x5D])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusOk 0 0) ∧
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x7B, 0x7D]))) 2 =
        some MaterializeInnerExactForm.emptyDict ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x7B, 0x7D])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusOk 0 0) ∧
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x22, 0x22]))) 2 =
        some MaterializeInnerExactForm.emptyString ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x22, 0x22])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusOk 0 0) ∧
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) 4 =
        some MaterializeInnerExactForm.trueLit ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x74, 0x72, 0x75, 0x65])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusOk 0 0) ∧
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]))) 5 =
        some MaterializeInnerExactForm.falseLit ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusOk 0 0) ∧
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]))) 4 =
        some MaterializeInnerExactForm.nullLit ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
          materializeInnerWitnessFullOps witnessesFallbackTinyOps
          materializeInnerWitnessUtf8Accept)
        materializeInnerStatusOk 0 0) := by
  refine ⟨⟨materializeInnerWitness_exactForm_emptyList,
      materializeInnerWitness_emptyList_value⟩,
    ⟨materializeInnerWitness_exactForm_emptyDict,
      materializeInnerWitness_emptyDict_value⟩,
    ⟨materializeInnerWitness_exactForm_emptyString,
      materializeInnerWitness_emptyString_value⟩,
    ⟨materializeInnerWitness_exactForm_true,
      materializeInnerWitness_true_value⟩,
    ⟨materializeInnerWitness_exactForm_false,
      materializeInnerWitness_false_value⟩,
    ⟨materializeInnerWitness_exactForm_null,
      materializeInnerWitness_null_value⟩⟩

/-- C20: non-vacuity conjunction for `materializeInner`: the six bounded exact
forms, tiny-builder accept for a short document, full-parser accept for `[1]`
and `{"a":1}`, BOM refusal, ordinary parser refusal through `rejectOf`, depth
refusal, bad-UTF-8 override refusal, the `validUtf8` total-overflow boundary,
`PyError`/`NoMemory`/`BadTape` propagation, and a deferred `snk.deinit()`
release witness with a tracked reference. -/
theorem materializeInner_witnesses :
    let fullOps := materializeInnerWitnessFullOps
    let fallback := witnessesFallbackTinyOps
    let utf8ok := materializeInnerWitnessUtf8Accept
    let utf8bad := materializeInnerWitnessUtf8Reject
    -- exact-form `[]`
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x5B, 0x5D]))) 2 =
        some MaterializeInnerExactForm.emptyList ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x5D])
          fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- exact-form `{}`
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem (ByteString.literal [0x7B, 0x7D]))) 2 =
        some MaterializeInnerExactForm.emptyDict ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x7B, 0x7D])
          fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- exact-form `""`
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x22, 0x22]))) 2 = some MaterializeInnerExactForm.emptyString ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x22, 0x22])
          fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- exact-form `true`
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) 4 = some MaterializeInnerExactForm.trueLit ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x74, 0x72, 0x75, 0x65]) fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- exact-form `false`
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]))) 5 =
        some MaterializeInnerExactForm.falseLit ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])
          fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- exact-form `null`
    (materializeInnerExactForm?
        (materializeInnerDocumentBytes materializeInnerWitnessDoc
          (materializeInnerWitnessMem
            (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]))) 4 =
        some MaterializeInnerExactForm.nullLit ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
          fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- tiny-builder accept for the one-byte document `1`
    (materializeInnerWitnessTinyAcceptOps.Admissible ∧
      materializeInnerWitnessTinyAcceptResult
        (materializeInnerWitnessDefault (ByteString.literal [0x31])
          fullOps materializeInnerWitnessTinyAcceptOps utf8ok)) ∧
    -- full-parser accept for `[1]`
    (materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x5B, 0x31, 0x5D]) fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- full-parser accept for `{"a":1}`
    (materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal
            [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D])
          fullOps fallback utf8ok)
        materializeInnerStatusOk 0 0) ∧
    -- BOM refusal: status_invalid, reject_byte_order_mark (16), offset 0
    (materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0xEF, 0xBB, 0xBF]) fullOps fallback utf8ok)
        materializeInnerStatusInvalid materializeInnerRejectByteOrderMark 0) ∧
    -- ordinary parser refusal mapped through `rejectOf`
    (rejectOfModel sinkReasonUnexpectedByte = 2 ∧
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ByteString.literal [0x5D])
          fullOps fallback utf8ok)
        materializeInnerStatusInvalid 2 0) ∧
    -- depth refusal: status_depth_exceeded
    (∃ offset : Nat,
      materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault (ModelFused.nestedDoc 1025)
          fullOps fallback utf8ok)
        materializeInnerStatusDepthExceeded 0 offset) ∧
    -- bad UTF-8 override refusal: status_invalid, reason_bad_utf8 (7), offset n
    (materializeInnerWitnessValueResult
        (materializeInnerWitnessDefault
          (ByteString.literal [0x22, 0x80, 0x22]) fullOps fallback utf8bad)
        materializeInnerStatusInvalid materializeInnerReasonBadUtf8 3) ∧
    -- `validUtf8` total-overflow boundary path
    (validUtf8Total (2 ^ 64 - 67) = 2 ^ 64 ∧
      validUtf8Source m1Alloc materializeInnerWitnessUtf8Accept
          (fun _ => 0) (2 ^ 64 - 67) Mem.empty =
        .overflow Mem.empty) ∧
    -- `PyError` propagation
    (materializeInnerWitnessFailResult
        (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x5D])
          witnessInvOps fallback utf8ok)
        .pyError) ∧
    -- `NoMemory` propagation through the bounded UTF-8 heap allocation path
    (materializeInnerWitnessFailResult
        (materializeInnerWitnessDefault
          (ByteString.literal (0x80 :: List.replicate 449 0x20))
          materializeInnerWitnessNoAllocOps fallback utf8ok)
        .noMemory) ∧
    -- `BadTape` propagation through a parser container close
    (materializeInnerWitnessFailResult
        (materializeInnerWitnessDefault (ByteString.literal [0x5B, 0x31, 0x5D])
          witnessInvOps fallback utf8ok)
        .badTape) ∧
    -- deferred `snk.deinit()` release witness with a pre-existing tracked root
    (let st : FusedDomState :=
        { witnessRootSink with
            base := { witnessRootSink.base with
              refs := { witnessRootSink.base.refs with root := some 3 } } };
     let out : FusedDomState × Mem := FusedDeinitDenotes Mem.empty st;
     FusedDomInv sampleSingletons Mem.empty st ∧
     MaterializeInnerDeinitFacts sampleSingletons Mem.empty st ∧
     st.trackedOccurs 3 = 1 ∧
     st.deinitIds.occurs 3 = 1 ∧
     out.2.WF ∧
     out.1.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
     out.1.base.refs.inv.owned.occurs 3 =
       st.base.refs.inv.owned.occurs 3 - st.deinitIds.occurs 3 ∧
     out.1.base.refs.root = none ∧ out.1.base.refs.stack = [] ∧
     out.1.base.keyCache = none ∧ out.1.stackPtr = none ∧
     out.1.cachePtr = none) := by
  obtain ⟨hList, hDict, hString, hTrue, hFalse, hNull⟩ :=
    materializeInnerWitness_exact_forms
  refine ⟨hList, hDict, hString, hTrue, hFalse, hNull, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact materializeInnerWitness_tinyAccept_result
  · exact materializeInnerWitness_arrayOne_value
  · exact materializeInnerWitness_objectOne_value
  · exact materializeInnerWitness_bom_refusal
  · exact materializeInnerWitness_ordinaryRefusal
  · exact materializeInnerWitness_depth
  · exact materializeInnerWitness_badUtf8
  · exact materializeInnerWitness_validUtf8_overflow
  · exact materializeInnerWitness_pyError
  · exact materializeInnerWitness_noMemory
  · exact materializeInnerWitness_badTape
  · exact materializeInnerWitness_deinit_release

#print axioms materializeInner_source_denotation
#print axioms materializeInner_witnesses

end Zjson.ParserProof.FusedRefinement
