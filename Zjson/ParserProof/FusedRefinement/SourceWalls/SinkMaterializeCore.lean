/-
Complete source-level model, interface, denotation and non-vacuity witness
statements for `sink.materializeWith` (`python/src/zigolean_sink.zig:756-934`).

The module supplies:

* `SinkMaterializeExternOps` and `SinkMaterializeExternOps.Spec` for the four
  sink externs `leanllvm_json_s1_masks`, `leanllvm_json_escape_list`,
  `leanllvm_json_entry_auto` and `leanllvm_json_utf8`, with the X3 LLVM/Zig
  compiler-boundary assumption membership and the existing
  `ExternalBoundaryDischarge` row for `leanllvm_json_utf8`, plus the X5
  platform-allocator membership for `malloc`/`free`;
* `SinkWalkOps` and `SinkWalkOps.Spec` tying the generic recursive walk
  closure (`SinkWalkRecursiveClosure`) and the sink `init`, `deinit` and
  `finishValue` operations to the existing `FusedDomContracts`,
  `FusedDomEndContracts`, `FusedDomDeinitContracts`, `FusedSourceContracts`
  and `SinkEntryClosures` contracts;
* the staged geometry and block loop from `SinkMaterializeStaging`, the
  `extern` mask/escape/entry/UTF-8 calls, the `ensureEntryTable()` source
  slice, sentinel writes, limits, noncharacter scan, three-way walk dispatch,
  result mapping, deferred `snk.deinit()` and `free(raw)`;
* `SinkMaterializeWithResult`, `sinkMaterializeWithSource` and
  `SinkMaterializeWithDenotes`;
* the source-denotation theorem `sinkMaterializeWith_source_denotation`, the
  exact source pin statement `sinkMaterializeWith_source_pins`, and the
  non-vacuity conjunction `sinkMaterializeWith_witnesses`.

The source-denotation contract is proved below, including the outcome-field
readback and deferred-free/staging result clauses; the non-vacuity witness
conjunction states the concrete witness rows over the pinned environment.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeStaging
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkEntry
import Zjson.ParserProof.FusedRefinement.SinkWalkRecursiveClosure
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkWalkReceiverFrame
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkWalkOffsetWidth
import Zjson.ParserProof.FusedRefinement.SinkValueAtTokenClosure
import Zjson.ParserProof.FusedRefinement.ValidUtf8SourceClosure
import Zjson.Theory.ZigSubset.SourceClosure.HasNonchar
import Zjson.Theory.ZigSubset.SourceClosure.Utf8Tail
import Zjson.Theory.ZigSubset.SourceClosure.RejectOf
import Zjson.Theory.ZigSubset.SourceClosure.NeLit
import Zjson.Theory.ZigSubset.SourceClosure.ParserRunCatchSwitchClosure
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.MemoryBridge.FusedDomEndContracts
import Zjson.MemoryBridge.FusedDomDeinitContracts
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.Semantics.Model.StoreFacts
import Zjson.Theory.ZigSubset.SourceClosure.Walls.ExternalBoundaryDischarge
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.CPython.ApiChecks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (PtrDesc AllocId Ty)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Source constants for `sink.materializeWith` -/

/-- `status_ok` (`zigolean_sink.zig:72`). -/
def sinkStatusOk : Nat := 0

/-- `status_invalid` (`zigolean_sink.zig:73`). -/
def sinkStatusInvalid : Nat := 1

/-- `status_input_too_long` (`zigolean_sink.zig:74`). -/
def sinkStatusInputTooLong : Nat := 2

/-- `status_depth_exceeded` (`zigolean_sink.zig:75`). -/
def sinkStatusDepthExceeded : Nat := 3

/-- `status_out_of_capacity` (`zigolean_sink.zig:76`). -/
def sinkStatusOutOfCapacity : Nat := 4

/-- `fail_no_memory` (`zigolean_sink.zig:751`). -/
def sinkFailNoMemory : Nat := 100

/-- `fail_bad_tape` (`zigolean_sink.zig:752`). -/
def sinkFailBadTape : Nat := 101

/-- `fail_py_error` (`zigolean_sink.zig:753`). -/
def sinkFailPyError : Nat := 102

/-- `reject_none` (`zigolean_sink.zig:78`). -/
def sinkRejectNone : Nat := 0

/-- `reject_byte_order_mark` (`zigolean_sink.zig:82`). -/
def sinkRejectByteOrderMark : Nat := 16

/-- `reason_bad_utf8` (`zigolean_sink.zig:91`). -/
def sinkReasonBadUtf8 : Nat := 7

/-- `reason_byte_order_mark` (`zigolean_sink.zig:95`). -/
def sinkReasonByteOrderMark : Nat := 15

/-- `swReasonDepthExceeded` from `SinkWalkRecursiveClosure`. -/
def sinkWalkReasonDepthExceeded : Nat := swReasonDepthExceeded

/-! ## Source pin for `sink.materializeWith` (756-934) -/

def sinkMaterializeWithStartLine : Nat := 756
def sinkMaterializeWithEndLine : Nat := 934

def sinkMaterializeWithAnchorLine : String :=
  "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {"

def sinkMaterializeWithSourceSha256 : String :=
  "584c37be9c4df8a9b41aa5ca9267115df9798fd3ea6728e9bae7c0fa28e12826"

theorem sinkMaterializeWith_source_pins :
    sinkMaterializeWithStartLine = 756 ∧
    sinkMaterializeWithEndLine = 934 ∧
    sinkMaterializeWithAnchorLine =
      "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {" ∧
    sinkMaterializeWithSourceSha256 =
      "584c37be9c4df8a9b41aa5ca9267115df9798fd3ea6728e9bae7c0fa28e12826" ∧
    sinkMaterializeWithSourceSha256.length = 64 ∧
    sinkMaterializeWithSourceSha256.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66))) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide

#eval do
  let src ← IO.FS.readFile "python/src/zigolean_sink.zig"
  let lines := src.splitOn "\n"
  if lines.length < sinkMaterializeWithEndLine then
    throw (IO.userError "sink.materializeWith pin: file shorter than end line")
  if lines.getD (sinkMaterializeWithStartLine - 1) "" !=
      sinkMaterializeWithAnchorLine then
    throw (IO.userError "sink.materializeWith pin: start anchor mismatch")
  if lines.getD (sinkMaterializeWithEndLine - 1) "" != "}" then
    throw (IO.userError "sink.materializeWith pin: end anchor mismatch")
  let sliceLines :=
    (lines.drop (sinkMaterializeWithStartLine - 1)).take
      (sinkMaterializeWithEndLine - sinkMaterializeWithStartLine + 1)
  let sliceText := String.intercalate "\n" sliceLines ++ "\n"
  let digestOut ← IO.Process.output
    { cmd := "sha256sum", args := #[] } (some sliceText)
  if digestOut.exitCode ≠ 0 then
    throw (IO.userError
      s!"sink.materializeWith pin: sha256sum failed: {digestOut.stderr}")
  let actualSha := (digestOut.stdout.splitOn " ").headD ""
  if actualSha ≠ sinkMaterializeWithSourceSha256 then
    throw (IO.userError
      s!"sink.materializeWith pin: sha256 mismatch: expected {sinkMaterializeWithSourceSha256}, observed {actualSha}")
  IO.println
    s!"sink.materializeWith source pin: lines {sinkMaterializeWithStartLine}-{sinkMaterializeWithEndLine} present, sha256 verified {actualSha}"

/-! ## Sink extern interface and specification -/

/-- `S1Carry` (`zigolean_sink.zig:31-35`): the three carry words carried
across each 64-byte block. -/
structure SinkS1Carry where
  esc_open : Nat
  esc_ppar : Nat
  im_carry : Nat
deriving Repr, DecidableEq

/-- `S1Masks` (`zigolean_sink.zig:37-44`): the six per-block mask words. -/
structure SinkS1Masks where
  quote : Nat
  delim : Nat
  in_string : Nat
  ws : Nat
  backslash : Nat
  ctl : Nat
deriving Repr, DecidableEq

/-- Result of `leanllvm_json_escape_list`: the updated escape table, its
cursor and the two carry words. -/
structure SinkEscapeListResult where
  xp : Nat → Nat
  nxp : Nat
  xcarry0 : Nat
  xcarry1 : Nat

/-- Result of `leanllvm_json_entry_auto`: the returned entry count and the
filled entry table. -/
structure SinkEntryAutoResult where
  k : Nat
  ep : Nat → Nat

/-- The four sink.zig external calls, abstracted as total operations over the
model's byte views, tables and scalar carries. -/
structure SinkMaterializeExternOps (S : Singletons) (E : Env) where
  /-- `leanllvm_json_s1_masks(p, &sc, &m)`: writes `m` and updates `sc`. -/
  s1_masks : (Nat → UInt8) → SinkS1Carry → SinkS1Masks × SinkS1Carry
  /-- `leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, xp,
  &nxp, &xcarry)`: appends escape positions into `xp[0..nxp]` and updates
  `xcarry`. -/
  escape_list : Nat → Nat → Nat → Nat → (Nat → Nat) → Nat →
    Nat × Nat → SinkEscapeListResult
  /-- `leanllvm_json_entry_auto(ent, 0, nblk, ep, 0)`: returns the entry
  count `k` and fills `ep`. -/
  entry_auto : (Nat → Nat) → Nat → Nat → (Nat → Nat) → Nat →
    SinkEntryAutoResult
  /-- `leanllvm_json_utf8(win, n, 0)`: returns nonzero iff the window fails
  UTF-8. -/
  utf8 : (Nat → UInt8) → Nat → Nat → Nat

/-- The X3 compiler/LLVM assumption statement from `MemoryBridge.Register`. -/
def sinkCompilerAssumption : String :=
  "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"

/-- The X5 platform-allocator assumption statement from `MemoryBridge.Register`. -/
def sinkPlatformAllocatorAssumptionText : String :=
  "malloc/free and the platform allocator satisfy the M1 local allocation and free contract"

/-- Membership of the X3 assumption in the registered external assumptions. -/
def SinkCompilerAssumptionMember : Prop :=
  ∃ a ∈ Zjson.MemoryBridge.externalAssumptions,
    a.system = .zigCompilerLLVM ∧ a.statement = sinkCompilerAssumption

/-- Membership of the X5 assumption in the registered external assumptions. -/
def SinkPlatformAllocatorAssumptionMember : Prop :=
  ∃ a ∈ Zjson.MemoryBridge.externalAssumptions,
    a.system = .platformAllocatorLibc ∧
      a.statement = sinkPlatformAllocatorAssumptionText

/-- A source extern boundary row in the `ExternalBoundaryDischarge` pattern:
the symbol, the named external system and assumption, and the call-boundary
predicate. -/
structure SinkExternBoundaryRow where
  symbol : String
  system : Zjson.MemoryBridge.ExternalSystem
  assumption : String
  callBoundary : Prop

/-- Row membership: the registered assumption matches the row's system and
statement. -/
def SinkExternBoundaryRow.Member (row : SinkExternBoundaryRow) : Prop :=
  ∃ a ∈ Zjson.MemoryBridge.externalAssumptions,
    a.system = row.system ∧ a.statement = row.assumption

/-- The three LLVM JSON helpers share the X3 compiler-boundary assumption and
the `ExternCallOracleBoundary` call semantics. -/
def sinkLLVMHelperCallBoundary : Prop :=
  SinkCompilerAssumptionMember ∧
    Zjson.Theory.ZigSubset.SourceClosure.ExternCallOracleBoundary 1000

def sinkS1MasksRow : SinkExternBoundaryRow :=
  { symbol := "leanllvm_json_s1_masks"
    system := .zigCompilerLLVM
    assumption := sinkCompilerAssumption
    callBoundary := sinkLLVMHelperCallBoundary }

def sinkEscapeListRow : SinkExternBoundaryRow :=
  { symbol := "leanllvm_json_escape_list"
    system := .zigCompilerLLVM
    assumption := sinkCompilerAssumption
    callBoundary := sinkLLVMHelperCallBoundary }

def sinkEntryAutoRow : SinkExternBoundaryRow :=
  { symbol := "leanllvm_json_entry_auto"
    system := .zigCompilerLLVM
    assumption := sinkCompilerAssumption
    callBoundary := sinkLLVMHelperCallBoundary }

def sinkUtf8Row : SinkExternBoundaryRow :=
  { symbol := "leanllvm_json_utf8"
    system := .zigCompilerLLVM
    assumption := sinkCompilerAssumption
    callBoundary :=
      Zjson.Theory.ZigSubset.SourceClosure.leanllvmJsonUtf8Row.Discharged ∧
        SinkCompilerAssumptionMember }

def sinkMallocRow : SinkExternBoundaryRow :=
  { symbol := "malloc"
    system := .platformAllocatorLibc
    assumption := sinkPlatformAllocatorAssumptionText
    callBoundary := SinkPlatformAllocatorAssumptionMember }

def sinkFreeRow : SinkExternBoundaryRow :=
  { symbol := "free"
    system := .platformAllocatorLibc
    assumption := sinkPlatformAllocatorAssumptionText
    callBoundary := SinkPlatformAllocatorAssumptionMember }

/-- Byte-level UTF-8 validity over a window body.  This is the model-side
meaning of the `leanllvm_json_utf8` boolean: `true` iff every code point is
well-formed, including the 3- and 4-byte lead/continuation ranges. -/
def sinkUtf8Continuation (b : UInt8) (lo hi : Nat) : Bool :=
  decide (lo ≤ b.toNat ∧ b.toNat ≤ hi)

def sinkUtf8ValidAux (win : Nat → UInt8) (n : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
      if i ≥ n then true
      else
        let b := (win i).toNat
        if b < 0x80 then sinkUtf8ValidAux win n fuel (i + 1)
        else if b < 0xC2 then false
        else if b ≤ 0xDF then
          decide (i + 1 < n) &&
            sinkUtf8Continuation (win (i + 1)) 0x80 0xBF &&
            sinkUtf8ValidAux win n fuel (i + 2)
        else if b ≤ 0xEF then
          if i + 2 < n then
            let b1 := (win (i + 1)).toNat
            let b2 := (win (i + 2)).toNat
            let b1ok : Bool :=
              if b = 0xE0 then decide (0xA0 ≤ b1 ∧ b1 ≤ 0xBF)
              else if b = 0xED then decide (0x80 ≤ b1 ∧ b1 ≤ 0x9F)
              else decide (0x80 ≤ b1 ∧ b1 ≤ 0xBF)
            b1ok && decide (0x80 ≤ b2 ∧ b2 ≤ 0xBF) &&
              sinkUtf8ValidAux win n fuel (i + 3)
          else false
        else if b ≤ 0xF4 then
          if i + 3 < n then
            let b1 := (win (i + 1)).toNat
            let b2 := (win (i + 2)).toNat
            let b3 := (win (i + 3)).toNat
            let b1ok : Bool :=
              if b = 0xF0 then decide (0x90 ≤ b1 ∧ b1 ≤ 0xBF)
              else if b = 0xF4 then decide (0x80 ≤ b1 ∧ b1 ≤ 0x8F)
              else decide (0x80 ≤ b1 ∧ b1 ≤ 0xBF)
            b1ok && decide (0x80 ≤ b2 ∧ b2 ≤ 0xBF) &&
              decide (0x80 ≤ b3 ∧ b3 ≤ 0xBF) &&
              sinkUtf8ValidAux win n fuel (i + 4)
          else false
        else false

def sinkUtf8Valid (win : Nat → UInt8) (n : Nat) : Bool :=
  sinkUtf8ValidAux win n n 0

/-- The source-effect specification of `SinkMaterializeExternOps`: the four
extern call effects, their width discipline, the X3 call-boundary membership
for the three LLVM JSON helpers and `leanllvm_json_utf8`, and the X5
allocator assumption membership. -/
structure SinkMaterializeExternOps.Spec (S : Singletons) (E : Env)
    (ext : SinkMaterializeExternOps S E) : Prop where
  s1_masks_row : sinkS1MasksRow.Member ∧ sinkS1MasksRow.callBoundary
  escape_list_row :
    sinkEscapeListRow.Member ∧ sinkEscapeListRow.callBoundary
  entry_auto_row : sinkEntryAutoRow.Member ∧ sinkEntryAutoRow.callBoundary
  utf8_row : sinkUtf8Row.Member ∧ sinkUtf8Row.callBoundary
  malloc_row : sinkMallocRow.Member ∧ sinkMallocRow.callBoundary
  free_row : sinkFreeRow.Member ∧ sinkFreeRow.callBoundary
  s1_masks_effect : ∀ (block : Nat → UInt8) (sc : SinkS1Carry),
    sc.esc_open < 2 ^ 64 → sc.esc_ppar < 2 ^ 64 → sc.im_carry < 2 ^ 64 →
    let out := ext.s1_masks block sc
    out.1.quote < 2 ^ 64 ∧ out.1.delim < 2 ^ 64 ∧
      out.1.in_string < 2 ^ 64 ∧ out.1.ws < 2 ^ 64 ∧
      out.1.backslash < 2 ^ 64 ∧ out.1.ctl < 2 ^ 64 ∧
      out.2.esc_open < 2 ^ 64 ∧ out.2.esc_ppar < 2 ^ 64 ∧
      out.2.im_carry < 2 ^ 64
  escape_list_effect : ∀ (bs ctl im blk0 : Nat) (xp : Nat → Nat)
      (nxp : Nat) (xcarry : Nat × Nat),
    bs < 2 ^ 64 → ctl < 2 ^ 64 → im < 2 ^ 64 → blk0 < 2 ^ 64 →
    nxp < 2 ^ 64 → (∀ j, xp j < 2 ^ 32) →
    xcarry.1 < 2 ^ 64 → xcarry.2 < 2 ^ 64 →
    let out := ext.escape_list bs ctl im blk0 xp nxp xcarry
    nxp ≤ out.nxp ∧ out.nxp < 2 ^ 64 ∧
      (∀ j, j < nxp → out.xp j = xp j) ∧
      (∀ j, out.xp j < 2 ^ 32) ∧
      out.xcarry0 < 2 ^ 64 ∧ out.xcarry1 < 2 ^ 64
  entry_auto_effect : ∀ (ent : Nat → Nat) (blk0 nblk : Nat)
      (ep : Nat → Nat) (k0 : Nat),
    blk0 < 2 ^ 64 → nblk < 2 ^ 64 → k0 < 2 ^ 64 →
    (∀ j, ep j < 2 ^ 32) →
    let out := ext.entry_auto ent blk0 nblk ep k0
    out.k < 2 ^ 64 ∧
      (∀ j, out.ep j < 2 ^ 32) ∧
      (∀ j, j + 1 < out.k → out.ep j < out.ep (j + 1))
  utf8_effect : ∀ (win : Nat → UInt8) (n ungated : Nat),
    (ext.utf8 win n ungated = 0) ↔ sinkUtf8Valid win n = true

/-! ## Sink walk interface and specification -/

/-- The concrete Sink method operations and walk closure wired to the
existing contract layer.  `init` constructs the receiver; `deinit` runs the
deferred `snk.deinit()`; `finishValue` runs `try snk.finishValue()`; `ops`
is the nine-method `SinkOps` receiver consumed by `SinkWalkRecursiveClosure`,
and `walkExterns`/`gap` are the two walker extern oracles. -/
structure SinkWalkOps (S : Singletons) (E : Env) where
  init : Mem → Ptr → Nat → FusedDomState × Mem
  deinit : FusedDomState → Mem → FusedDomState × Mem
  finishValue : FusedDomState → Mem →
    FusedDomState × (Except Fail (Option ObjId) × Mem)
  ops : SinkOps FusedDomState
  walkExterns : SinkWalkExterns
  gap : SinkGapRecoverOp

/-- The source-effect specification of `SinkWalkOps`: the `Sink.Ctx` and
`sinkFail` source refinement from `SinkEntryClosures`, `init`/`deinit`/
`finishValue` against the `FusedDomContracts`/`FusedDomDeinitContracts`/
`FusedSourceContracts` contracts, and the recursive walk closure from
`SinkWalkRecursiveClosure` and `SinkValueAtTokenClosure`. -/
structure SinkWalkOps.Spec (S : Singletons) (E : Env)
    (sinkOps : SinkWalkOps S E) : Prop where
  sink_ctx_refinement :
    Zjson.Theory.ZigSubset.SourceClosure.sinkCtxLayout.lookup "Ctx" ≠ none ∧
      (Zjson.Theory.ZigSubset.SourceClosure.sinkCtxFields
        Zjson.Theory.ZigSubset.SourceClosure.sinkParamTy).length = 15
  sink_fail_refinement :
    Zjson.Theory.ZigSubset.SourceClosure.sinkFailProgram.wf = true
  init_contract : ∀ (m : Mem) (doc : Ptr) (n : Nat),
    m.WF →
    let out := sinkOps.init m doc n
    out.2 = m ∧ FusedDomInv S m out.1 ∧
      out.1.stackPtr = none ∧ out.1.cachePtr = none ∧
      out.1.base.keyCache = none ∧ out.1.base.scratch.ptr = none
  deinit_contract : ∀ (st : FusedDomState) (m : Mem),
    FusedDomInv S m st →
      sinkOps.deinit st m = FusedDeinitDenotes m st ∧
      (∀ id : AllocId,
        (∀ p : Ptr, st.stackPtr = some p → id ≠ p.prov.id) →
        (∀ p : Ptr, st.cachePtr = some p → id ≠ p.prov.id) →
        (∀ p : Ptr, st.base.scratch.ptr = some p → id ≠ p.prov.id) →
        (sinkOps.deinit st m).2.cells id = m.cells id)
  finishValue_contract : ∀ (st : FusedDomState) (m : Mem)
      (st' : FusedDomState) (res : Except Fail (Option ObjId)) (m' : Mem),
    FusedDomInv S m st →
    sinkOps.finishValue st m = (st', res, m') →
      m' = m ∧
      st'.stackPtr = st.stackPtr ∧ st'.cachePtr = st.cachePtr ∧
      st'.base.keyCache = st.base.keyCache ∧
      st'.base.scratch = st.base.scratch ∧
      st'.base.onHeap = st.base.onHeap ∧
      st'.base.stackCap = st.base.stackCap ∧
      FusedDomInv S m' st' ∧
      (∀ rootOpt : Option ObjId, res = .ok rootOpt → rootOpt ≠ none) ∧
      (∀ root : ObjId, res = .ok (some root) →
        st'.base.refs.root = none ∧
        root ∈ st.base.refs.inv.owned ∧
        st.base.refs.inv.heap.live root = true) ∧
      (∀ e : Fail, res = .error e →
        e = .badTape ∨ e = .noMemory ∨ e = .pyError)
  walk_state_contract :
    ∀ (m : Mem) (doc : Ptr) (n : Nat) (empty policy : Bool) (L : Nat)
      (a : SinkWalkArgs FusedDomState),
      m.WF →
      a.sink = (sinkOps.init m doc n).1 →
      let c := (sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
        empty policy L a).1
      FusedDomInv S m c.sink ∧
      c.sink.stackPtr = none ∧ c.sink.cachePtr = none ∧
      c.sink.base.keyCache = none ∧ c.sink.base.scratch.ptr = none
  walk_externs_outcome_width :
    SinkWalkExternsOutcomeWidth sinkOps.walkExterns
  gap_outcome_width : ∀ (b : Nat -> UInt8) (n : Nat) (ep : Nat -> Nat)
    (m k pu : Nat), pu < 2 ^ 64 -> (sinkOps.gap.call b n ep m k pu).2 < 2 ^ 64
  walk_closure : ∀ (empty policy : Bool) (L : Nat)
      (a : SinkWalkArgs FusedDomState),
    SinkWalkWidth a L → SinkWalkExternsWidth sinkOps.walkExterns →
    SinkSentinel a.ep a.n L → L + 20 < 2 ^ 64 →
      (sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
          empty policy L a).2 ≠ swWalkOutOfFuel ∧
        SinkCtxWidth (sinkWalkModel sinkOps.ops sinkOps.walkExterns
          sinkOps.gap empty policy L a).1 L

/-! ## Outcome writes and model helpers -/

/-- Write an eight-byte little-endian field into the `Outcome` record cell. -/
def sinkOutcomeFieldWrite (m : Mem) (outDesc : PtrDesc)
    (fieldOff value : Nat) : Mem :=
  match m.cells outDesc.alloc with
  | none => m
  | some c =>
      m.setCell outDesc.alloc (c.writeBytes (outDesc.offset + fieldOff) value 8)

/-- The source's three `Outcome` field writes in order: `status`, `reason`,
`offset`. -/
def sinkWriteOutcome (m : Mem) (outDesc : PtrDesc)
    (status reason offset : Nat) : Mem :=
  let m1 := sinkOutcomeFieldWrite m outDesc 0 status
  let m2 := sinkOutcomeFieldWrite m1 outDesc 8 reason
  sinkOutcomeFieldWrite m2 outDesc 16 offset

/-- Read back an eight-byte little-endian `Outcome` field. -/
def sinkOutcomeField (m : Mem) (outDesc : PtrDesc) (fieldOff : Nat) : Nat :=
  match m.cells outDesc.alloc with
  | none => 0
  | some c => c.bytesNat (outDesc.offset + fieldOff) 8

/-- The initial `Outcome` writes preserve document liveness when the outcome
cell is disjoint from the document cell: this supplies `doc.Live m0` as the
premise of the staging contract on the post-initialisation memory. -/
theorem sinkWriteOutcome_doc_live {m : Mem} {doc : Ptr} {outDesc : PtrDesc}
    (hdocLive : doc.Live m) (hne : outDesc.alloc ≠ doc.prov.id)
    (status reason offset : Nat) :
    doc.Live (sinkWriteOutcome m outDesc status reason offset) := by
  obtain ⟨c, hc, hgen⟩ := hdocLive
  have hne' : doc.prov.id ≠ outDesc.alloc := hne.symm
  have hstep : ∀ (m' : Mem) (fieldOff value : Nat),
      m'.cells doc.prov.id = some c →
      (sinkOutcomeFieldWrite m' outDesc fieldOff value).cells doc.prov.id =
        some c := by
    intro m' fieldOff value hm'
    unfold sinkOutcomeFieldWrite
    cases hc2 : m'.cells outDesc.alloc with
    | none => simpa [hc2] using hm'
    | some c2 => simpa [hc2, Mem.setCell, hne'] using hm'
  refine ⟨c, ?_, hgen⟩
  unfold sinkWriteOutcome
  exact hstep _ 16 offset (hstep _ 8 reason (hstep _ 0 status hc))

private theorem sinkRejectOfModel_lt (r : Nat) : rejectOfModel r < 2 ^ 64 :=
  rejectOfModel_lt_2_64 r

theorem sinkRawFree_cells_other (m : Mem) (p : Ptr) (id : AllocId)
    (hne : id ≠ p.prov.id) :
    (rawFree m p).cells id = m.cells id := by
  unfold rawFree
  cases hf : m.free? p with
  | ok m' => exact Mem.free_other hf hne
  | error e => rfl

private theorem sinkRawFree_wf (m : Mem) (p : Ptr) (hwf : m.WF) :
    (rawFree m p).WF := by
  unfold rawFree
  cases hf : m.free? p with
  | ok m' => exact Mem.free_wf hwf hf
  | error e => exact hwf

private theorem sinkRawFree_kills_of_cell {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hbor : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false) :
    (rawFree m p).cells p.prov.id = none := by
  have hfree := rawFree_of_cell hc hgen hown hrefs hbor hoff hborp
  rw [hfree.2]
  exact Mem.free_kills hfree.1

private theorem sinkFusedDomInv_outcome_write {S : Singletons} {m : Mem}
    {st : FusedDomState} {outDesc : PtrDesc} {status reason offset : Nat}
    (hst : FusedDomInv S m st)
    (hstack : st.stackPtr = none) (hcache : st.cachePtr = none)
    (hkey : st.base.keyCache = none) (hscratch : st.base.scratch.ptr = none)
    (hwf' : (sinkWriteOutcome m outDesc status reason offset).WF) :
    FusedDomInv S (sinkWriteOutcome m outDesc status reason offset) st := by
  obtain ⟨vrefs, vstacklen, vstackcap, vframeslen, vstarts, vscratch, vkc⟩ :=
    hst.valid
  have hcap0 : st.base.scratch.cap = 0 :=
    ScratchState.WF_none vscratch hscratch
  have hon : st.base.onHeap = false := by
    cases h : st.base.onHeap with
    | false => rfl
    | true =>
        rcases hst.heapStack h with ⟨_, p, hp, _⟩
        rw [hstack] at hp
        cases hp
  have hvalid : FusedBuilderValid S
      (sinkWriteOutcome m outDesc status reason offset) st.base := by
    refine ⟨vrefs, vstacklen, vstackcap, vframeslen, vstarts, ?_, vkc⟩
    unfold ScratchState.WF
    rw [hscratch]
    exact hcap0
  refine ⟨hwf', hvalid, hst.framesOrdered, ?_, ?_, ?_,
    hst.refsCacheEmpty, hst.trackedBound, hst.stackCacheDistinct,
    hst.stackScratchDistinct, hst.cacheScratchDistinct⟩
  · intro h
    rw [hon] at h
    cases h
  · intro h
    exact hst.inlineStack h
  · refine ⟨?_, ?_⟩
    · exact hst.cachePtrInv.1
    · intro kc hkc
      rw [hkey] at hkc
      cases hkc

private theorem sinkDeinit_unchanged_of_no_pointers (m : Mem) (st : FusedDomState)
    (hstack : st.stackPtr = none) (hcache : st.cachePtr = none)
    (hkey : st.base.keyCache = none)
    (hscratch : st.base.scratch.ptr = none) :
    (FusedDeinitDenotes m st).2 = m := by
  unfold FusedDeinitDenotes freeStackMem freeCacheMem scratchDeinit
  cases hon : st.base.onHeap <;> simp [hon, hstack, hcache, hkey, hscratch]

private theorem sinkOutcomeFieldWrite_cells_other (m : Mem) (outDesc : PtrDesc)
    (fieldOff value : Nat) (id : AllocId) (hne : id ≠ outDesc.alloc) :
    (sinkOutcomeFieldWrite m outDesc fieldOff value).cells id = m.cells id := by
  unfold sinkOutcomeFieldWrite
  cases hc : m.cells outDesc.alloc with
  | none => simp [hc]
  | some c => simp [hc, Mem.setCell, hne]

private theorem sinkWriteOutcome_cells_other (m : Mem) (outDesc : PtrDesc)
    (status reason offset : Nat) (id : AllocId) (hne : id ≠ outDesc.alloc) :
    (sinkWriteOutcome m outDesc status reason offset).cells id = m.cells id := by
  unfold sinkWriteOutcome
  have h0 := sinkOutcomeFieldWrite_cells_other m outDesc 0 status id hne
  have h1 := sinkOutcomeFieldWrite_cells_other
    (sinkOutcomeFieldWrite m outDesc 0 status) outDesc 8 reason id hne
  have h2 := sinkOutcomeFieldWrite_cells_other
    (sinkOutcomeFieldWrite (sinkOutcomeFieldWrite m outDesc 0 status)
      outDesc 8 reason) outDesc 16 offset id hne
  exact h2.trans (h1.trans h0)

private theorem sinkOutcomeFieldWrite_wf {m : Mem} {outDesc : PtrDesc}
    {fieldOff value : Nat} (hwf : m.WF) :
    (sinkOutcomeFieldWrite m outDesc fieldOff value).WF := by
  unfold sinkOutcomeFieldWrite
  cases hc : m.cells outDesc.alloc with
  | none => simpa [hc] using hwf
  | some c =>
      have hw := Mem.setCell_wf hwf hc
        (Cell.writeBytes_gen c (outDesc.offset + fieldOff) value 8)
      simpa [hc] using hw

private theorem sinkWriteOutcome_wf {m : Mem} {outDesc : PtrDesc}
    {status reason offset : Nat} (hwf : m.WF) :
    (sinkWriteOutcome m outDesc status reason offset).WF := by
  unfold sinkWriteOutcome
  exact sinkOutcomeFieldWrite_wf
    (sinkOutcomeFieldWrite_wf (sinkOutcomeFieldWrite_wf hwf))

private theorem sinkStagingStep_ok_facts {A : AllocOp} (hA : A.Admissible)
    {m0 : Mem} (hwf0 : m0.WF) {doc : Ptr} {n : Nat} {raw : Ptr}
    {mStaged : Mem} (hstep : sinkStagingStep A m0 doc n = .ok (raw, mStaged)) :
    mStaged.WF ∧
    raw.offset = 0 ∧ raw.width = 1 ∧ raw.isConst = false ∧ raw.borrowed = false ∧
    m0.cells raw.prov.id = none ∧
    (∃ c : Cell, mStaged.cells raw.prov.id = some c ∧ c.gen = raw.prov.gen ∧
      c.owner = .zig ∧ c.extent = sinkStagingBytes n ∧ c.refs = 0 ∧
      c.borrows = 0) ∧
    (∀ id : AllocId, id ≠ raw.prov.id → mStaged.cells id = m0.cells id) := by
  unfold sinkStagingStep at hstep
  by_cases hov : sinkStagingBytes n > maxUsize
  · rw [if_pos hov] at hstep
    cases hstep
  · rw [if_neg hov] at hstep
    cases hadm : A.alloc m0 (sinkStagingBytes n) with
    | none => simp [hadm] at hstep
    | some pm =>
        rcases pm with ⟨p, m1⟩
        simp only [hadm] at hstep
        injection hstep with hpair
        injection hpair with hp hm
        subst raw
        subst mStaged
        obtain ⟨hm1wf, hoff, hwid, hconst, hbor, hfresh,
          ⟨c0, hc0, hgen0, hown0, hext0, hrefs0, hbor0⟩, hother, hgens, hgenso⟩ :=
          hA m0 (sinkStagingBytes n) p m1 hwf0 hadm
        let L := sinkRegionLayout p n
        let c' := sinkStagedCell (sinkDocumentBytes doc m0) n L c0
        have hmstage : sinkStageWindow p n (sinkDocumentBytes doc m0) m1 =
            m1.setCell p.prov.id c' := by
          unfold sinkStageWindow
          rw [hc0]
        have hc'gen : c'.gen = c0.gen := by
          simp [c', sinkStagedCell, sinkCellMemset, sinkCellMemcpy]
        rw [hmstage]
        refine ⟨?_, hoff, hwid, hconst, hbor, hfresh, ?_, ?_⟩
        · exact Mem.setCell_wf hm1wf hc0 hc'gen
        · refine ⟨c', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [Mem.setCell]
          · simpa [c', sinkStagedCell, sinkCellMemset, sinkCellMemcpy] using hgen0
          · simpa [c', sinkStagedCell, sinkCellMemset, sinkCellMemcpy] using hown0
          · simpa [c', sinkStagedCell, sinkCellMemset, sinkCellMemcpy] using hext0
          · simpa [c', sinkStagedCell, sinkCellMemset, sinkCellMemcpy] using hrefs0
          · simpa [c', sinkStagedCell, sinkCellMemset, sinkCellMemcpy] using hbor0
        · intro id hid
          have hid' : id ≠ p.prov.id := by simpa using hid
          simp only [Mem.setCell]
          rw [if_neg hid']
          exact hother id hid'

private theorem sinkWriteBytes_idem (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).writeBytes base v n = c.writeBytes base v n := by
  cases c with
  | mk gen extent bytes init refs borrows owner =>
      simp only [Cell.writeBytes]
      congr 1
      · funext j
        by_cases h : j < base + n ∧ base ≤ j <;> simp [h]
      · funext j
        by_cases h : j < base + n ∧ base ≤ j <;> simp [h]

private theorem sinkWriteBytes_comm (c : Cell) (b1 v1 n1 b2 v2 n2 : Nat)
    (hdisj : b1 + n1 ≤ b2 ∨ b2 + n2 ≤ b1) :
    (c.writeBytes b1 v1 n1).writeBytes b2 v2 n2 =
      (c.writeBytes b2 v2 n2).writeBytes b1 v1 n1 := by
  cases c with
  | mk gen extent bytes init refs borrows owner =>
      simp only [Cell.writeBytes]
      congr 1
      · funext j
        by_cases h1 : j < b1 + n1 ∧ b1 ≤ j <;>
          by_cases h2 : j < b2 + n2 ∧ b2 ≤ j <;>
            simp [h1, h2]
        all_goals
          exfalso
          rcases hdisj with h | h <;> omega
      · funext j
        by_cases h1 : j < b1 + n1 ∧ b1 ≤ j <;>
          by_cases h2 : j < b2 + n2 ∧ b2 ≤ j <;>
            simp [h1, h2]
        all_goals
          exfalso
          rcases hdisj with h | h <;> omega

private theorem sinkWriteBytes_fixed_disjoint (c : Cell) (b1 v1 n1 b2 v2 n2 : Nat)
    (hdisj : b1 + n1 ≤ b2 ∨ b2 + n2 ≤ b1) :
    ((c.writeBytes b1 v1 n1).writeBytes b2 v2 n2).writeBytes b1 v1 n1 =
      (c.writeBytes b1 v1 n1).writeBytes b2 v2 n2 := by
  rw [sinkWriteBytes_comm (c.writeBytes b1 v1 n1) b2 v2 n2 b1 v1 n1
      (by rcases hdisj with h | h; exact Or.inr h; exact Or.inl h),
    sinkWriteBytes_idem]

private theorem sinkOutcomeField_cells {m1 m2 : Mem} {outDesc : PtrDesc}
    {fieldOff : Nat}
    (h : m1.cells outDesc.alloc = m2.cells outDesc.alloc) :
    sinkOutcomeField m1 outDesc fieldOff = sinkOutcomeField m2 outDesc fieldOff := by
  unfold sinkOutcomeField
  rw [h]

private theorem sinkWriteBytes_get_word (c : Cell) (base v n : Nat) {j : Nat}
    (hj : j < n) :
    (c.writeBytes base v n).bytes (base + j) =
      Zjson.Semantics.Model.wordByte v j := by
  have hlt : base + j < base + n := Nat.add_lt_add_left hj base
  have hge : base ≤ base + j := Nat.le_add_right base j
  have hsub : base + j - base = j := Nat.add_sub_cancel_left base j
  simp [Cell.writeBytes, hlt, hge, hsub, Zjson.Semantics.Model.wordByte,
    Nat.shiftRight_eq_div_pow]

private theorem sinkWriteBytes_bytes_other (c : Cell) (base v n : Nat) {j : Nat}
    (hnot : ¬ (base ≤ j ∧ j < base + n)) :
    (c.writeBytes base v n).bytes j = c.bytes j := by
  unfold Cell.writeBytes
  have hc : ¬ (j < base + n ∧ base ≤ j) := fun h => hnot ⟨h.2, h.1⟩
  simp [hc]

private theorem sinkBytesNat_congr_cells (c c' : Cell) (base n : Nat)
    (h : ∀ j, j < n → c'.bytes (base + j) = c.bytes (base + j)) :
    c'.bytesNat base n = c.bytesNat base n := by
  unfold Cell.bytesNat
  exact Zjson.Semantics.Model.Ptr.bytesNat_congr c.toAlloc c'.toAlloc base n h

private theorem sinkBytesNat_write_same (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).bytesNat base n = v % 2 ^ (8 * n) := by
  unfold Cell.bytesNat
  rw [Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (c.writeBytes base v n).toAlloc base v n]
  intro j hj
  exact sinkWriteBytes_get_word c base v n hj

private theorem sinkBytesNat_write_disjoint (c : Cell) (base v n base' n' : Nat)
    (hdisj : base + n ≤ base' ∨ base' + n' ≤ base) :
    (c.writeBytes base v n).bytesNat base' n' = c.bytesNat base' n' := by
  apply sinkBytesNat_congr_cells
  intro j hj
  apply sinkWriteBytes_bytes_other
  rcases hdisj with h | h <;> omega

private theorem sinkRawFree_outcomeField (m : Mem) (p : Ptr) (outDesc : PtrDesc)
    (fieldOff : Nat) (hne : outDesc.alloc ≠ p.prov.id) :
    sinkOutcomeField (rawFree m p) outDesc fieldOff =
      sinkOutcomeField m outDesc fieldOff := by
  unfold sinkOutcomeField
  rw [sinkRawFree_cells_other m p outDesc.alloc hne]

private theorem sinkWriteOutcome_cells_alloc {m : Mem} {outDesc : PtrDesc}
    {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    (sinkWriteOutcome m outDesc status reason offset).cells outDesc.alloc =
      some ((((c.writeBytes (outDesc.offset + 0) status 8).writeBytes
          (outDesc.offset + 8) reason 8).writeBytes
          (outDesc.offset + 16) offset 8)) := by
  unfold sinkWriteOutcome sinkOutcomeFieldWrite
  simp [hc, Mem.setCell]

private theorem sinkWriteOutcome_idem_cells {m : Mem} {outDesc : PtrDesc}
    {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    (sinkWriteOutcome (sinkWriteOutcome m outDesc status reason offset)
      outDesc status reason offset).cells outDesc.alloc =
    (sinkWriteOutcome m outDesc status reason offset).cells outDesc.alloc := by
  let b0 := outDesc.offset + 0
  let b1 := outDesc.offset + 8
  let b2 := outDesc.offset + 16
  let c1 := c.writeBytes b0 status 8
  let c2 := c1.writeBytes b1 reason 8
  let c3 := c2.writeBytes b2 offset 8
  have hd01 : b0 + 8 ≤ b1 := by omega
  have hd02 : b0 + 8 ≤ b2 := by omega
  have hd12 : b1 + 8 ≤ b2 := by omega
  have hfirst : (sinkWriteOutcome m outDesc status reason offset).cells
      outDesc.alloc = some c3 := by
    simpa [b0, b1, b2, c1, c2, c3] using sinkWriteOutcome_cells_alloc hc
  have hfix0 : c3.writeBytes b0 status 8 = c3 := by
    dsimp only [c3, c2, c1]
    rw [sinkWriteBytes_comm _ b2 offset 8 b0 status 8 (Or.inr hd02)]
    rw [sinkWriteBytes_comm _ b1 reason 8 b0 status 8 (Or.inr hd01)]
    rw [sinkWriteBytes_idem]
  have hfix1 : c3.writeBytes b1 reason 8 = c3 := by
    dsimp only [c3, c2]
    rw [sinkWriteBytes_comm _ b2 offset 8 b1 reason 8 (Or.inr hd12)]
    rw [sinkWriteBytes_idem]
  have hfix2 : c3.writeBytes b2 offset 8 = c3 := by
    dsimp only [c3]
    rw [sinkWriteBytes_idem]
  have hsecond : (sinkWriteOutcome (sinkWriteOutcome m outDesc status reason offset)
      outDesc status reason offset).cells outDesc.alloc =
      some (((c3.writeBytes b0 status 8).writeBytes b1 reason 8).writeBytes
        b2 offset 8) := by
    simpa [b0, b1, b2] using sinkWriteOutcome_cells_alloc (m :=
      sinkWriteOutcome m outDesc status reason offset) hfirst
  rw [hsecond, hfix0, hfix1, hfix2, hfirst]

private theorem sinkOutcomeField_write0 {m : Mem} {outDesc : PtrDesc}
    {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    sinkOutcomeField (sinkWriteOutcome m outDesc status reason offset) outDesc 0 =
      status % 2 ^ 64 := by
  let c1 := c.writeBytes (outDesc.offset + 0) status 8
  let c2 := c1.writeBytes (outDesc.offset + 8) reason 8
  let c3 := c2.writeBytes (outDesc.offset + 16) offset 8
  have hcell : (sinkWriteOutcome m outDesc status reason offset).cells
      outDesc.alloc = some c3 := by
    simpa [c1, c2, c3] using sinkWriteOutcome_cells_alloc hc
  unfold sinkOutcomeField
  rw [hcell]
  dsimp only
  have h1 : c3.bytesNat (outDesc.offset + 0) 8 =
      c2.bytesNat (outDesc.offset + 0) 8 := by
    apply sinkBytesNat_write_disjoint
    omega
  have h2 : c2.bytesNat (outDesc.offset + 0) 8 =
      c1.bytesNat (outDesc.offset + 0) 8 := by
    apply sinkBytesNat_write_disjoint
    omega
  have h3 : c1.bytesNat (outDesc.offset + 0) 8 = status % 2 ^ 64 := by
    simpa [c1, Nat.zero_add, show 8 * 8 = 64 by decide] using
      (sinkBytesNat_write_same c (outDesc.offset + 0) status 8)
  rw [h1, h2, h3]

private theorem sinkOutcomeField_write8 {m : Mem} {outDesc : PtrDesc}
    {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    sinkOutcomeField (sinkWriteOutcome m outDesc status reason offset) outDesc 8 =
      reason % 2 ^ 64 := by
  let c1 := c.writeBytes (outDesc.offset + 0) status 8
  let c2 := c1.writeBytes (outDesc.offset + 8) reason 8
  let c3 := c2.writeBytes (outDesc.offset + 16) offset 8
  have hcell : (sinkWriteOutcome m outDesc status reason offset).cells
      outDesc.alloc = some c3 := by
    simpa [c1, c2, c3] using sinkWriteOutcome_cells_alloc hc
  unfold sinkOutcomeField
  rw [hcell]
  dsimp only
  have h1 : c3.bytesNat (outDesc.offset + 8) 8 =
      c2.bytesNat (outDesc.offset + 8) 8 := by
    apply sinkBytesNat_write_disjoint
    omega
  have h2 : c2.bytesNat (outDesc.offset + 8) 8 = reason % 2 ^ 64 := by
    simpa [c2, show 8 * 8 = 64 by decide] using
      (sinkBytesNat_write_same c1 (outDesc.offset + 8) reason 8)
  rw [h1, h2]

private theorem sinkOutcomeField_write16 {m : Mem} {outDesc : PtrDesc}
    {status reason offset : Nat} {c : Cell}
    (hc : m.cells outDesc.alloc = some c) :
    sinkOutcomeField (sinkWriteOutcome m outDesc status reason offset) outDesc 16 =
      offset % 2 ^ 64 := by
  let c1 := c.writeBytes (outDesc.offset + 0) status 8
  let c2 := c1.writeBytes (outDesc.offset + 8) reason 8
  let c3 := c2.writeBytes (outDesc.offset + 16) offset 8
  have hcell : (sinkWriteOutcome m outDesc status reason offset).cells
      outDesc.alloc = some c3 := by
    simpa [c1, c2, c3] using sinkWriteOutcome_cells_alloc hc
  unfold sinkOutcomeField
  rw [hcell]
  dsimp only
  have h3 : c3.bytesNat (outDesc.offset + 16) 8 = offset % 2 ^ 64 := by
    simpa [c3, show 8 * 8 = 64 by decide] using
      (sinkBytesNat_write_same c2 (outDesc.offset + 16) offset 8)
  exact h3

theorem sinkDirect_result_facts {m : Mem} {outDesc : PtrDesc}
    {cOut : Cell} {status reason offset : Nat}
    (hwf : m.WF) (hcOut : m.cells outDesc.alloc = some cOut)
    (hstlt : status < 2 ^ 64) (hreaslt : reason < 2 ^ 64)
    (hofflt : offset < 2 ^ 64) :
    (sinkWriteOutcome m outDesc status reason offset).WF ∧
    sinkOutcomeField (sinkWriteOutcome m outDesc status reason offset) outDesc 0 =
      status ∧
    sinkOutcomeField (sinkWriteOutcome m outDesc status reason offset) outDesc 8 =
      reason ∧
    sinkOutcomeField (sinkWriteOutcome m outDesc status reason offset) outDesc 16 =
      offset := by
  refine ⟨sinkWriteOutcome_wf hwf, ?_, ?_, ?_⟩
  · simpa [Nat.mod_eq_of_lt hstlt] using
      (sinkOutcomeField_write0 (m := m) (outDesc := outDesc) (status := status)
        (reason := reason) (offset := offset) (c := cOut) hcOut)
  · simpa [Nat.mod_eq_of_lt hreaslt] using
      (sinkOutcomeField_write8 (m := m) (outDesc := outDesc) (status := status)
        (reason := reason) (offset := offset) (c := cOut) hcOut)
  · simpa [Nat.mod_eq_of_lt hofflt] using
      (sinkOutcomeField_write16 (m := m) (outDesc := outDesc) (status := status)
        (reason := reason) (offset := offset) (c := cOut) hcOut)

private theorem sinkRawFreeWrite_result_facts {m : Mem} {p : Ptr}
    {outDesc : PtrDesc} {cOut : Cell} {status reason offset : Nat}
    (hwf : m.WF) (hcOut : m.cells outDesc.alloc = some cOut)
    (hne : outDesc.alloc ≠ p.prov.id)
    (hstlt : status < 2 ^ 64) (hreaslt : reason < 2 ^ 64)
    (hofflt : offset < 2 ^ 64) :
    (rawFree (sinkWriteOutcome m outDesc status reason offset) p).WF ∧
    sinkOutcomeField
        (rawFree (sinkWriteOutcome m outDesc status reason offset) p)
        outDesc 0 = status ∧
    sinkOutcomeField
        (rawFree (sinkWriteOutcome m outDesc status reason offset) p)
        outDesc 8 = reason ∧
    sinkOutcomeField
        (rawFree (sinkWriteOutcome m outDesc status reason offset) p)
        outDesc 16 = offset := by
  have hwf' : (rawFree (sinkWriteOutcome m outDesc status reason offset) p).WF :=
    sinkRawFree_wf _ p (sinkWriteOutcome_wf hwf)
  refine ⟨hwf', ?_, ?_, ?_⟩
  · rw [sinkRawFree_outcomeField _ p outDesc 0 hne]
    simpa [Nat.mod_eq_of_lt hstlt] using
      (sinkOutcomeField_write0 (m := m) (outDesc := outDesc) (status := status)
        (reason := reason) (offset := offset) (c := cOut) hcOut)
  · rw [sinkRawFree_outcomeField _ p outDesc 8 hne]
    simpa [Nat.mod_eq_of_lt hreaslt] using
      (sinkOutcomeField_write8 (m := m) (outDesc := outDesc) (status := status)
        (reason := reason) (offset := offset) (c := cOut) hcOut)
  · rw [sinkRawFree_outcomeField _ p outDesc 16 hne]
    simpa [Nat.mod_eq_of_lt hofflt] using
      (sinkOutcomeField_write16 (m := m) (outDesc := outDesc) (status := status)
        (reason := reason) (offset := offset) (c := cOut) hcOut)

private theorem sinkWriteOutcome_cells_eq_of_cells_eq {m1 m2 : Mem}
    {outDesc : PtrDesc} {status reason offset : Nat}
    (h : m1.cells outDesc.alloc = m2.cells outDesc.alloc) :
    (sinkWriteOutcome m1 outDesc status reason offset).cells outDesc.alloc =
      (sinkWriteOutcome m2 outDesc status reason offset).cells outDesc.alloc := by
  unfold sinkWriteOutcome sinkOutcomeFieldWrite
  cases hm2 : m2.cells outDesc.alloc with
  | none =>
      have hm1 : m1.cells outDesc.alloc = none := h.trans hm2
      simp [hm1, hm2]
  | some c =>
      have hm1 : m1.cells outDesc.alloc = some c := h.trans hm2
      simp [hm1, hm2, Mem.setCell]

/-- Facts common to every non-ok refusal exit after a successful staging step:
the deferred `snk.deinit()` on the no-pointer receiver leaves the outcome-write
memory unchanged, `free(raw)` kills the fresh staged cell, the document and
outcome cells survive, and the three outcome fields read back the written
status/reason/offset. -/
private theorem sinkRefusalCommon {S : Singletons} {E : Env}
    (sinkOps : SinkWalkOps S E) (hsink : SinkWalkOps.Spec S E sinkOps)
    {mStaged : Mem} {raw : Ptr} {doc : Ptr} {outDesc : PtrDesc}
    {snkInit : FusedDomState × Mem} {st : FusedDomState}
    {c0 cRaw : Cell} {status reason offset : Nat}
    (hsnkMem : snkInit.2 = mStaged)
    (hmwfStaged : mStaged.WF)
    (hdomCtx : FusedDomInv S mStaged st)
    (hctxStack : st.stackPtr = none) (hctxCache : st.cachePtr = none)
    (hctxKey : st.base.keyCache = none)
    (hctxScratch : st.base.scratch.ptr = none)
    (houtNeDoc : outDesc.alloc ≠ doc.prov.id)
    (hneOutRaw : outDesc.alloc ≠ raw.prov.id)
    (hdocNeRaw : doc.prov.id ≠ raw.prov.id)
    (hcOutStaged : mStaged.cells outDesc.alloc = some c0)
    (hcRaw : mStaged.cells raw.prov.id = some cRaw)
    (hcRawGen : cRaw.gen = raw.prov.gen)
    (hcRawOwn : cRaw.owner = .zig)
    (hcRawRefs : cRaw.refs = 0)
    (hcRawBors : cRaw.borrows = 0)
    (hrawOff : raw.offset = 0)
    (hrawBor : raw.borrowed = false)
    (hstlt : status < 2 ^ 64) (hreaslt : reason < 2 ^ 64)
    (hofflt : offset < 2 ^ 64) :
    (rawFree (sinkOps.deinit st
      (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw).WF ∧
    (rawFree (sinkOps.deinit st
      (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw).cells
        raw.prov.id = none ∧
    (rawFree (sinkOps.deinit st
      (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw).cells
        doc.prov.id = mStaged.cells doc.prov.id ∧
    (rawFree (sinkOps.deinit st
      (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw).cells
        outDesc.alloc =
      (sinkWriteOutcome mStaged outDesc status reason offset).cells
        outDesc.alloc ∧
    sinkOutcomeField
      (rawFree (sinkOps.deinit st
        (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw)
      outDesc 0 = status ∧
    sinkOutcomeField
      (rawFree (sinkOps.deinit st
        (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw)
      outDesc 8 = reason ∧
    sinkOutcomeField
      (rawFree (sinkOps.deinit st
        (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2 raw)
      outDesc 16 = offset := by
  generalize hmOut : sinkWriteOutcome snkInit.2 outDesc status reason offset = mOut
  have hmOutM : mOut =
      sinkWriteOutcome mStaged outDesc status reason offset := by
    rw [← hmOut, hsnkMem]
  have hmOutWF : mOut.WF := by
    rw [hmOutM]
    exact sinkWriteOutcome_wf hmwfStaged
  have hdomOut : FusedDomInv S mOut st := by
    rw [hmOutM]
    exact sinkFusedDomInv_outcome_write (S := S) (m := mStaged) (st := st)
      (outDesc := outDesc) (status := status) (reason := reason)
      (offset := offset) hdomCtx hctxStack hctxCache hctxKey hctxScratch
      (sinkWriteOutcome_wf hmwfStaged)
  have hdeinitEq : sinkOps.deinit st mOut = FusedDeinitDenotes mOut st :=
    (hsink.deinit_contract st mOut hdomOut).1
  have hdeinitMem : (sinkOps.deinit st mOut).2 = mOut := by
    rw [hdeinitEq]
    exact sinkDeinit_unchanged_of_no_pointers mOut st hctxStack hctxCache
      hctxKey hctxScratch
  have hmOutRaw : mOut.cells raw.prov.id = some cRaw := by
    rw [hmOutM]
    rw [sinkWriteOutcome_cells_other mStaged outDesc status reason offset
      raw.prov.id hneOutRaw.symm]
    exact hcRaw
  have hrawKill :
      (rawFree mOut raw).cells raw.prov.id = none :=
    sinkRawFree_kills_of_cell hmOutRaw hcRawGen hcRawOwn hcRawRefs
      hcRawBors hrawOff hrawBor
  have hdocOut : mOut.cells doc.prov.id =
      mStaged.cells doc.prov.id := by
    rw [hmOutM]
    exact sinkWriteOutcome_cells_other mStaged outDesc status reason offset
      doc.prov.id houtNeDoc.symm
  have hdocFinal : (rawFree mOut raw).cells doc.prov.id =
      mStaged.cells doc.prov.id := by
    rw [sinkRawFree_cells_other (m := mOut) (p := raw)
      (id := doc.prov.id) hdocNeRaw]
    exact hdocOut
  have houtFinal : (rawFree mOut raw).cells outDesc.alloc =
      (sinkWriteOutcome mStaged outDesc status reason offset).cells
        outDesc.alloc := by
    rw [sinkRawFree_cells_other (m := mOut) (p := raw)
      (id := outDesc.alloc) hneOutRaw]
    rw [hmOutM]
  have hfield0 : sinkOutcomeField mOut outDesc 0 = status := by
    rw [hmOutM]
    have h := sinkOutcomeField_write0 (m := mStaged) (outDesc := outDesc)
      (status := status) (reason := reason) (offset := offset)
      (c := c0) hcOutStaged
    simpa [Nat.mod_eq_of_lt hstlt] using h
  have hfield8 : sinkOutcomeField mOut outDesc 8 = reason := by
    rw [hmOutM]
    have h := sinkOutcomeField_write8 (m := mStaged) (outDesc := outDesc)
      (status := status) (reason := reason) (offset := offset)
      (c := c0) hcOutStaged
    simpa [Nat.mod_eq_of_lt hreaslt] using h
  have hfield16 : sinkOutcomeField mOut outDesc 16 = offset := by
    rw [hmOutM]
    have h := sinkOutcomeField_write16 (m := mStaged) (outDesc := outDesc)
      (status := status) (reason := reason) (offset := offset)
      (c := c0) hcOutStaged
    simpa [Nat.mod_eq_of_lt hofflt] using h
  have hfield0Final :=
    (sinkRawFree_outcomeField mOut raw outDesc 0 hneOutRaw).trans hfield0
  have hfield8Final :=
    (sinkRawFree_outcomeField mOut raw outDesc 8 hneOutRaw).trans hfield8
  have hfield16Final :=
    (sinkRawFree_outcomeField mOut raw outDesc 16 hneOutRaw).trans hfield16
  rw [hdeinitMem]
  exact ⟨sinkRawFree_wf mOut raw hmOutWF, hrawKill, hdocFinal, houtFinal,
    hfield0Final, hfield8Final, hfield16Final⟩

/-- Map the caught sink `SinkFail` to the `Fail` error union. -/
def sinkFailToFail : SinkFail → Fail
  | .pyError => .pyError
  | .noMemory => .noMemory
  | .badTape => .badTape

/-- `ensureEntryTable()`'s void effect on the source global state.  The extern
fill is represented by the identity fill op; the closed `SinkEntry` module
proves the sequential transition publishes `ready = true`. -/
def sinkEntryTableNoopFill : EntryTableFillOp where
  fill := fun xs => xs
  length_fill := fun _ => rfl

def sinkEnsureEntryTableState : EntryTableState :=
  (ensureEntryTableStep sinkEntryTableNoopFill entryTableInitZeros).1

/-- The source block loop state: carries, block masks, escape table, sentinels
source entry table and accumulated ASCII OR. -/
structure SinkBlockState where
  sc : SinkS1Carry
  prev_s : Nat
  xcarry0 : Nat
  xcarry1 : Nat
  nxp : Nat
  ent : Nat → Nat
  xp : Nat → Nat
  ascii_or : Nat

def sinkInitialBlockState : SinkBlockState :=
  { sc := { esc_open := 0, esc_ppar := 0, im_carry := 0 }
    prev_s := 0
    xcarry0 := 0
    xcarry1 := 0
    nxp := 0
    ent := fun _ => 0
    xp := fun _ => 0
    ascii_or := 0 }

def sinkMaxU64 : Nat := 2 ^ 64 - 1

def sinkU64Not (x : Nat) : Nat := sinkMaxU64 - Nat.land x sinkMaxU64

def sinkU64Land (x y : Nat) : Nat := Nat.land x y

def sinkU64Lor (x y : Nat) : Nat := Nat.lor x y

/-- OR of a byte range of the window view. -/
def sinkByteRangeOr (win : Nat → UInt8) (start len : Nat) : Nat :=
  (List.range len).foldl
    (fun acc k => Nat.lor acc (win (start + k)).toNat) 0

/-- One iteration of the `while (i < nblk)` staging block loop: masks, entry
mask `ent[i]`, conditional escape-list append, and ASCII OR accumulation. -/
def sinkBlockStep {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E) (win : Nat → UInt8) (n i : Nat)
    (st : SinkBlockState) : SinkBlockState :=
  let block : Nat → UInt8 := fun k => win (i * 64 + k)
  let blockOr := sinkByteRangeOr win (i * 64) 64
  let maskOut := ext.s1_masks block st.sc
  let m := maskOut.1
  let sc' := maskOut.2
  let s := sinkU64Not (sinkU64Lor (sinkU64Lor m.quote m.delim)
    (sinkU64Lor m.in_string m.ws))
  let e0 := sinkU64Lor (Nat.land m.quote sinkMaxU64)
    (sinkU64Land (Nat.land m.delim sinkMaxU64) (sinkU64Not m.in_string))
  let shifted := sinkU64Lor (Nat.shiftLeft s 1) st.prev_s
  let e1 := sinkU64Lor e0
    (sinkU64Land s (sinkU64Not shifted))
  let prev_s' := Nat.shiftRight s 63
  let lim64 := n - i * 64
  let e := if lim64 < 64 then
      Nat.land e1 (2 ^ lim64 - 1)
    else e1
  let ent' := fun j => if j = i then e else st.ent j
  let ascii_or' := Nat.lor st.ascii_or blockOr
  if sinkU64Lor m.backslash m.ctl ≠ 0 then
    let esc := ext.escape_list m.backslash m.ctl m.in_string i
      st.xp st.nxp (st.xcarry0, st.xcarry1)
    { sc := sc', prev_s := prev_s', xcarry0 := esc.xcarry0,
      xcarry1 := esc.xcarry1, nxp := esc.nxp, ent := ent',
      xp := esc.xp, ascii_or := ascii_or' }
  else
    { sc := sc', prev_s := prev_s', xcarry0 := 0, xcarry1 := 0,
      nxp := st.nxp, ent := ent', xp := st.xp, ascii_or := ascii_or' }

/-- Fuel-indexed staging block loop; fuel `sinkNblk n` is exact. -/
def sinkBlockLoopAux {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E) (win : Nat → UInt8) (n : Nat) :
    Nat → Nat → SinkBlockState → SinkBlockState
  | 0, _, st => st
  | fuel + 1, i, st =>
      if i < sinkNblk n then
        sinkBlockLoopAux ext win n fuel (i + 1)
          (sinkBlockStep ext win n i st)
      else st

def sinkBlockLoop {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E) (win : Nat → UInt8) (n : Nat) :
    SinkBlockState :=
  sinkBlockLoopAux ext win n (sinkNblk n) 0 sinkInitialBlockState

private theorem sinkStrictOrdered_le (ep : Nat → Nat) (k : Nat)
    (hord : ∀ j, j + 1 < k -> ep j < ep (j + 1))
    (hep : ∀ j, ep j < 2 ^ 32) : k ≤ 2 ^ 32 := by
  have hmono : ∀ i, i < k -> ep 0 + i ≤ ep i := by
    intro i
    induction i with
    | zero =>
        intro _
        simp
    | succ i ih =>
        intro hi
        have hi' : i < k := by omega
        have h1 := ih hi'
        have h2 := hord i (by omega)
        omega
  by_cases hk : k ≤ 2 ^ 32
  · exact hk
  · exfalso
    have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
    have hi : 2 ^ 32 < k := by omega
    have hm := hmono (2 ^ 32) hi
    have h0 := hep 0
    have h1 := hep (2 ^ 32)
    omega

private def SinkBlockSafe (st : SinkBlockState) : Prop :=
  st.xcarry0 < 2 ^ 64 ∧ st.xcarry1 < 2 ^ 64 ∧ st.nxp < 2 ^ 64 ∧
    (∀ j, st.xp j < 2 ^ 32) ∧
    st.sc.esc_open < 2 ^ 64 ∧ st.sc.esc_ppar < 2 ^ 64 ∧
    st.sc.im_carry < 2 ^ 64

private theorem sinkBlockStep_safe {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E)
    (hext : SinkMaterializeExternOps.Spec S E ext)
    (win : Nat → UInt8) (n i : Nat) (st : SinkBlockState)
    (hi : i < 2 ^ 64) (hs : SinkBlockSafe st) :
    SinkBlockSafe (sinkBlockStep ext win n i st) := by
  unfold SinkBlockSafe at hs ⊢
  obtain ⟨hxc0, hxc1, hnxp, hxp, hsc1, hsc2, hsc3⟩ := hs
  unfold sinkBlockStep
  dsimp only
  cases hmasks : ext.s1_masks (fun k => win (i * 64 + k)) st.sc with
  | mk m sc' =>
      have hme := hext.s1_masks_effect (fun k => win (i * 64 + k)) st.sc
        hsc1 hsc2 hsc3
      dsimp only at hme
      rw [hmasks] at hme
      obtain ⟨hq, hd, hin, hws, hbs, hctl, hsc1', hsc2', hsc3'⟩ := hme
      by_cases hesc : sinkU64Lor m.backslash m.ctl ≠ 0
      · rw [if_pos hesc]
        dsimp only
        cases hesc' : ext.escape_list m.backslash m.ctl m.in_string i
            st.xp st.nxp (st.xcarry0, st.xcarry1) with
        | mk xp' nxp' xc0' xc1' =>
            have hee := hext.escape_list_effect m.backslash m.ctl m.in_string
              i st.xp st.nxp (st.xcarry0, st.xcarry1)
              hbs hctl hin hi hnxp hxp hxc0 hxc1
            dsimp only at hee
            rw [hesc'] at hee
            obtain ⟨hnxp_le, hnxp_lt, _, hxp'lt, hxc0'', hxc1''⟩ := hee
            exact ⟨hxc0'', hxc1'', hnxp_lt, hxp'lt, hsc1', hsc2', hsc3'⟩
      · rw [if_neg hesc]
        dsimp only
        exact ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64, hnxp, hxp,
          hsc1', hsc2', hsc3'⟩

private theorem sinkBlockLoopAux_safe {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E)
    (hext : SinkMaterializeExternOps.Spec S E ext)
    (win : Nat → UInt8) (n : Nat) (hnblk : sinkNblk n < 2 ^ 64) :
    ∀ fuel i st, i + fuel ≤ sinkNblk n -> SinkBlockSafe st ->
      SinkBlockSafe (sinkBlockLoopAux ext win n fuel i st) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i st _ hs
      simpa [sinkBlockLoopAux] using hs
  | succ f ih =>
      intro i st hsum hs
      unfold sinkBlockLoopAux
      by_cases hlt : i < sinkNblk n
      · rw [if_pos hlt]
        exact ih (i + 1) (sinkBlockStep ext win n i st)
          (by omega) (sinkBlockStep_safe ext hext win n i st (by omega) hs)
      · rw [if_neg hlt]
        exact hs

private theorem sinkBlockLoop_safe {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E)
    (hext : SinkMaterializeExternOps.Spec S E ext)
    (win : Nat → UInt8) (n : Nat) (hnblk : sinkNblk n < 2 ^ 64) :
    SinkBlockSafe (sinkBlockLoop ext win n) := by
  unfold sinkBlockLoop
  apply sinkBlockLoopAux_safe ext hext win n hnblk (sinkNblk n) 0
    sinkInitialBlockState (by omega)
  unfold SinkBlockSafe sinkInitialBlockState
  simp

/-- Write the eight `flat_sentinels` slots `ep[k .. k+7]` with
`n mod 2^32`. -/
def sinkIsSentinelSlot (k j : Nat) : Bool :=
  decide (j ≥ k ∧ j < k + sinkFlatSentinels)

def sinkWriteSentinels (ep : Nat → Nat) (k n : Nat) : Nat → Nat :=
  fun j => if sinkIsSentinelSlot k j then n % 2 ^ 32 else ep j

private theorem sinkSourceWalkWidth {S : Singletons} {E : Env}
    (ext : SinkMaterializeExternOps S E)
    (hext : SinkMaterializeExternOps.Spec S E ext)
    (win : Nat → UInt8) (n : Nat) (hn : n < 2 ^ 64)
    (hbound : n ≤ (2 ^ 30) - 1) (anyHi : Bool) (sink : FusedDomState) :
    let blocks := sinkBlockLoop ext win n
    let auto := ext.entry_auto blocks.ent 0 (sinkNblk n) (fun _ => 0) 0
    SinkWalkWidth
      { win := win
        n := n
        ep := sinkWriteSentinels auto.ep auto.k n
        xp := blocks.xp
        nxp := blocks.nxp
        any_hi := anyHi
        max_depth := sinkStagingMaxDepth
        sink := sink
        refuse_reason := 0
        refuse_offset := 0
        sink_error := none } auto.k := by
  let blocks := sinkBlockLoop ext win n
  let auto := ext.entry_auto blocks.ent 0 (sinkNblk n) (fun _ => 0) 0
  change SinkWalkWidth
      { win := win
        n := n
        ep := sinkWriteSentinels auto.ep auto.k n
        xp := blocks.xp
        nxp := blocks.nxp
        any_hi := anyHi
        max_depth := sinkStagingMaxDepth
        sink := sink
        refuse_reason := 0
        refuse_offset := 0
        sink_error := none } auto.k
  have hblk64 : sinkNblk n < 2 ^ 64 :=
    (sinkMaterializeStaging_layout n hn hbound).2.2.2.1
  have hsafe := sinkBlockLoop_safe ext hext win n hblk64
  have hent := hext.entry_auto_effect blocks.ent 0 (sinkNblk n)
    (fun _ => 0) 0 (by decide) hblk64 (by decide) (by intro j; decide)
  dsimp only at hent
  obtain ⟨hk64, hep32, hord⟩ := hent
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold sinkWriteSentinels
    dsimp only
    by_cases hs : sinkIsSentinelSlot auto.k i = true
    · rw [if_pos hs]
      exact Nat.mod_lt n (by decide : 0 < 2 ^ 32)
    · rw [if_neg hs]
      exact hep32 i
  · have hbig : (1024 : Nat) < 2 ^ 64 := by decide
    simpa [sinkStagingMaxDepth] using hbig
  · exact hsafe.2.2.2.1
  · exact hsafe.2.2.1
  · intro i hi
    have hi_lt : i < auto.k := by omega
    have hi1_lt : i + 1 < auto.k := hi
    have hni : sinkIsSentinelSlot auto.k i = false := by
      unfold sinkIsSentinelSlot
      have hcond : ¬ (i ≥ auto.k ∧ i < auto.k + sinkFlatSentinels) := by omega
      exact decide_eq_false hcond
    have hni1 : sinkIsSentinelSlot auto.k (i + 1) = false := by
      unfold sinkIsSentinelSlot
      have hcond : ¬ (i + 1 ≥ auto.k ∧ i + 1 < auto.k + sinkFlatSentinels) := by omega
      exact decide_eq_false hcond
    simp [sinkWriteSentinels, hni, hni1]
    exact hord i hi

/-- The three-way `walk` dispatch choice: `(empty, policy)`. -/
def sinkWalkDispatch (nxp : Nat) (anyHi : Bool) : Bool × Bool :=
  if nxp == 0 && !anyHi then (true, false)
  else if anyHi then (false, true)
  else (false, false)

/-- The window body pointer `win = window + pad_before` as a byte view. -/
def sinkWindowBody (pbytes : Nat → UInt8) (n : Nat) : Nat → UInt8 :=
  fun k => sinkStagedWindowView pbytes n (sinkPadBefore + k)

/-! ## Result type, source model and denotation -/

/-- Result of the complete `sink.materializeWith` source model: a value
return (possibly null) with the final memory and the exact `Outcome` fields,
or a `Fail` error return. -/
inductive SinkMaterializeWithResult where
  | value (root : Option ObjId) (m : Mem) (status reason offset : Nat)
  | fail (e : Fail)

/-- The model-side deinit/free exit for a value result: `snk.deinit()` runs
before `free(raw)` (defers are LIFO). -/
def sinkDeinitFreeValue {S : Singletons} {E : Env}
    (sinkOps : SinkWalkOps S E) (raw : Ptr) (st : FusedDomState) (m : Mem)
    (root : Option ObjId) (status reason offset : Nat) :
    SinkMaterializeWithResult :=
  let mD := (sinkOps.deinit st m).2
  .value root (rawFree mD raw) status reason offset

/-- The model-side deinit/free exit for a refusal after `S.init`: writes the
`Outcome` fields, then runs `snk.deinit()` and `free(raw)`. -/
def sinkDeinitFreeRefuse {S : Singletons} {E : Env}
    (sinkOps : SinkWalkOps S E) (raw : Ptr) (st : FusedDomState) (m : Mem)
    (outDesc : PtrDesc) (status reason offset : Nat) :
    SinkMaterializeWithResult :=
  let mOut := sinkWriteOutcome m outDesc status reason offset
  let mD := (sinkOps.deinit st mOut).2
  .value none (rawFree mD raw) status reason offset

/-- The model-side deinit/free exit for a `Fail` return: the deferred
`snk.deinit()` and `free(raw)` both run before the error propagates. -/
def sinkDeinitFreeFail {S : Singletons} {E : Env}
    (sinkOps : SinkWalkOps S E) (raw : Ptr) (st : FusedDomState) (m : Mem)
    (e : Fail) : SinkMaterializeWithResult :=
  let _mD := (sinkOps.deinit st m).2
  let _mF := rawFree _mD raw
  .fail e

/-- Complete source model of `sink.materializeWith` (`zigolean_sink.zig:756-934`),
generic in the comptime sink parameter `S`.  It follows source order exactly:
the initial `Outcome` writes, input-length guard, BOM guard, staged geometry and
allocation with deferred `free(raw)`, staging memsets/memcpy, the 64-byte block
loop with mask/escape calls, `ensureEntryTable()`, `entry_auto`, ASCII/UTF-8
check before `S.init`, sentinel writes, limits, noncharacter scan, `S.init`,
three-way walk dispatch over the closed recursive closure, result mapping, and
the deferred `snk.deinit()` then `free(raw)`. -/
def sinkMaterializeWithSource (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (sinkOps : SinkWalkOps S E) (ext : SinkMaterializeExternOps S E)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc) :
    SinkMaterializeWithResult :=
  let m0 := sinkWriteOutcome m outDesc sinkStatusOk sinkRejectNone 0
  if n > sinkMaxInput ∨ n > sinkInputBound then
    .value none
      (sinkWriteOutcome m outDesc sinkStatusInputTooLong sinkRejectNone n)
      sinkStatusInputTooLong sinkRejectNone n
  else
    let pbytes := sinkDocumentBytes doc m
    if n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF then
      .value none
        (sinkWriteOutcome m outDesc sinkStatusInvalid
          sinkRejectByteOrderMark 0)
        sinkStatusInvalid sinkRejectByteOrderMark 0
    else
      let nblk := sinkNblk n
      if sinkStagingBytes n > maxUsize then
        .fail .noMemory
      else
        match sinkStagingStep A m0 doc n with
        | .error _ => .fail .noMemory
        | .ok (raw, mStaged) =>
            let window := sinkStagedWindowView pbytes n
            let winBytes := sinkWindowBody pbytes n
            let blocks := sinkBlockLoop ext winBytes n
            let _table := sinkEnsureEntryTableState
            let auto := ext.entry_auto blocks.ent 0 nblk (fun _ => 0) 0
            let k := auto.k
            let ep0 := auto.ep
            let asciiDoc : Bool := Nat.land blocks.ascii_or 0x80 == 0
            let utf8Bad : Bool :=
              decide (ext.utf8 winBytes n 0 ≠ 0) ||
                !(utf8TailCompleteModel winBytes n)
            if (!asciiDoc) && utf8Bad then
              let mOut := sinkWriteOutcome mStaged outDesc
                sinkStatusInvalid sinkReasonBadUtf8 n
              .value none (rawFree mOut raw)
                sinkStatusInvalid sinkReasonBadUtf8 n
            else
              let ep := sinkWriteSentinels ep0 k n
              let anyHi : Bool := (!asciiDoc) &&
                hasNoncharByteModel pbytes n
              let snkInit := sinkOps.init mStaged doc n
              let snk := snkInit.1
              let mInit := snkInit.2
              let dispatch := sinkWalkDispatch blocks.nxp anyHi
              let args : SinkWalkArgs FusedDomState :=
                { win := winBytes
                  n := n
                  ep := ep
                  xp := blocks.xp
                  nxp := blocks.nxp
                  any_hi := anyHi
                  max_depth := sinkStagingMaxDepth
                  sink := snk
                  refuse_reason := 0
                  refuse_offset := 0
                  sink_error := none }
              let wr := sinkWalkModel sinkOps.ops sinkOps.walkExterns
                sinkOps.gap dispatch.1 dispatch.2 k args
              let ctx := wr.1
              let code := wr.2
              if code = swWalkOk then
                let fin := sinkOps.finishValue ctx.sink mInit
                let stF := fin.1
                match fin.2.1 with
                | .ok root =>
                    sinkDeinitFreeValue sinkOps raw stF fin.2.2 root
                      sinkStatusOk sinkRejectNone 0
                | .error e =>
                    sinkDeinitFreeFail sinkOps raw stF fin.2.2 e
              else if code = swWalkInvalid then
                sinkDeinitFreeRefuse sinkOps raw ctx.sink mInit outDesc
                  sinkStatusInvalid (rejectOfModel ctx.err_reason)
                  ctx.err_offset
              else if code = swWalkLimit then
                let status :=
                  if ctx.err_reason = sinkWalkReasonDepthExceeded then
                    sinkStatusDepthExceeded
                  else sinkStatusOutOfCapacity
                sinkDeinitFreeRefuse sinkOps raw ctx.sink mInit outDesc
                  status sinkRejectNone ctx.err_offset
              else if code = swWalkAborted then
                if ctx.refuse_reason ≠ 0 then
                  sinkDeinitFreeRefuse sinkOps raw ctx.sink mInit outDesc
                    sinkStatusInvalid ctx.refuse_reason ctx.refuse_offset
                else
                  sinkDeinitFreeRefuse sinkOps raw ctx.sink mInit outDesc
                    sinkStatusOutOfCapacity sinkRejectNone ctx.err_offset
              else if code = swWalkFailed then
                match ctx.sink_error with
                | some e =>
                    sinkDeinitFreeFail sinkOps raw ctx.sink mInit
                      (sinkFailToFail e)
                | none =>
                    sinkDeinitFreeFail sinkOps raw ctx.sink mInit .noMemory
              else
                sinkDeinitFreeFail sinkOps raw ctx.sink mInit .noMemory

private def SinkRefuseIn {σ : Type} (c : SinkCtx σ) : Prop :=
  c.refuse_reason = 0 ∨ c.refuse_reason = swRejectNoncharacter

private theorem SinkRefuseIn.of_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkRefuseIn c) (heq : c'.refuse_reason = c.refuse_reason) :
    SinkRefuseIn c' := by
  rcases h with h | h
  · left
    rw [heq, h]
  · right
    rw [heq, h]

private theorem sinkWalkBodyFirst_refuseIn {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat)
    (h : SinkRefuseIn c) :
    SinkRefuseIn (sinkWalkBodyFirst ext empty c quote close).1 := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simpa [hempty] using h
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
          c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
            quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        have hbase : SinkRefuseIn ({ c with xj := xj' } : SinkCtx σ) :=
          h.of_eq (by simp)
        by_cases hret : ret = 0
        · simpa [hval, hret, SinkRefuseIn, sinkWalkInvalidModel] using hbase
        · simpa [hval, hret, SinkRefuseIn] using hbase
    · rw [if_neg hcond]
      dsimp only
      exact h.of_eq (by simp)

private theorem sinkWalkBodyPolicy_refuseIn {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat)
    (h : SinkRefuseIn c) :
    SinkRefuseIn (sinkWalkBodyPolicy ext policy c quote close).1 := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan (fun i => c.win (quote + 1 + i))
          (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        by_cases htw : (pol &&& swTwBodyNoncharacter) ≠ 0
        · simp only [if_pos htw]
          simp [SinkRefuseIn]
        · simp only [if_neg htw]
          simpa [SinkRefuseIn] using h
    · simp only [if_neg hhi]
      simpa [SinkRefuseIn] using h
  · simp only [if_neg hpol]
    simpa [SinkRefuseIn] using h

private theorem sinkWalkBodySink_refuseIn {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool)
    (h : SinkRefuseIn c) :
    SinkRefuseIn (sinkWalkBodySink ops c quote close is_key).1 := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    cases r with
    | ok u =>
        simpa [hcall, SinkRefuseIn] using h
    | error e =>
        simpa [hcall, sinkFailModel, SinkRefuseIn] using h

private theorem sinkWalkBodyModel_refuseIn {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) (h : SinkRefuseIn c) :
    SinkRefuseIn
      (sinkWalkBodyModel ops ext empty policy c quote close is_key).1 := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    exact sinkWalkBodyFirst_refuseIn ext empty c quote close h
  · simp only [if_neg h1]
    have hfirst := sinkWalkBodyFirst_refuseIn ext empty c quote close h
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp only [if_pos h2]
      exact sinkWalkBodyPolicy_refuseIn ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close hfirst
    · simp only [if_neg h2]
      exact sinkWalkBodySink_refuseIn ops
        (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
        quote close is_key
        (sinkWalkBodyPolicy_refuseIn ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close hfirst)

private theorem sinkStringValueAtModel_refuseIn {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) (h : SinkRefuseIn c) :
    SinkRefuseIn
      (sinkStringValueAtModel ops ext empty policy c p close n).1 := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · rw [if_pos hge]
    simpa [SinkRefuseIn, sinkWalkInvalidModel] using h
  · rw [if_neg hge]
    exact sinkWalkBodyModel_refuseIn ops ext empty policy c p close false h

private theorem sinkScalarAfter_refuseIn {σ : Type} (c : SinkCtx σ)
    (b : Nat → UInt8) (ee ip : Nat) (σ' : σ)
    (r : Except SinkFail Unit)
    (h : SinkRefuseIn ({ c with sink := σ' } : SinkCtx σ)) :
    SinkRefuseIn
      (let c' := { c with sink := σ' }
       match r with
       | .ok _ =>
           if ee < ip then
             let q := sinkSecondTokenQ b ee ip
             if q < ip then sinkWalkInvalidModel c' swReasonUnexpectedByte q
             else (c', swWalkOk)
           else (c', swWalkOk)
       | .error e => sinkFailModel c' e).1 := by
  cases r with
  | ok u =>
    cases u
    dsimp only
    by_cases h1 : ee < ip
    · rw [if_pos h1]
      by_cases h2 : sinkSecondTokenQ b ee ip < ip
      · rw [if_pos h2]
        simpa [SinkRefuseIn, sinkWalkInvalidModel] using h
      · rw [if_neg h2]
        simpa [SinkRefuseIn] using h
    · rw [if_neg h1]
      simpa [SinkRefuseIn] using h
  | error e =>
    dsimp only
    simpa [sinkFailModel, SinkRefuseIn] using h

private theorem sinkScalarAtModel_refuseIn {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat)
    (h : SinkRefuseIn c) :
    SinkRefuseIn (sinkScalarAtModel ops gap c p ip k n).1 := by
  unfold sinkScalarAtModel
  dsimp only
  by_cases hlead : sinkNumberLead (c.b p) = true
  · simp only [if_pos hlead]
    cases hnum : numGrammarModel (fun j => c.b (p + j))
        (sinkScalarEe c.b p ip - p) with
    | mk okb eiOpt =>
      cases okb with
      | true =>
        cases hcall : ops.number c.sink p (sinkScalarEe c.b p ip) with
        | mk σ' r =>
          have hbase : SinkRefuseIn ({ c with sink := σ' } : SinkCtx σ) :=
            h.of_eq (by simp)
          have hres := sinkScalarAfter_refuseIn c c.b
            (sinkScalarEe c.b p ip) ip σ' r hbase
          simp only [hnum, hcall]
          exact hres
      | false =>
        simp only [hnum]
        simpa [SinkRefuseIn, sinkWalkInvalidModel] using h
  · simp only [if_neg hlead]
    cases hsel : sinkLiteralSelect (c.b p) with
    | none =>
        simp only [hsel]
        simpa [SinkRefuseIn, sinkWalkInvalidModel] using h
    | some x =>
        rcases x with ⟨lit, ln, isBool, val⟩
        cases hlit : neLitModel (fun j => c.b (p + j))
            (sinkScalarEe c.b p ip - p) lit ln with
        | mk okb eiOpt =>
          cases okb with
          | true =>
            cases hcall :
                (if isBool then ops.boolean c.sink val
                 else ops.nullValue c.sink) with
            | mk σ' r =>
              have hbase : SinkRefuseIn ({ c with sink := σ' } : SinkCtx σ) :=
                h.of_eq (by simp)
              have hres := sinkScalarAfter_refuseIn c c.b
                (sinkScalarEe c.b p ip) ip σ' r hbase
              simp only [hsel, hlit, hcall]
              exact hres
          | false =>
            simp only [hsel, hlit]
            simpa [SinkRefuseIn, sinkWalkInvalidModel] using h

private theorem sinkAux_refuseIn {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k : Nat), SinkRefuseIn c →
          SinkRefuseIn (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).1) ∧
      (∀ (c : SinkCtx σ) (depth : Nat), SinkRefuseIn c →
          SinkRefuseIn (sinkObjectLoopAux ops ext gap empty policy f c
            depth).1) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat), SinkRefuseIn c →
          SinkRefuseIn (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1) ∧
      (∀ (c : SinkCtx σ) (depth : Nat), SinkRefuseIn c →
          SinkRefuseIn (sinkArrayLoopAux ops ext gap empty policy f c
            depth).1) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat), SinkRefuseIn c →
          SinkRefuseIn (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k h
      simpa [sinkValueAtTokenAux] using h
    · intro c depth h
      simpa [sinkObjectLoopAux] using h
    · intro c depth k quote h
      simpa [sinkObjectMemberAux] using h
    · intro c depth h
      simpa [sinkArrayLoopAux] using h
    · intro c depth k h
      simpa [sinkArrayStepAux] using h
  | succ f ih =>
    have ihV : ∀ (c : SinkCtx σ) (p depth k : Nat), SinkRefuseIn c →
        SinkRefuseIn (sinkValueAtTokenAux ops ext gap empty policy f
          c p depth k).1 := ih.1
    have ihObj : ∀ (c : SinkCtx σ) (depth : Nat), SinkRefuseIn c →
        SinkRefuseIn (sinkObjectLoopAux ops ext gap empty policy f c
          depth).1 := ih.2.1
    have ihMem : ∀ (c : SinkCtx σ) (depth k quote : Nat), SinkRefuseIn c →
        SinkRefuseIn (sinkObjectMemberAux ops ext gap empty policy f c
          depth k quote).1 := ih.2.2.1
    have ihArr : ∀ (c : SinkCtx σ) (depth : Nat), SinkRefuseIn c →
        SinkRefuseIn (sinkArrayLoopAux ops ext gap empty policy f c
          depth).1 := ih.2.2.2.1
    have ihStep : ∀ (c : SinkCtx σ) (depth k : Nat), SinkRefuseIn c →
        SinkRefuseIn (sinkArrayStepAux ops ext gap empty policy f c
          depth k).1 := ih.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k h
      by_cases hge : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hge]
        simpa [SinkRefuseIn] using h
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hge hb7b hd]
            simpa [SinkRefuseIn] using h
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hge hb7b hd hcall]
                simpa [SinkRefuseIn] using h
              | ok u =>
                have hbase : SinkRefuseIn ({ c with sink := σ' } : SinkCtx σ) :=
                  h.of_eq (by simp)
                have hbase2 : SinkRefuseIn
                    ({ c with sink := σ', k := k } : SinkCtx σ) :=
                  hbase.of_eq (by simp)
                have hOL := ihObj { c with sink := σ', k := k } (depth + 1) hbase2
                cases hres : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hc3 : SinkRefuseIn c3 := by simpa [hres] using hOL
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hd hcall hres hr]
                    simpa using hc3
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hd hcall hres hr]
                    simpa using hc3
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hge hb7b hb5b hd]
              simpa [SinkRefuseIn] using h
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hge hb7b hb5b hd hcall]
                  simpa [SinkRefuseIn] using h
                | ok u =>
                  have hbase : SinkRefuseIn ({ c with sink := σ' } : SinkCtx σ) :=
                    h.of_eq (by simp)
                  have hbase2 : SinkRefuseIn
                      ({ c with sink := σ', k := k } : SinkCtx σ) :=
                    hbase.of_eq (by simp)
                  have hAL := ihArr { c with sink := σ', k := k } (depth + 1) hbase2
                  cases hres : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hc3 : SinkRefuseIn c3 := by simpa [hres] using hAL
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hb5b hd hcall hres hr]
                      simpa using hc3
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hb5b hd hcall hres hr]
                      simpa using hc3
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hge hb7b hb5b hb22]
              dsimp only
              exact sinkStringValueAtModel_refuseIn ops ext empty policy c p
                (c.ep k) c.n h
            · rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hge hb7b hb5b hb22]
              dsimp only
              exact sinkScalarAtModel_refuseIn ops gap c p (c.ep k) k c.n h
    · -- objectLoop
      intro c depth h
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simpa [SinkRefuseIn] using h
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              simpa [SinkRefuseIn] using h
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              simpa [SinkRefuseIn] using h
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            exact ihMem c depth (c.k + 1) (c.ep c.k) h
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            simpa [SinkRefuseIn] using h
    · -- objectMember
      intro c depth k quote h
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        simpa [SinkRefuseIn] using h
      · generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbP : SinkRefuseIn wb.1 := by
          have hv := sinkWalkBodyModel_refuseIn ops ext empty policy c quote
            (c.ep k) true h
          simpa [hwb] using hv
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            simpa [SinkRefuseIn, swWithErr] using hwbP
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              simpa [SinkRefuseIn, swWithErr] using hwbP
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hVP : SinkRefuseIn outV.1 := by
                have hv := ihV wb.1 (wb.1.ep (k + 2)) depth (k + 3) hwbP
                simpa [houtV] using hv
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  simpa [SinkRefuseIn, swWithErr] using hVP
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        simpa [SinkRefuseIn, swWithSinkK] using hVP
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        simpa [SinkRefuseIn, swWithSinkError] using hVP
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        simpa [SinkRefuseIn, swWithErr] using hVP
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge
                          exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb :
                              outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        exact ihMem outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1)) hVP
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      simpa [SinkRefuseIn, swWithErr] using hVP
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact hVP
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact hwbP
    · -- arrayLoop
      intro c depth h
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simpa [SinkRefuseIn, swWithErr] using h
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              simpa [SinkRefuseIn, swWithSinkK] using h
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              simpa [SinkRefuseIn, swWithSinkError] using h
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ihStep c depth c.k h
    · -- arrayStep
      intro c depth k h
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hVP : SinkRefuseIn outV.1 := by
        have hv := ihV c (c.ep k) depth (k + 1) h
        simpa [houtV] using hv
      by_cases hvalok : outV.2.2 = swWalkOk
      · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          simpa [SinkRefuseIn, swWithErr] using hVP
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                simpa [SinkRefuseIn, swWithSinkK] using hVP
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                simpa [SinkRefuseIn, swWithSinkError] using hVP
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact ihStep outV.1 depth (outV.2.1 + 1) hVP
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              simpa [SinkRefuseIn, swWithErr] using hVP
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact hVP

private theorem sinkParseValueAtAux_refuseIn {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (h : SinkRefuseIn c) :
    SinkRefuseIn
      (sinkParseValueAtAux ops ext gap empty policy f c depth).1 := by
  have hc0 : SinkRefuseIn ({ c with k := c.k + 1 } : SinkCtx σ) :=
    h.of_eq (by simp)
  have hv := (sinkAux_refuseIn ops ext gap empty policy f).1
    { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1) hc0
  rw [sinkParseValueAtAux_eq ops ext gap empty policy f c depth]
  dsimp only
  exact hv.of_eq (by simp [swWithK])

private theorem sinkWalkAux_refuseIn {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (h : SinkRefuseIn (sinkWalkInitialCtx a)) :
    SinkRefuseIn (sinkWalkAux ops ext gap empty policy f a).1 := by
  have hparse := sinkParseValueAtAux_refuseIn ops ext gap empty policy f
    (sinkWalkInitialCtx a) 0 h
  cases hres : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 with
  | mk c1 r =>
    have hc1 : SinkRefuseIn c1 := by simpa [hres] using hparse
    by_cases hr : r = swWalkOk
    · have hparse_ok : sinkParseValueAtAux ops ext gap empty policy f
          (sinkWalkInitialCtx a) 0 = (c1, swWalkOk) := by
        simpa [hr] using hres
      by_cases hnxt : c1.ep c1.k < a.n
      · rw [sinkWalk_trailing ops ext gap empty policy f a c1 hparse_ok hnxt]
        simpa [SinkRefuseIn, swWithErr] using hc1
      · rw [sinkWalk_ok ops ext gap empty policy f a c1 hparse_ok hnxt]
        simpa [SinkRefuseIn, swWithErr] using hc1
    · rw [sinkWalk_parse_fail ops ext gap empty policy f a c1 r hres hr]
      exact hc1

private theorem sinkWalkModel_refuse_reason_bound
    {ops : SinkOps FusedDomState} {ext : SinkWalkExterns}
    {gap : SinkGapRecoverOp} {empty policy : Bool} {L : Nat}
    (a : SinkWalkArgs FusedDomState)
    (ha : a.refuse_reason = 0) :
    (sinkWalkModel ops ext gap empty policy L a).1.refuse_reason < 2 ^ 64 := by
  have h0 : SinkRefuseIn (sinkWalkInitialCtx a) := by
    left
    simpa [sinkWalkInitialCtx] using ha
  have hres := sinkWalkAux_refuseIn ops ext gap empty policy
    (swWalkFuel L a) a h0
  unfold sinkWalkModel
  rcases hres with h | h
  · rw [h]
    exact Nat.two_pow_pos 64
  · rw [h]
    unfold swRejectNoncharacter
    decide

/-- Denotation predicate of `sinkMaterializeWithSource`: exact equality with
the source model together with the branch, `Outcome` field-write, staging and
deferred-free, memory-WF, status/reason/offset, walk-dispatch, ASCII/UTF-8,
noncharacter, `ensureEntryTable`, `entry_auto`, sentinel and ownership facts. -/
def SinkMaterializeWithDenotes (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (sinkOps : SinkWalkOps S E) (ext : SinkMaterializeExternOps S E)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : SinkMaterializeWithResult) : Prop :=
  let m0 := sinkWriteOutcome m outDesc sinkStatusOk sinkRejectNone 0
  let pbytes := sinkDocumentBytes doc m
  let inputTooLong : Prop := n > sinkMaxInput ∨ n > sinkInputBound
  let bom : Prop :=
    n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF
  let window := sinkStagedWindowView pbytes n
  let winBytes := sinkWindowBody pbytes n
  let blocks := sinkBlockLoop ext winBytes n
  let auto := ext.entry_auto blocks.ent 0 (sinkNblk n) (fun _ => 0) 0
  let asciiDoc : Bool := Nat.land blocks.ascii_or 0x80 == 0
  let anyHi : Bool := (!asciiDoc) && hasNoncharByteModel pbytes n
  r = sinkMaterializeWithSource S A E hA hL sinkOps ext m doc n outDesc ∧
  outDesc.alloc ≠ doc.prov.id ∧
  sinkDocumentBytes doc m0 = sinkDocumentBytes doc m ∧
  (inputTooLong →
    r = .value none
      (sinkWriteOutcome m outDesc sinkStatusInputTooLong sinkRejectNone n)
      sinkStatusInputTooLong sinkRejectNone n) ∧
  (¬ inputTooLong ∧ bom →
    r = .value none
      (sinkWriteOutcome m outDesc sinkStatusInvalid
        sinkRejectByteOrderMark 0)
      sinkStatusInvalid sinkRejectByteOrderMark 0) ∧
  (¬ inputTooLong ∧ ¬ bom →
    SinkStagingResultContract m0 doc n (sinkStagingStep A m0 doc n)) ∧
  (¬ inputTooLong ∧ ¬ bom ∧ sinkStagingBytes n > maxUsize →
    r = .fail .noMemory) ∧
  (¬ inputTooLong ∧ ¬ bom ∧
      ¬ (sinkStagingBytes n > maxUsize) ∧
      sinkStagingStep A m0 doc n = .error .noMemory →
    r = .fail .noMemory) ∧
  (¬ inputTooLong ∧ ¬ bom ∧ asciiDoc = false ∧
      (ext.utf8 winBytes n 0 ≠ 0 ∨
        utf8TailCompleteModel winBytes n = false) ∧
      (∃ raw mStaged,
        sinkStagingStep A m0 doc n = .ok (raw, mStaged)) →
    r = .value none
      (rawFree (sinkWriteOutcome
        (match sinkStagingStep A m0 doc n with
         | .ok (_, mStaged) => mStaged
         | .error _ => m0)
        outDesc sinkStatusInvalid sinkReasonBadUtf8 n)
        (match sinkStagingStep A m0 doc n with
         | .ok (raw, _) => raw
         | .error _ => sinkBaseRaw))
      sinkStatusInvalid sinkReasonBadUtf8 n) ∧
  (¬ inputTooLong ∧ ¬ bom ∧
      ¬ (sinkStagingBytes n > maxUsize) ∧
      (∃ raw mStaged, sinkStagingStep A m0 doc n = .ok (raw, mStaged)) →
    sinkEnsureEntryTableState.ready = true ∧
    auto.k < 2 ^ 64 ∧
    (∀ j, j < sinkNblk n * 64 + 8 → auto.ep j < 2 ^ 32) ∧
    (n ≤ sinkInputBound →
      SinkSentinel (sinkWriteSentinels auto.ep auto.k n) n auto.k)) ∧
  (∀ (root : Option ObjId) (m' : Mem) (status reason offset : Nat),
    r = .value root m' status reason offset →
      m.WF → m'.WF ∧
      (status = sinkStatusOk ∨ status = sinkStatusInvalid ∨
        status = sinkStatusInputTooLong ∨ status = sinkStatusDepthExceeded ∨
        status = sinkStatusOutOfCapacity) ∧
      sinkOutcomeField m' outDesc 0 = status ∧
      sinkOutcomeField m' outDesc 8 = reason ∧
      sinkOutcomeField m' outDesc 16 = offset ∧
      (status = sinkStatusOk → root ≠ none) ∧
      (status ≠ sinkStatusOk → root = none)) ∧
  (∀ (raw : Ptr) (mStaged : Mem) (root : Option ObjId) (m' : Mem)
      (status reason offset : Nat),
    ¬ inputTooLong ∧ ¬ bom →
    sinkStagingStep A m0 doc n = .ok (raw, mStaged) →
    r = .value root m' status reason offset →
      m'.cells raw.prov.id = none ∧
      m'.cells doc.prov.id = mStaged.cells doc.prov.id ∧
      m'.cells outDesc.alloc =
        (sinkWriteOutcome mStaged outDesc status reason offset).cells
          outDesc.alloc ∧
      (let ep := sinkWriteSentinels auto.ep auto.k n
       let snkInit := sinkOps.init mStaged doc n
       let args : SinkWalkArgs FusedDomState :=
         { win := winBytes
           n := n
           ep := ep
           xp := blocks.xp
           nxp := blocks.nxp
           any_hi := anyHi
           max_depth := sinkStagingMaxDepth
           sink := snkInit.1
           refuse_reason := 0
           refuse_offset := 0
           sink_error := none }
       let wr := sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
         (sinkWalkDispatch blocks.nxp anyHi).1
         (sinkWalkDispatch blocks.nxp anyHi).2 auto.k args
       let fin := sinkOps.finishValue wr.1.sink snkInit.2
       (status = sinkStatusOk →
         wr.2 = swWalkOk ∧ fin.2.1 = .ok root ∧
         (∀ rObj : ObjId, root = some rObj →
           rObj ∈ wr.1.sink.base.refs.inv.owned ∧
           wr.1.sink.base.refs.inv.heap.live rObj = true) ∧
         m' = rawFree (sinkOps.deinit fin.1 fin.2.2).2 raw) ∧
       (status ≠ sinkStatusOk →
         (asciiDoc = false ∧
           (ext.utf8 winBytes n 0 ≠ 0 ∨
             utf8TailCompleteModel winBytes n = false) ∧
           m' = rawFree
             (sinkWriteOutcome mStaged outDesc status reason offset) raw) ∨
         (m' = rawFree
           (sinkOps.deinit wr.1.sink
             (sinkWriteOutcome snkInit.2 outDesc status reason offset)).2
           raw)))) ∧
  (sinkMaxInput = 2 ^ 30 - 1 ∧ sinkStagingMaxDepth = 1024 ∧
    sinkMaxTokens = sinkInputBound ∧ sinkFlatSentinels = 8)

/-- The source-denotation contract of `sink.materializeWith`: under the local
allocator admissibility, layout assumption, sink and extern specifications, a
well-formed memory, a readable document of length `n` and a writable
24-byte `Outcome` cell, the complete model result satisfies
`SinkMaterializeWithDenotes`. -/
theorem sinkMaterializeWith_source_denotation_core
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (sinkOps : SinkWalkOps S E) (hsink : SinkWalkOps.Spec S E sinkOps)
    (ext : SinkMaterializeExternOps S E)
    (hext : SinkMaterializeExternOps.Spec S E ext)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (hwf : m.WF) (hdocLive : doc.Live m)
    (hdoc : ∀ i, i < n → doc.Readable m i)
    (hout : outDesc.isConst = false ∧ outDesc.alloc ≠ doc.prov.id ∧
      ∃ c : Cell, m.cells outDesc.alloc = some c ∧
        outDesc.offset + 24 ≤ c.extent)
    (hn : n < 2 ^ 64)
    (r : SinkMaterializeWithResult)
    (h : sinkMaterializeWithSource S A E hA hL sinkOps ext m doc n outDesc = r) :
    SinkMaterializeWithDenotes S A E hA hL sinkOps ext m doc n outDesc r := by
  let m0 := sinkWriteOutcome m outDesc sinkStatusOk sinkRejectNone 0
  have hdocLive0 : doc.Live m0 := by
    simpa only [m0] using
      (sinkWriteOutcome_doc_live (m := m) (doc := doc) (outDesc := outDesc)
        hdocLive hout.2.1 sinkStatusOk sinkRejectNone 0)
  have hwf0 : m0.WF := by
    simpa only [m0] using sinkWriteOutcome_wf hwf
  obtain ⟨cOut, hcOut, houtExtent⟩ := hout.2.2
  let c0 : Cell :=
    (((cOut.writeBytes (outDesc.offset + 0) sinkStatusOk 8).writeBytes
      (outDesc.offset + 8) sinkRejectNone 8).writeBytes
      (outDesc.offset + 16) 0 8)
  have hm0Out : m0.cells outDesc.alloc = some c0 := by
    simpa [m0, c0] using
      (sinkWriteOutcome_cells_alloc (m := m) (outDesc := outDesc)
        (status := sinkStatusOk) (reason := sinkRejectNone) (offset := 0)
        (c := cOut) hcOut)
  have hm0Fields := sinkDirect_result_facts (m := m) (outDesc := outDesc)
    (cOut := cOut) (status := sinkStatusOk) (reason := sinkRejectNone)
    (offset := 0) hwf hcOut (by decide : sinkStatusOk < 2 ^ 64)
    (by decide : sinkRejectNone < 2 ^ 64) (Nat.two_pow_pos 64)
  have hm0Field0 : sinkOutcomeField m0 outDesc 0 = 0 := by
    simpa [m0, sinkStatusOk] using hm0Fields.2.1
  have hm0Field8 : sinkOutcomeField m0 outDesc 8 = 0 := by
    simpa [m0, sinkRejectNone] using hm0Fields.2.2.1
  have hm0Field16 : sinkOutcomeField m0 outDesc 16 = 0 := by
    simpa [m0] using hm0Fields.2.2.2
  have hbound_of : ¬ (n > sinkMaxInput ∨ n > sinkInputBound) →
      n ≤ (2 ^ 30) - 1 := by
    intro hIT
    have hle : n ≤ sinkInputBound := by
      by_cases h : n ≤ sinkInputBound
      · exact h
      · exfalso
        exact hIT (Or.inr (by omega))
    unfold sinkInputBound at hle
    exact hle
  have hdoc0 : ∀ i, i < n → doc.Readable m0 i := by
    intro i hi
    obtain ⟨c, hc, hgen, hbnd, hinit⟩ := hdoc i hi
    refine ⟨c, ?_, hgen, hbnd, hinit⟩
    have hcell := sinkWriteOutcome_cells_other m outDesc sinkStatusOk
      sinkRejectNone 0 doc.prov.id hout.2.1.symm
    simpa [m0] using hcell.trans hc
  unfold SinkMaterializeWithDenotes
  dsimp only
  refine ⟨h.symm, hout.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    have hcell := sinkWriteOutcome_cells_other m outDesc sinkStatusOk
      sinkRejectNone 0 doc.prov.id hout.2.1.symm
    simp only [sinkDocumentBytes]
    rw [hcell]
  · intro hIT
    rw [← h]
    unfold sinkMaterializeWithSource
    simp [hIT]
  · intro h
    rcases h with ⟨hIT, hbom⟩
    rw [← h]
    unfold sinkMaterializeWithSource
    simp [hIT, hbom]
  · intro h
    rcases h with ⟨hIT, hbom⟩
    have hbound := hbound_of hIT
    have hC := sinkMaterializeStaging_contract hA m0 hwf0 doc hdocLive0 n hn
      hbound hdoc0 (sinkStagingStep A m0 doc n) rfl
    simpa only [m0] using hC
  · intro h
    rcases h with ⟨hIT, hbom, hov⟩
    exfalso
    have hbound := hbound_of hIT
    have hle := (sinkMaterializeStaging_layout n hn hbound).2.1
    omega
  · intro h
    rcases h with ⟨hIT, hbom, hnotov, hstep⟩
    rw [← h]
    unfold sinkMaterializeWithSource
    simp [hIT, hbom, hnotov, hstep]
  · intro h
    rcases h with ⟨hIT, hbom, hascii, hutf8, raw, mStaged, hstep⟩
    have hnotov : ¬ sinkStagingBytes n > maxUsize := by
      intro hov
      unfold sinkStagingStep at hstep
      rw [if_pos hov] at hstep
      cases hstep
    rw [← h]
    unfold sinkMaterializeWithSource
    dsimp only
    rw [if_neg hIT, if_neg hbom, if_neg hnotov]
    rw [hstep]
    dsimp only
    rw [if_pos (by
      have hnotascii :
          (!(((sinkBlockLoop ext
              (sinkWindowBody (sinkDocumentBytes doc m) n) n).ascii_or.land 128) == 0)) = true := by
        rw [hascii]
        rfl
      have hutf8bad :
          (decide (ext.utf8
              (sinkWindowBody (sinkDocumentBytes doc m) n) n 0 ≠ 0) ||
            !utf8TailCompleteModel
              (sinkWindowBody (sinkDocumentBytes doc m) n) n) = true := by
        rcases hutf8 with hh | hh
        · have hd : decide (ext.utf8
              (sinkWindowBody (sinkDocumentBytes doc m) n) n 0 ≠ 0) = true :=
            decide_eq_true_eq.mpr hh
          simp [hd]
        · simp [hh]
      rw [hnotascii, hutf8bad]
      rfl)]
    try rfl
  · intro h
    rcases h with ⟨hIT, hbom, hnotov, raw, mStaged, hstep⟩
    have hbound := hbound_of hIT
    have hblk64 : sinkNblk n < 2 ^ 64 :=
      (sinkMaterializeStaging_layout n hn hbound).2.2.2.1
    have hent := hext.entry_auto_effect
      (sinkBlockLoop ext (sinkWindowBody (sinkDocumentBytes doc m) n) n).ent
      0 (sinkNblk n) (fun _ => 0) 0 (by decide) hblk64 (by decide)
      (by intro j; decide)
    dsimp only at hent
    obtain ⟨hk64, hep32, _hord⟩ := hent
    refine ⟨?_, hk64, ?_, ?_⟩
    · simpa [sinkEnsureEntryTableState] using
        (ensureEntryTable_ready_after sinkEntryTableNoopFill
          entryTableInitZeros)
    · intro j _
      exact hep32 j
    · intro _
      refine ⟨fun s hs => ?_⟩
      have hs' : s < sinkFlatSentinels := by
        simpa [sinkFlatSentinels, swFlatSentinels] using hs
      have hcond :
          (ext.entry_auto
              (sinkBlockLoop ext
                (sinkWindowBody (sinkDocumentBytes doc m) n) n).ent
              0 (sinkNblk n) (fun _ => 0) 0).k + s ≥
            (ext.entry_auto
              (sinkBlockLoop ext
                (sinkWindowBody (sinkDocumentBytes doc m) n) n).ent
              0 (sinkNblk n) (fun _ => 0) 0).k ∧
          (ext.entry_auto
              (sinkBlockLoop ext
                (sinkWindowBody (sinkDocumentBytes doc m) n) n).ent
              0 (sinkNblk n) (fun _ => 0) 0).k + s <
            (ext.entry_auto
              (sinkBlockLoop ext
                (sinkWindowBody (sinkDocumentBytes doc m) n) n).ent
              0 (sinkNblk n) (fun _ => 0) 0).k + sinkFlatSentinels := by
        constructor <;> omega
      have hn32 : n < 2 ^ 32 := by omega
      simp [sinkWriteSentinels, sinkIsSentinelSlot, hcond,
        Nat.mod_eq_of_lt hn32]
  · intro root m' status reason offset hrval hmwf
    have hval : sinkMaterializeWithSource S A E hA hL sinkOps ext m doc n outDesc =
        .value root m' status reason offset := h.trans hrval
    unfold sinkMaterializeWithSource at hval
    try dsimp only at hval
    by_cases hIT : n > sinkMaxInput ∨ n > sinkInputBound
    · rw [if_pos hIT] at hval
      injection hval with hroot hm hst hreas hoff
      have hroot' : root = none := hroot.symm
      have hm' : m' = sinkWriteOutcome m outDesc sinkStatusInputTooLong
          sinkRejectNone n := hm.symm
      have hst' : status = sinkStatusInputTooLong := hst.symm
      have hreas' : reason = sinkRejectNone := hreas.symm
      have hoff' : offset = n := hoff.symm
      rw [hroot', hm', hst', hreas', hoff']
      have hdirect := sinkDirect_result_facts (m := m) (outDesc := outDesc)
        (cOut := cOut) (status := sinkStatusInputTooLong)
        (reason := sinkRejectNone) (offset := n) hwf hcOut
        (by decide : sinkStatusInputTooLong < 2 ^ 64)
        (by decide : sinkRejectNone < 2 ^ 64) hn
      refine ⟨hdirect.1, Or.inr (Or.inr (Or.inl rfl)), hdirect.2.1,
        hdirect.2.2.1, hdirect.2.2.2, ?_, ?_⟩
      · intro hbad
        exact absurd hbad (by decide : sinkStatusInputTooLong ≠ sinkStatusOk)
      · intro _; rfl
    · rw [if_neg hIT] at hval
      try dsimp only at hval
      by_cases hbom : n ≥ 3 ∧ sinkDocumentBytes doc m 0 = 0xEF ∧
          sinkDocumentBytes doc m 1 = 0xBB ∧
          sinkDocumentBytes doc m 2 = 0xBF
      · rw [if_pos hbom] at hval
        injection hval with hroot hm hst hreas hoff
        have hroot' : root = none := hroot.symm
        have hm' : m' = sinkWriteOutcome m outDesc sinkStatusInvalid
            sinkRejectByteOrderMark 0 := hm.symm
        have hst' : status = sinkStatusInvalid := hst.symm
        have hreas' : reason = sinkRejectByteOrderMark := hreas.symm
        have hoff' : offset = 0 := hoff.symm
        rw [hroot', hm', hst', hreas', hoff']
        have hdirect := sinkDirect_result_facts (m := m) (outDesc := outDesc)
          (cOut := cOut) (status := sinkStatusInvalid)
          (reason := sinkRejectByteOrderMark) (offset := 0) hwf hcOut
          (by decide : sinkStatusInvalid < 2 ^ 64)
          (by decide : sinkRejectByteOrderMark < 2 ^ 64)
          (Nat.two_pow_pos 64)
        refine ⟨hdirect.1, Or.inr (Or.inl rfl), hdirect.2.1,
          hdirect.2.2.1, hdirect.2.2.2, ?_, ?_⟩
        · intro hbad
          exact absurd hbad (by decide : sinkStatusInvalid ≠ sinkStatusOk)
        · intro _; rfl
      · rw [if_neg hbom] at hval
        try dsimp only at hval
        by_cases hov : sinkStagingBytes n > maxUsize
        · rw [if_pos hov] at hval
          cases hval
        · rw [if_neg hov] at hval
          try dsimp only at hval
          cases hstep : sinkStagingStep A
              (sinkWriteOutcome m outDesc sinkStatusOk sinkRejectNone 0)
              doc n with
          | error e =>
              rw [hstep] at hval
              try dsimp only at hval
              cases hval
          | ok pair =>
              rcases pair with ⟨raw, mStaged⟩
              rw [hstep] at hval
              try dsimp only at hval
              simp only [sinkDeinitFreeValue, sinkDeinitFreeRefuse,
                sinkDeinitFreeFail] at hval
              obtain ⟨hmwfStaged, hroff, hrwid, hrconst, hrbor, hrfresh,
                ⟨cRaw, hcRaw, hcRawGen, hcRawOwn, hcRawExt, hcRawRefs,
                  hcRawBors⟩, hrother⟩ :=
                sinkStagingStep_ok_facts hA hwf0 hstep
              have hneOutRaw : outDesc.alloc ≠ raw.prov.id := by
                intro heq
                have hsome : m0.cells raw.prov.id = some c0 := by
                  rw [← heq]
                  exact hm0Out
                rw [hrfresh] at hsome
                cases hsome
              have hcOutStaged : mStaged.cells outDesc.alloc = some c0 := by
                rw [hrother outDesc.alloc hneOutRaw]
                exact hm0Out
              have hdoc_ne_raw : doc.prov.id ≠ raw.prov.id := by
                intro heq
                obtain ⟨cdoc, hcdoc, _⟩ := hdocLive0
                have hdocNone : m0.cells doc.prov.id = none := by
                  rw [heq]
                  exact hrfresh
                rw [hdocNone] at hcdoc
                cases hcdoc
              generalize hwinB : sinkWindowBody (sinkDocumentBytes doc m) n = winB at hval
              generalize hblocks : sinkBlockLoop ext winB n = blocks at hval
              generalize hauto : ext.entry_auto blocks.ent 0 (sinkNblk n)
                (fun _ => 0) 0 = auto at hval
              generalize hascii :
                (Nat.land blocks.ascii_or 0x80 == 0) = asciiDoc at hval
              generalize hutf8 :
                (decide (ext.utf8 winB n 0 ≠ 0) ||
                  !(utf8TailCompleteModel winB n)) = utf8Bad at hval
              by_cases hbad : ((!asciiDoc) && utf8Bad) = true
              · rw [if_pos hbad] at hval
                injection hval with hroot hm hst hreas hoff
                have hroot' : root = none := hroot.symm
                have hm' : m' = rawFree (sinkWriteOutcome mStaged outDesc
                    sinkStatusInvalid sinkReasonBadUtf8 n) raw := hm.symm
                have hst' : status = sinkStatusInvalid := hst.symm
                have hreas' : reason = sinkReasonBadUtf8 := hreas.symm
                have hoff' : offset = n := hoff.symm
                rw [hroot', hm', hst', hreas', hoff']
                have hrf := sinkRawFreeWrite_result_facts (m := mStaged)
                  (p := raw) (outDesc := outDesc) (cOut := c0)
                  (status := sinkStatusInvalid) (reason := sinkReasonBadUtf8)
                  (offset := n) hmwfStaged hcOutStaged hneOutRaw
                  (by decide : sinkStatusInvalid < 2 ^ 64)
                  (by decide : sinkReasonBadUtf8 < 2 ^ 64) hn
                refine ⟨hrf.1, Or.inr (Or.inl rfl), hrf.2.1, hrf.2.2.1,
                  hrf.2.2.2, ?_, ?_⟩
                · intro hbad2
                  exact absurd hbad2 (by decide : sinkStatusInvalid ≠ sinkStatusOk)
                · intro _; rfl
              · rw [if_neg hbad] at hval
                try dsimp only at hval
                generalize hep : sinkWriteSentinels auto.ep auto.k n = ep at hval
                generalize hanyhi :
                  ((!asciiDoc) &&
                    hasNoncharByteModel (sinkDocumentBytes doc m) n) = anyHi at hval
                generalize hsnk : sinkOps.init mStaged doc n = snkInit at hval
                generalize hdisp : sinkWalkDispatch blocks.nxp anyHi = disp at hval
                generalize hargs :
                    ({ win := winB, n := n, ep := ep, xp := blocks.xp,
                       nxp := blocks.nxp, any_hi := anyHi,
                       max_depth := sinkStagingMaxDepth, sink := snkInit.1,
                       refuse_reason := 0, refuse_offset := 0,
                       sink_error := none } : SinkWalkArgs FusedDomState) =
                      args at hval
                generalize hwr :
                    sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
                      disp.1 disp.2 auto.k args = wr at hval
                have hbound : n ≤ (2 ^ 30) - 1 := hbound_of hIT
                have hblk64 : sinkNblk n < 2 ^ 64 :=
                  (sinkMaterializeStaging_layout n hn hbound).2.2.2.1
                have hent := hext.entry_auto_effect blocks.ent 0 (sinkNblk n)
                  (fun _ => 0) 0 (by decide) hblk64 (by decide)
                  (by intro j; decide)
                dsimp only at hent
                obtain ⟨hk64, hep32, hord⟩ := hent
                have hk64' : auto.k < 2 ^ 64 := by
                  simpa [hauto] using hk64
                have hwSrc := sinkSourceWalkWidth (S := S) (E := E) ext hext
                  winB n hn hbound anyHi (sinkOps.init mStaged doc n).1
                have hwArgs : SinkWalkWidth args auto.k := by
                  simpa [hblocks, hauto, hep, hsnk, hargs] using hwSrc
                have hrefuse : args.refuse_offset < 2 ^ 64 := by
                  rw [← hargs]
                  exact Nat.two_pow_pos 64
                have hep32' : ∀ j, auto.ep j < 2 ^ 32 := by
                  intro j
                  simpa [hauto] using hep32 j
                have hord' : ∀ j, j + 1 < auto.k →
                    auto.ep j < auto.ep (j + 1) := by
                  intro j hj
                  have hj' : j + 1 <
                      (ext.entry_auto blocks.ent 0 (sinkNblk n)
                        (fun _ => 0) 0).k := by
                    simpa [hauto] using hj
                  have hlt := hord j hj'
                  simpa [hauto] using hlt
                have hk32 : auto.k ≤ 2 ^ 32 :=
                  sinkStrictOrdered_le auto.ep auto.k hord' hep32'
                have hL : auto.k + 20 < 2 ^ 64 := by
                  have h1 : auto.k + 20 ≤ 2 ^ 32 + 20 :=
                    Nat.add_le_add_right hk32 20
                  have h2 : (2 : Nat) ^ 32 + 20 < 2 ^ 64 := by decide
                  exact Nat.lt_of_le_of_lt h1 h2
                have hwidth := sinkWalkModel_result_width
                  (ops := sinkOps.ops) (ext := sinkOps.walkExterns)
                  (gap := sinkOps.gap) (empty := disp.1) (policy := disp.2)
                  (L := auto.k) (a := args) hwArgs
                  hsink.walk_externs_outcome_width hsink.gap_outcome_width
                  hrefuse hL
                dsimp only at hwidth
                rw [hwr] at hwidth
                obtain ⟨herrOff, hrefOff, herrRea⟩ := hwidth
                have hrefReasonZero : args.refuse_reason = 0 := by
                  rw [← hargs]
                have hrefReason := sinkWalkModel_refuse_reason_bound
                  (ops := sinkOps.ops) (ext := sinkOps.walkExterns)
                  (gap := sinkOps.gap) (empty := disp.1) (policy := disp.2)
                  (L := auto.k) args hrefReasonZero
                rw [hwr] at hrefReason
                have hinit := hsink.init_contract mStaged doc n hmwfStaged
                dsimp only at hinit
                obtain ⟨hinitMem0, hdomInit, hinitStack, hinitCache,
                  hinitKey, hinitScratch⟩ := hinit
                have hsnkMem : snkInit.2 = mStaged := by
                  rw [← hsnk]
                  exact hinitMem0
                have hwalkState := hsink.walk_state_contract mStaged doc n
                  disp.1 disp.2 auto.k args hmwfStaged (by rw [← hargs, hsnk])
                dsimp only at hwalkState
                rw [hwr] at hwalkState
                obtain ⟨hdomCtx, hctxStack, hctxCache, hctxKey,
                  hctxScratch⟩ := hwalkState
                by_cases hcode : wr.2 = swWalkOk
                · rw [if_pos hcode] at hval
                  try dsimp only at hval
                  generalize hfin : sinkOps.finishValue wr.1.sink snkInit.2 =
                    fin at hval
                  cases hres : fin.2.1 with
                  | error e =>
                      rw [hres] at hval
                      try dsimp only at hval
                      cases hval
                  | ok root0 =>
                      rw [hres] at hval
                      try dsimp only at hval
                      injection hval with hroot hm hst hreas hoff
                      have hroot' : root = root0 := hroot.symm
                      have hm' : m' = rawFree
                          (sinkOps.deinit fin.1 fin.2.2).2 raw := hm.symm
                      have hst' : status = sinkStatusOk := hst.symm
                      have hreas' : reason = sinkRejectNone := hreas.symm
                      have hoff' : offset = 0 := hoff.symm
                      have hdomForFinish : FusedDomInv S snkInit.2 wr.1.sink := by
                        rw [hsnkMem]
                        exact hdomCtx
                      have hfinEq : sinkOps.finishValue wr.1.sink snkInit.2 =
                          (fin.1, fin.2.1, fin.2.2) := by
                        rw [hfin]
                      have hfinContract := hsink.finishValue_contract
                        wr.1.sink snkInit.2 fin.1 fin.2.1 fin.2.2
                        hdomForFinish hfinEq
                      obtain ⟨hfinMem, hstStackEq, hstCacheEq, hstKeyEq,
                        hstScratchEq, hstOnHeapEq, hstStackCapEq, hstInv,
                        hfinRootNe, hfinRootFacts, hfinErrFacts⟩ :=
                          hfinContract
                      have hfinMem' : fin.2.2 = mStaged :=
                        hfinMem.trans hsnkMem
                      have hstStackNone : fin.1.stackPtr = none :=
                        hstStackEq.trans hctxStack
                      have hstCacheNone : fin.1.cachePtr = none :=
                        hstCacheEq.trans hctxCache
                      have hstKeyNone : fin.1.base.keyCache = none :=
                        hstKeyEq.trans hctxKey
                      have hstScratchNone : fin.1.base.scratch.ptr = none := by
                        rw [hstScratchEq]
                        exact hctxScratch
                      have hdeinitEq : sinkOps.deinit fin.1 fin.2.2 =
                          FusedDeinitDenotes fin.2.2 fin.1 :=
                        (hsink.deinit_contract fin.1 fin.2.2 hstInv).1
                      have hdeinitMem :
                          (sinkOps.deinit fin.1 fin.2.2).2 = fin.2.2 := by
                        rw [hdeinitEq]
                        exact sinkDeinit_unchanged_of_no_pointers fin.2.2
                          fin.1 hstStackNone hstCacheNone hstKeyNone
                          hstScratchNone
                      have hmStage : m' = rawFree mStaged raw := by
                        rw [hm', hdeinitMem, hfinMem']
                      rw [hroot', hmStage, hst', hreas', hoff']
                      have hcellEq : mStaged.cells outDesc.alloc =
                          m0.cells outDesc.alloc :=
                        hrother outDesc.alloc hneOutRaw
                      have hfieldStaged0 : sinkOutcomeField mStaged outDesc 0 = 0 :=
                        (sinkOutcomeField_cells (m1 := mStaged) (m2 := m0)
                          (outDesc := outDesc) (fieldOff := 0)
                          hcellEq).trans hm0Field0
                      have hfieldStaged8 : sinkOutcomeField mStaged outDesc 8 = 0 :=
                        (sinkOutcomeField_cells (m1 := mStaged) (m2 := m0)
                          (outDesc := outDesc) (fieldOff := 8)
                          hcellEq).trans hm0Field8
                      have hfieldStaged16 :
                          sinkOutcomeField mStaged outDesc 16 = 0 :=
                        (sinkOutcomeField_cells (m1 := mStaged) (m2 := m0)
                          (outDesc := outDesc) (fieldOff := 16)
                          hcellEq).trans hm0Field16
                      have hfield0 :=
                        (sinkRawFree_outcomeField mStaged raw outDesc 0
                          hneOutRaw).trans hfieldStaged0
                      have hfield8 :=
                        (sinkRawFree_outcomeField mStaged raw outDesc 8
                          hneOutRaw).trans hfieldStaged8
                      have hfield16 :=
                        (sinkRawFree_outcomeField mStaged raw outDesc 16
                          hneOutRaw).trans hfieldStaged16
                      refine ⟨sinkRawFree_wf mStaged raw hmwfStaged, Or.inl rfl, ?_, ?_,
                        ?_, ?_, ?_⟩
                      · simpa [sinkStatusOk] using hfield0
                      · simpa [sinkRejectNone] using hfield8
                      · simpa using hfield16
                      · intro _
                        exact hfinRootNe root0 hres
                      · intro hne
                        exact absurd rfl hne
                · rw [if_neg hcode] at hval
                  try dsimp only at hval
                  by_cases hinv : wr.2 = swWalkInvalid
                  · rw [if_pos hinv] at hval
                    injection hval with hroot hm hst hreas hoff
                    have hroot' : root = none := hroot.symm
                    have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                        (sinkWriteOutcome snkInit.2 outDesc sinkStatusInvalid
                          (rejectOfModel wr.1.err_reason) wr.1.err_offset)).2
                        raw := hm.symm
                    have hst' : status = sinkStatusInvalid := hst.symm
                    have hreas' : reason =
                        rejectOfModel wr.1.err_reason := hreas.symm
                    have hoff' : offset = wr.1.err_offset := hoff.symm
                    rw [hroot', hm', hst', hreas', hoff']
                    have hcommon := sinkRefusalCommon (S := S) (E := E)
                      sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                      (raw := raw) (doc := doc) (outDesc := outDesc)
                      (c0 := c0) (cRaw := cRaw) (status := sinkStatusInvalid)
                      (reason := rejectOfModel wr.1.err_reason)
                      (offset := wr.1.err_offset) hsnkMem hmwfStaged hdomCtx
                      hctxStack hctxCache hctxKey hctxScratch hout.2.1
                      hneOutRaw hdoc_ne_raw hcOutStaged hcRaw hcRawGen
                      hcRawOwn hcRawRefs hcRawBors hroff hrbor
                      (by decide : sinkStatusInvalid < 2 ^ 64)
                      (sinkRejectOfModel_lt wr.1.err_reason) herrOff
                    obtain ⟨hWF, _hraw, _hdoc, _hout, hf0, hf8, hf16⟩ := hcommon
                    refine ⟨hWF, Or.inr (Or.inl rfl), hf0, hf8, hf16, ?_, ?_⟩
                    · intro hbad
                      exact absurd hbad (by decide : sinkStatusInvalid ≠ sinkStatusOk)
                    · intro _; rfl
                  · rw [if_neg hinv] at hval
                    try dsimp only at hval
                    by_cases hlim : wr.2 = swWalkLimit
                    · rw [if_pos hlim] at hval
                      try dsimp only at hval
                      by_cases hdep : wr.1.err_reason = sinkWalkReasonDepthExceeded
                      · rw [if_pos hdep] at hval
                        injection hval with hroot hm hst hreas hoff
                        have hroot' : root = none := hroot.symm
                        have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                            (sinkWriteOutcome snkInit.2 outDesc
                              sinkStatusDepthExceeded sinkRejectNone
                              wr.1.err_offset)).2 raw := hm.symm
                        have hst' : status = sinkStatusDepthExceeded := hst.symm
                        have hreas' : reason = sinkRejectNone := hreas.symm
                        have hoff' : offset = wr.1.err_offset := hoff.symm
                        rw [hroot', hm', hst', hreas', hoff']
                        have hcommon := sinkRefusalCommon (S := S) (E := E)
                          sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                          (raw := raw) (doc := doc) (outDesc := outDesc)
                          (c0 := c0) (cRaw := cRaw)
                          (status := sinkStatusDepthExceeded)
                          (reason := sinkRejectNone) (offset := wr.1.err_offset)
                          hsnkMem hmwfStaged hdomCtx hctxStack hctxCache
                          hctxKey hctxScratch hout.2.1 hneOutRaw hdoc_ne_raw
                          hcOutStaged hcRaw hcRawGen hcRawOwn hcRawRefs
                          hcRawBors hroff hrbor
                          (by decide : sinkStatusDepthExceeded < 2 ^ 64)
                          (by decide : sinkRejectNone < 2 ^ 64) herrOff
                        obtain ⟨hWF, _hraw, _hdoc, _hout, hf0, hf8, hf16⟩ :=
                          hcommon
                        refine ⟨hWF, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                          hf0, hf8, hf16, ?_, ?_⟩
                        · intro hbad
                          exact absurd hbad
                            (by decide : sinkStatusDepthExceeded ≠ sinkStatusOk)
                        · intro _; rfl
                      · rw [if_neg hdep] at hval
                        injection hval with hroot hm hst hreas hoff
                        have hroot' : root = none := hroot.symm
                        have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                            (sinkWriteOutcome snkInit.2 outDesc
                              sinkStatusOutOfCapacity sinkRejectNone
                              wr.1.err_offset)).2 raw := hm.symm
                        have hst' : status = sinkStatusOutOfCapacity := hst.symm
                        have hreas' : reason = sinkRejectNone := hreas.symm
                        have hoff' : offset = wr.1.err_offset := hoff.symm
                        rw [hroot', hm', hst', hreas', hoff']
                        have hcommon := sinkRefusalCommon (S := S) (E := E)
                          sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                          (raw := raw) (doc := doc) (outDesc := outDesc)
                          (c0 := c0) (cRaw := cRaw)
                          (status := sinkStatusOutOfCapacity)
                          (reason := sinkRejectNone) (offset := wr.1.err_offset)
                          hsnkMem hmwfStaged hdomCtx hctxStack hctxCache
                          hctxKey hctxScratch hout.2.1 hneOutRaw hdoc_ne_raw
                          hcOutStaged hcRaw hcRawGen hcRawOwn hcRawRefs
                          hcRawBors hroff hrbor
                          (by decide : sinkStatusOutOfCapacity < 2 ^ 64)
                          (by decide : sinkRejectNone < 2 ^ 64) herrOff
                        obtain ⟨hWF, _hraw, _hdoc, _hout, hf0, hf8, hf16⟩ :=
                          hcommon
                        refine ⟨hWF, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
                          hf0, hf8, hf16, ?_, ?_⟩
                        · intro hbad
                          exact absurd hbad
                            (by decide : sinkStatusOutOfCapacity ≠ sinkStatusOk)
                        · intro _; rfl
                    · rw [if_neg hlim] at hval
                      try dsimp only at hval
                      by_cases habort : wr.2 = swWalkAborted
                      · rw [if_pos habort] at hval
                        try dsimp only at hval
                        by_cases hrefuseNz : wr.1.refuse_reason ≠ 0
                        · rw [if_pos hrefuseNz] at hval
                          injection hval with hroot hm hst hreas hoff
                          have hroot' : root = none := hroot.symm
                          have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                              (sinkWriteOutcome snkInit.2 outDesc
                                sinkStatusInvalid wr.1.refuse_reason
                                wr.1.refuse_offset)).2 raw := hm.symm
                          have hst' : status = sinkStatusInvalid := hst.symm
                          have hreas' : reason = wr.1.refuse_reason := hreas.symm
                          have hoff' : offset = wr.1.refuse_offset := hoff.symm
                          rw [hroot', hm', hst', hreas', hoff']
                          have hcommon := sinkRefusalCommon (S := S) (E := E)
                            sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                            (raw := raw) (doc := doc) (outDesc := outDesc)
                            (c0 := c0) (cRaw := cRaw)
                            (status := sinkStatusInvalid)
                            (reason := wr.1.refuse_reason)
                            (offset := wr.1.refuse_offset) hsnkMem
                            hmwfStaged hdomCtx hctxStack hctxCache hctxKey
                            hctxScratch hout.2.1 hneOutRaw hdoc_ne_raw
                            hcOutStaged hcRaw hcRawGen hcRawOwn hcRawRefs
                            hcRawBors hroff hrbor
                            (by decide : sinkStatusInvalid < 2 ^ 64)
                            hrefReason hrefOff
                          obtain ⟨hWF, _hraw, _hdoc, _hout, hf0, hf8, hf16⟩ :=
                            hcommon
                          refine ⟨hWF, Or.inr (Or.inl rfl), hf0, hf8, hf16,
                            ?_, ?_⟩
                          · intro hbad
                            exact absurd hbad
                              (by decide : sinkStatusInvalid ≠ sinkStatusOk)
                          · intro _; rfl
                        · rw [if_neg hrefuseNz] at hval
                          injection hval with hroot hm hst hreas hoff
                          have hroot' : root = none := hroot.symm
                          have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                              (sinkWriteOutcome snkInit.2 outDesc
                                sinkStatusOutOfCapacity sinkRejectNone
                                wr.1.err_offset)).2 raw := hm.symm
                          have hst' : status = sinkStatusOutOfCapacity := hst.symm
                          have hreas' : reason = sinkRejectNone := hreas.symm
                          have hoff' : offset = wr.1.err_offset := hoff.symm
                          rw [hroot', hm', hst', hreas', hoff']
                          have hcommon := sinkRefusalCommon (S := S) (E := E)
                            sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                            (raw := raw) (doc := doc) (outDesc := outDesc)
                            (c0 := c0) (cRaw := cRaw)
                            (status := sinkStatusOutOfCapacity)
                            (reason := sinkRejectNone)
                            (offset := wr.1.err_offset) hsnkMem hmwfStaged
                            hdomCtx hctxStack hctxCache hctxKey hctxScratch
                            hout.2.1 hneOutRaw hdoc_ne_raw hcOutStaged hcRaw
                            hcRawGen hcRawOwn hcRawRefs hcRawBors hroff hrbor
                            (by decide : sinkStatusOutOfCapacity < 2 ^ 64)
                            (by decide : sinkRejectNone < 2 ^ 64) herrOff
                          obtain ⟨hWF, _hraw, _hdoc, _hout, hf0, hf8, hf16⟩ :=
                            hcommon
                          refine ⟨hWF, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
                            hf0, hf8, hf16, ?_, ?_⟩
                          · intro hbad
                            exact absurd hbad
                              (by decide : sinkStatusOutOfCapacity ≠ sinkStatusOk)
                          · intro _; rfl
                      · rw [if_neg habort] at hval
                        try dsimp only at hval
                        by_cases hfail : wr.2 = swWalkFailed
                        · rw [if_pos hfail] at hval
                          try dsimp only at hval
                          cases hsinkErr : wr.1.sink_error with
                          | some e =>
                              rw [hsinkErr] at hval
                              try dsimp only at hval
                              cases hval
                          | none =>
                              rw [hsinkErr] at hval
                              try dsimp only at hval
                              cases hval
                        · rw [if_neg hfail] at hval
                          try dsimp only at hval
                          cases hval
  · intro raw mStaged root m' status reason offset hnot hstep hrval
    rcases hnot with ⟨hnotIT, hnotBom⟩
    have hval : sinkMaterializeWithSource S A E hA hL sinkOps ext m doc n outDesc =
        .value root m' status reason offset := h.trans hrval
    unfold sinkMaterializeWithSource at hval
    try dsimp only at hval
    rw [if_neg hnotIT] at hval
    try dsimp only at hval
    rw [if_neg hnotBom] at hval
    try dsimp only at hval
    have hnotov : ¬ sinkStagingBytes n > maxUsize := by
      intro hov
      unfold sinkStagingStep at hstep
      rw [if_pos hov] at hstep
      cases hstep
    rw [if_neg hnotov] at hval
    rw [hstep] at hval
    try dsimp only at hval
    simp only [sinkDeinitFreeValue, sinkDeinitFreeRefuse,
      sinkDeinitFreeFail] at hval
    obtain ⟨hmwfStaged, hroff, hrwid, hrconst, hrbor, hrfresh,
      ⟨cRaw, hcRaw, hcRawGen, hcRawOwn, hcRawExt, hcRawRefs,
        hcRawBors⟩, hrother⟩ := sinkStagingStep_ok_facts hA hwf0 hstep
    have hneOutRaw : outDesc.alloc ≠ raw.prov.id := by
      intro heq
      have hsome : m0.cells raw.prov.id = some c0 := by
        rw [← heq]
        exact hm0Out
      rw [hrfresh] at hsome
      cases hsome
    have hcOutStaged : mStaged.cells outDesc.alloc = some c0 := by
      rw [hrother outDesc.alloc hneOutRaw]
      exact hm0Out
    have hdoc_ne_raw : doc.prov.id ≠ raw.prov.id := by
      intro heq
      obtain ⟨cdoc, hcdoc, _⟩ := hdocLive0
      have hdocNone : m0.cells doc.prov.id = none := by
        rw [heq]
        exact hrfresh
      rw [hdocNone] at hcdoc
      cases hcdoc
    generalize hwinB : sinkWindowBody (sinkDocumentBytes doc m) n = winB at hval
    generalize hblocks : sinkBlockLoop ext winB n = blocks at hval
    generalize hauto : ext.entry_auto blocks.ent 0 (sinkNblk n)
      (fun _ => 0) 0 = auto at hval
    generalize hascii :
      (Nat.land blocks.ascii_or 0x80 == 0) = asciiDoc at hval
    generalize hutf8 :
      (decide (ext.utf8 winB n 0 ≠ 0) ||
        !(utf8TailCompleteModel winB n)) = utf8Bad at hval
    try dsimp only
    try simp only [hwinB, hblocks, hauto, hascii]
    by_cases hbad : ((!asciiDoc) && utf8Bad) = true
    · rw [if_pos hbad] at hval
      have hasciiFalse : asciiDoc = false := by
        have hnotA : (!asciiDoc) = true := by
          have hh := hbad
          simp only [Bool.and_eq_true] at hh
          exact hh.1
        cases asciiDoc <;> simp_all
      have hutf8Prop : ext.utf8 winB n 0 ≠ 0 ∨
          utf8TailCompleteModel winB n = false := by
        have hutfT : utf8Bad = true := by
          have hh := hbad
          simp only [Bool.and_eq_true] at hh
          exact hh.2
        have hutf' : (decide (ext.utf8 winB n 0 ≠ 0) ||
            !(utf8TailCompleteModel winB n)) = true := by
          rw [hutf8]
          exact hutfT
        have hd : decide (ext.utf8 winB n 0 ≠ 0) = true ∨
            !(utf8TailCompleteModel winB n) = true := by
          by_cases h1 : decide (ext.utf8 winB n 0 ≠ 0) = true
          · exact Or.inl h1
          · right
            have h1f : decide (ext.utf8 winB n 0 ≠ 0) = false := by
              cases hv : decide (ext.utf8 winB n 0 ≠ 0) with
              | false => rfl
              | true => exact absurd hv h1
            have hh := hutf'
            simp [h1f] at hh
            simpa using hh
        rcases hd with hd | ht
        · left
          exact of_decide_eq_true hd
        · right
          cases htail : utf8TailCompleteModel winB n <;> simp_all
      injection hval with hroot hm hst hreas hoff
      have hroot' : root = none := hroot.symm
      have hm' : m' = rawFree (sinkWriteOutcome mStaged outDesc
          sinkStatusInvalid sinkReasonBadUtf8 n) raw := hm.symm
      have hst' : status = sinkStatusInvalid := hst.symm
      have hreas' : reason = sinkReasonBadUtf8 := hreas.symm
      have hoff' : offset = n := hoff.symm
      rw [hroot', hm', hst', hreas', hoff']
      have hmOutRaw : (sinkWriteOutcome mStaged outDesc sinkStatusInvalid
          sinkReasonBadUtf8 n).cells raw.prov.id = some cRaw := by
        rw [sinkWriteOutcome_cells_other mStaged outDesc sinkStatusInvalid
          sinkReasonBadUtf8 n raw.prov.id hneOutRaw.symm]
        exact hcRaw
      have hrawKill := sinkRawFree_kills_of_cell hmOutRaw hcRawGen
        hcRawOwn hcRawRefs hcRawBors hroff hrbor
      have hdocPres : (rawFree (sinkWriteOutcome mStaged outDesc
          sinkStatusInvalid sinkReasonBadUtf8 n) raw).cells doc.prov.id =
          mStaged.cells doc.prov.id := by
        rw [sinkRawFree_cells_other
          (m := sinkWriteOutcome mStaged outDesc sinkStatusInvalid
            sinkReasonBadUtf8 n) (p := raw) (id := doc.prov.id)
          hdoc_ne_raw]
        rw [sinkWriteOutcome_cells_other mStaged outDesc sinkStatusInvalid
          sinkReasonBadUtf8 n doc.prov.id hout.2.1.symm]
      have houtPres : (rawFree (sinkWriteOutcome mStaged outDesc
          sinkStatusInvalid sinkReasonBadUtf8 n) raw).cells outDesc.alloc =
          (sinkWriteOutcome mStaged outDesc sinkStatusInvalid
            sinkReasonBadUtf8 n).cells outDesc.alloc :=
        sinkRawFree_cells_other
          (m := sinkWriteOutcome mStaged outDesc sinkStatusInvalid
            sinkReasonBadUtf8 n) (p := raw) (id := outDesc.alloc)
          hneOutRaw
      refine ⟨hrawKill, hdocPres, houtPres, ?_, ?_⟩
      · intro hbad2
        exact absurd hbad2 (by decide : sinkStatusInvalid ≠ sinkStatusOk)
      · intro _
        exact Or.inl ⟨hasciiFalse, hutf8Prop, rfl⟩
    · rw [if_neg hbad] at hval
      try dsimp only at hval
      generalize hep : sinkWriteSentinels auto.ep auto.k n = ep at hval
      generalize hanyhi :
        ((!asciiDoc) &&
          hasNoncharByteModel (sinkDocumentBytes doc m) n) = anyHi at hval
      generalize hsnk : sinkOps.init mStaged doc n = snkInit at hval
      generalize hdisp : sinkWalkDispatch blocks.nxp anyHi = disp at hval
      generalize hargs :
          ({ win := winB, n := n, ep := ep, xp := blocks.xp,
             nxp := blocks.nxp, any_hi := anyHi,
             max_depth := sinkStagingMaxDepth, sink := snkInit.1,
             refuse_reason := 0, refuse_offset := 0,
             sink_error := none } : SinkWalkArgs FusedDomState) =
            args at hval
      generalize hwr :
          sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
            disp.1 disp.2 auto.k args = wr at hval
      try dsimp only
      try simp only [hep, hanyhi, hsnk, hdisp, hargs, hwr]
      have hbound : n ≤ (2 ^ 30) - 1 := hbound_of hnotIT
      have hblk64 : sinkNblk n < 2 ^ 64 :=
        (sinkMaterializeStaging_layout n hn hbound).2.2.2.1
      have hent := hext.entry_auto_effect blocks.ent 0 (sinkNblk n)
        (fun _ => 0) 0 (by decide) hblk64 (by decide)
        (by intro j; decide)
      dsimp only at hent
      obtain ⟨hk64, hep32, hord⟩ := hent
      have hk64' : auto.k < 2 ^ 64 := by
        simpa [hauto] using hk64
      have hwSrc := sinkSourceWalkWidth (S := S) (E := E) ext hext
        winB n hn hbound anyHi (sinkOps.init mStaged doc n).1
      have hwArgs : SinkWalkWidth args auto.k := by
        simpa [hblocks, hauto, hep, hsnk, hargs] using hwSrc
      have hrefuse : args.refuse_offset < 2 ^ 64 := by
        rw [← hargs]
        exact Nat.two_pow_pos 64
      have hep32' : ∀ j, auto.ep j < 2 ^ 32 := by
        intro j
        simpa [hauto] using hep32 j
      have hord' : ∀ j, j + 1 < auto.k →
          auto.ep j < auto.ep (j + 1) := by
        intro j hj
        have hj' : j + 1 <
            (ext.entry_auto blocks.ent 0 (sinkNblk n)
              (fun _ => 0) 0).k := by
          simpa [hauto] using hj
        have hlt := hord j hj'
        simpa [hauto] using hlt
      have hk32 : auto.k ≤ 2 ^ 32 :=
        sinkStrictOrdered_le auto.ep auto.k hord' hep32'
      have hL : auto.k + 20 < 2 ^ 64 := by
        have h1 : auto.k + 20 ≤ 2 ^ 32 + 20 :=
          Nat.add_le_add_right hk32 20
        have h2 : (2 : Nat) ^ 32 + 20 < 2 ^ 64 := by decide
        exact Nat.lt_of_le_of_lt h1 h2
      have hwidth := sinkWalkModel_result_width
        (ops := sinkOps.ops) (ext := sinkOps.walkExterns)
        (gap := sinkOps.gap) (empty := disp.1) (policy := disp.2)
        (L := auto.k) (a := args) hwArgs
        hsink.walk_externs_outcome_width hsink.gap_outcome_width
        hrefuse hL
      dsimp only at hwidth
      rw [hwr] at hwidth
      obtain ⟨herrOff, hrefOff, herrRea⟩ := hwidth
      have hrefReasonZero : args.refuse_reason = 0 := by
        rw [← hargs]
      have hrefReason := sinkWalkModel_refuse_reason_bound
        (ops := sinkOps.ops) (ext := sinkOps.walkExterns)
        (gap := sinkOps.gap) (empty := disp.1) (policy := disp.2)
        (L := auto.k) args hrefReasonZero
      rw [hwr] at hrefReason
      have hinit := hsink.init_contract mStaged doc n hmwfStaged
      dsimp only at hinit
      obtain ⟨hinitMem0, hdomInit, hinitStack, hinitCache,
        hinitKey, hinitScratch⟩ := hinit
      have hsnkMem : snkInit.2 = mStaged := by
        rw [← hsnk]
        exact hinitMem0
      have hwalkState := hsink.walk_state_contract mStaged doc n
        disp.1 disp.2 auto.k args hmwfStaged (by rw [← hargs, hsnk])
      dsimp only at hwalkState
      rw [hwr] at hwalkState
      obtain ⟨hdomCtx, hctxStack, hctxCache, hctxKey,
        hctxScratch⟩ := hwalkState
      by_cases hcode : wr.2 = swWalkOk
      · rw [if_pos hcode] at hval
        try dsimp only at hval
        generalize hfin : sinkOps.finishValue wr.1.sink snkInit.2 = fin at hval
        try simp only [hfin]
        cases hres : fin.2.1 with
        | error e =>
            rw [hres] at hval
            try dsimp only at hval
            cases hval
        | ok root0 =>
            rw [hres] at hval
            try dsimp only at hval
            injection hval with hroot hm hst hreas hoff
            have hroot' : root = root0 := hroot.symm
            have hm' : m' = rawFree (sinkOps.deinit fin.1 fin.2.2).2 raw :=
              hm.symm
            have hst' : status = sinkStatusOk := hst.symm
            have hreas' : reason = sinkRejectNone := hreas.symm
            have hoff' : offset = 0 := hoff.symm
            have hdomForFinish : FusedDomInv S snkInit.2 wr.1.sink := by
              rw [hsnkMem]
              exact hdomCtx
            have hfinEq : sinkOps.finishValue wr.1.sink snkInit.2 =
                (fin.1, fin.2.1, fin.2.2) := by
              rw [hfin]
            have hfinContract := hsink.finishValue_contract
              wr.1.sink snkInit.2 fin.1 fin.2.1 fin.2.2
              hdomForFinish hfinEq
            obtain ⟨hfinMem, hstStackEq, hstCacheEq, hstKeyEq,
              hstScratchEq, hstOnHeapEq, hstStackCapEq, hstInv,
              hfinRootNe, hfinRootFacts, hfinErrFacts⟩ :=
                hfinContract
            have hfinMem' : fin.2.2 = mStaged :=
              hfinMem.trans hsnkMem
            have hstStackNone : fin.1.stackPtr = none :=
              hstStackEq.trans hctxStack
            have hstCacheNone : fin.1.cachePtr = none :=
              hstCacheEq.trans hctxCache
            have hstKeyNone : fin.1.base.keyCache = none :=
              hstKeyEq.trans hctxKey
            have hstScratchNone : fin.1.base.scratch.ptr = none := by
              rw [hstScratchEq]
              exact hctxScratch
            have hdeinitEq : sinkOps.deinit fin.1 fin.2.2 =
                FusedDeinitDenotes fin.2.2 fin.1 :=
              (hsink.deinit_contract fin.1 fin.2.2 hstInv).1
            have hdeinitMem :
                (sinkOps.deinit fin.1 fin.2.2).2 = fin.2.2 := by
              rw [hdeinitEq]
              exact sinkDeinit_unchanged_of_no_pointers fin.2.2 fin.1
                hstStackNone hstCacheNone hstKeyNone hstScratchNone
            have hmStage : m' = rawFree mStaged raw := by
              rw [hm', hdeinitMem, hfinMem']
            have hrawKillStaged : (rawFree mStaged raw).cells raw.prov.id = none :=
              sinkRawFree_kills_of_cell hcRaw hcRawGen hcRawOwn hcRawRefs
                hcRawBors hroff hrbor
            have hdocPresStaged : (rawFree mStaged raw).cells doc.prov.id =
                mStaged.cells doc.prov.id :=
              sinkRawFree_cells_other (m := mStaged) (p := raw)
                (id := doc.prov.id) hdoc_ne_raw
            have hcellEq : mStaged.cells outDesc.alloc =
                m0.cells outDesc.alloc :=
              hrother outDesc.alloc hneOutRaw
            have houtWriteEq : (sinkWriteOutcome mStaged outDesc sinkStatusOk
                  sinkRejectNone 0).cells outDesc.alloc =
                mStaged.cells outDesc.alloc := by
              have h1 := sinkWriteOutcome_cells_eq_of_cells_eq
                (m1 := mStaged) (m2 := m0) (outDesc := outDesc)
                (status := sinkStatusOk) (reason := sinkRejectNone)
                (offset := 0) hcellEq
              have h2 := sinkWriteOutcome_idem_cells (m := m)
                (outDesc := outDesc) (status := sinkStatusOk)
                (reason := sinkRejectNone) (offset := 0) (c := cOut) hcOut
              have h3 : (sinkWriteOutcome mStaged outDesc sinkStatusOk
                    sinkRejectNone 0).cells outDesc.alloc =
                  m0.cells outDesc.alloc := h1.trans h2
              exact h3.trans hcellEq.symm
            have houtPres : (rawFree mStaged raw).cells outDesc.alloc =
                (sinkWriteOutcome mStaged outDesc sinkStatusOk
                  sinkRejectNone 0).cells outDesc.alloc := by
              rw [sinkRawFree_cells_other (m := mStaged) (p := raw)
                (id := outDesc.alloc) hneOutRaw]
              exact houtWriteEq.symm
            rw [hroot', hmStage, hst', hreas', hoff']
            refine ⟨hrawKillStaged, hdocPresStaged, houtPres, ?_, ?_⟩
            · intro _
              refine ⟨hcode, rfl, ?_, ?_⟩
              · intro rObj hrObj
                have hresSome : fin.2.1 = .ok (some rObj) := by
                  rw [hres, hrObj]
                obtain ⟨_, hOwn, hLive⟩ := hfinRootFacts rObj hresSome
                exact ⟨hOwn, hLive⟩
              · rw [hdeinitMem, hfinMem']
            · intro hne
              exact absurd rfl hne
      · rw [if_neg hcode] at hval
        try dsimp only at hval
        by_cases hinv : wr.2 = swWalkInvalid
        · rw [if_pos hinv] at hval
          injection hval with hroot hm hst hreas hoff
          have hroot' : root = none := hroot.symm
          have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
              (sinkWriteOutcome snkInit.2 outDesc sinkStatusInvalid
                (rejectOfModel wr.1.err_reason) wr.1.err_offset)).2
              raw := hm.symm
          have hst' : status = sinkStatusInvalid := hst.symm
          have hreas' : reason = rejectOfModel wr.1.err_reason := hreas.symm
          have hoff' : offset = wr.1.err_offset := hoff.symm
          rw [hroot', hm', hst', hreas', hoff']
          have hcommon := sinkRefusalCommon (S := S) (E := E)
            sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
            (raw := raw) (doc := doc) (outDesc := outDesc)
            (c0 := c0) (cRaw := cRaw) (status := sinkStatusInvalid)
            (reason := rejectOfModel wr.1.err_reason)
            (offset := wr.1.err_offset) hsnkMem hmwfStaged hdomCtx
            hctxStack hctxCache hctxKey hctxScratch hout.2.1 hneOutRaw
            hdoc_ne_raw hcOutStaged hcRaw hcRawGen hcRawOwn hcRawRefs
            hcRawBors hroff hrbor
            (by decide : sinkStatusInvalid < 2 ^ 64)
            (sinkRejectOfModel_lt wr.1.err_reason) herrOff
          obtain ⟨_hWF, hraw, hdoc, hout, _hf0, _hf8, _hf16⟩ := hcommon
          refine ⟨hraw, hdoc, hout, ?_, ?_⟩
          · intro hbad
            exact absurd hbad (by decide : sinkStatusInvalid ≠ sinkStatusOk)
          · intro _
            exact Or.inr rfl
        · rw [if_neg hinv] at hval
          try dsimp only at hval
          by_cases hlim : wr.2 = swWalkLimit
          · rw [if_pos hlim] at hval
            try dsimp only at hval
            by_cases hdep : wr.1.err_reason = sinkWalkReasonDepthExceeded
            · rw [if_pos hdep] at hval
              injection hval with hroot hm hst hreas hoff
              have hroot' : root = none := hroot.symm
              have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                  (sinkWriteOutcome snkInit.2 outDesc
                    sinkStatusDepthExceeded sinkRejectNone
                    wr.1.err_offset)).2 raw := hm.symm
              have hst' : status = sinkStatusDepthExceeded := hst.symm
              have hreas' : reason = sinkRejectNone := hreas.symm
              have hoff' : offset = wr.1.err_offset := hoff.symm
              rw [hroot', hm', hst', hreas', hoff']
              have hcommon := sinkRefusalCommon (S := S) (E := E)
                sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                (raw := raw) (doc := doc) (outDesc := outDesc)
                (c0 := c0) (cRaw := cRaw)
                (status := sinkStatusDepthExceeded)
                (reason := sinkRejectNone) (offset := wr.1.err_offset)
                hsnkMem hmwfStaged hdomCtx hctxStack hctxCache hctxKey
                hctxScratch hout.2.1 hneOutRaw hdoc_ne_raw hcOutStaged
                hcRaw hcRawGen hcRawOwn hcRawRefs hcRawBors hroff hrbor
                (by decide : sinkStatusDepthExceeded < 2 ^ 64)
                (by decide : sinkRejectNone < 2 ^ 64) herrOff
              obtain ⟨_hWF, hraw, hdoc, hout, _hf0, _hf8, _hf16⟩ :=
                hcommon
              refine ⟨hraw, hdoc, hout, ?_, ?_⟩
              · intro hbad
                exact absurd hbad
                  (by decide : sinkStatusDepthExceeded ≠ sinkStatusOk)
              · intro _
                exact Or.inr rfl
            · rw [if_neg hdep] at hval
              injection hval with hroot hm hst hreas hoff
              have hroot' : root = none := hroot.symm
              have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                  (sinkWriteOutcome snkInit.2 outDesc
                    sinkStatusOutOfCapacity sinkRejectNone
                    wr.1.err_offset)).2 raw := hm.symm
              have hst' : status = sinkStatusOutOfCapacity := hst.symm
              have hreas' : reason = sinkRejectNone := hreas.symm
              have hoff' : offset = wr.1.err_offset := hoff.symm
              rw [hroot', hm', hst', hreas', hoff']
              have hcommon := sinkRefusalCommon (S := S) (E := E)
                sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                (raw := raw) (doc := doc) (outDesc := outDesc)
                (c0 := c0) (cRaw := cRaw)
                (status := sinkStatusOutOfCapacity)
                (reason := sinkRejectNone) (offset := wr.1.err_offset)
                hsnkMem hmwfStaged hdomCtx hctxStack hctxCache hctxKey
                hctxScratch hout.2.1 hneOutRaw hdoc_ne_raw hcOutStaged
                hcRaw hcRawGen hcRawOwn hcRawRefs hcRawBors hroff hrbor
                (by decide : sinkStatusOutOfCapacity < 2 ^ 64)
                (by decide : sinkRejectNone < 2 ^ 64) herrOff
              obtain ⟨_hWF, hraw, hdoc, hout, _hf0, _hf8, _hf16⟩ :=
                hcommon
              refine ⟨hraw, hdoc, hout, ?_, ?_⟩
              · intro hbad
                exact absurd hbad
                  (by decide : sinkStatusOutOfCapacity ≠ sinkStatusOk)
              · intro _
                exact Or.inr rfl
          · rw [if_neg hlim] at hval
            try dsimp only at hval
            by_cases habort : wr.2 = swWalkAborted
            · rw [if_pos habort] at hval
              try dsimp only at hval
              by_cases hrefuseNz : wr.1.refuse_reason ≠ 0
              · rw [if_pos hrefuseNz] at hval
                injection hval with hroot hm hst hreas hoff
                have hroot' : root = none := hroot.symm
                have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                    (sinkWriteOutcome snkInit.2 outDesc sinkStatusInvalid
                      wr.1.refuse_reason wr.1.refuse_offset)).2 raw :=
                  hm.symm
                have hst' : status = sinkStatusInvalid := hst.symm
                have hreas' : reason = wr.1.refuse_reason := hreas.symm
                have hoff' : offset = wr.1.refuse_offset := hoff.symm
                rw [hroot', hm', hst', hreas', hoff']
                have hcommon := sinkRefusalCommon (S := S) (E := E)
                  sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                  (raw := raw) (doc := doc) (outDesc := outDesc)
                  (c0 := c0) (cRaw := cRaw) (status := sinkStatusInvalid)
                  (reason := wr.1.refuse_reason)
                  (offset := wr.1.refuse_offset) hsnkMem hmwfStaged
                  hdomCtx hctxStack hctxCache hctxKey hctxScratch
                  hout.2.1 hneOutRaw hdoc_ne_raw hcOutStaged hcRaw
                  hcRawGen hcRawOwn hcRawRefs hcRawBors hroff hrbor
                  (by decide : sinkStatusInvalid < 2 ^ 64) hrefReason
                  hrefOff
                obtain ⟨_hWF, hraw, hdoc, hout, _hf0, _hf8, _hf16⟩ :=
                  hcommon
                refine ⟨hraw, hdoc, hout, ?_, ?_⟩
                · intro hbad
                  exact absurd hbad
                    (by decide : sinkStatusInvalid ≠ sinkStatusOk)
                · intro _
                  exact Or.inr rfl
              · rw [if_neg hrefuseNz] at hval
                injection hval with hroot hm hst hreas hoff
                have hroot' : root = none := hroot.symm
                have hm' : m' = rawFree (sinkOps.deinit wr.1.sink
                    (sinkWriteOutcome snkInit.2 outDesc
                      sinkStatusOutOfCapacity sinkRejectNone
                      wr.1.err_offset)).2 raw := hm.symm
                have hst' : status = sinkStatusOutOfCapacity := hst.symm
                have hreas' : reason = sinkRejectNone := hreas.symm
                have hoff' : offset = wr.1.err_offset := hoff.symm
                rw [hroot', hm', hst', hreas', hoff']
                have hcommon := sinkRefusalCommon (S := S) (E := E)
                  sinkOps hsink (snkInit := snkInit) (st := wr.1.sink)
                  (raw := raw) (doc := doc) (outDesc := outDesc)
                  (c0 := c0) (cRaw := cRaw)
                  (status := sinkStatusOutOfCapacity)
                  (reason := sinkRejectNone) (offset := wr.1.err_offset)
                  hsnkMem hmwfStaged hdomCtx hctxStack hctxCache hctxKey
                  hctxScratch hout.2.1 hneOutRaw hdoc_ne_raw hcOutStaged
                  hcRaw hcRawGen hcRawOwn hcRawRefs hcRawBors hroff
                  hrbor (by decide : sinkStatusOutOfCapacity < 2 ^ 64)
                  (by decide : sinkRejectNone < 2 ^ 64) herrOff
                obtain ⟨_hWF, hraw, hdoc, hout, _hf0, _hf8, _hf16⟩ :=
                  hcommon
                refine ⟨hraw, hdoc, hout, ?_, ?_⟩
                · intro hbad
                  exact absurd hbad
                    (by decide : sinkStatusOutOfCapacity ≠ sinkStatusOk)
                · intro _
                  exact Or.inr rfl
            · rw [if_neg habort] at hval
              try dsimp only at hval
              by_cases hfail : wr.2 = swWalkFailed
              · rw [if_pos hfail] at hval
                try dsimp only at hval
                cases hsinkErr : wr.1.sink_error with
                | some e =>
                    rw [hsinkErr] at hval
                    try dsimp only at hval
                    cases hval
                | none =>
                    rw [hsinkErr] at hval
                    try dsimp only at hval
                    cases hval
              · rw [if_neg hfail] at hval
                try dsimp only at hval
                cases hval
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem sinkMaterializeWith_source_denotation
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (sinkOps : SinkWalkOps S E) (hsink : SinkWalkOps.Spec S E sinkOps)
    (ext : SinkMaterializeExternOps S E)
    (hext : SinkMaterializeExternOps.Spec S E ext)
    (hwalkExtWidth : SinkWalkExternsWidth sinkOps.walkExterns)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (hwf : m.WF) (hdocLive : doc.Live m)
    (hdoc : ∀ i, i < n → doc.Readable m i)
    (hout : outDesc.isConst = false ∧ outDesc.alloc ≠ doc.prov.id ∧
      ∃ c : Cell, m.cells outDesc.alloc = some c ∧
        outDesc.offset + 24 ≤ c.extent)
    (hn : n < 2 ^ 64)
    (r : SinkMaterializeWithResult)
    (h : sinkMaterializeWithSource S A E hA hL sinkOps ext m doc n outDesc = r) :
    SinkMaterializeWithDenotes S A E hA hL sinkOps ext m doc n outDesc r :=
  sinkMaterializeWith_source_denotation_core hA hL sinkOps hsink ext hext
    m doc n outDesc hwf hdocLive hdoc hout hn r h


end Zjson.ParserProof.FusedRefinement
