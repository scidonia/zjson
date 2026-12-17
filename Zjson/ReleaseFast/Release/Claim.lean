/-
# The ReleaseFast release claim

The closing record: a disposition for every pinned branch, the per-status
counts, R7's measured build identity as recorded observations, the pinned build
inputs, and the register the release rests on, bundled into one kernel-checked
claim.  It cites landed theorems; it re-proves none of them, and it makes no
compiled-object, Zig-lowering, adapter-memory or benchmark-entry assertion.
-/
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ReleaseFast.Boundary.Register

set_option autoImplicit false

namespace Zjson.ReleaseFast.Release

open Zjson.Externs
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary

/-- The audited status of one pinned branch row. -/
inductive Disposition where
  | discharged (anchor : String)
  | dischargedConditional (premise anchor : String)
  | reduced (anchor : String)
  | excluded (reason anchor : String)
  | assumed (reason source : String)
deriving Repr, DecidableEq

/-- Every field the disposition names is nonempty. -/
def Disposition.named : Disposition → Bool
  | .discharged a => decide (a ≠ "")
  | .dischargedConditional p a => decide (p ≠ "") && decide (a ≠ "")
  | .reduced a => decide (a ≠ "")
  | .excluded r a => decide (r ≠ "") && decide (a ≠ "")
  | .assumed r s => decide (r ≠ "") && decide (s ≠ "")

/-- The predicate is not constant: a blank anchor is rejected. -/
theorem named_rejects_empty : Disposition.named (.discharged "") = false := by
  decide

/-- The predicate accepts a nonempty anchor. -/
theorem named_accepts_anchor : Disposition.named (.discharged "a") = true := by
  decide

/-- Per-disposition counts of the audited table. -/
structure Tally where
  discharged : Nat
  dischargedConditional : Nat
  reduced : Nat
  excluded : Nat
  assumed : Nat
deriving Repr, DecidableEq

/-- The 50 audited rows, in `BranchId` declaration order. -/
def coverageRows : List (BranchId × Disposition) :=
  [ (.adapterInputTooLong, .discharged "adapter_too_long_excluded")
  , (.adapterCapOverflow, .discharged "adapter_cap_guard_uninhabited")
  , (.adapterNoMemoryPanic, .excluded "allocation outcome; no parse claim" "earlyRefusal")
  , (.adapterHeaderWrite,
      .assumed "header layout is decoded by Lean-LLVM ParseNative; no in-repo theorem binds it"
        "Safety.Boundary.cMemoryAbiFidelity")
  , (.adapterEntrySelection,
      .assumed "compile-time entry selection; the compiled choice is not a kernel term"
        "Safety.Boundary.noFallback")
  , (.stagingCapacityFallback, .excluded "unreachable under AdapterPre" "staging_fallback_excluded")
  , (.stagingInputTooLong, .discharged "staging_input_too_long_uninhabited")
  , (.stagingByteOrderMark, .discharged "byteOrderMark_refuses")
  , (.stagingAllocOverflow, .discharged "alloc_overflow_uninhabited")
  , (.stagingAllocFail, .excluded "allocation outcome; no parse claim" "earlyRefusal")
  , (.stagingEscListGate,
      .assumed "escape list is not consumed by the model" "R3 A6; R6 RECORD limits")
  , (.stagingUtf8Gate, .dischargedConditional "AdapterReplay" "earlyRefusal")
  , (.stagingNoncharPrefilter,
      .assumed "prefilter soundness is carried, not derived"
        "R3 A2; Body.Basic.StagedPrefilterSound")
  , (.stagingDispatchEmpty, .discharged "staged_dispatch_empty")
  , (.stagingDispatchPol, .discharged "staged_dispatch_pol")
  , (.stagingDispatchNopol, .discharged "staged_dispatch_nopol")
  , (.stagingWalkOk, .dischargedConditional "StagedBodySafe" "publicBoundary.accepts")
  , (.stagingWalkInvalid, .dischargedConditional "StagedBodySafe" "publicBoundary.invalid")
  , (.stagingWalkLimitDepth, .dischargedConditional "StagedBodySafe" "publicBoundary.limit")
  , (.stagingWalkLimitCapacity, .dischargedConditional "StagedBodySafe" "publicBoundary.limit")
  , (.stagingWalkAbortedRefusal,
      .assumed "the public source walk is pinnedWalk; it runs the arm-selected body step, and its refusal is noncharBytes_pinnedWalk_aborted"
        "Policy/Adapter.lean policyArmBody; Boundary/Register.lean walkBodyStepWiring")
  , (.stagingWalkAbortedCapacity, .discharged "staged_abort_free; sink_abort_channel")
  , (.stagingWalkUnknown,
      .excluded "walk result set is {OK, INVALID, LIMIT, ABORTED}" "Pin.Entry branchRows target")
  , (.walkWrapperNopol, .discharged "walkNopol_contract")
  , (.walkWrapperPol, .discharged "walkPol_contract")
  , (.walkReadBase, .reduced "staged_readable; paddedWindow_getD_pad")
  , (.walkDepthClamp, .discharged "staged_depth_clamp")
  , (.walkRootPropagate, .discharged "walk_contract")
  , (.walkRootTrailing, .discharged "walk_contract")
  , (.walkRootFinalize, .discharged "walk_contract")
  , (.walkBodyEmptySkip, .dischargedConditional "StagedBodySafe" "staging_to_walk_empty")
  , (.walkBodyValidateCursor, .discharged "walkBody_contract")
  , (.walkBodyValidateCall, .discharged "walkBody_contract")
  , (.walkBodyValidateReject, .discharged "walkBody_contract")
  , (.walkBodyPolicyScan,
      .assumed "the policy scan is the arm-selected body step of pinnedWalk; the old walkFull-only sentence is historical"
        "Policy/Adapter.lean policyArmBody; Boundary/Register.lean walkBodyStepWiring")
  , (.walkBodyPolicyAbort,
      .assumed "the policy abort is the pinnedWalk body step; noncharBytes_pinnedWalk_aborted records the U+FDD0 refusal"
        "Policy/Refusal.lean policyBodyFull_of_noncharacter; Policy/Adapter.lean adapterOut_policyBodyFull; Boundary/Register.lean walkBodyStepWiring")
  , (.walkBodyDecodeExcluded,
      .excluded "validate_only=true in both scored instances" "Pin.Entry branchRows target")
  , (.walkPhaseIsWs, .discharged "isWs_contract")
  , (.walkPhaseInvalid, .discharged "walkInvalid_contract")
  , (.walkPhaseLimit, .discharged "walkLimit_contract")
  , (.walkPhaseNumGrammar, .discharged "numGrammar_contract")
  , (.walkPhaseNumFast,
      .assumed "fast-num is native-only and not a model distinction"
        "R6 RECORD limits; R6 corpus fast/grammar rows")
  , (.walkPhaseNeLit, .discharged "neLit_contract")
  , (.walkPhaseNeLitPadded,
      .assumed "padded literal compare is native-only" "R6 RECORD limits; R6 corpus")
  , (.walkPhaseParseValueAt, .discharged "parseValueAt_contract")
  , (.walkPhaseValueAtToken, .discharged "valueAtToken_contract")
  , (.walkPhaseStringValueAt, .discharged "stringValueAt_contract")
  , (.walkPhaseObjectLoop, .discharged "objectLoop_contract")
  , (.walkPhaseArrayLoop, .discharged "arrayLoop_contract")
  , (.walkPhaseScalarAt, .discharged "scalarAt_contract") ]

/-- Counts derived from `coverageRows`, not asserted independently. -/
def coverageTally : Tally :=
  { discharged := (coverageRows.filter (fun p => match p.2 with
      | .discharged _ => true | _ => false)).length
    dischargedConditional := (coverageRows.filter (fun p => match p.2 with
      | .dischargedConditional _ _ => true | _ => false)).length
    reduced := (coverageRows.filter (fun p => match p.2 with
      | .reduced _ => true | _ => false)).length
    excluded := (coverageRows.filter (fun p => match p.2 with
      | .excluded _ _ => true | _ => false)).length
    assumed := (coverageRows.filter (fun p => match p.2 with
      | .assumed _ _ => true | _ => false)).length }

-- The pin's table has fifty rows.
set_option maxRecDepth 1000000 in
theorem branchRows_length : branchRows.length = 50 := by
  decide

-- The audit has one row per constructor.
set_option maxRecDepth 1000000 in
theorem coverage_complete : ∀ id : BranchId, id ∈ coverageRows.map Prod.fst := by
  intro id
  cases id <;> decide

/-- The audit is exactly the pin's table: same constructors in the same order. -/
theorem coverage_ids : coverageRows.map Prod.fst = branchRows.map (fun r => r.id) := by
  rfl

-- Every audited row carries a nonempty anchor or source.
set_option maxRecDepth 1000000 in
theorem coverage_named : coverageRows.all (fun p => p.2.named) = true := by
  decide

-- No row was dropped or duplicated.
set_option maxRecDepth 1000000 in
theorem coverage_length : coverageRows.length = 50 := by
  decide

-- The per-disposition counts of §5.
set_option maxRecDepth 1000000 in
theorem coverage_tally : coverageTally = ⟨29, 6, 1, 5, 9⟩ := by
  decide

/-- R7's measured harness build identity. These are recorded observations of
the harness walk objects, not a relation to the Lean model. -/
structure MeasuredBuild where
  archiveZig : String
  walkObject : String
  cHelpersObject : String
  tapeFlatZigObject : String
  tapeAbiZigObject : String
  zigEntryObject : String
  hostDigest : String
  corpusManifest : String
  refusalTable : String
deriving Repr, DecidableEq

def measuredFast : MeasuredBuild :=
  { archiveZig := "9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525"
    walkObject := "f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0"
    cHelpersObject := "0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5"
    tapeFlatZigObject := "f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620"
    tapeAbiZigObject := "835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966"
    zigEntryObject := "fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368"
    hostDigest := "08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302"
    corpusManifest := "890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2"
    refusalTable := "1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031" }

def measuredSafe : MeasuredBuild :=
  { archiveZig := "dfa626bc1bb7789d4fa6f933a592e60c2d6f9708fe08c915f1c102e15bb2dc78"
    walkObject := "db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f"
    cHelpersObject := "0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5"
    tapeFlatZigObject := "f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620"
    tapeAbiZigObject := "835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966"
    zigEntryObject := "951cb0fa7fa508c2f497614a1f6435affcb4513c65cf4d89b96b34653eee831d"
    hostDigest := "08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302"
    corpusManifest := "890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2"
    refusalTable := "1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031" }

theorem measuredFast_walk :
    measuredFast.walkObject =
      "f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0" := by
  rfl

theorem measuredSafe_walk :
    measuredSafe.walkObject =
      "db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f" := by
  rfl

/-- R1's recorded walk object is not the object R7 measured. -/
theorem r1_r7_objects_differ :
    scoredBuild.walkObjectSha ≠ measuredFast.walkObject := by
  decide

/-- The pinned inputs the release claim is stated over. -/
structure PinnedBuild : Prop where
  pinWellFormed : scoredSourcePin.wf = true
  referenceRevision : scoredSourcePin.theoremReference =
    "dcfcb07491d200cde9179b59e044a0f49a3db722"
  walkFlagsRecorded : scoredBuild.walkFlags = scoredWalkFlags
  stagingDefines : stagedDefines.length = 5
  inputBound : inputBound = 1073741823
  externSymbols : scoredExternSymbols =
    ["llzig_string_body", "llzig_gap_recover", "llzig_body_scan",
     "llzig_source_offset", "llzig_validate_body"]
  noFallback : scoredCallTraceHasFallback = false
  exportsPinned : scoredExports.map (fun e => e.symbol) =
    [entrySymbol .walkValNopol, entrySymbol .walkValPol, entrySymbol .walkEmpty]
  undefinedSymbolGate : undefinedSymbolGate =
    "^(llzig_[A-Za-z0-9_]+|memcpy|memset|memmove|abort|write|getauxval|__tls_get_addr|_DYNAMIC|__stack_chk_fail)$"
  measured : measuredFast.walkObject =
    "f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0"
  measuredSafeWalk : measuredSafe.walkObject =
    "db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f"
  nonIdentification : scoredBuild.walkObjectSha ≠ measuredFast.walkObject

theorem pinnedBuild : PinnedBuild :=
  { pinWellFormed := scoredSourcePin_wf
    referenceRevision := scoredSourcePin_reference
    walkFlagsRecorded := scoredBuild_walkFlags
    stagingDefines := stagedDefines_length
    inputBound := inputBound_eq
    externSymbols := scoredExternSymbols_eq
    noFallback := scoredCallTrace_noFallback
    exportsPinned := scoredExports_symbols
    undefinedSymbolGate := undefinedSymbolGate_recorded
    measured := measuredFast_walk
    measuredSafeWalk := measuredSafe_walk
    nonIdentification := r1_r7_objects_differ }

/-- The release claim: the audited table, the composed boundary and register,
and the pinned build inputs, in one bundle. -/
structure ReleaseClaim : Prop where
  coverageLength : coverageRows.length = 50
  coverageComplete : ∀ id : BranchId, id ∈ coverageRows.map Prod.fst
  coverageIds : coverageRows.map Prod.fst = branchRows.map (fun r => r.id)
  coverageNamed : coverageRows.all (fun p => p.2.named) = true
  coverageTally : coverageTally = ⟨29, 6, 1, 5, 9⟩
  trusted : TrustedCore
  build : PinnedBuild

theorem releaseClaim : ReleaseClaim :=
  { coverageLength := coverage_length
    coverageComplete := coverage_complete
    coverageIds := coverage_ids
    coverageNamed := coverage_named
    coverageTally := coverage_tally
    trusted := trustedCore
    build := pinnedBuild }

end Zjson.ReleaseFast.Release
