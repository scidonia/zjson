import Zjson.Externs.Basic
import Zjson.ParserProof.Core.Inventory

namespace Zjson.ReleaseFast.Pin

open Zjson.Externs
open Zjson.ParserProof.Core (LineSpan PhaseId WalkConfig)

structure SourcePin where
  repo : String
  branch : String
  commit : String
  theoremReference : String
  walk : String
  walkMatched : String
  tapeFlat : String
  tapeAbi : String
  cHelpers : String
  buildSh : String
  archive : String
  sums : String
deriving Repr, DecidableEq

def scoredSourcePin : SourcePin :=
  { repo := "https://github.com/scidonia/lean-llvm"
    branch := "dag/json-perf"
    commit := "89250da2e85080b0c4aaa4a8da87fc96863eea6c"
    theoremReference := "dcfcb07491d200cde9179b59e044a0f49a3db722"
    walk := "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845"
    walkMatched := "0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5"
    tapeFlat := "e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016"
    tapeAbi := "409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5"
    cHelpers := "8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394"
    buildSh := "1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba"
    archive := "64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc"
    sums := "2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19" }

def SourcePin.wf (p : SourcePin) : Bool :=
  decide (p.repo = "https://github.com/scidonia/lean-llvm") &&
  decide (p.branch = "dag/json-perf") &&
  decide (p.commit = "89250da2e85080b0c4aaa4a8da87fc96863eea6c") &&
  decide (p.theoremReference = "dcfcb07491d200cde9179b59e044a0f49a3db722") &&
  decide (p.walk = "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845") &&
  decide (p.walkMatched = "0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5") &&
  decide (p.tapeFlat = "e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016") &&
  decide (p.tapeAbi = "409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5") &&
  decide (p.cHelpers = "8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394") &&
  decide (p.buildSh = "1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba") &&
  decide (p.archive = "64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc") &&
  decide (p.sums = "2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19")

theorem scoredSourcePin_wf : scoredSourcePin.wf = true := by
  decide

theorem scoredSourcePin_reference :
    scoredSourcePin.theoremReference = "dcfcb07491d200cde9179b59e044a0f49a3db722" := by
  rfl

structure BuildPin where
  zigPath : String
  zigVersion : String
  target : String
  cpu : String
  walkFlags : String
  cFlags : String
  adapterFlags : String
  archiveSha : String
  walkObjectSha : String
deriving Repr, DecidableEq

def scoredWalkFlags : String :=
  "build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json"

def scoredCFlags : String :=
  "-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json"

def scoredAdapterFlags : String :=
  "-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1"

def inputBound : Nat := 2 ^ 30 - 1

def scoredBuild : BuildPin :=
  { zigPath := "/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig"
    zigVersion := "0.17.1"
    target := "x86_64-linux-gnu"
    cpu := "x86_64_v3+pclmul"
    walkFlags := scoredWalkFlags
    cFlags := scoredCFlags
    adapterFlags := scoredAdapterFlags
    archiveSha := "eb32c62dee2b37df64ac045d16d96124b648a3c324ba87b9d6fb7e4e6deecf89"
    walkObjectSha := "7e10abcf7ed6a56ca6b397ed061f0a5dc3c03e9c09240dcb3ea8cbfa71a203e8" }

theorem scoredBuild_walkFlags : scoredBuild.walkFlags = scoredWalkFlags := by
  rfl

theorem inputBound_eq : inputBound = 1073741823 := by
  decide

structure StagingConfig where
  inlineS1 : Bool
  esclistGate : Bool
  asciiUtf8Skip : Bool
  emitAuto : Bool
  emptyWalk : Bool
deriving Repr, DecidableEq

def StagingConfig.ofValidate (v : Bool) : StagingConfig :=
  { inlineS1 := v, esclistGate := v, asciiUtf8Skip := v, emitAuto := v,
    emptyWalk := v }

def stagedDefines : List String :=
  ["-DFLAT_INLINE_S1=1", "-DFLAT_ESCLIST_GATE=1", "-DFLAT_ASCII_UTF8_SKIP=1",
   "-DFLAT_EMIT_AUTO=1", "-DFLAT_EMPTY_WALK=1"]

def cWalkDefines : List String :=
  ["-DFLAT_VALIDATE_ONLY=1", "-DFLAT_BODYVAL_TABLE=1", "-DFLAT_PADDED_BASE=1",
   "-DFLAT_FAST_NUM=1"]

def scoredStaging : StagingConfig := StagingConfig.ofValidate true

theorem scoredStaging_derivation : scoredStaging = StagingConfig.ofValidate true := by
  rfl

theorem scoredStaging_fields :
    scoredStaging.inlineS1 = true ∧ scoredStaging.esclistGate = true ∧
      scoredStaging.asciiUtf8Skip = true ∧ scoredStaging.emitAuto = true ∧
      scoredStaging.emptyWalk = true := by
  decide

theorem stagedDefines_length : stagedDefines.length = 5 := by
  decide

def scoredExternSymbols : List String :=
  Zjson.Externs.externDecls.map (fun d => d.symbol)

def undefinedSymbolGate : String :=
  "^(llzig_[A-Za-z0-9_]+|memcpy|memset|memmove|abort|write|getauxval|__tls_get_addr|_DYNAMIC|__stack_chk_fail)$"

theorem scoredExternSymbols_eq :
    scoredExternSymbols =
      ["llzig_string_body", "llzig_gap_recover", "llzig_body_scan",
       "llzig_source_offset", "llzig_validate_body"] := by
  rfl

theorem undefinedSymbolGate_recorded :
    undefinedSymbolGate =
      "^(llzig_[A-Za-z0-9_]+|memcpy|memset|memmove|abort|write|getauxval|__tls_get_addr|_DYNAMIC|__stack_chk_fail)$" := by
  rfl

inductive WalkArm where
  | empty
  | nopol
  | pol
deriving Repr, DecidableEq

def dispatchArm (nxp : Nat) (anyHi : Bool) : WalkArm :=
  if nxp = 0 ∧ anyHi = false then .empty
  else if anyHi then .pol
  else .nopol

theorem dispatchArm_true (nxp : Nat) : dispatchArm nxp true = .pol := by
  simp [dispatchArm]

theorem dispatchArm_false_zero : dispatchArm 0 false = .empty := by
  simp [dispatchArm]

theorem dispatchArm_false_pos {nxp : Nat} (h : nxp ≠ 0) :
    dispatchArm nxp false = .nopol := by
  simp [dispatchArm, h]

#guard dispatchArm 0 false == .empty
#guard dispatchArm 0 true == .pol
#guard dispatchArm 3 false == .nopol
#guard dispatchArm 3 true == .pol

structure ExportPin where
  arm : WalkArm
  symbol : String
  cfg : WalkConfig
deriving Repr, DecidableEq

def scoredExports : List ExportPin :=
  [ { arm := .nopol, symbol := entrySymbol .walkValNopol,
      cfg := { validateOnly := true, «empty» := false, policy := true,
               paddedBase := true, fastNum := true } }
  , { arm := .pol, symbol := entrySymbol .walkValPol,
      cfg := { validateOnly := true, «empty» := false, policy := true,
               paddedBase := true, fastNum := true } }
  , { arm := .empty, symbol := entrySymbol .walkEmpty,
      cfg := { validateOnly := true, «empty» := true, policy := false,
               paddedBase := true, fastNum := true } } ]

theorem scoredExports_symbols :
    scoredExports.map (fun e => e.symbol) =
      [entrySymbol .walkValNopol, entrySymbol .walkValPol, entrySymbol .walkEmpty] := by
  rfl

theorem scoredExports_arms :
    scoredExports.map (fun e => e.arm) = [.nopol, .pol, .empty] := by
  rfl

theorem scoredExports_no_general_walk :
    scoredExports.all (fun e =>
      decide (e.symbol ≠ entrySymbol .walkNopol) &&
        decide (e.symbol ≠ entrySymbol .walkPol)) = true := by
  decide

theorem scoredExports_cfg :
    scoredExports.map (fun e => e.cfg) =
      [ { validateOnly := true, «empty» := false, policy := true,
          paddedBase := true, fastNum := true }
      , { validateOnly := true, «empty» := false, policy := true,
          paddedBase := true, fastNum := true }
      , { validateOnly := true, «empty» := true, policy := false,
          paddedBase := true, fastNum := true } ] := by
  rfl

inductive TraceStep where
  | leanEntry
  | externCall
  | adapter
  | staging
  | walkExport
  | fallback
deriving Repr, DecidableEq

structure TraceRow where
  step : TraceStep
  site : String
  note : String
deriving Repr, DecidableEq

def scoredCallTrace : List TraceRow :=
  [ { step := .leanEntry, site := "LeanLLVM.JSON.parseBytesNativeTape",
      note := "decodes the packed object with decodeNativeOut" }
  , { step := .leanEntry, site := "LeanLLVM.JSON.nativeTapeRun",
      note := "opaque, @[extern \"leanllvm_json_tape_native\"]" }
  , { step := .externCall, site := "kernel/json/tape_abi.c:leanllvm_json_tape_native",
      note := "run_tape_entry; TAPE_ABI_ZIG=1 selects TAPE_ABI_ENTRY" }
  , { step := .adapter, site := "kernel/json/tape_abi.c:run_tape_entry",
      note := "inputTooLong pre-check, one allocation, header + records" }
  , { step := .staging, site := "kernel/json/tape_flat.c:leanllvm_json_tape_flat_zig",
      note := "stage, then dispatch on nxp and any_hi" }
  , { step := .walkExport, site := "kernel/json/zig/walk_matched.zig:@export",
      note := "one of the three recorded exports" } ]

def TraceStep.isFallback : TraceStep → Bool
  | .fallback => true
  | _ => false

def scoredCallTraceHasFallback : Bool :=
  scoredCallTrace.any (fun r => r.step.isFallback)

theorem scoredCallTrace_length : scoredCallTrace.length = 6 := by
  decide

theorem scoredCallTrace_steps :
    scoredCallTrace.map (fun r => r.step) =
      [.leanEntry, .leanEntry, .externCall, .adapter, .staging, .walkExport] := by
  rfl

theorem scoredCallTrace_noFallback : scoredCallTraceHasFallback = false := by
  decide

theorem fallback_detected :
    ([TraceRow.mk .fallback "synthetic-control" "control"]).any
      (fun r => r.step.isFallback) = true := by
  decide

inductive BranchId where
  | adapterInputTooLong
  | adapterCapOverflow
  | adapterNoMemoryPanic
  | adapterHeaderWrite
  | adapterEntrySelection
  | stagingCapacityFallback
  | stagingInputTooLong
  | stagingByteOrderMark
  | stagingAllocOverflow
  | stagingAllocFail
  | stagingEscListGate
  | stagingUtf8Gate
  | stagingNoncharPrefilter
  | stagingDispatchEmpty
  | stagingDispatchPol
  | stagingDispatchNopol
  | stagingWalkOk
  | stagingWalkInvalid
  | stagingWalkLimitDepth
  | stagingWalkLimitCapacity
  | stagingWalkAbortedRefusal
  | stagingWalkAbortedCapacity
  | stagingWalkUnknown
  | walkWrapperNopol
  | walkWrapperPol
  | walkReadBase
  | walkDepthClamp
  | walkRootPropagate
  | walkRootTrailing
  | walkRootFinalize
  | walkBodyEmptySkip
  | walkBodyValidateCursor
  | walkBodyValidateCall
  | walkBodyValidateReject
  | walkBodyPolicyScan
  | walkBodyPolicyAbort
  | walkBodyDecodeExcluded
  | walkPhaseIsWs
  | walkPhaseInvalid
  | walkPhaseLimit
  | walkPhaseNumGrammar
  | walkPhaseNumFast
  | walkPhaseNeLit
  | walkPhaseNeLitPadded
  | walkPhaseParseValueAt
  | walkPhaseValueAtToken
  | walkPhaseStringValueAt
  | walkPhaseObjectLoop
  | walkPhaseArrayLoop
  | walkPhaseScalarAt
deriving Repr, DecidableEq

inductive BranchTarget where
  | contract (name : String)
  | obligation (name : String)
  | pin (name : String)
  | excluded (reason : String)
deriving Repr, DecidableEq

structure BranchRow where
  id : BranchId
  phase : Option PhaseId
  source : String
  span : LineSpan
  condition : String
  target : BranchTarget
deriving Repr, DecidableEq

def BranchTarget.isAssigned : BranchTarget → Bool
  | .contract n => decide (n ≠ "")
  | .obligation n => decide (n ≠ "")
  | .pin n => decide (n ≠ "")
  | .excluded r => decide (r ≠ "")

def reachablePhases : List PhaseId :=
  [.isWs, .walkInvalid, .walkLimit, .numGrammar, .neLit, .walkBody,
   .parseValueAt, .valueAtToken, .stringValueAt, .objectLoop, .arrayLoop,
   .scalarAt, .walk, .walkNopol, .walkPol]

def branchRows : List BranchRow :=
  [ { id := .adapterInputTooLong, phase := none, source := "kernel/json/tape_abi.c",
      span := ⟨117, 122⟩, condition := "n > max_input || n > TAPE_INPUT_BOUND",
      target := .pin "tape_abi.c: header-only inputTooLong object" }
  , { id := .adapterCapOverflow, phase := none, source := "kernel/json/tape_abi.c",
      span := ⟨126, 128⟩, condition := "cap > (SIZE_MAX - 16) / 8",
      target := .obligation "R4: capacity bound under the input bound" }
  , { id := .adapterNoMemoryPanic, phase := none, source := "kernel/json/tape_abi.c",
      span := ⟨140, 141⟩, condition := "o.status == TAPE_STATUS_NO_MEMORY",
      target := .pin "tape_abi.c: runtime panic, not a parse outcome" }
  , { id := .adapterHeaderWrite, phase := none, source := "kernel/json/tape_abi.c",
      span := ⟨143, 148⟩,
      condition := "status | reason << 8 | found << 16 | lit << 24; offset; size 16 + 8*count",
      target := .pin "ParseNative.decodeNativeOut header layout" }
  , { id := .adapterEntrySelection, phase := none, source := "kernel/json/tape_abi.c",
      span := ⟨164, 168⟩, condition := "TAPE_ABI_ZIG=1 -> leanllvm_json_tape_flat_zig",
      target := .pin "tape_abi.c: compile-time entry selection, no runtime fallback" }
  , { id := .stagingCapacityFallback, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨340, 342⟩, condition := "cap < n || max_tokens < n (adapter passes cap = n)",
      target := .excluded "scored default entry: max_tokens < n is false because Limits.default.maxTokens = maxInput >= n (capacity_fallback_excluded)" }
  , { id := .stagingInputTooLong, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨344, 348⟩, condition := "n > max_input || n > TAPE_INPUT_BOUND",
      target := .obligation "R2: adapter pre-check implies the staging bound" }
  , { id := .stagingByteOrderMark, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨350, 354⟩, condition := "n >= 3 && data[0..3] = EF BB BF",
      target := .obligation "R2: staging BOM refusal agrees with parseBytes" }
  , { id := .stagingAllocOverflow, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨374, 377⟩, condition := "bytes > (uint64_t)SIZE_MAX",
      target := .obligation "R4: staging budget fits size_t under the input bound" }
  , { id := .stagingAllocFail, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨379, 383⟩, condition := "malloc == NULL",
      target := .pin "tape_flat.c: NO_MEMORY status" }
  , { id := .stagingEscListGate, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨437, 444⟩, condition := "inline arm (!FLAT_ABLATE_ESCLIST): (bm | ctl) != 0 -> leanllvm_json_escape_list(bm, ctl, im, i, xp, &nxp, xcarry), else reset xcarry",
      target := .obligation "R2: staged xp/nxp are the escape-list positions used by the dispatch and body validator" }
  , { id := .stagingUtf8Gate, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨487, 496⟩, condition := "!ascii_doc && (utf8 != 0 || tail incomplete)",
      target := .obligation "R2: staging UTF-8 refusal" }
  , { id := .stagingNoncharPrefilter, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨512, 515⟩, condition := "any_hi = !ascii_doc && tw_has_nonchar_byte(data, n); ascii_doc short-circuits the scan",
      target := .obligation "R2: any_hi production feeds the dispatch and body policy" }
  , { id := .stagingDispatchEmpty, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨540, 545⟩, condition := "nxp == 0 && !any_hi",
      target := .contract "Zjson.ReleaseFast.Pin.dispatchArm_false_zero" }
  , { id := .stagingDispatchPol, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨546, 551⟩, condition := "any_hi",
      target := .contract "Zjson.ReleaseFast.Pin.dispatchArm_true" }
  , { id := .stagingDispatchNopol, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨552, 556⟩, condition := "otherwise",
      target := .contract "Zjson.ReleaseFast.Pin.dispatchArm_false_pos" }
  , { id := .stagingWalkOk, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨557, 559⟩, condition := "r == LOADS_OK",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .stagingWalkInvalid, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨560, 567⟩, condition := "r == LOADS_INVALID",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .stagingWalkLimitDepth, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨568, 571⟩, condition := "LOADS_LIMIT && reason == DEPTH_EXCEEDED",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .stagingWalkLimitCapacity, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨572, 575⟩, condition := "LOADS_LIMIT otherwise",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .stagingWalkAbortedRefusal, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨576, 580⟩, condition := "LOADS_ABORTED && refuse_reason != 0",
      target := .obligation "R3: policy noncharacter abort channel" }
  , { id := .stagingWalkAbortedCapacity, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨581, 584⟩, condition := "LOADS_ABORTED otherwise",
      target := .obligation "R4: sink abort channel" }
  , { id := .stagingWalkUnknown, phase := none, source := "kernel/json/tape_flat.c",
      span := ⟨585, 586⟩, condition := "unrecognised r",
      target := .excluded "walk result set is {OK, INVALID, LIMIT, ABORTED}" }
  , { id := .walkWrapperNopol, phase := some .walkNopol, source := "kernel/json/zig/walk.zig",
      span := ⟨839, 856⟩, condition := "policy-free export",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walkNopol_contract" }
  , { id := .walkWrapperPol, phase := some .walkPol, source := "kernel/json/zig/walk.zig",
      span := ⟨858, 875⟩, condition := "policy export; empty instance is policy-free by compile error",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walkPol_contract" }
  , { id := .walkReadBase, phase := some .walk, source := "kernel/json/zig/walk.zig",
      span := ⟨787, 787⟩, condition := "cfg.padded_base -> b = win, else doc",
      target := .obligation "R2: padded window reads agree with the model's doc reads (PhasePre.surfaceAgree plus zero padding)" }
  , { id := .walkDepthClamp, phase := some .walk, source := "kernel/json/zig/walk.zig",
      span := ⟨804, 804⟩, condition := "depth_lim = min(lim.max_depth, max_depth_bound)",
      target := .pin "walk.zig:804 depth clamp; inert on ScoredPre because maxDepth = 128 <= maxDepthBound = 520" }
  , { id := .walkRootPropagate, phase := some .walk, source := "kernel/json/zig/walk.zig",
      span := ⟨816, 817⟩, condition := "parseValueAt result != LOADS_OK",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .walkRootTrailing, phase := some .walk, source := "kernel/json/zig/walk.zig",
      span := ⟨820, 822⟩, condition := "ep[k] < n",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .walkRootFinalize, phase := some .walk, source := "kernel/json/zig/walk.zig",
      span := ⟨824, 830⟩, condition := "ep[k] >= n",
      target := .contract "Zjson.ParserProof.Agreement.Entry.walk_contract" }
  , { id := .walkBodyEmptySkip, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨299, 300⟩, condition := "validate_only && empty",
      target := .obligation "R3: empty-instance body equivalence" }
  , { id := .walkBodyValidateCursor, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨302, 304⟩, condition := "validate_only && !empty: cursor to first entry at or past pos0",
      target := .contract "Zjson.ParserProof.Agreement.Body.walkBody_contract" }
  , { id := .walkBodyValidateCall, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨305, 308⟩, condition := "entry inside [pos0, pos0 + len): llzig_validate_body",
      target := .contract "Zjson.ParserProof.Agreement.Body.walkBody_contract" }
  , { id := .walkBodyValidateReject, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨305, 309⟩, condition := "validator returns 0",
      target := .contract "Zjson.ParserProof.Agreement.Body.walkBody_contract" }
  , { id := .walkBodyPolicyScan, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨313, 320⟩, condition := "policy && any_hi: llzig_body_scan on the source span",
      target := .obligation "R3: source-body policy scan" }
  , { id := .walkBodyPolicyAbort, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨321, 328⟩, condition := "scan reports noncharacter",
      target := .obligation "R3: abort on noncharacter" }
  , { id := .walkBodyDecodeExcluded, phase := some .walkBody, source := "kernel/json/zig/walk.zig",
      span := ⟨334, 405⟩, condition := "!validate_only decode path",
      target := .excluded "validate_only=true in both scored instances" }
  , { id := .walkPhaseIsWs, phase := some .isWs, source := "kernel/json/zig/walk.zig",
      span := ⟨187, 189⟩, condition := "space, LF, CR, TAB",
      target := .contract "Zjson.ParserProof.Agreement.Helpers.isWs_contract" }
  , { id := .walkPhaseInvalid, phase := some .walkInvalid, source := "kernel/json/zig/walk.zig",
      span := ⟨191, 196⟩, condition := "invalid write",
      target := .contract "Zjson.ParserProof.Agreement.Error.walkInvalid_contract" }
  , { id := .walkPhaseLimit, phase := some .walkLimit, source := "kernel/json/zig/walk.zig",
      span := ⟨198, 203⟩, condition := "limit write",
      target := .contract "Zjson.ParserProof.Agreement.Error.walkLimit_contract" }
  , { id := .walkPhaseNumGrammar, phase := some .numGrammar, source := "kernel/json/zig/walk.zig",
      span := ⟨221, 259⟩, condition := "grammar path",
      target := .contract "Zjson.ParserProof.Agreement.Number.numGrammar_contract" }
  , { id := .walkPhaseNumFast, phase := some .numGrammar, source := "kernel/json/zig/walk.zig",
      span := ⟨211, 220⟩, condition := "fast_num prefix accepts a leading-digit integer run",
      target := .obligation "R2: fast-num prefix agrees with the grammar reference" }
  , { id := .walkPhaseNeLit, phase := some .neLit, source := "kernel/json/zig/walk.zig",
      span := ⟨270, 287⟩, condition := "byte loop",
      target := .contract "Zjson.ParserProof.Agreement.Literal.neLit_contract" }
  , { id := .walkPhaseNeLitPadded, phase := some .neLit, source := "kernel/json/zig/walk.zig",
      span := ⟨265, 269⟩, condition := "padded_base word compare",
      target := .obligation "R2: padded literal compare agrees with the byte loop" }
  , { id := .walkPhaseParseValueAt, phase := some .parseValueAt, source := "kernel/json/zig/walk.zig",
      span := ⟨413, 422⟩, condition := "consume ep[k], dispatch",
      target := .contract "Zjson.ParserProof.Agreement.Entry.parseValueAt_contract" }
  , { id := .walkPhaseValueAtToken, phase := some .valueAtToken, source := "kernel/json/zig/walk.zig",
      span := ⟨435, 484⟩, condition := "p >= n; object/array/string/scalar; depth checks",
      target := .contract "Zjson.ParserProof.Agreement.Value.valueAtToken_contract" }
  , { id := .walkPhaseStringValueAt, phase := some .stringValueAt, source := "kernel/json/zig/walk.zig",
      span := ⟨488, 492⟩, condition := "close >= n; walkBody",
      target := .contract "Zjson.ParserProof.Agreement.Value.stringValueAt_contract" }
  , { id := .walkPhaseObjectLoop, phase := some .objectLoop, source := "kernel/json/zig/walk.zig",
      span := ⟨497, 568⟩, condition := "empty close, key, colon, value, close/comma",
      target := .contract "Zjson.ParserProof.Agreement.Container.objectLoop_contract" }
  , { id := .walkPhaseArrayLoop, phase := some .arrayLoop, source := "kernel/json/zig/walk.zig",
      span := ⟨573, 676⟩, condition := "arr_first close, nested flattening, value kinds, close/comma",
      target := .contract "Zjson.ParserProof.Agreement.Container.arrayLoop_contract" }
  , { id := .walkPhaseScalarAt, phase := some .scalarAt, source := "kernel/json/zig/walk.zig",
      span := ⟨681, 765⟩, condition := "gap scan, number/literal, second token",
      target := .contract "Zjson.ParserProof.Agreement.Value.scalarAt_contract" } ]

theorem branchRows_complete (id : BranchId) :
    id ∈ branchRows.map (fun r => r.id) := by
  cases id <;> decide

theorem branchRows_wf : branchRows.all (fun r => r.span.wf) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem branchRows_targets_assigned :
    branchRows.all (fun r => r.target.isAssigned) = true := by
  decide

theorem branchRows_ids_distinct :
    (branchRows.map (fun r => r.id)).eraseDups.length = branchRows.length := by
  decide

theorem branchRows_phases_cover :
    reachablePhases.all
      (fun p => decide (p ∈ branchRows.filterMap (fun r => r.phase))) = true := by
  decide

theorem branchRows_phases_sound :
    (branchRows.filterMap (fun r => r.phase)).all
      (fun p => decide (p ∈ reachablePhases)) = true := by
  decide

inductive ExternalAssumption where
  | sourceCheckoutHashes
  | theoremReferenceSplit
  | zigCompilerFidelity
  | abiObjectLayout
  | nativeDecisionAgreement
  | adapterRefusalReplay
  | stagingPaddedWindow
  | externContracts
  | noFallback
deriving Repr, DecidableEq

def ExternalAssumption.statement : ExternalAssumption → String
  | .sourceCheckoutHashes =>
      "sha256sum --check --strict source-verification/SHA256SUMS at the pinned commit"
  | .theoremReferenceSplit =>
      "parseBytes and docBytes are from the lake dependency at dcfcb07491d200cde9179b59e044a0f49a3db722, while the walk and staging identity is 89250da2e85080b0c4aaa4a8da87fc96863eea6c"
  | .zigCompilerFidelity =>
      "stock Zig 0.17.1 compiles the pinned source to the recorded walk object"
  | .abiObjectLayout =>
      "the adapter's ByteArray header, record words, ownership and panic behaviour"
  | .nativeDecisionAgreement =>
      "the producer accepts exactly the documents the reference accepts"
  | .adapterRefusalReplay =>
      "on refusal the adapter replays parseBytes and returns its ParseError"
  | .stagingPaddedWindow =>
      "the padded window is zero beyond n, so padded reads equal getD ... 0"
  | .externContracts =>
      "the five llzig_* helpers satisfy the recorded extern contracts"
  | .noFallback =>
      "TAPE_ABI_ENTRY is a compile-time selection with no runtime fallback"

def externalAssumptions : List ExternalAssumption :=
  [.sourceCheckoutHashes, .theoremReferenceSplit, .zigCompilerFidelity,
   .abiObjectLayout, .nativeDecisionAgreement, .adapterRefusalReplay,
   .stagingPaddedWindow, .externContracts, .noFallback]

theorem externalAssumptions_count : externalAssumptions.length = 9 := by
  decide

set_option maxRecDepth 1000000 in
theorem externalAssumptions_named :
    externalAssumptions.all (fun a => decide (a.statement ≠ "")) = true := by
  decide

end Zjson.ReleaseFast.Pin
