/-
# The frozen ReleaseFast public entry

The kernel-checked record of the scored ReleaseFast public call path: the entry
symbol chain, the dispatch guards and their equivalence with `Pin.dispatchArm`,
the padding and window geometry, the R1 build/configuration record, the five
linked helper symbols, the R7 binary identity with the explicit
non-identification of R1's recorded hashes, and R8's consumed theorems. The
public target theorem is stated in `Target.lean`; this file proves none.

The R7 literals are tied by `rfl` to `Release.measuredFast`. They are recorded
harness observations, not a relation to the Lean model. The model's `entryArray`
length (`n + 8`) and the compiled allocation's slot counts are recorded as two
separate facts; no relation between them is proved here.
-/
import Zjson.ReleaseFast.Pin.Entry
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ReleaseFast.Staging.Run
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Release.Claim
import Zjson.Externs.Basic
import Zjson.ParserProof.Stage1.Defs
import LeanLLVM.JSON.Parse
import Zjson.ReleaseFast.Boundary.Split
import Zjson.ReleaseFast.Boundary.Refusal
import Zjson.ReleaseFast.Boundary.Register

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Externs
open Zjson.ParserProof
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Release

/-! ## Entry chain -/

/-- The scored entry symbol chain: the Lean extern, the C adapter's producer,
and the three walk exports in dispatch order. -/
structure EntryChain where
  leanExtern : String
  producer : String
  walks : List String
deriving Repr, DecidableEq

/-- The scored entry chain (`tape_abi.c:leanllvm_json_tape_native`,
`FLAT_ENTRY_NAME`, and `walk_matched.zig`'s `@export` names). -/
def frozenEntryChain : EntryChain :=
  { leanExtern := "leanllvm_json_tape_native"
    producer := "leanllvm_json_tape_flat_zig"
    walks := ["leanllvm_json_zig_walk_val_nopol",
              "leanllvm_json_zig_walk_val_pol",
              "leanllvm_json_zig_walk_empty"] }

/-- The exported walk list is the pin's scored export list. -/
theorem frozenEntryChain_walks :
    frozenEntryChain.walks = scoredExports.map (fun e => e.symbol) := by
  rw [scoredExports_symbols]
  rfl

/-- The exported walk list, through `entrySymbol`. -/
theorem frozenEntryChain_symbols :
    frozenEntryChain.walks =
      [entrySymbol .walkValNopol, entrySymbol .walkValPol, entrySymbol .walkEmpty] := by
  rw [frozenEntryChain_walks, scoredExports_symbols]

/-- The exact entry-chain literal. -/
theorem frozenEntryChain_eq :
    frozenEntryChain =
      { leanExtern := "leanllvm_json_tape_native"
        producer := "leanllvm_json_tape_flat_zig"
        walks := ["leanllvm_json_zig_walk_val_nopol",
                  "leanllvm_json_zig_walk_val_pol",
                  "leanllvm_json_zig_walk_empty"] } := by
  rfl

/-! ## Dispatch guards -/

/-- The empty arm's C guard: `nxp == 0 && !any_hi`. -/
def emptyGuard (nxp : Nat) (anyHi : Bool) : Prop := nxp = 0 ∧ anyHi = false

/-- The policy arm's C guard: `any_hi`. -/
def polGuard (_nxp : Nat) (anyHi : Bool) : Prop := anyHi = true

/-- The no-policy arm's C guard: `nxp != 0 && !any_hi`. -/
def nopolGuard (nxp : Nat) (anyHi : Bool) : Prop := nxp ≠ 0 ∧ anyHi = false

/-- `dispatchArm` selects `.empty` exactly on the empty guard. -/
theorem dispatchArm_empty_iff (nxp : Nat) (anyHi : Bool) :
    dispatchArm nxp anyHi = .empty ↔ emptyGuard nxp anyHi := by
  cases anyHi <;> simp [dispatchArm, emptyGuard]

/-- `dispatchArm` selects `.pol` exactly on the policy guard. -/
theorem dispatchArm_pol_iff (nxp : Nat) (anyHi : Bool) :
    dispatchArm nxp anyHi = .pol ↔ polGuard nxp anyHi := by
  cases anyHi <;> by_cases hz : nxp = 0 <;> simp [dispatchArm, polGuard, hz]

/-- `dispatchArm` selects `.nopol` exactly on the no-policy guard. -/
theorem dispatchArm_nopol_iff (nxp : Nat) (anyHi : Bool) :
    dispatchArm nxp anyHi = .nopol ↔ nopolGuard nxp anyHi := by
  by_cases anyHi <;> by_cases nxp = 0 <;> simp [dispatchArm, nopolGuard, *]

/-- The dispatch is total: one of the three arms is always selected. -/
theorem dispatchArm_total (nxp : Nat) (anyHi : Bool) :
    dispatchArm nxp anyHi = .empty ∨ dispatchArm nxp anyHi = .pol ∨
      dispatchArm nxp anyHi = .nopol := by
  by_cases h : anyHi <;> by_cases hz : nxp = 0 <;> simp [dispatchArm, h, hz]

/-- The C guard source strings, one per arm. -/
structure DispatchFreeze where
  empty : String
  pol : String
  nopol : String
deriving Repr, DecidableEq

/-- The recorded C guards. -/
def frozenDispatch : DispatchFreeze :=
  { empty := "nxp = 0 && !any_hi"
    pol := "any_hi"
    nopol := "nxp != 0 && !any_hi" }

/-- The exact dispatch literal. -/
theorem frozenDispatch_eq :
    frozenDispatch =
      { empty := "nxp = 0 && !any_hi"
        pol := "any_hi"
        nopol := "nxp != 0 && !any_hi" } := by
  rfl

/-! ## Padding and window geometry -/

theorem padBefore_eq : padBefore = 3 := rfl

theorem padAfter_eq : padAfter = 128 := rfl

/-- The eight sentinel slots appended to the staged entry array. -/
def sentinelCount : Nat := 8

theorem sentinelCount_eq : sentinelCount = 8 := rfl

/-- The model's entry array has `n + 8` slots. -/
theorem entry_array_slots (doc : List Nat) (n : Nat) :
    (entryArray doc n).length = n + 8 :=
  entryArray_length doc n

/-- A readable staged run's entry array has `n + 8` slots. -/
theorem staged_ep_slots {st : Staged} (h : StagedReadable st) :
    st.ep.length = st.n + 8 :=
  h.epLength

/-- The compiled allocation's entry-word count (`tape_flat.c:357-372`). -/
def compiledEpSlots (n : Nat) : Nat := blockCount n * 64 + 8

/-- The compiled allocation's escape-list word count. -/
def compiledXpSlots (n : Nat) : Nat := blockCount n * 64 + 72

/-- The compiled allocation's entry-count word count. -/
def compiledEntSlots (n : Nat) : Nat := blockCount n + 8

/-- The compiled allocation's scratch byte count. -/
def compiledScratchBytes (n : Nat) : Nat := n + 64

/-- The compiled allocation's padded-window byte count. -/
def compiledWindowBytes (n : Nat) : Nat := 3 + n + 128

/-- The five compiled slot counts, as recorded. -/
theorem compiledSlots_eq (n : Nat) :
    compiledEpSlots n = blockCount n * 64 + 8 ∧
      compiledXpSlots n = blockCount n * 64 + 72 ∧
      compiledEntSlots n = blockCount n + 8 ∧
      compiledScratchBytes n = n + 64 ∧
      compiledWindowBytes n = 3 + n + 128 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The padded window has `n + 128` slots. -/
theorem window_length {data : List Nat} {n : Nat} (hn : n ≤ data.length) :
    (paddedWindow data n).length = n + 128 := by
  simpa [padAfter] using paddedWindow_length (data := data) (n := n) hn

/-- The padded window is zero beyond `n`. -/
theorem window_zero_pad {data : List Nat} {n j : Nat} (h1 : n ≤ j)
    (h2 : j < n + 128) : (paddedWindow data n).getD j 0 = 0 := by
  have h2' : j < n + padAfter := by simpa [padAfter] using h2
  exact paddedWindow_getD_pad (data := data) (n := n) (j := j) h1 h2'

/-- The padded window's first `n` bytes are the document's first `n` bytes. -/
theorem window_document_copy {data : List Nat} {n : Nat} (hn : n ≤ data.length) :
    (paddedWindow data n).take n = data.take n :=
  paddedWindow_take (data := data) (n := n) hn

/-- The staging allocation's byte count in closed form. -/
theorem stageBytes_shape (n : Nat) :
    stageBytes n = 520 * blockCount n + 2 * n + 611 := by
  simp only [stageBytes, padBefore, padAfter]
  omega

/-! ## Build and configuration -/

/-- The R1 build and configuration record. -/
structure BuildFreeze where
  walkFlags : String
  cFlags : String
  adapterFlags : String
  stagingDefines : List String
  walkDefines : List String
  maxInput : Nat
  maxDepth : Nat
  maxTokens : Nat
deriving Repr, DecidableEq

/-- The scored build record: R1's flags, the staged and walk defines, the
default limits. -/
def frozenBuild : BuildFreeze :=
  { walkFlags := scoredWalkFlags
    cFlags := scoredCFlags
    adapterFlags := scoredAdapterFlags
    stagingDefines := stagedDefines
    walkDefines := cWalkDefines
    maxInput := Limits.default.maxInput
    maxDepth := Limits.default.maxDepth
    maxTokens := Limits.default.maxTokens }

/-- The exact build literal. -/
theorem frozenBuild_eq :
    frozenBuild =
      { walkFlags :=
          "build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json"
        cFlags :=
          "-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json"
        adapterFlags :=
          "-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1"
        stagingDefines :=
          ["-DFLAT_INLINE_S1=1", "-DFLAT_ESCLIST_GATE=1", "-DFLAT_ASCII_UTF8_SKIP=1",
           "-DFLAT_EMIT_AUTO=1", "-DFLAT_EMPTY_WALK=1"]
        walkDefines :=
          ["-DFLAT_VALIDATE_ONLY=1", "-DFLAT_BODYVAL_TABLE=1", "-DFLAT_PADDED_BASE=1",
           "-DFLAT_FAST_NUM=1"]
        maxInput := 1048576
        maxDepth := 128
        maxTokens := 1048576 } := by
  rfl

/-- Five staged defines and four walk defines. -/
theorem frozenBuild_defines :
    frozenBuild.stagingDefines.length = 5 ∧ frozenBuild.walkDefines.length = 4 :=
  ⟨stagedDefines_length, by decide⟩

/-- The default limits literal. -/
theorem limitsDefault_eq :
    Limits.default = { maxInput := 1048576, maxDepth := 128, maxTokens := 1048576 } :=
  rfl

theorem limitsMaxInput : Limits.default.maxInput = 1048576 := rfl

theorem limitsMaxDepth : Limits.default.maxDepth = 128 := rfl

theorem limitsMaxTokens : Limits.default.maxTokens = 1048576 := rfl

/-- The default token capacity is the input bound. -/
theorem limitsCapacity : Limits.default.maxTokens = Limits.default.maxInput :=
  default_limits_maxTokens

/-- The adapter's record capacity is the input length. -/
theorem adapterCap_eq (a : AdapterInput) : a.cap = a.n := rfl

/-- The compile-time ABI selection. -/
def abiSelection : String := "-DTAPE_ABI_ZIG=1"

theorem abiSelection_eq : abiSelection = "-DTAPE_ABI_ZIG=1" := rfl

/-- No runtime fallback is in the scored call trace. -/
theorem noRuntimeFallback : scoredCallTraceHasFallback = false :=
  scoredCallTrace_noFallback

/-- The scored call trace's steps. -/
def callTraceSteps : List TraceStep := scoredCallTrace.map (fun r => r.step)

/-- The six-step scored call trace. -/
theorem callTraceSteps_eq :
    callTraceSteps =
      [.leanEntry, .leanEntry, .externCall, .adapter, .staging, .walkExport] :=
  scoredCallTrace_steps

/-! ## Linked helper symbols -/

/-- The five linked helper symbols, from the extern declaration table. -/
def helperSymbols : List String := scoredExternSymbols

theorem helperSymbols_eq :
    helperSymbols =
      ["llzig_string_body", "llzig_gap_recover", "llzig_body_scan",
       "llzig_source_offset", "llzig_validate_body"] :=
  scoredExternSymbols_eq

/-- The helper symbol/signature pairs, cited from `Externs.externDecls`. -/
def helperSignatureTable : List (String × Signature) :=
  externDecls.map (fun d => (d.symbol, d.sig))

theorem helperSignatureTable_length : helperSignatureTable.length = 5 := rfl

/-! ## R7 binary identity -/

/-- R7's five ReleaseFast object hashes and the archive hash. -/
structure R7Objects where
  walkObject : String
  cHelpersObject : String
  tapeFlatZigObject : String
  tapeAbiZigObject : String
  zigEntryObject : String
  archiveZig : String
deriving Repr, DecidableEq

/-- R7's measured identity, taken by reference from `Release.measuredFast`. -/
def r7Fast : R7Objects :=
  { walkObject := measuredFast.walkObject
    cHelpersObject := measuredFast.cHelpersObject
    tapeFlatZigObject := measuredFast.tapeFlatZigObject
    tapeAbiZigObject := measuredFast.tapeAbiZigObject
    zigEntryObject := measuredFast.zigEntryObject
    archiveZig := measuredFast.archiveZig }

/-- The exact R7 literal. These are recorded observations, not a model relation. -/
theorem r7Fast_eq :
    r7Fast =
      { walkObject :=
          "f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0"
        cHelpersObject :=
          "0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5"
        tapeFlatZigObject :=
          "f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620"
        tapeAbiZigObject :=
          "835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966"
        zigEntryObject :=
          "fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368"
        archiveZig :=
          "9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525" } := by
  rfl

/-- R1's recorded walk object is not R7's measured walk object. -/
theorem r1WalkObject_not_r7 : scoredBuild.walkObjectSha ≠ r7Fast.walkObject :=
  r1_r7_objects_differ

/-- R1's recorded archive is not R7's measured archive. -/
theorem r1Archive_not_r7 : scoredBuild.archiveSha ≠ r7Fast.archiveZig := by
  decide

/-- The archive composition: the one replaced object and the four added ones. -/
structure ArchiveComposition where
  replaced : List String
  added : List String
deriving Repr, DecidableEq

/-- The recorded archive composition. -/
def frozenArchiveComposition : ArchiveComposition :=
  { replaced := ["tape_abi.o"]
    added := ["tape_abi_zig.o", "tape_flat_zig.o", "c_helpers.o", "walk_fast.o"] }

/-- The exact archive-composition literal. -/
theorem frozenArchiveComposition_eq :
    frozenArchiveComposition =
      { replaced := ["tape_abi.o"]
        added := ["tape_abi_zig.o", "tape_flat_zig.o", "c_helpers.o", "walk_fast.o"] } := by
  rfl

/-! ## Policy arguments -/

/-- The no-policy wrapper's policy argument (`walkNopol` passes `false`). -/
def nopolPolicyArgument : Bool := false

theorem nopolPolicyArgument_eq : nopolPolicyArgument = false := rfl

/-- The policy wrapper's policy argument (`walkPol` passes `cfg.policy`). -/
def polPolicyArgument : Bool := true

theorem polPolicyArgument_eq : polPolicyArgument = true := rfl

/-! ## R8, consumed and re-exported -/

/-- R8's composed boundary surface, as a proposition. -/
def r8BoundarySurface : Prop :=
  ∀ {a : AdapterInput} {st : Staged}, AdapterPre a → StageRun a (.staged st) →
    StagedBodySafe st → Zjson.ReleaseFast.Boundary.PublicBoundary a st

/-- R8's composed boundary theorem holds. -/
theorem r8BoundarySurface_holds : r8BoundarySurface :=
  fun hpre hrun hsafe => Zjson.ReleaseFast.Boundary.publicBoundary hpre hrun hsafe

/-! ## N2, consumed beside R8 -/

/-- The narrowed boundary surface: `StagedBodyClean` and the named prefilter
soundness replace `StagedBodySafe` as the premise, with the scanning path
exposing the per-entry clean-or-refusal split. R8's `r8BoundarySurface` above
is unchanged; this is the narrowed form N3 promotes. -/
def r8BoundarySurfaceNarrowed : Prop :=
  Zjson.ReleaseFast.Boundary.NarrowedBoundarySurface

/-- The narrowed boundary surface holds. -/
theorem r8BoundarySurfaceNarrowed_holds : r8BoundarySurfaceNarrowed :=
  Zjson.ReleaseFast.Boundary.narrowedBoundarySurface

#print axioms Zjson.ReleaseFast.Public.r8BoundarySurfaceNarrowed_holds

/-- R8's scored entry interface. -/
def r8ScoredInterface : Zjson.ReleaseFast.Pin.ScoredEntryInterface :=
  scoredEntryInterface

/-- R8's release claim. -/
def r8ReleaseClaim : Zjson.ReleaseFast.Release.ReleaseClaim := releaseClaim

/-- R8's assumption register. -/
def r8TrustedCore : Zjson.ReleaseFast.Boundary.TrustedCore :=
  Zjson.ReleaseFast.Boundary.trustedCore

/-! ## N3, consumed beside N2 -/

/-- The composed boundary surface: the narrowed split, with each scan-path
refusal carrying the public refusal pair, and the composed walk's no-abort over
the enlarged domain. -/
def r8ComposedBoundarySurface : Prop :=
  Zjson.ReleaseFast.Boundary.ComposedBoundarySurface

/-- The composed boundary surface holds. -/
theorem r8ComposedBoundarySurface_holds : r8ComposedBoundarySurface :=
  Zjson.ReleaseFast.Boundary.composedBoundary

#print axioms Zjson.ReleaseFast.Public.r8ComposedBoundarySurface_holds

/-- The N3 release record: the composed surface beside the narrowed surface, the
stock-Zig compiler assumption, the scored entry chain, the scored build and R7's
measured objects. -/
theorem r8PolicyBoundaryRelease :
    r8ComposedBoundarySurface ∧
    Zjson.ReleaseFast.Boundary.NarrowedBoundarySurface ∧
    Zjson.ReleaseFast.Boundary.TrustedRow.safety
      Zjson.ReleaseFast.Safety.BoundaryItem.stockZigTranscription ∈
      Zjson.ReleaseFast.Boundary.trustedRows ∧
    frozenEntryChain =
      { leanExtern := "leanllvm_json_tape_native"
        producer := "leanllvm_json_tape_flat_zig"
        walks := ["leanllvm_json_zig_walk_val_nopol",
                  "leanllvm_json_zig_walk_val_pol",
                  "leanllvm_json_zig_walk_empty"] } ∧
    frozenBuild =
      { walkFlags :=
          "build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json"
        cFlags :=
          "-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json"
        adapterFlags :=
          "-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1"
        stagingDefines :=
          ["-DFLAT_INLINE_S1=1", "-DFLAT_ESCLIST_GATE=1", "-DFLAT_ASCII_UTF8_SKIP=1",
           "-DFLAT_EMIT_AUTO=1", "-DFLAT_EMPTY_WALK=1"]
        walkDefines :=
          ["-DFLAT_VALIDATE_ONLY=1", "-DFLAT_BODYVAL_TABLE=1", "-DFLAT_PADDED_BASE=1",
           "-DFLAT_FAST_NUM=1"]
        maxInput := 1048576
        maxDepth := 128
        maxTokens := 1048576 } ∧
    r7Fast =
      { walkObject :=
          "f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0"
        cHelpersObject :=
          "0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5"
        tapeFlatZigObject :=
          "f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620"
        tapeAbiZigObject :=
          "835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966"
        zigEntryObject :=
          "fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368"
        archiveZig :=
          "9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525" } :=
  ⟨r8ComposedBoundarySurface_holds,
   Zjson.ReleaseFast.Boundary.narrowedBoundarySurface,
   Zjson.ReleaseFast.Boundary.trustedRows_complete
     (Zjson.ReleaseFast.Boundary.TrustedRow.safety
       Zjson.ReleaseFast.Safety.BoundaryItem.stockZigTranscription),
   frozenEntryChain_eq, frozenBuild_eq, r7Fast_eq⟩

#print axioms Zjson.ReleaseFast.Public.r8PolicyBoundaryRelease

end Zjson.ReleaseFast.Public
