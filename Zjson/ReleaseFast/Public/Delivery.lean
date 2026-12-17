/-
# Public delivery: tested executable, ownership, residuals and non-claims

The entry-level trust record. `TestedExecutable` records the frozen entry chain,
build, R7 objects, archive composition, helper symbols and source pin;
`RuntimeOwnership` the adapter's ownership facts and the five helper labels;
`ResidualCAssumptions` the residual C and runtime register with its
undefined-symbol gate; `EntryContract` names the two premises of the conditional
target against the pin's external assumptions; `DeliveryRecord` bundles them
with `NativeEntryContracts → publicTarget`; and `DeliveryNonClaim` states what
is not related, measured or claimed.
-/
import Zjson.ReleaseFast.Public.Target
import Zjson.ReleaseFast.Public.Freeze
import Zjson.ReleaseFast.Public.Output
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Release.Claim
import Zjson.ReleaseFast.Safety.Boundary
import Zjson.ReleaseFast.Pin.Entry
import Zjson.Externs.Basic
import LeanLLVM.JSON.Parse

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Externs
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Release
open Zjson.ReleaseFast.Safety

/-! ## The tested executable identity -/

/-- The tested executable's recorded identity: the frozen entry chain and build
record, the R7 object set and archive composition, the five linked helper
symbols, and the pinned source identity. Recorded observations, not a relation to
the Lean model. -/
structure TestedExecutable : Prop where
  entryChain : frozenEntryChain.walks = scoredExports.map (fun e => e.symbol)
  entryChainLiteral : frozenEntryChain =
    { leanExtern := "leanllvm_json_tape_native"
      producer := "leanllvm_json_tape_flat_zig"
      walks := ["leanllvm_json_zig_walk_val_nopol",
                "leanllvm_json_zig_walk_val_pol",
                "leanllvm_json_zig_walk_empty"] }
  buildFlags : frozenBuild.walkFlags = scoredWalkFlags
  buildDefines : frozenBuild.stagingDefines.length = 5 ∧
    frozenBuild.walkDefines.length = 4
  limits : Limits.default =
    { maxInput := 1048576, maxDepth := 128, maxTokens := 1048576 }
  capacity : Limits.default.maxTokens = Limits.default.maxInput
  abiSelection : abiSelection = "-DTAPE_ABI_ZIG=1"
  noFallback : scoredCallTraceHasFallback = false
  objects : r7Fast =
    { walkObject := "f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0"
      cHelpersObject := "0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5"
      tapeFlatZigObject := "f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620"
      tapeAbiZigObject := "835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966"
      zigEntryObject := "fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368"
      archiveZig := "9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525" }
  r1WalkDistinct : scoredBuild.walkObjectSha ≠ r7Fast.walkObject
  r1ArchiveDistinct : scoredBuild.archiveSha ≠ r7Fast.archiveZig
  archive : frozenArchiveComposition =
    { replaced := ["tape_abi.o"]
      added := ["tape_abi_zig.o", "tape_flat_zig.o", "c_helpers.o", "walk_fast.o"] }
  helpers : helperSymbols =
    ["llzig_string_body", "llzig_gap_recover", "llzig_body_scan",
     "llzig_source_offset", "llzig_validate_body"]
  helperCount : helperSignatureTable.length = 5
  pinWf : scoredSourcePin.wf = true
  reference : scoredSourcePin.theoremReference =
    "dcfcb07491d200cde9179b59e044a0f49a3db722"

theorem testedExecutable : TestedExecutable :=
  { entryChain := frozenEntryChain_walks
    entryChainLiteral := frozenEntryChain_eq
    buildFlags := rfl
    buildDefines := frozenBuild_defines
    limits := limitsDefault_eq
    capacity := limitsCapacity
    abiSelection := abiSelection_eq
    noFallback := noRuntimeFallback
    objects := r7Fast_eq
    r1WalkDistinct := r1WalkObject_not_r7
    r1ArchiveDistinct := r1Archive_not_r7
    archive := frozenArchiveComposition_eq
    helpers := helperSymbols_eq
    helperCount := helperSignatureTable_length
    pinWf := scoredSourcePin_wf
    reference := scoredSourcePin_reference }

/-- The identity is one record: entry chain, build, measured archive, helpers and
pin. -/
theorem testedExecutable_reachesPinned :
    frozenEntryChain.walks = scoredExports.map (fun e => e.symbol) ∧
      frozenBuild.walkFlags = scoredWalkFlags ∧
      r7Fast.archiveZig = measuredFast.archiveZig ∧
      helperSymbols =
        ["llzig_string_body", "llzig_gap_recover", "llzig_body_scan",
         "llzig_source_offset", "llzig_validate_body"] ∧
      scoredSourcePin.wf = true :=
  ⟨frozenEntryChain_walks, rfl, rfl, helperSymbols_eq, scoredSourcePin_wf⟩

/-- The stock-compiler premise the tested executable's identity rests on: the
pinned source is compiled to the recorded objects by the pinned stock Zig. -/
theorem testedExecutable_compilerFidelity :
    ExternalAssumption.zigCompilerFidelity ∈ externalAssumptions := by decide

/-! ## Runtime ownership and the helper labels -/

/-- One recorded ownership fact and the pin's assumption that carries it. -/
structure OwnershipRow where
  fact : String
  assumption : ExternalAssumption
deriving Repr, DecidableEq

/-- The adapter's documented ownership facts, each carried by the pin's
`abiObjectLayout` assumption. -/
def ownershipRows : List OwnershipRow :=
  [ { fact := "the input bytes are owned by the runtime for the call's duration and released by the adapter after it", assumption := .abiObjectLayout }
  , { fact := "the returned object is owned by the caller and its records are the object's tail", assumption := .abiObjectLayout }
  , { fact := "a staging allocation failure panics the runtime in the adapter rather than becoming a parse outcome", assumption := .abiObjectLayout }
  , { fact := "the input bound refuses an input at or above 2^30 bytes before a record span can truncate", assumption := .abiObjectLayout } ]

theorem ownershipRows_named :
    ownershipRows.all (fun r => decide (r.fact ≠ "")) = true := by decide

theorem ownershipRows_external :
    ownershipRows.all (fun r => decide (r.assumption ∈ externalAssumptions)) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- The five linked helpers record no allocation, no I/O and no abort inside
their preconditions, a trusted body label, and their alias labels: four declare
disjoint pointers, and one records a read-only body with no output cells. -/
theorem helpers_pure :
    externDecls.all (fun d => d.fault.allocates = false && d.fault.io = false &&
      d.fault.aborts = false) = true := by decide

set_option maxRecDepth 1000000 in
theorem helpers_alias_recorded :
    externDecls.map (fun d => d.aliasDisjoint) = [true, true, true, false, true] := by
  decide

set_option maxRecDepth 1000000 in
theorem helpers_trusted : externDecls.all (fun d => d.bodyStatus = .trusted) = true := by
  decide

theorem helpers_external :
    ExternalAssumption.externContracts ∈ externalAssumptions := by decide

structure RuntimeOwnership : Prop where
  named : ownershipRows.all (fun r => decide (r.fact ≠ "")) = true
  external : ownershipRows.all (fun r => decide (r.assumption ∈ externalAssumptions)) = true
  pure : externDecls.all (fun d => d.fault.allocates = false && d.fault.io = false &&
    d.fault.aborts = false) = true
  aliasRecorded : externDecls.map (fun d => d.aliasDisjoint) = [true, true, true, false, true]
  trusted : externDecls.all (fun d => d.bodyStatus = .trusted) = true
  contracts : ExternalAssumption.externContracts ∈ externalAssumptions

theorem runtimeOwnership : RuntimeOwnership :=
  { named := ownershipRows_named
    external := ownershipRows_external
    pure := helpers_pure
    aliasRecorded := helpers_alias_recorded
    trusted := helpers_trusted
    contracts := helpers_external }

/-! ## Residual C and runtime assumptions -/

/-- One residual C or runtime assumption, the pin assumption that carries it if
any, and its source. -/
structure ResidualRow where
  fact : String
  assumption : Option ExternalAssumption
  source : String
deriving Repr, DecidableEq

/-- The residual assumptions the entry does not cross. -/
def residualRows : List ResidualRow :=
  [ { fact := "the C allocator behind the runtime's byte-array allocation meets the runtime's allocation contract", assumption := none, source := "Lean runtime allocation" }
  , { fact := "memcpy, memset and memmove behave as the C library specifies on their ranges", assumption := none, source := "C library; undefined-symbol gate" }
  , { fact := "a failed allocation panics through the runtime rather than returning a parse outcome", assumption := some .abiObjectLayout, source := "tape_abi.c allocation branch" }
  , { fact := "__tls_get_addr, getauxval and _DYNAMIC resolve through the pinned dynamic loader", assumption := none, source := "pinned dynamic loader; undefined-symbol gate" }
  , { fact := "the Lean runtime's byte-array header, size and ownership fields are as the adapter reads them", assumption := some .abiObjectLayout, source := "ParseNative ABI record" }
  , { fact := "the C compiler's layout and padding of the adapter arguments and the record header are the x86-64 System V layout", assumption := some .abiObjectLayout, source := "x86-64 System V; Externs.Scalar" } ]

set_option maxRecDepth 1000000 in
theorem residualRows_named :
    residualRows.all (fun r => decide (r.fact ≠ "") && decide (r.source ≠ "")) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem residualRows_mapped :
    residualRows.all (fun r => match r.assumption with
      | some a => decide (a ∈ externalAssumptions)
      | none => true) = true := by
  decide

/-- The residual register: every row is named, every carried assumption is the
pin's, and the undefined-symbol gate is the recorded one. -/
structure ResidualCAssumptions : Prop where
  named : residualRows.all (fun r => decide (r.fact ≠ "") && decide (r.source ≠ "")) = true
  mapped : residualRows.all (fun r => match r.assumption with
    | some a => decide (a ∈ externalAssumptions)
    | none => true) = true
  gate : undefinedSymbolGate =
    "^(llzig_[A-Za-z0-9_]+|memcpy|memset|memmove|abort|write|getauxval|__tls_get_addr|_DYNAMIC|__stack_chk_fail)$"

theorem residualCAssumptions : ResidualCAssumptions :=
  { named := residualRows_named
    mapped := residualRows_mapped
    gate := undefinedSymbolGate_recorded }

/-! ## The entry contracts named against the pin -/

/-- The two contract families the public target rests on. -/
inductive EntryContract where
  | statusWord
  | recordWords
deriving Repr, DecidableEq

def EntryContract.statement : EntryContract → String
  | .statusWord =>
      "the producer's header status word is zero exactly when the reference parser accepts"
  | .recordWords =>
      "on a successful reference parse the returned object is the 16-byte header plus one 8-byte record per token, and the records in order decode to the reference's token list and are its packed words"

def EntryContract.assumption : EntryContract → ExternalAssumption
  | .statusWord => .nativeDecisionAgreement
  | .recordWords => .abiObjectLayout

def entryContracts : List EntryContract := [.statusWord, .recordWords]

set_option maxRecDepth 1000000 in
theorem entryContracts_named :
    entryContracts.all (fun c => decide (c.statement ≠ "")) = true := by decide

theorem entryContracts_pinned :
    entryContracts.all (fun c => decide (c.assumption ∈ externalAssumptions)) = true := by
  decide

theorem entryContracts_statements :
    entryContracts.map EntryContract.statement =
      [ "the producer's header status word is zero exactly when the reference parser accepts"
      , "on a successful reference parse the returned object is the 16-byte header plus one 8-byte record per token, and the records in order decode to the reference's token list and are its packed words" ] := by
  rfl

/-! ## The delivery record -/

/-- The tested executable's trust record: the recorded identity, the release
claim, the safety boundary register, runtime ownership, the residual C
assumptions, the two entry contracts named, the stock-compiler premise, and the
conditional public target. -/
structure DeliveryRecord : Prop where
  tested : TestedExecutable
  release : ReleaseClaim
  safety : BoundaryRecord
  runtime : RuntimeOwnership
  residual : ResidualCAssumptions
  contractsNamed : entryContracts.all (fun c => decide (c.statement ≠ "")) = true
  contractsPinned : entryContracts.all (fun c => decide (c.assumption ∈ externalAssumptions)) = true
  compilerFidelity : ExternalAssumption.zigCompilerFidelity ∈ externalAssumptions
  targetOfContracts : NativeEntryContracts → publicTarget

theorem deliveryRecord : DeliveryRecord :=
  { tested := testedExecutable
    release := releaseClaim
    safety := boundaryRecord
    runtime := runtimeOwnership
    residual := residualCAssumptions
    contractsNamed := entryContracts_named
    contractsPinned := entryContracts_pinned
    compilerFidelity := testedExecutable_compilerFidelity
    targetOfContracts := publicTarget_of_native }

/-- The public target follows from the delivery record and the two entry
contracts. This claims no end-to-end benchmark; the executable build and the
public-entry differential are recorded in
`Zjson/ReleaseFast/Differential/PUBLIC-RECORD.md`. -/
theorem publicTarget_of_delivery (d : DeliveryRecord) (h : NativeEntryContracts) :
    publicTarget := d.targetOfContracts h

/-! ## Non-claims -/

/-- The entry's non-claims: what this record does not relate, measure or
claim. -/
inductive DeliveryNonClaim where
  | noCompiledObjectRelation
  | noZigLoweringTheorem
  | noAdapterMemoryIdentity
  | noEndToEndBenchmark
deriving Repr, DecidableEq

def DeliveryNonClaim.statement : DeliveryNonClaim → String
  | .noCompiledObjectRelation =>
      "no theorem relates the model or the ABI record to a compiled C object's memory and registers"
  | .noZigLoweringTheorem =>
      "no theorem relates the pinned source to the Zig compiler's lowering"
  | .noAdapterMemoryIdentity =>
      "no theorem identifies the model-side adapter rendering with the compiled adapter's opaque exposure"
  | .noEndToEndBenchmark =>
      "no end-to-end benchmark of the public Lean call is measured"

def deliveryNonClaims : List DeliveryNonClaim :=
  [.noCompiledObjectRelation, .noZigLoweringTheorem, .noAdapterMemoryIdentity,
   .noEndToEndBenchmark]

theorem deliveryNonClaims_complete (c : DeliveryNonClaim) :
    c ∈ deliveryNonClaims := by
  cases c <;> decide

set_option maxRecDepth 1000000 in
theorem deliveryNonClaims_named :
    deliveryNonClaims.all (fun c => decide (c.statement ≠ "")) = true := by
  decide

theorem deliveryNonClaims_statements :
    deliveryNonClaims.map DeliveryNonClaim.statement =
      [ "no theorem relates the model or the ABI record to a compiled C object's memory and registers"
      , "no theorem relates the pinned source to the Zig compiler's lowering"
      , "no theorem identifies the model-side adapter rendering with the compiled adapter's opaque exposure"
      , "no end-to-end benchmark of the public Lean call is measured" ] := by
  rfl

/-- The remaining open measurement item is named, and this record claims it
not. -/
theorem deliveryNonClaims_openItems :
    .noEndToEndBenchmark ∈ deliveryNonClaims := by decide

/-! ## The bridge on the delivery path -/

/-- The entry contracts, the public target and the bridge's pinned register,
bundled so the target is reachable through the delivery record rather than only
by importing the entry module. -/
structure BridgeDelivery : Prop where
  contracts : NativeEntryContracts
  target : publicTarget
  pinned : bridgeFields.all (fun f => decide (f.assumption ∈ externalAssumptions)) = true

/-- The bridge's delivery bundle. -/
theorem bridgeDelivery (B : NativeEntryBridge) : BridgeDelivery :=
  { contracts := nativeEntryContracts_of_bridge B
    target := publicTarget_of_bridge B
    pinned := bridgeFields_pinned }

/-- The public target through the delivery record and the bridge's contracts. -/
theorem deliveryRecord_bridge (d : DeliveryRecord) (B : NativeEntryBridge) : publicTarget :=
  d.targetOfContracts (nativeEntryContracts_of_bridge B)

/-! ## Axiom census -/

#print axioms bridgeDelivery
#print axioms deliveryRecord_bridge
#print axioms testedExecutable
#print axioms testedExecutable_reachesPinned
#print axioms testedExecutable_compilerFidelity
#print axioms ownershipRows_named
#print axioms ownershipRows_external
#print axioms helpers_pure
#print axioms helpers_alias_recorded
#print axioms helpers_trusted
#print axioms helpers_external
#print axioms runtimeOwnership
#print axioms residualRows_named
#print axioms residualRows_mapped
#print axioms residualCAssumptions
#print axioms entryContracts_named
#print axioms entryContracts_pinned
#print axioms entryContracts_statements
#print axioms deliveryRecord
#print axioms publicTarget_of_delivery
#print axioms deliveryNonClaims_complete
#print axioms deliveryNonClaims_named
#print axioms deliveryNonClaims_statements
#print axioms deliveryNonClaims_openItems

end Zjson.ReleaseFast.Public
