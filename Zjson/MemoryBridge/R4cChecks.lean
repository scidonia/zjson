/-
R4c obligation ledger, witnesses and axiom census.

The item reduces the builder/input/parser source wall manifest by
source-encoding and denoting three builder scalar slices, corrects the six
adapter-parity-shifted `zigolean_json_ext.zig` wall ranges, and advances the
multiplicity-aware dict and raw-payload/release bridge.  The manifest has
closed forty-seven pinned builder rows: seven whose source-level contracts
live in `BuilderSourceContracts`, four refcount-lane rows whose contracts live
in `RefcountLane`, six source contracts in `Utf8Strict`, `ListOwnership`,
`DictOwnership`, `ReleaseInline` and `FusedSourceContracts`, nine rows in
`UnicodeSourceContracts` and `FusedControlContracts`, the three Fused key-cache
rows in `FusedCacheContracts`, the `KeyCache` aggregate row in
`KeyCacheClosure`, six `zigolean_json_ext.zig` rows in
`JsonExtSourceContracts`, five fused-builder method rows in
`FusedDomContracts`, the two fused-builder teardown rows in
`FusedDomEndContracts` and `FusedDomDeinitContracts`, and the three builder
byte-conversion rows `newBigInt`, `newFloatLexeme` and `newUtf8String` in
`BuilderByteSourceContracts`; `FusedExtSourceContracts`
records a conditional ABI/call contract for `zigolean_tiny_materialize`, and
`BuilderSourceWalls/TinyRunClosure.lean` closes that final row with complete
tiny-builder source semantics, ownership/lifetime obligations and concrete
accepting witnesses, recording it in `closedBuilderTinyMaterializeWalls` and
emptying the 13-feature residual census.  The manifest records 0 remaining
source walls.  Residual walls are recorded explicitly in `r4cObligations` below.
-/
import Zjson.MemoryBridge.R4bChecks
import Zjson.MemoryBridge.DictMultiplicity
import Zjson.MemoryBridge.RawPayloadBridge
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.BuilderByteSourceContracts
import Zjson.MemoryBridge.RefcountLane
import Zjson.MemoryBridge.ReleaseInline
import Zjson.MemoryBridge.Utf8Strict
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.FusedControlContracts
import Zjson.MemoryBridge.FusedCacheContracts
import Zjson.MemoryBridge.JsonExtSourceContracts
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.MemoryBridge.FusedDomEndContracts
import Zjson.MemoryBridge.FusedDomDeinitContracts
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.ShippedFaultFreedom
import Zjson.CPython.ApiChecks
import Zjson.Theory.ZigSubset.SourceClosure.BuilderScalars
import Zjson.Theory.ZigSubset.SourceClosure.Checks

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.MemoryBridge
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

def r4cObligations : List R4bObligation :=
  [ ⟨"R4c-SRC-1", "sourceClosure", "proved",
      "SourceClosure.BuilderScalars: utf8SeqLen, utf8SeqCp, unicodeWidth pinned, encoded, guarded, wf and denoted"⟩
  , ⟨"R4c-SRC-2", "sourceWalls", "proved",
      "historical: BuilderSourceWalls.builderInputWalls 50 -> 47 rows and six json_ext ranges corrected to current source; current wall state is recorded in R4c-SRC-3 and R4c-WALL-3"⟩
  , ⟨"R4c-DICT-1", "dictOwnership", "proved",
      "DictMultiplicity.dictInsert_multiSafe / knownHashSetItem_contract_multiSafe / knownHash_err_multiSafe"⟩
  , ⟨"R4c-DICT-2", "refcounts", "proved",
      "DictMultiplicity.dictSource_pair_success_multiSafe / dictSource_pair_failure_multiSafe use decRefOne/releaseOne occurrence counts"⟩
  , ⟨"R4c-DICT-3", "dictOwnership", "proved",
      "DictMultiplicity.dictReplace_multiSafe / knownHashSetItem_replace_multiSafe / dictSource_pair_replace_multiSafe / DictMultiPairSuccess / DictMultiPairFailure / dictSourceLoop_ok_multiSafe / dictSourceLoop_fail_multiSafe: duplicate-key replace and frame-based pair-loop composition under Invocation.MultiSafe"⟩
  , ⟨"R4c-SRC-3", "sourceClosure", "proved",
      "BuilderSourceContracts holds 36 exact source pins (20 historical plus 16 Unicode writers, Fused control rows and their capacity/entry facts); UnicodeSourceContracts and FusedControlContracts close newAsciiString, newUnicodeKnown, newUnicodeFromCodes, Fused.init, Fused.cacheUsable, Fused.begin, Fused.beginArray, Fused.buildList and Fused.buildDict; FusedCacheContracts pins six key-cache source slices and closes Fused.findKey, Fused.rememberKey and Fused.keyCache over KeyCacheState and the local allocator; FusedDomContracts pins six method source slices and closes Fused.ensure, Fused.pushBuilt, Fused.reserve, Fused.pushCached and Fused.push; FusedDomEndContracts pins the Fused.end and soft-build slices and closes Fused.end; FusedDomDeinitContracts pins Fused.deinit, freeSlice and Scratch.deinit and closes Fused.deinit; JsonExtSourceContracts pins twelve source slices, checks the SourceSlices docView/fusedLoads hashes, derives the Py_buffer layout, and closes Py_buffer, raiseFusedFailure, isSubtype, docView, fusedLoads and zigolean_fused_materialize; FusedExtSourceContracts pins six slices and records the conditional ABI/call contract for zigolean_tiny_materialize; BuilderSourceWalls/TinyRunClosure.lean discharges complete tiny-builder source semantics, ownership/lifetime obligations and concrete accepting witnesses (tinyBuilderWall_closed), closing zigolean_tiny_materialize and recording it in closedBuilderTinyMaterializeWalls; BuilderByteSourceContracts re-asserts the four pinned source coordinates (cString/newBigInt/newFloatLexeme/newUtf8String), states M1-backed source byte contracts with fault exhaustion, oracle slice provenance and ownership, and instantiates concrete M1-backed witnesses, closing newBigInt, newFloatLexeme and newUtf8String (closedBuilderByteConstructorWalls); KeyCache is closed by KeyCacheSourceContracts/KeyCacheClosure over the supplied x86-64 layout fact, document-relative pointer codec, byte-level invariant, operation/deinit simulations and concrete M1 witnesses; builderInputWallZ0Features is the empty residual census"⟩
  , ⟨"R4c-LANE-1", "sourceClosure", "proved",
      "RefcountLane.retainCachedLane_of_lt / retainCachedLane_at_max / retainCached_lane_multiSafe / newNone_source_lane / newTrue_source_lane / newFalse_source_lane: pinned low-32-bit lane add, alias cast, conditional store and immortal saturation correspond to Invocation.retainCachedModel under MultiSafe; closedBuilderSourceWalls records the four closed rows"⟩
  , ⟨"R4c-FF-1", "inputBuffer", "proved",
      "ShippedFaultFreedom.inputCell_not_freeable / staticEmpty_not_freeable / docView_success_span_readable / docView_release_once / fusedBoundary_span_readable / fusedBoundary_fault_free / imageOps_c3_bridge / imageOps_fusedBoundary_fault_free / releaseOneAll_no_double_release / bytesSink_cleanup_release_once: loads boundary preserves cells and non-freeability, gives only readable spans, releases each acquired buffer borrow once; the concrete imageOps satisfies InputOps.Admissible and its definitionally equivalent C3StrengthenedPostClauses clause list (N4-FF1/N4-FF2 are closed by the exact canonical-pointer bytes/Unicode C3 span posts and image realizations; N4-FF3 is closed by BufferTokenProvenance under the unique-token contract precondition)"⟩
  , ⟨"R4c-PAYLOAD-1", "inputBuffer", "proved",
      "RawPayloadBridge: PayloadSource, Mem.ofRawPayload, WF, concrete bytearray query contracts, descriptor-aware memoryview getBuffer acquisition with derived canonical pointer rawRepr, cell-image release correspondence under active-export survival, and exact single-record token release under the unique-token contract precondition; BufferProtocolChecks supplies the concrete bytearray/memoryview/length/refusal/release/mutability/resize/last-reference/ExportSurvival witnesses"⟩
  , ⟨"R4c-WALL-1", "dictOwnership", "proved",
      "closed by R4c-DICT-3: dictReplace, duplicate-key pair and the MultiSafe loop frame composition are proved; concrete iteration-to-frame instantiation remains caller-supplied exactly as in DictRefs Safe and is not asserted for a concrete heap-content loop"⟩
  , ⟨"R4c-WALL-2", "inputBuffer", "proved",
      "rawPayloadResidualWalls is empty. lastReferenceRelease is closed by Invocation.ExportSurvival in C3Model.ImageInvariant, rawPayload_release_contract with RawPayloadCellImage, rawPayloadCellImage_cells and ofInvocationBuffers_releaseBufferToken_eq (release preserves the view cell under active-export survival; C3Model.releaseOne_erases_cell_wall remains a counterexample outside ImageInvariant); arbitraryC3Pointer is closed by Ptr.bufferPtr/Ptr.rawRepr_bufferPtr, C3Model.getBufferPostOk_realization deriving Ptr.rawRepr acq.ptr = d.ptr, and RawPayloadBridge.rawPayload_getBuffer_realization; R4bChecks.witness_c3_payload_bridge and witness_imageOpsWith_memoryView_slice instantiate the descriptor. arbitraryC3Token remains closed by the unique-token contract precondition and BufferTokenProvenance; the two earlier rows remain closed (Mem.ofInvocationBuffers / payload_BufferLength / BufferLength_exact and C3Walls exact bytearray/buffer contracts)"⟩
  , ⟨"R4c-WALL-3", "sourceWalls", "proved",
      "BuilderSourceWalls.builderInputWalls reduced from 47 to 40 by the seven BuilderSourceContracts rows, to 36 by the four RefcountLane rows, to 30 by the six builder source contracts, to 21 by the nine UnicodeSourceContracts/FusedControlContracts rows (newAsciiString, newUnicodeKnown, newUnicodeFromCodes, Fused.init, Fused.cacheUsable, Fused.begin, Fused.beginArray, Fused.buildList, Fused.buildDict), to 18 by FusedCacheContracts (Fused.findKey, Fused.rememberKey, Fused.keyCache), to 12 by JsonExtSourceContracts (Py_buffer, raiseFusedFailure, isSubtype, docView, fusedLoads, zigolean_fused_materialize), to 7 by FusedDomContracts (Fused.ensure, Fused.pushBuilt, Fused.reserve, Fused.pushCached, Fused.push), to 5 by FusedDomEndContracts and FusedDomDeinitContracts (Fused.end, Fused.deinit), to 2 by BuilderByteSourceContracts (newBigInt, newFloatLexeme, newUtf8String), and to 0 by BuilderSourceWalls/TinyRunClosure.lean (zigolean_tiny_materialize closed, recorded in closedBuilderTinyMaterializeWalls); KeyCache is closed by KeyCacheSourceContracts/KeyCacheClosure; builderInputWalls is empty and builderInputWallZ0Features is the empty census"⟩
  , ⟨"R4c-SRC-4", "sourceClosure", "proved",
      "Utf8Strict.utf8StepStrict_contract / utf8StepStrict_read_contract / scanUtf8Body_contract / scanUtf8Body_read_contract, ListOwnership.newListFromRefs_contract, DictOwnership.newDictFromRefs_contract, ReleaseInline.release_inline_contract, FusedSourceContracts.Fused_releaseRange_contract / Fused_finishValue_contract, UnicodeSourceContracts.newAsciiString_contract / newUnicodeKnown_contract / newUnicodeFromCodes_contract, FusedControlContracts.Fused_init_contract / Fused_cacheUsable_contract / Fused_begin_contract / Fused_beginArray_contract / Fused_buildList_contract / Fused_buildDict_contract, FusedCacheContracts.Fused_findKey_contract / Fused_keyCache_contract / Fused_rememberKey_contract, JsonExtSourceContracts.py_buffer_layout_contract / Py_buffer_contract / raiseFusedFailure_contract / isSubtype_contract / docView_source_contract / docView_source_span_readable / docView_source_release_once / fusedLoads_contract / fused_materialize_abi_match / zigolean_fused_materialize_contract, FusedExtSourceContracts.zigolean_tiny_materialize_contract, BuilderByteSourceContracts.newBigInt_source_contract / newFloatLexeme_source_contract / newUtf8String_source_contract: exact source pins and conditional ABI/call contract over the explicit TinyMaterializeOps.Admissible boundary; the zigolean_tiny_materialize row is closed by BuilderSourceWalls/TinyRunClosure.lean (builderInputWalls = [], closedBuilderTinyMaterializeWalls records the row)"⟩
  , ⟨"R4c-SRC-5", "sourceClosure", "proved",
      "FusedDomContracts pins the six fused-builder method source slices and closes Fused.ensure, Fused.pushBuilt, Fused.reserve, Fused.pushCached and Fused.push with source-branch denotations, memory/reference/ownership contracts and non-vacuity witnesses over FusedDomState/FusedDomInv"⟩
  , ⟨"R4c-SRC-6", "sourceClosure", "proved",
      "FusedDomEndContracts.Fused_end_contract and FusedDomDeinitContracts.Fused_deinit_contract pin the Fused.end, soft-build, deinit, freeSlice and Scratch.deinit slices and close Fused.end and Fused.deinit with source-branch denotations, ownership/lifetime contracts and non-vacuity witnesses; KeyCache is closed by KeyCacheClosure over the supplied x86-64 layout fact, document-relative pointer codec, byte-level invariant, allocation/findKey/rememberKey/deinit simulations and concrete M1 witnesses"⟩
  , ⟨"R4c-WALL-4", "sourceWalls", "proved",
      "builderInputWalls has 0 rows: the former zigolean_tiny_materialize row is closed by BuilderSourceWalls/TinyRunClosure.lean and recorded in closedBuilderTinyMaterializeWalls; builderInputWallZ0Features is empty; BuilderByteSourceContracts closes newBigInt, newFloatLexeme and newUtf8String with exact source pins, source-level byte contracts and concrete M1-backed witnesses; KeyCacheSourceContracts/KeyCacheClosure close the KeyCache aggregate row; rawPayloadResidualWalls is empty (lastReferenceRelease and arbitraryC3Pointer closed, arbitraryC3Token closed by the unique-token contract and BufferTokenProvenance); the shipped tiny-builder body has no residual parser-manifest row"⟩ ]

theorem r4cObligation_ids_distinct :
    (r4cObligations.map (fun o => o.id)).Nodup := by decide

theorem witness_source_wall_count_12 :
    builderInputWalls.length = 0 ∧
      builderInputWalls.all (fun w => w.startLine ≤ w.endLine) = true := by
  refine ⟨builderInputWalls_count, ?_⟩
  decide

theorem witness_builder_source_contracts_closed :
    builderInputWalls.length = 0 ∧
      builderSourceSliceTexts.length = 36 ∧
      closedBuilderOwnershipWalls.length = 6 ∧
      closedBuilderUnicodeControlWalls.length = 9 ∧
      closedBuilderCacheWalls.length = 3 ∧
      closedBuilderKeyCacheLayoutWalls.length = 1 ∧
      closedBuilderJsonExtWalls.length = 6 ∧
      closedBuilderDomFusedWalls.length = 7 ∧
      closedBuilderByteConstructorWalls.length = 3 ∧
      builderInputWallZ0Features.length = 0 ∧
      closedBuilderOwnershipWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true ∧
      closedBuilderUnicodeControlWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true ∧
      closedBuilderCacheWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true ∧
      closedBuilderKeyCacheLayoutWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true ∧
      closedBuilderJsonExtWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true ∧
      closedBuilderDomFusedWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true ∧
      closedBuilderByteConstructorWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true := by
  refine ⟨builderInputWalls_count, by decide, closedBuilderOwnershipWalls_count,
    closedBuilderUnicodeControlWalls_count, closedBuilderCacheWalls_count,
    closedBuilderKeyCacheLayoutWalls_count,
    closedBuilderJsonExtWalls_count, closedBuilderDomFusedWalls_count,
    closedBuilderByteConstructorWalls_count,
    builderInputWallZ0Features_count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem witness_dict_insert_duplicate :
    let s : Invocation := (sampleInvocation.acquire 1).acquire 1
    Invocation.MultiSafe sampleSingletons s ∧
      Invocation.MultiSafe sampleSingletons (s.dictInsert 7 3 6) :=
  witness_dictInsert_multiSafe_duplicate

@[reducible] def dictReplaceWitnessHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .dict [(4, 6)], refcnt := 1, immortal := false }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] }, refcnt := 1, immortal := false }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x76] }, refcnt := 2, immortal := false }) ]

@[reducible] def dictReplaceWitness : Invocation :=
  { heap := dictReplaceWitnessHeap, owned := [3], borrowed := [], err := none }

theorem witness_dictReplace_base :
    Invocation.MultiSafe sampleSingletons dictReplaceWitness := by decide

theorem witness_dict_replace_multiSafe :
    Invocation.MultiSafe sampleSingletons
      (dictReplaceWitness.dictReplace 3 4 5) := by
  have hd : dictReplaceWitness.heap.lookup 3 =
      some { obj := .dict [(4, 6)], refcnt := 1, immortal := false } := by
    simp [dictReplaceWitness, dictReplaceWitnessHeap, Heap.lookup]
  have hc : ({ obj := .dict [(4, 6)], refcnt := 1, immortal := false } : HeapObject).obj =
      .dict [(4, 6)] := rfl
  have hv : dictReplaceWitness.heap.live 5 = true := by
    simp [dictReplaceWitness, dictReplaceWitnessHeap, Heap.live, Heap.lookup]
  have hnot : (6 : ObjId) ≠ 3 := by decide
  have hbor : (6 : ObjId) ∉ dictReplaceWitness.borrowed := by
    simp [dictReplaceWitness]
  have herr : (6 : ObjId) ∉ dictReplaceWitness.errRefs := by
    simp [dictReplaceWitness, Invocation.errRefs]
  exact dictReplace_multiSafe (S := sampleSingletons) (s := dictReplaceWitness)
    (d := 3) (k := 4) (v := 5) (es := [(4, 6)]) (es' := [(4, 5)]) (old := 6)
    (c := { obj := .dict [(4, 6)], refcnt := 1, immortal := false })
    witness_dictReplace_base hd hc (by decide) hv hnot hbor herr

theorem witness_builder_source_contracts :
    builderSourceSliceTexts.length = 36 ∧
      builderInputWallZ0Features.length = 0 ∧
      (builderInputWallZ0Features.map Prod.fst) =
        builderInputWalls.map (fun w => w.symbol) := by
  refine ⟨by decide, builderInputWallZ0Features_count, ?_⟩
  exact builderInputWallZ0Features_cover

theorem witness_keyCache_layout_closed :
    builderInputWalls.length = 0 ∧
      closedBuilderKeyCacheLayoutWalls.length = 1 ∧
      closedBuilderKeyCacheLayoutWalls.all
        (fun s => builderInputWalls.all (fun w => w.symbol ≠ s)) = true := by
  refine ⟨builderInputWalls_count, closedBuilderKeyCacheLayoutWalls_count, ?_⟩
  decide

@[reducible] def rawReleaseWitnessHeap : Heap :=
  sampleHeap ++
    [(9, { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 2,
           immortal := false })]

@[reducible] def rawReleaseWitnessDescriptor : BufferDescriptor :=
  { dataOwner := 9, offset := 0, ptr := bufferPtrRepr 9 0, len := 4,
    readonly := false, contiguous := true }

@[reducible] def rawReleaseWitnessExport : BufferExport :=
  { token := 7, viewObj := 9, descriptor := rawReleaseWitnessDescriptor,
    flags := PyBUF_CONTIG_RO }

@[reducible] def rawReleaseWitnessInvocation : Invocation :=
  { heap := rawReleaseWitnessHeap, owned := [9], borrowed := [], err := none,
    buffers := [rawReleaseWitnessExport] }

@[reducible] def rawReleaseWitnessPayload : PayloadSource :=
  { extent := 4, byte := fun i =>
      (⟨[0x61, 0x62, 0x63, 0x64]⟩ : PyByteArray).data[i]?.getD 0 }

theorem witness_rawPayload_release_image :
    let s := rawReleaseWitnessInvocation
    let views : List ObjId := [9]
    let s' := s.releaseBufferToken 7
    let views' := views.removeFirstOwned 9
    ∃ mInv' : Mem,
      sampleReleaseBuffer (Mem.ofRawPayload 9 rawReleaseWitnessPayload 0 1)
        (rawPayloadPtr 9) = some (Mem.ofRawPayload 9 rawReleaseWitnessPayload 0 0) ∧
      (imageOps (fun _ => .byteArray)).releaseBuffer
        (Mem.ofInvocationBuffers s views) (Ptr.objPtr 9) = some mInv' ∧
      mInv' = Mem.ofInvocationBuffers s' views' ∧
      mInv'.cells 9 = some (rawPayloadCell rawReleaseWitnessPayload 0 0) ∧
      s'.heap.lookup 9 ≠ none ∧
      ImageInvariant sampleSingletons s' views' ∧
      Invocation.ExportSurvival s' ∧
      s'.buffers = [] := by
  dsimp only
  let s := rawReleaseWitnessInvocation
  let views : List ObjId := [9]
  have hraw : RawPayloadCellImage s views 9 rawReleaseWitnessPayload 0 1 := by
    refine ⟨{ obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 2,
              immortal := false }, ?_, ?_, ?_, ?_, ?_⟩
    · show s.heap.lookup 9 = some _
      rfl
    · rfl
    · intro i
      rfl
    · decide
    · decide
  have hms : Invocation.MultiSafe sampleSingletons s := by decide
  have hvc : ViewCorrespondence s views := by
    intro id
    by_cases h : id = 9
    · subst h
      decide
    · have h9 : ¬ (9 : ObjId) = id := fun hh => h hh.symm
      simp [views, rawReleaseWitnessInvocation, List.occurs, h9]
  have hnd : s.tokensNodup := by decide
  have hsurv : Invocation.ExportSurvival s := by
    intro b hb
    simp only [s, rawReleaseWitnessInvocation, List.mem_singleton] at hb
    subst hb
    refine ⟨{ obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 2,
              immortal := false }, ?_, ?_⟩
    · show s.heap.lookup 9 = some _
      rfl
    · right
      decide
  have himg : ImageInvariant sampleSingletons s views :=
    ⟨hms, hvc, hnd, hsurv⟩
  have htok : lookupBufferToken s 7 = some rawReleaseWitnessExport := by
    simp [s, rawReleaseWitnessInvocation, rawReleaseWitnessExport,
      lookupBufferToken, lookupBufferTokenList]
  have hview : rawReleaseWitnessExport.viewObj = 9 := rfl
  have hown : rawReleaseWitnessExport.viewObj ∈ s.owned := by decide
  have herr : rawReleaseWitnessExport.viewObj ∉ s.errRefs := by
    simp [s, rawReleaseWitnessInvocation, Invocation.errRefs]
  have hbor : (1 : Nat) ≠ 0 := by decide
  have hnonneg : (0 : Int) ≤ 7 := by decide
  obtain ⟨mInv', hrawRel, hrel, hmInvEq, hcells, hlookNe, himgTok, _hpre,
    _hpost, _hnd', _hunique, _hbnot, _hbufs, _hpres, _howned, _hocc⟩ :=
    rawPayload_release_contract (S := sampleSingletons) (E := pinnedEnv)
      (s := s) (views := views) (id := 9) (pl := rawReleaseWitnessPayload)
      (refs := 0) (borrows := 1) (tok := 7) (b := rawReleaseWitnessExport)
      (kindOf := fun _ => .byteArray) himg hraw hview hnonneg htok hown herr hbor
  have hbuffersEmpty : (s.releaseBufferToken 7).buffers = [] := by
    simp [s, rawReleaseWitnessInvocation, Invocation.releaseBufferToken,
      lookupBufferToken, lookupBufferTokenList, rawReleaseWitnessExport]
  exact ⟨mInv', hrawRel, hrel, hmInvEq, hcells, hlookNe, himgTok,
    himgTok.2.2.2, hbuffersEmpty⟩

theorem witness_raw_payload_bridge :
    rawPayloadResidualWalls.length = 0 ∧
      (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1).WF ∧
      sampleSpanRead (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
        (rawPayloadPtr 9) = some (rawPayloadPtr 9, 4) ∧
      sampleReleaseBuffer (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
        (rawPayloadPtr 9) =
        some (Mem.ofRawPayload 9 witnessRawPayloadSource 1 0) := by
  refine ⟨rawPayloadResidualWalls_length, ?_⟩
  have h := witness_rawPayload_four
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-! ## Closed non-vacuity witnesses for the multiplicity and source contracts -/

theorem sampleInvocation_multiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

theorem witness_allocPost_multiSafe_closed :
    Invocation.MultiSafe sampleSingletons (sampleInvocation.alloc 9 (.list [])) := by
  have hpost : AllocPost sampleInvocation (.list []) (.newRef 9)
      (sampleInvocation.alloc 9 (.list [])) :=
    ⟨9, rfl, by decide, by decide, by decide, rfl⟩
  exact allocPost_multiSafe sampleInvocation_multiSafe hpost
    (by decide) rfl rfl (by decide) (by decide) (by decide)

theorem witness_raise_multiSafe_closed :
    Invocation.MultiSafe sampleSingletons
      (sampleInvocation.raise ⟨.value, "x", some 6, none⟩) := by
  refine Invocation.raise_multiSafe sampleInvocation_multiSafe ?_
  intro o ho
  have ho' : o ∈ ([6] : List ObjId) := by simpa using ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
  rcases ho' with rfl
  decide

theorem witness_retainCached_denotation_closed :
    Invocation.MultiSafe sampleSingletons (retainCachedDenotes sampleInvocation 3) ∧
      (retainCachedDenotes sampleInvocation 3).owned.occurs 3 =
        sampleInvocation.owned.occurs 3 + 1 := by
  refine retainCached_denotation_multiSafe sampleInvocation_multiSafe ?_
  decide

theorem witness_newTrue_denotation_closed :
    Invocation.MultiSafe sampleSingletons
        (newTrueDenotes sampleSingletons sampleInvocation).2 ∧
      (newTrueDenotes sampleSingletons sampleInvocation).1 = sampleSingletons.true ∧
      (newTrueDenotes sampleSingletons sampleInvocation).2.owned.occurs
          sampleSingletons.true =
        sampleInvocation.owned.occurs sampleSingletons.true + 1 := by
  refine newTrue_denotation_multiSafe sampleInvocation_multiSafe ?_
  decide

theorem witness_newFalse_denotation_closed :
    Invocation.MultiSafe sampleSingletons
        (newFalseDenotes sampleSingletons sampleInvocation).2 ∧
      (newFalseDenotes sampleSingletons sampleInvocation).1 = sampleSingletons.false ∧
      (newFalseDenotes sampleSingletons sampleInvocation).2.owned.occurs
          sampleSingletons.false =
        sampleInvocation.owned.occurs sampleSingletons.false + 1 := by
  refine newFalse_denotation_multiSafe sampleInvocation_multiSafe ?_
  decide

theorem witness_newEmptyList_denotation_closed :
    Invocation.MultiSafe sampleSingletons (sampleInvocation.alloc 9 (.list [])) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.list [])) o (.list []) ∧
        (sampleInvocation.alloc 9 (.list [])).owned = o :: sampleInvocation.owned :=
  witness_newEmptyList_denotation (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe

theorem witness_newEmptyDict_denotation_closed :
    Invocation.MultiSafe sampleSingletons (sampleInvocation.alloc 9 (.dict [])) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.dict [])) o (.dict []) ∧
        (sampleInvocation.alloc 9 (.dict [])).owned = o :: sampleInvocation.owned := by
  have h := newEmptyDict_denotation_multiSafe sampleInvocation_multiSafe
    (witness_newEmptyDict_post pinnedEnv)
  rcases h.2 with hok | hfail
  · exact ⟨h.1, hok⟩
  · rcases hfail with ⟨hr, e, he, _⟩
    cases hr

theorem witness_newUnsigned_denotation_closed :
    Invocation.MultiSafe sampleSingletons (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) o
          (.int (PyLong.ofNat 0)) ∧
        (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))).owned =
          o :: sampleInvocation.owned :=
  witness_newUnsigned_denotation (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe

theorem witness_newSigned_denotation_closed :
    Invocation.MultiSafe sampleSingletons (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))) o
          (.int (PyLong.ofInt 0)) ∧
        (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))).owned =
          o :: sampleInvocation.owned :=
  witness_newSigned_denotation (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe

theorem witness_newFloat_denotation_closed :
    Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))) o
          (.float (Float.ofBits (UInt64.ofNat 0))) ∧
        (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))).owned =
          o :: sampleInvocation.owned :=
  witness_newFloat_denotation (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe

theorem witness_newUtf8String_denotation_closed :
    Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) ∧
      ∃ o st, (ApiResult.newRef 9) = .newRef o ∧ st.wellFormed ∧
        st.scalarOnly ∧
        sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩) =
          sampleInvocation.alloc o (.str st) :=
  witness_newUtf8String_denotation (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe

/-- Non-empty buffer-token state used to close the `DocView.deinit` contract. -/
@[reducible] def docWitnessCell : Cell :=
  { witnessInputCell with borrows := 1 }

@[reducible] def docWitnessMem : Mem :=
  { cells := fun id => if id = 0 then some docWitnessCell else none
    gens := fun _ => 0
    nextId := 1
    freeList := [] }

theorem witness_docViewDeinit_contract_closed :
    ∃ m' : Mem,
      docViewDeinit (sampleOps .memoryView)
          { span := { ptr := witnessInputPtr, len := 0 },
            buffer := some witnessInputPtr } docWitnessMem = some m' ∧
        ∃ c : Cell, docWitnessMem.cells witnessInputPtr.prov.id = some c ∧
          c.gen = witnessInputPtr.prov.gen ∧ c.borrows ≠ 0 ∧
          m' = docWitnessMem.setCell witnessInputPtr.prov.id (subBorrow c) := by
  have htok : ∀ tok,
      ({ span := ({ ptr := witnessInputPtr, len := 0 } : Span),
          buffer := some witnessInputPtr } : DocView).buffer =
        some tok →
      ∃ c : Cell, docWitnessMem.cells tok.prov.id = some c ∧
        c.gen = tok.prov.gen ∧ c.borrows ≠ 0 := by
    intro tok hb
    simp only [Option.some.injEq] at hb
    subst tok
    exact ⟨docWitnessCell, rfl, rfl, by decide⟩
  have h := docViewDeinit_contract (sampleOps_admissible .memoryView)
    { span := ({ ptr := witnessInputPtr, len := 0 } : Span),
      buffer := some witnessInputPtr } docWitnessMem htok
  simpa using h

private theorem utf8SeqLenStepNat_le_four (c : UInt8) :
    utf8SeqLenStepNat c ≤ 4 := by
  unfold utf8SeqLenStepNat
  by_cases h1 : c < 0x80
  · simp [h1]
  · by_cases h2 : c < 0xE0
    · simp [h1, h2]
    · by_cases h3 : c < 0xF0
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

theorem witness_utf8Step_contract_closed :
    (∀ k, k < utf8SeqLenStepNat (utf8MemByte witnessInputPtr witnessMem 0) →
      0 + k < 4 ∧ witnessInputPtr.Readable witnessMem (0 + k)) ∧
    utf8StepDenote (utf8MemByte witnessInputPtr witnessMem) 0 4 =
      (utf8SeqCpStepNat (fun k => utf8MemByte witnessInputPtr witnessMem (0 + k)),
        utf8SeqLenStepNat (utf8MemByte witnessInputPtr witnessMem 0)) := by
  refine utf8Step_contract (p := witnessInputPtr) (m := witnessMem) (i := 0) (len := 4)
    (by decide) ?_ (by decide)
  intro k hk
  have hk4 : k < 4 := by
    have hle := utf8SeqLenStepNat_le_four
      (utf8MemByte witnessInputPtr witnessMem 0)
    omega
  refine ⟨witnessInputCell, ?_, rfl, ?_, ?_⟩
  · rfl
  · change 0 + k * 1 + 1 ≤ witnessInputCell.extent
    simp [witnessInputCell]
    omega
  · intro j hj
    have hj0 : j = 0 := by simp [witnessInputPtr] at hj; omega
    subst hj0
    simp [witnessInputPtr, witnessInputCell, hk4]

@[reducible] def utf8CrossCell : Cell :=
  { witnessInputCell with extent := 1, bytes := fun _ => 0xE2, init := fun _ => true }

@[reducible] def utf8CrossMem : Mem :=
  { cells := fun id => if id = 0 then some utf8CrossCell else none
    gens := fun _ => 0
    nextId := 1
    freeList := [] }

theorem witness_utf8Step_crossing_no_tail_closed :
    witnessInputPtr.Readable utf8CrossMem 0 ∧
      utf8StepDenote (utf8MemByte witnessInputPtr utf8CrossMem) 0 1 = (0, 1) := by
  refine utf8Step_crossing_no_tail (p := witnessInputPtr) (m := utf8CrossMem)
    (i := 0) (len := 1) (by decide) ?_ (by decide)
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  refine ⟨utf8CrossCell, ?_, rfl, ?_, ?_⟩
  · rfl
  · change 0 + 0 * 1 + 1 ≤ utf8CrossCell.extent
    simp [utf8CrossCell]
  · intro j hj
    have hj0 : j = 0 := by simp [witnessInputPtr] at hj; omega
    subst hj0
    simp [utf8CrossCell]

/-! ### MultiSafe replacement, pair frames and loop witnesses -/

@[reducible] def replacePairCell7 : HeapObject :=
  { obj := .dict [(4, 6), (5, 11)], refcnt := 2, immortal := false }

@[reducible] def replacePairHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .list [1, 7], refcnt := 1, immortal := false }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] }, refcnt := 2, immortal := false }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x76] }, refcnt := 2, immortal := false }),
    (7, replacePairCell7),
    (8, { obj := .int { sign := .positive, digits := [12345] }, refcnt := 1, immortal := false }),
    (9, { obj := .list [], refcnt := 1, immortal := false }),
    (10, { obj := .str { kind := .ascii, codePoints := [0x65] }, refcnt := 1, immortal := false }),
    (11, { obj := .int { sign := .positive, digits := [7] }, refcnt := 1, immortal := false }) ]

@[reducible] def replacePairBase : Invocation :=
  { heap := replacePairHeap, owned := [7, 8, 5, 9, 3], borrowed := [4],
    err := some { cls := .jsonDecode, message := "unexpectedByte",
                  value := some 10, traceback := none } }

@[reducible] def replacePairT : Invocation := replacePairBase.dictReplace 7 5 8
@[reducible] def replacePairU : Invocation := replacePairT.releaseOne 5
@[reducible] def replacePairV : Invocation := replacePairU.releaseOne 8

@[reducible] def replacePairErr : PyErr :=
  ⟨.type, "unhashable", none, none⟩

theorem replacePairBase_multiSafe :
    Invocation.MultiSafe sampleSingletons replacePairBase := by decide

private theorem replacePair_lookup7 :
    replacePairBase.heap.lookup 7 = some replacePairCell7 := by
  simp [replacePairBase, replacePairHeap, replacePairCell7, Heap.lookup]

private theorem replacePair_findKey :
    replacePairBase.heap.findKeyEqualB [(4, 6), (5, 11)] 5 = some 5 := by decide

private theorem replacePair_hpre :
    (dictSetItemKnownHash pinnedEnv).pre replacePairBase
      [.obj (some 7), .obj (some 5), .obj (some 8), .num 98] := by
  unfold dictSetItemKnownHash
  refine ⟨[(4, 6), (5, 11)], ⟨replacePairCell7, replacePair_lookup7, rfl⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

private theorem replacePair_hpostK :
    (dictSetItemKnownHash pinnedEnv).postOk replacePairBase
      [.obj (some 7), .obj (some 5), .obj (some 8), .num 98]
      (.int 0) [] replacePairT := by
  unfold dictSetItemKnownHash
  refine ⟨rfl, ?_⟩
  unfold DictSetPost Invocation.dictUpsert
  dsimp only [replacePairT, replacePairBase, replacePairHeap, replacePairCell7]
  rw [show
    (Heap.lookup
      [(0, { obj := .none, refcnt := 1, immortal := true }),
       (1, { obj := .bool true, refcnt := 1, immortal := true }),
       (2, { obj := .bool false, refcnt := 1, immortal := true }),
       (3, { obj := .list [1, 7], refcnt := 1, immortal := false }),
       (4, { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }),
       (5, { obj := .str { kind := .ascii, codePoints := [0x62] }, refcnt := 2, immortal := false }),
       (6, { obj := .str { kind := .ascii, codePoints := [0x76] }, refcnt := 2, immortal := false }),
       (7, { obj := .dict [(4, 6), (5, 11)], refcnt := 2, immortal := false }),
       (8, { obj := .int { sign := .positive, digits := [12345] }, refcnt := 1, immortal := false }),
       (9, { obj := .list [], refcnt := 1, immortal := false }),
       (10, { obj := .str { kind := .ascii, codePoints := [0x65] }, refcnt := 1, immortal := false }),
       (11, { obj := .int { sign := .positive, digits := [7] }, refcnt := 1, immortal := false })])
      7 = some { obj := .dict [(4, 6), (5, 11)], refcnt := 2, immortal := false } from
      replacePair_lookup7]
  rfl

theorem witness_knownHash_replace_multiSafe_closed :
    Invocation.MultiSafe sampleSingletons replacePairT :=
  knownHashSetItem_replace_multiSafe (S := sampleSingletons) (E := pinnedEnv)
    (s := replacePairBase) (t := replacePairT) (d := 7) (k := 5) (val := 8)
    (h := 98) (es := [(4, 6), (5, 11)]) (es' := [(4, 6), (5, 8)])
    (old := 5) (oldVal := 11) (c := replacePairCell7) (r := .int 0) (out := [])
    replacePairBase_multiSafe replacePair_lookup7 rfl replacePair_findKey
    (by decide) (by decide) (by decide) (by decide) replacePair_hpre replacePair_hpostK

private theorem replacePair_hpostKey :
    (decRefOne pinnedEnv).postOk replacePairT [.obj (some 5)] (.null) [] replacePairU := by
  unfold decRefOne
  exact ⟨rfl, rfl⟩

private theorem replacePair_hpostVal :
    (decRefOne pinnedEnv).postOk replacePairU [.obj (some 8)] (.null) [] replacePairV := by
  unfold decRefOne
  exact ⟨rfl, rfl⟩

theorem witness_dictSource_pair_replace_multiSafe_closed :
    Invocation.MultiSafe sampleSingletons replacePairV ∧
      replacePairU = replacePairT.releaseOne 5 ∧
      replacePairV = replacePairU.releaseOne 8 ∧
      replacePairV.owned.occurs 5 = replacePairT.owned.occurs 5 - 1 ∧
      replacePairV.owned.occurs 8 = replacePairT.owned.occurs 8 - 1 := by
  refine dictSource_pair_replace_multiSafe (S := sampleSingletons) (E := pinnedEnv)
    (s := replacePairBase) (t := replacePairT) (u := replacePairU) (v := replacePairV)
    (d := 7) (k := 5) (val := 8) (old := 5) (oldVal := 11) (h := 98)
    (es := [(4, 6), (5, 11)]) (es' := [(4, 6), (5, 8)]) (c := replacePairCell7)
    (rK := .int 0) (outK := []) (rK' := .null) (outV := []) (rV := .null)
    replacePairBase_multiSafe replacePair_lookup7 rfl replacePair_findKey
    (by decide) (by decide) (by decide) (by decide) replacePair_hpre replacePair_hpostK
    (by decide) (by decide) (by decide) (by decide) (by decide)
    replacePair_hpostKey replacePair_hpostVal

theorem witness_dictPairSuccess_frame_closed :
    DictMultiPairSuccess sampleSingletons 7 5 8 replacePairBase replacePairV :=
  dictPairSuccess_multiSafe (S := sampleSingletons) (E := pinnedEnv)
    (s := replacePairBase) (t := replacePairT) (u := replacePairU) (v := replacePairV)
    (d := 7) (k := 5) (val := 8) (h := 98) (rK := .int 0) (outK := [])
    (rK' := .null) (rV := .null) (outV := [])
    witness_dictSource_pair_replace_multiSafe_closed replacePair_hpostK
    (by decide) (by decide) (by decide)

private theorem replacePair_postErr :
    (dictSetItemKnownHash pinnedEnv).postErr replacePairBase
      [.obj (some 7), .obj (some 5), .obj (some 8), .num 98]
      (.int (-1)) [] replacePairErr (replacePairBase.raise replacePairErr) := by
  unfold dictSetItemKnownHash
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem witness_dictPairFailure_frame_closed :
    DictMultiPairFailure sampleSingletons 7 5 8 replacePairBase
      ((replacePairBase.raise replacePairErr).releaseOne 7) :=
  dictPairFailure_multiSafe (S := sampleSingletons) (E := pinnedEnv)
    (s := replacePairBase) (t := replacePairBase.raise replacePairErr)
    (d := 7) (k := 5) (val := 8) (h := 98) (r := .int (-1)) (out := [])
    (e := replacePairErr)
    replacePairBase_multiSafe replacePair_postErr
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem replacePair_hcount :
    ∀ x, (pairIds [(5, 8)]).occurs x ≤ replacePairBase.owned.occurs x := by
  intro x
  by_cases h5 : x = 5
  · subst x
    decide
  · by_cases h8 : x = 8
    · subst x
      decide
    · have hnot : x ∉ pairIds [(5, 8)] := by
        simp [pairIds, h5, h8]
      rw [List.occurs_eq_zero_of_not_mem hnot]
      omega

theorem witness_dictSourceLoop_ok_multiSafe_closed :
    Invocation.MultiSafe sampleSingletons replacePairV ∧
      (7 : ObjId) ∈ replacePairV.owned ∧
      (∀ x, replacePairV.owned.occurs x =
        replacePairBase.owned.occurs x - (pairIds [(5, 8)]).occurs x) := by
  let hloop : DictMultiLoopOk sampleSingletons 7 replacePairBase [(5, 8)] replacePairV :=
    DictMultiLoopOk.step replacePairBase replacePairV [] replacePairV 5 8
      witness_dictPairSuccess_frame_closed (DictMultiLoopOk.nil replacePairV)
  refine dictSourceLoop_ok_multiSafe (S := sampleSingletons) (d := 7) hloop
    replacePairBase_multiSafe (by decide) ?_ replacePair_hcount
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  exact ⟨by decide, by decide⟩

theorem witness_dictSourceLoop_fail_multiSafe_closed :
    Invocation.MultiSafe sampleSingletons
        ((replacePairBase.raise replacePairErr).releaseOne 7) ∧
      ((replacePairBase.raise replacePairErr).releaseOne 7).owned.occurs 7 =
        replacePairBase.owned.occurs 7 - 1 ∧
      ∀ p ∈ [(5, 8)],
        p.1 ∈ ((replacePairBase.raise replacePairErr).releaseOne 7).owned ∧
        p.2 ∈ ((replacePairBase.raise replacePairErr).releaseOne 7).owned := by
  let hloop : DictMultiLoopFail sampleSingletons 7 replacePairBase [(5, 8)] [(5, 8)]
      ((replacePairBase.raise replacePairErr).releaseOne 7) :=
    DictMultiLoopFail.here replacePairBase
      ((replacePairBase.raise replacePairErr).releaseOne 7) [] 5 8
      witness_dictPairFailure_frame_closed
  refine dictSourceLoop_fail_multiSafe (S := sampleSingletons) (d := 7) hloop
    replacePairBase_multiSafe (by decide) ?_ replacePair_hcount
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl
  exact ⟨by decide, by decide⟩

#print axioms r4cObligations
#print axioms r4cObligation_ids_distinct
#print axioms witness_source_wall_count_12
#print axioms witness_builder_source_contracts_closed
#print axioms witness_keyCache_layout_closed
#print axioms Zjson.MemoryBridge.newAsciiString_contract
#print axioms Zjson.MemoryBridge.newUnicodeKnown_contract
#print axioms Zjson.MemoryBridge.newUnicodeFromCodes_contract
#print axioms Zjson.MemoryBridge.Fused_init_contract
#print axioms Zjson.MemoryBridge.Fused_cacheUsable_contract
#print axioms Zjson.MemoryBridge.Fused_begin_contract
#print axioms Zjson.MemoryBridge.Fused_beginArray_contract
#print axioms Zjson.MemoryBridge.Fused_buildList_contract
#print axioms Zjson.MemoryBridge.Fused_buildDict_contract
#print axioms Zjson.MemoryBridge.closedBuilderUnicodeControlWalls_count
#print axioms Zjson.MemoryBridge.closedBuilderCacheWalls_count
#print axioms Zjson.MemoryBridge.closedBuilderKeyCacheLayoutWalls_count
#print axioms Zjson.MemoryBridge.closedBuilderJsonExtWalls_count
#print axioms Zjson.MemoryBridge.Py_buffer_contract
#print axioms Zjson.MemoryBridge.raiseFusedFailure_contract
#print axioms Zjson.MemoryBridge.isSubtype_contract
#print axioms Zjson.MemoryBridge.docView_source_contract
#print axioms Zjson.MemoryBridge.docView_source_span_readable
#print axioms Zjson.MemoryBridge.docView_source_release_once
#print axioms Zjson.MemoryBridge.fusedLoads_contract
#print axioms Zjson.MemoryBridge.zigolean_fused_materialize_contract
#print axioms Zjson.MemoryBridge.zigolean_tiny_materialize_contract
#print axioms Zjson.MemoryBridge.keyHashSlot_eq_mod
#print axioms Zjson.MemoryBridge.Fused_findKey_contract
#print axioms Zjson.MemoryBridge.Fused_keyCache_contract
#print axioms Zjson.MemoryBridge.Fused_rememberKey_contract
#print axioms Zjson.MemoryBridge.witness_newAsciiString_empty
#print axioms Zjson.MemoryBridge.witness_newUnicodeFromCodes_empty
#print axioms Zjson.MemoryBridge.witness_newUnicodeKnown_ascii_empty
#print axioms Zjson.MemoryBridge.witness_Fused_init
#print axioms Zjson.MemoryBridge.witness_Fused_cacheUsable
#print axioms Zjson.MemoryBridge.witness_Fused_begin
#print axioms Zjson.MemoryBridge.witness_Fused_beginArray
#print axioms Zjson.MemoryBridge.witness_Fused_buildList_empty
#print axioms Zjson.MemoryBridge.witness_Fused_buildDict_empty
#print axioms Zjson.MemoryBridge.utf8StepStrict_contract
#print axioms Zjson.MemoryBridge.utf8StepStrictReads
#print axioms Zjson.MemoryBridge.utf8StepStrict_read_contract
#print axioms Zjson.MemoryBridge.scanUtf8Body_contract
#print axioms Zjson.MemoryBridge.scanUtf8BodyReads
#print axioms Zjson.MemoryBridge.scanUtf8Body_read_contract
#print axioms Zjson.MemoryBridge.newListFromRefs_contract
#print axioms Zjson.MemoryBridge.newDictFromRefs_contract
#print axioms Zjson.MemoryBridge.release_inline_contract
#print axioms Zjson.MemoryBridge.Fused_releaseRange_contract
#print axioms Zjson.MemoryBridge.Fused_finishValue_contract
#print axioms witness_dict_insert_duplicate
#print axioms witness_dict_replace_multiSafe
#print axioms witness_dictReplace_base
#print axioms witness_builder_source_contracts
#print axioms witness_raw_payload_bridge
#print axioms sampleInvocation_multiSafe
#print axioms witness_allocPost_multiSafe_closed
#print axioms witness_raise_multiSafe_closed
#print axioms witness_retainCached_denotation_closed
#print axioms witness_newTrue_denotation_closed
#print axioms witness_newFalse_denotation_closed
#print axioms witness_newEmptyList_denotation_closed
#print axioms witness_newEmptyDict_denotation_closed
#print axioms witness_newUnsigned_denotation_closed
#print axioms witness_newSigned_denotation_closed
#print axioms witness_newFloat_denotation_closed
#print axioms witness_newUtf8String_denotation_closed
#print axioms witness_docViewDeinit_contract_closed
#print axioms witness_utf8Step_contract_closed
#print axioms witness_utf8Step_crossing_no_tail_closed
#print axioms replacePairBase_multiSafe
#print axioms witness_knownHash_replace_multiSafe_closed
#print axioms witness_dictSource_pair_replace_multiSafe_closed
#print axioms witness_dictPairSuccess_frame_closed
#print axioms witness_dictPairFailure_frame_closed
#print axioms witness_dictSourceLoop_ok_multiSafe_closed
#print axioms witness_dictSourceLoop_fail_multiSafe_closed

#print axioms Invocation.safeOfMultiSafeDedup
#print axioms dictInsert_multiSafe
#print axioms knownHashSetItem_contract_multiSafe
#print axioms knownHash_err_multiSafe
#print axioms dictSource_pair_success_multiSafe
#print axioms dictSource_pair_failure_multiSafe
#print axioms witness_dictInsert_multiSafe_duplicate
#print axioms dictReplace_multiSafe
#print axioms knownHashSetItem_replace_multiSafe
#print axioms dictSource_pair_replace_multiSafe
#print axioms dictPairSuccess_multiSafe
#print axioms dictPairFailure_multiSafe
#print axioms dictSourceLoop_ok_multiSafe
#print axioms dictSourceLoop_fail_multiSafe
#print axioms builderSourceSliceTexts
#print axioms retainCached_denotation_multiSafe
#print axioms newNone_denotation_multiSafe
#print axioms newTrue_denotation_multiSafe
#print axioms newFalse_denotation_multiSafe
#print axioms newEmptyList_denotation_multiSafe
#print axioms newEmptyDict_denotation_multiSafe
#print axioms newUnsigned_denotation_multiSafe
#print axioms newSigned_denotation_multiSafe
#print axioms newFloat_denotation_multiSafe
#print axioms newUtf8String_denotation_multiSafe
#print axioms docViewDeinit_contract
#print axioms utf8Step_contract
#print axioms utf8Step_crossing_no_tail
#print axioms builderInputWallZ0Features
#print axioms builderInputWallZ0Features_cover
#print axioms rawPayload_release_preserves_cell
#print axioms BufferInvariant
#print axioms lookupBufferToken
#print axioms Invocation.acquireBuffer
#print axioms Invocation.releaseBufferToken
#print axioms Invocation.byteArraySet
#print axioms Invocation.byteArrayResize
#print axioms Zjson.MemoryBridge.retainCached_lane_multiSafe
#print axioms Zjson.MemoryBridge.newNone_source_lane
#print axioms Zjson.MemoryBridge.newTrue_source_lane
#print axioms Zjson.MemoryBridge.newFalse_source_lane
#print axioms Zjson.MemoryBridge.closedBuilderSourceWalls_count
#print axioms Zjson.MemoryBridge.closedBuilderDomFusedWalls_count
#print axioms Zjson.MemoryBridge.fusedBoundary_fault_free
#print axioms Zjson.MemoryBridge.docView_release_once
#print axioms Zjson.MemoryBridge.imageOps_c3_bridge
#print axioms Zjson.MemoryBridge.releaseOneAll_no_double_release
#print axioms PayloadSource
#print axioms rawPayloadCell
#print axioms rawPayloadPtr
#print axioms Mem.ofRawPayload
#print axioms ofRawPayload_WF
#print axioms ofRawPayload_cells_some
#print axioms allInitB_rawPayloadCell
#print axioms sampleSpanRead_rawPayload
#print axioms sampleGetBuffer_rawPayload
#print axioms rawPayload_byteArray_realization
#print axioms rawPayload_getBuffer_realization
#print axioms rawPayload_release_step
#print axioms RawPayloadCellImage
#print axioms rawPayloadCellImage_cells
#print axioms rawPayload_release_contract
#print axioms rawReleaseWitnessHeap
#print axioms rawReleaseWitnessDescriptor
#print axioms rawReleaseWitnessExport
#print axioms rawReleaseWitnessInvocation
#print axioms rawReleaseWitnessPayload
#print axioms witness_rawPayload_release_image
#print axioms rawPayloadResidualWalls
#print axioms rawPayloadResidualWalls_length
#print axioms arbitraryC3Pointer_witness
#print axioms arbitraryC3Token_witness
#print axioms witness_rawPayload_four
#print axioms builderByteSourcePins
#print axioms builderByteSourcePins_length
#print axioms memByteOracle
#print axioms memByteOracle_slice_eq
#print axioms newBigInt_source_contract
#print axioms newFloatLexeme_source_contract
#print axioms NewUtf8StringSourceDenotes
#print axioms newUtf8String_source_contract
#print axioms witness_newBigInt_source_success
#print axioms witness_newBigInt_source_success_heap
#print axioms witness_newBigInt_source_digitLimit
#print axioms witness_newBigInt_source_invalid
#print axioms witness_newBigInt_source_cStringFail
#print axioms witness_newFloatLexeme_source_success
#print axioms witness_newFloatLexeme_source_success_heap
#print axioms witness_newFloatLexeme_source_invalid
#print axioms witness_newFloatLexeme_source_cStringFail
#print axioms witness_newFloatLexeme_source_preExistingError
#print axioms witness_newFloatLexeme_source_floatFailure
#print axioms witness_newUtf8String_source_ascii
#print axioms witness_newUtf8String_source_multibyte
#print axioms witness_newUtf8String_source_invalid
#print axioms Zjson.MemoryBridge.closedBuilderByteConstructorWalls_count

end Zjson.MemoryBridge
