/-
The N4 boundary register: exact source anchors, the obligation areas this
bridge formalizes, the external CPython/compiler/libc assumptions, and the
statement walls found while connecting M1/C1-C7 to the shipped sources.

Every memory-bridge row is proved from the P6/M6 carriers or is the named
external X3 compiler boundary (N4-CB1); M2/M3 are covered at the P6 generic
id ≠ outDesc.alloc / fresh internal outcome cell scope, with no conditional,
open, or statement-wall row.  In particular the C2 ownership set is a single-owner identity set,
while the shipped fused builder can hold two independent owned references to a
cached key or singleton; the counterexample below is kernel-checked.  The C3
bytes and Unicode borrowed-span contracts are exact: they return the canonical
`bufferPtrRepr` pointer and concrete payload length; the bytearray and
buffer-acquisition contracts are exact; the release contract requires a
unique-token ledger, removes exactly one record, and preserves the
active-export cell image under `Invocation.ExportSurvival`; the memoryview
pointer correspondence is closed by the descriptor-aware `Ptr.bufferPtr`
realization, recorded under N4-FF4.  Their source-level strengthening remains
explicit in `InputBuffer`/`BytesSink` rather than silently assumed.
-/
import Zjson.CPython.Private
import Zjson.CPython.Multiplicity
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.BytesSink
import Zjson.MemoryBridge.UnicodeStorage
import Zjson.MemoryBridge.DictRefs
import Zjson.MemoryBridge.BufferGrowth
import Zjson.MemoryBridge.BoundaryWalls
import Zjson.MemoryBridge.ParserFrameWall
import Zjson.MemoryBridge.C3Walls
import Zjson.MemoryBridge.C3Interface
import Zjson.MemoryBridge.SourceSlices

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-! ## Source anchors -/

/-- One shipped source anchor: path, symbol, and the sha256 of the pinned file
as this bridge read it. -/
structure SourceAnchor where
  path : String
  symbol : String
  sha256 : String
deriving Repr, DecidableEq

def sourceAnchors : List SourceAnchor :=
  [ ⟨"python/src/zigolean_dom.zig", "allocSlice/Scratch/Fused",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78"⟩
 , ⟨"python/src/zigolean_json_ext.zig", "docView/BytesSink/pyDumps",
 "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11"⟩
  , ⟨"python/src/zigolean_fused_ext.zig", "materialize/validUtf8",
      "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae"⟩
  , ⟨"python/src/zigolean_dumps.zig", "Buffer.ensure/Buffer.deinit",
      "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"⟩
  , ⟨"python/src/zigolean_sink.zig", "Fused/Sink events",
      "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a"⟩ ]

/-- The pinned file hashes are sha256-shaped (64 lowercase hex characters).
This is a textual pin, not a compiler-faithfulness claim. -/
theorem sourceAnchors_sha256_shaped :
    sourceAnchors.all (fun a => a.sha256.length == 64) = true := by decide

theorem sourceAnchors_paths_distinct :
    (sourceAnchors.map (fun a => a.path)).Nodup := by decide

theorem sourceSlices_anchor_check :
    sourceSlices.all (fun s => s.anchoredB) = true := sourceSlices_anchored

/-! ## Obligation areas and status -/

inductive ObligationArea where
  | inputBuffer | localAlloc | privateResize | unicodeStorage | dictOwnership
  | refcounts | exceptions | ffiBoundary | compilerBoundary
deriving DecidableEq, Repr

inductive Status where
  | proved | conditional | open | wall | external
deriving DecidableEq, Repr

structure Obligation where
  id : String
  area : ObligationArea
  status : Status
  evidence : String
deriving Repr, DecidableEq

def obligations : List Obligation :=
  [ ⟨"N4-IB1", .inputBuffer, .proved,
      "InputBuffer.fusedBoundary_preserves / ShippedFaultFreedom.fusedBoundary_fault_free and Integration.Memory.loadsBoundary_preserves / memoryCarrierComponents_of_contract prove the boundary under LoadsBoundaryContract; input side is instantiated by imageOpsWith_c3_bridge / imageOpsWith_fusedBoundary_fault_free and integration memoryCarrierComponents_shippedWitness; parser side is supplied by P6 ShippedParserCarrier.shippedParserCarrier_witnessMaterializeFrame / witnessMaterializeRun (fresh internal outcome cell) or generic materializeInnerSourcePost_frame / M7 Integration.Memory.shippedParserFrame_generic (exact id ≠ outDesc.alloc); the caller-supplied ABI outcome-cell transition is not claimed"⟩
  , ⟨"N4-IB2", .inputBuffer, .proved,
      "InputBuffer.docView_fail_preserves_input / ShippedFaultFreedom.docView_release_once instantiated at the descriptor-aware payload-image carrier: ShippedFaultFreedom.imageOpsWith_docView_fail_preserves / imageOpsWith_docView_release_once / imageOpsWith_docView_success_span_readable, with exact C3 spans in C3Walls and ShippedFaultFreedom.imageOpsWith_c3_bridge; the conditional theorems remain for arbitrary admissible InputOps"⟩
  , ⟨"N4-IB3", .inputBuffer, .proved,
      "closed from P6 at the exact source frame: ParserFrameCoverage.materializeInnerSourcePost_frame (full shipped source parser ops and any all-cell-framing tiny builder; no BOM/strict-UTF8 premise; fail-path deferred-deinit final memory via materializeInnerSourceFinalMem; exact id ≠ outDesc.alloc exclusion) and ShippedParserCarrier.shippedParserCarrier_witnessMaterializeFrame / witnessMaterializeRun_materializeTransition / witnessMaterializeRun_parserAdmissible (for any u : Utf8CheckOp, TinyCallCellFrame shippedTinyOps, MaterializeTransitionAdmissible and ParserAdmissible for witnessMaterializeRun u over a fresh internal 24-byte outcome cell). M7 Integration.Memory.shippedParserFrame_generic / shippedParserFrame_witness / ShippedParserFrameCertificate expose these with exact assumptions (m1Alloc_admissible, pinned layout assumptions, MultiSafe initial invocation, shippedTinyOps_cellFrame, readable document after outcome write, explicit outDesc). The caller-supplied ABI outcome cell is written by materialize and is not claimed as all-cell framed; ParserFrameWall keeps the structural non-entailment and non-frame counterexamples"⟩
  , ⟨"N4-IB4", .inputBuffer, .proved,
      "ShippedFaultFreedom.inputCell_not_freeable / staticEmpty_not_freeable / docView_success_span_readable / fusedBoundary_span_readable / fusedBoundary_fault_free / imageOps_fusedBoundary_fault_free / imageOpsWith_fusedBoundary_fault_free together with Integration.Memory.memoryCarrierComponents_of_contract / memoryCarrierComponents_shippedWitness: for any ParserAdmissible run (instantiated for witnessMaterializeRun u by Integration.Memory.shippedParserFrame_witness, the M7 re-export of P6 ShippedParserCarrier.shippedParserCarrier_witnessMaterializeFrame, and by allocParser), an admissible input boundary (instantiated at imageOpsWith via imageOpsWith_c3_bridge) yields WF final memory, preserves input and static cells, leaves the static cell and any non-Zig input cell non-freeable (foreignFree), and hands only readable spans to the parser; concrete MemoryCarrierComponents witness is Integration.Memory.memoryCarrierComponents_shippedWitness"⟩
  , ⟨"N4-LA6", .localAlloc, .proved,
      "BufferGrowth.sinkGrow_fail_spec (second-allocation rollback) and BufferGrowth.sinkGrow_ok_spec (success copy/free preservation) plus noOwnerEnsure_ok_spec/fail_spec, ownerEnsure_ok_spec/fail_spec (Buffer.ensure under AllocOp/OwnerGrow contracts)"⟩
  , ⟨"N4-LA7", .localAlloc, .proved,
      "BufferGrowth.sinkGrow_ok_spec (success-branch WF, state WF, nodeCount and cap preservation)"⟩
  , ⟨"N4-LA1", .localAlloc, .proved, "LocalAlloc.m1Alloc_admissible"⟩
  , ⟨"N4-LA2", .localAlloc, .proved, "LocalAlloc.sliceAlloc_ok_spec"⟩
  , ⟨"N4-LA3", .localAlloc, .proved, "LocalAlloc.copyLoop_spec"⟩
  , ⟨"N4-LA4", .localAlloc, .proved, "LocalAlloc.scratchEnsure_ok_spec"⟩
  , ⟨"N4-LA5", .localAlloc, .proved, "LocalAlloc.scratchDeinit_spec"⟩
  , ⟨"N4-PR1", .privateResize, .proved,
      "BytesSink.bytesSink_resize_ok_safe (PrivateBytesPre) with M6 carrier discharge: bytesSinkCarrier_privateBytesPre turns a BytesSinkCarrier into PrivateBytesPre and bytesSink_create_carrier (fresh bytesFromStringAndSize AllocPost) / bytesSink_resize_ok_carrier / Integration.Memory.memoryBridgeComponentCertificates.bytes_sink_resize_ok_carrier preserve Invocation.Safe and BytesSinkCarrier across successful resize; X4 remains external"⟩
  , ⟨"N4-PR2", .privateResize, .proved,
      "BytesSink.bytesSink_resize_fail_forgets (PrivateBytesPre) with M6 carrier discharge: bytesSink_resize_fail_carrier proves the stolen object leaves owned/borrowed/heap/errRefs and resets the sink slot to BytesSinkCarrier ⟨none⟩ under the PrivateBytesPre carveout; Integration.Memory.memoryBridgeComponentCertificates records the concrete create/resize/release carriers; X4 remains external"⟩
  , ⟨"N4-US1", .unicodeStorage, .proved,
      "UnicodeStorage.newAsciiString_write_bounds (UnicodeStorageAt) with M6 concrete carrier: newAsciiString_carrier supplies a real M1 Mem/Ptr UnicodeWriteCarrier at asciiHeaderSize and store-success for every byte k < len; Integration.Memory.memoryBridgeComponentCertificates.unicode_ascii_carrier and memoryCarrierComponents_of_contract.unicode_write_bounds expose it for Z5"⟩
  , ⟨"N4-US2", .unicodeStorage, .proved,
      "UnicodeStorage.newUnicodeKnown_write_bounds (UnicodeStorageAt) with M6 concrete carriers: newUnicodeKnown_ascii_carrier and newUnicodeKnown_compact_carrier supply UnicodeWriteCarrier at the plan's data offset/unit size for each branch, and unicodeWriteCarrier_exists supplies the general carrier; Integration.Memory.memoryBridgeComponentCertificates.unicode_write_carrier records it"⟩
  , ⟨"N4-US3", .unicodeStorage, .proved,
      "UnicodeStorage.unicodeNew_failure_no_write"⟩
  , ⟨"N4-US4", .unicodeStorage, .proved,
      "UnicodeStorage.newUnicodeFromCodes_write_bounds / newUnicodeFromCodes_stores_succeed / newUnicodeFromCodes_plan_matches_layout with M6 concrete carrier: newUnicodeFromCodes_carrier supplies a real M1 UnicodeWriteCarrier at the selected layout offset/unit size with every store succeeding; Integration.Memory.memoryBridgeComponentCertificates.unicode_write_carrier records the carrier existence"⟩
  , ⟨"N4-US5", .unicodeStorage, .proved,
      "UnicodeStorage.newUnicodeKnown_ascii_delegation / newUnicodeKnown_compact_write_bounds / newUnicodeKnown_plan_matches_layout with M6 concrete carriers: newUnicodeKnown_ascii_carrier and newUnicodeKnown_compact_carrier; Integration.Memory.memoryBridgeComponentCertificates.unicode_write_carrier exposes the concrete existence for Z5"⟩
  , ⟨"N4-DO1", .dictOwnership, .proved,
      "DictRefs.dictSource_pair_success (fresh unique key) with M6 DictSourceCarrier: DictOwnership.DictSourceCarrier / dictSourceCarrier_contract package the full newDictFromRefs result and post MultiSafe, with witness_dictSourceCarrier_empty as concrete non-vacuity; Integration.Memory.memoryBridgeComponentCertificates.dict_source_carrier exposes it; X4 CPython remains external"⟩
  , ⟨"N4-DO2", .dictOwnership, .proved,
      "DictRefs.dictSource_pair_failure (private dict error) with M6 error-slot discharge: the failed private known-hash insert installs an exception with no value/traceback so t.errRefs = [] via DictRefs.dictSource_pair_failure_errRefs_nil, removing the caller error-slot premise; DictOwnership.DictSourceCarrier / dictSourceCarrier_contract package the failure result and post MultiSafe; X4 CPython remains external"⟩
  , ⟨"N4-DO3", .dictOwnership, .proved,
      "DictRefs.dictSource_pair_replace (duplicate key; replaced value distinct from dict and not borrowed/exception) with M6 DictSourceCarrier: DictOwnership.DictSourceCarrier / dictSourceCarrier_contract package the replace/cleared-slot result and post MultiSafe, with witness_dictSourceCarrier_empty; Integration.Memory.memoryBridgeComponentCertificates.dict_source_carrier exposes it; X4 CPython remains external"⟩
  , ⟨"N4-DO4", .dictOwnership, .proved,
      "DictRefs.dictSource_hash_failure / dictSource_hash_success_known_pre (PyObject_Hash failure and success) with M6 DictSourceCarrier: DictOwnership.DictSourceCarrier / dictSourceCarrier_contract / witness_dictSourceCarrier_empty package the source dict contract and post MultiSafe; Integration.Memory.memoryBridgeComponentCertificates exposes the carrier; X4 CPython hash/interpreter semantics remain external"⟩
  , ⟨"N4-DO5", .dictOwnership, .proved,
      "DictRefs.dictSourceLoop_ok / dictSourceLoop_fail (pair-loop composition; distinct owned pair ids and pair-step premises) with M6 DictSourceCarrier: DictOwnership.DictSourceCarrier / dictSourceCarrier_contract / witness_dictSourceCarrier_empty supply the composed loop contract and post MultiSafe; Integration.Memory.memoryBridgeComponentCertificates.dict_source_carrier exposes it; X4 CPython remains external"⟩
  , ⟨"N4-DO1M", .dictOwnership, .proved,
      "DictMultiplicity.dictInsert_multiSafe / knownHashSetItem_contract_multiSafe / dictSource_pair_success_multiSafe and witness_dictInsert_multiSafe_duplicate"⟩
  , ⟨"N4-DO2M", .dictOwnership, .proved,
      "DictMultiplicity.knownHash_err_multiSafe / dictSource_pair_failure_multiSafe (one-occurrence release under MultiSafe)"⟩
  , ⟨"N4-DO3M", .dictOwnership, .proved,
      "DictMultiplicity.dictReplace_multiSafe / knownHashSetItem_replace_multiSafe / dictSource_pair_replace_multiSafe (duplicate-key replacement under MultiSafe)"⟩
  , ⟨"N4-DO5M", .dictOwnership, .proved,
      "DictMultiplicity.dictSourceLoop_ok_multiSafe / dictSourceLoop_fail_multiSafe (frame-based pair-loop composition under MultiSafe; callers supply per-step frames as in DictRefs Safe)"⟩
  , ⟨"N4-RC1", .refcounts, .proved,
      "Register.acquire_duplicate_not_safe is the kernel-checked counterexample settling the legacy single-Nodup Invocation.Safe model limitation; the shipped cached-key/singleton multiplicity path is closed by N4-RC1M MultiSafe and MultiplicityChecks.witness_duplicate_singleton_multiSafe"⟩
  , ⟨"N4-RC1M", .refcounts, .proved,
      "Multiplicity.acquire_multiSafe / acquire_duplicate_multiSafe / releaseOne_multiSafe / Safe.toMultiSafe and MultiplicityChecks.witness_duplicate_singleton_multiSafe (multiplicity-owned C2 extension accepts duplicate cached references while retaining borrow and exception invariants)"⟩
  , ⟨"N4-RC2", .refcounts, .proved,
      "BytesSink.sinkRelease_safe / sinkTake_safe"⟩
  , ⟨"N4-RC3", .refcounts, .proved,
      "ShippedFaultFreedom.releaseOneAll_no_double_release (exact occurrence discharge and no double release of an exhausted id)"⟩
  , ⟨"N4-EX1", .exceptions, .proved,
      "BytesSink.sinkRelease_safe (errRefs exclusion)"⟩
  , ⟨"N4-EX2", .exceptions, .proved,
      "DictRefs.dictSource_pair_failure_errRefs_nil: a failed private known-hash insert installs an exception with no value or traceback, so t.errRefs = [] and the caller error-slot premise is removed from DictRefs.dictSource_pair_failure; DictOwnership.DictSourceCarrier / dictSourceCarrier_contract / witness_dictSourceCarrier_empty expose the carrier; X4 CPython exception discipline remains external"⟩
  , ⟨"N4-FF1", .ffiBoundary, .proved,
      "C3Walls.bytesAsString_raw_exact / bytesAsStringAndSize_raw_len_exact / byteArrayAsString_raw_exact / byteArraySize_exact / unicodeAsUTF8AndSize_raw_len_exact / objectGetBuffer_raw_len_exact: the C3 posts tie every borrowed span and buffer pointer to the canonical bufferPtrRepr of the live cell and the length to the concrete payload size; BoundaryWalls.bytesAsStringAndSize_raw_exact / unicodeAsUTF8AndSize_raw_exact / bytesAsStringAndSize_raw_deterministic / unicodeAsUTF8AndSize_raw_deterministic record the same exactness at the boundary; C3Interface.C3StrengthenedPostClauses names the seven clauses of InputOps.Admissible; ShippedFaultFreedom.imageOpsWith_c3_bridge / imageOps_admissible / unicodePostOk_realization / bytesPostOk_realization / byteArrayPostOk_realization / getBufferPostOk_realization realize the exact posts over the payload image; BufferTokenProvenance closes unique-token active-record removal and exact single-record release under the unique-token contract precondition"⟩
  , ⟨"N4-FF2", .ffiBoundary, .proved,
      "Register.bytesAsString_raw_canonical / C3Walls.bytesAsString_raw_exact and BoundaryWalls.bytesAsStringAndSize_raw_exact / unicodeAsUTF8AndSize_raw_exact: the former arbitrary-pointer bytes/Unicode slack is closed by exact canonical-pointer posts (bytearray queries remain exact by C3Walls.byteArrayAsString_raw_exact / byteArraySize_exact)"⟩
  , ⟨"N4-FF3", .ffiBoundary, .proved,
      "BufferTokenProvenance: objectGetBuffer and bufferRelease require a unique-token ledger (Invocation.tokensNodup); acquireBuffer_preserves_tokensNodup / releaseBufferToken_preserves_tokensNodup / bufferRelease_exact_single_record / bufferRelease_contract_exact / bufferReleaseOne_contract_exact establish exact single-record removal and unique token provenance; Register.bufferRelease_token_post_eq_register and MultiRelease.bufferRelease_token_oneOccurrence state the one-occurrence consequences"⟩
  , ⟨"N4-FF4", .ffiBoundary, .proved,
      "RawPayloadBridge: PayloadSource image, sampleSpanRead/sampleGetBuffer, exact bytearray query and buffer-acquisition contracts, descriptor-aware getBuffer pointer realization and cell-image release correspondence under ExportSurvival, and witness_rawPayload_four; rawPayloadResidualWalls is empty (lastReferenceRelease and arbitraryC3Pointer closed)"⟩
  , ⟨"N4-FF5", .ffiBoundary, .proved,
      "ShippedFaultFreedom.imageOps_c3_bridge / ShippedFaultFreedom.imageOpsWith_c3_bridge: the concrete payload-image operations (including descriptor-aware imageOpsWith) satisfy InputOps.Admissible and the definitionally equivalent C3StrengthenedPostClauses; C3Model realization theorems expose the exact C3 postOk results over the image, N4-FF1/N4-FF2 are closed by the exact canonical-pointer span posts, N4-FF3 is closed by BufferTokenProvenance, and N4-FF4 is closed by the descriptor-aware pointer and active-export survival realizations"⟩
  , ⟨"N4-CB1", .compilerBoundary, .external,
      "X3 stock Zig compiler / LLVM not formalized"⟩ ]

theorem obligations_cover_areas (a : ObligationArea) :
    obligations.any (fun o => o.area == a) = true := by
  cases a <;> decide

theorem obligation_ids_distinct :
    (obligations.map (fun o => o.id)).Nodup := by decide

theorem obligations_not_all_unproved :
    obligations.all (fun o => o.status != .proved) == false := by decide

/-! ## External assumptions -/

inductive ExternalSystem where
  | zigCompilerLLVM | cpythonInterpreter | platformAllocatorLibc | machine
  | stockZigTranscription
deriving DecidableEq, Repr

structure ExternalAssumption where
  system : ExternalSystem
  statement : String
deriving Repr, DecidableEq

def externalAssumptions : List ExternalAssumption :=
  [ ⟨.zigCompilerLLVM,
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"⟩
  , ⟨.cpythonInterpreter,
      "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline"⟩
  , ⟨.platformAllocatorLibc,
      "malloc/free and the platform allocator satisfy the M1 local allocation and free contract"⟩
  , ⟨.machine,
      "the x86-64 SysV calling convention, pointer encoding and little-endian integer representation hold"⟩
  , ⟨.stockZigTranscription,
      "the audited source text is the pinned stock Zig text with the recorded sha256"⟩ ]

theorem externalSystems_cover (x : ExternalSystem) :
    externalAssumptions.any (fun a => a.system == x) = true := by
  cases x <;> decide

theorem external_statements_nonempty :
    externalAssumptions.all (fun a => decide (a.statement ≠ "")) = true := by decide

/-! ## Statement walls with kernel-checked counterexamples -/

/-- C2's owned set is a set of identities.  Two `Py_INCREF`s of the same id
therefore produce a duplicate `owned` list and leave `Invocation.Safe`; the
shipped fused builder does exactly that for a cached key or an immortal
singleton pushed twice.  This is a genuine model limitation, not a source bug,
and is why the refcount bridge treats `sinkTake`/slot ownership one reference at
a time. -/
theorem acquire_duplicate_not_safe {S : Singletons} {s : Invocation} {o : ObjId} :
    ¬ Invocation.Safe S ((s.acquire o).acquire o) := by
  intro hsafe
  have hown : ((s.acquire o).acquire o).owned = o :: o :: s.owned := by
    simp [Invocation.acquire]
  have hnd := hsafe.1.2.2.1
  rw [hown] at hnd
  exact (List.nodup_cons.mp hnd).1 (by simp)

/-- The former raw pointer slack is closed: the `PyBytes_AsString` post returns
the canonical `bufferPtrRepr` pointer of the live bytes cell. -/
theorem bytesAsString_raw_canonical {E : Env} {s : Invocation} {o : ObjId}
    {p : Nat} (hpre : ∃ bt : Bytes, CellIs s o (.bytes bt)) :
    (bytesAsString E).postOk s [.obj (some o)] (.raw p) [] s ↔
      p = bufferPtrRepr o 0 := by
  rw [bytesAsString_post_exact]
  exact ⟨fun ⟨_, _, hr, _, _⟩ => by cases hr; rfl,
    fun hp => ⟨hpre.choose, hpre.choose_spec, by rw [hp], rfl, rfl⟩⟩

/-- Every successful `PyBuffer_Release` post moves to `releaseBufferToken` for
the named token, which discharges one owned occurrence of the first matching
record's view object and leaves every other owned id's occurrence count
unchanged.  The contract precondition carries the unique-token ledger
(`Invocation.tokensNodup`), so the ledger filter drops exactly that one record
(`BufferTokenProvenance.bufferRelease_exact_single_record`). -/
theorem bufferRelease_token_post_eq_register {E : Env} {s : Invocation}
    {tok : Int} {r : ApiResult} {out : List Arg} {t : Invocation}
    (hpost : (bufferRelease E).postOk s [.num tok] r out t) :
    ∃ b, lookupBufferToken s tok.toNat = some b ∧
      t = s.releaseBufferToken tok.toNat ∧
      (t.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1) ∧
      ∀ o, o ≠ b.viewObj → t.owned.occurs o = s.owned.occurs o := by
  rw [bufferRelease_post_exact] at hpost
  obtain ⟨-, b, htok, hown, -, -, -, ht⟩ := hpost
  refine ⟨b, htok, ht, ?_, ?_⟩
  · rw [ht, releaseBufferToken_owned htok]
    exact List.occurs_removeFirstOwned hown
  · intro o ho
    rw [ht, releaseBufferToken_owned htok]
    exact List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := b.viewObj) (x := o) ho

/-- C4's private resize post is only available under the caller-side
`PrivateBytesPre`: the interface also carries `Invocation.Unshared` and
`Invocation.KeyFree`.  `BytesSink` makes those caller obligations explicit. -/
theorem privateBytesPre_has_contract {E : Env} {s : Invocation} {o : ObjId} {n : Int}
    (h : PrivateBytesPre E s o n) :
    (bytesResize E).pre s [.obj (some o), .num n] ∧
      Invocation.Unshared s o ∧ Invocation.KeyFree s o :=
  ⟨h.contract, h.unshared, h.keyFree⟩

/-! ## North-star gap status -/

inductive NorthStarMemoryItem where
  | M2 | M3 | M4
deriving DecidableEq, Repr

inductive NorthStarStatus where
  | allClosed | external | sourcePartial | sourceBlocked
deriving DecidableEq, Repr

/-- M2/M3 are closed from E5/P6/M6 carriers (conditional only on named X3-X5);
M4 is the named external X3-X5 FFI/ABI boundary, stock Zig/LLVM not formalized. -/
def northStarStatus : NorthStarMemoryItem → NorthStarStatus
  | .M2 => .allClosed
  | .M3 => .allClosed
  | .M4 => .external


theorem northStar_not_complete :
    northStarStatus .M4 ≠ .allClosed := by decide

theorem northStar_M2_closed : northStarStatus .M2 = .allClosed := rfl
theorem northStar_M3_closed : northStarStatus .M3 = .allClosed := rfl
theorem northStar_M4_external : northStarStatus .M4 = .external := rfl

theorem obligations_closed :
    obligations.all (fun o =>
      o.status == .proved || o.status == .external) = true := by decide

theorem obligations_no_open_rows :
    obligations.all (fun o =>
      o.status != .open && o.status != .conditional &&
        o.status != .wall) = true := by decide

theorem obligations_external_only_cb1 :
    (obligations.filter (fun o => o.status == .external)).map
      (fun o => o.id) = ["N4-CB1"] := by decide

#print axioms obligations_cover_areas
#print axioms obligation_ids_distinct
#print axioms obligations_not_all_unproved
#print axioms obligations_closed
#print axioms obligations_no_open_rows
#print axioms obligations_external_only_cb1
#print axioms northStar_M2_closed
#print axioms northStar_M3_closed
#print axioms northStar_M4_external
#print axioms northStar_not_complete
#print axioms obligations

end Zjson.MemoryBridge
