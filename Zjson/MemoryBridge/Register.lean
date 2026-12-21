/-
The N4 boundary register: exact source anchors, the obligation areas this
bridge formalizes, the external CPython/compiler/libc assumptions, and the
statement walls found while connecting M1/C1-C7 to the shipped sources.

This is a register, not a completeness theorem for M2-M4.  Every item whose
proof lives in a sibling module carries that theorem's name; items that remain
caller or external obligations stay `conditional`, `open`, `wall`, or
`external`.  In particular the C2 ownership set is a single-owner identity set,
while the shipped fused builder can hold two independent owned references to a
cached key or singleton; the counterexample below is kernel-checked.  C3's
bytes and Unicode borrowed-span contracts still leave pointer provenance and
readable-span slack;
the bytearray and buffer-acquisition contracts are exact; the release contract
requires a unique-token ledger, removes exactly one record, and preserves the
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
  [ ⟨"N4-IB1", .inputBuffer, .conditional,
      "InputBuffer.fusedBoundary_preserves / ShippedFaultFreedom.fusedBoundary_fault_free (ParserAdmissible premise)"⟩
  , ⟨"N4-IB2", .inputBuffer, .conditional,
      "InputBuffer.docView_fail_preserves_input / ShippedFaultFreedom.docView_release_once (InputOps.Admissible premise)"⟩
  , ⟨"N4-IB3", .inputBuffer, .wall,
      "statement wall (not proved): no M1 source-semantics instantiation for shipped zigolean_fused_ext.materialize; ParserFrameWall.memorySafety_allows_nonInputCell_loss shows MemorySafety does not guarantee preservation of non-input cells, MaterializeTransitionAdmissible names the required M1 frame interface, and InputBuffer/BoundaryWalls.parserAdmissible_not_automatic plus ParserFrameWall.inputOps_admissible_not_entail_parserAdmissible show the boundary does not entail the frame; ShippedFaultFreedom.fusedBoundary_premises_independent confirms the two premises are independent; JsonExtSourceContracts/FusedExtSourceContracts add conditional ABI/branch contracts over FusedLoadsOps/TinyMaterializeOps admissibility without discharging this shipped-body wall; the former zigolean_tiny_materialize builder/input wall row is closed by BuilderSourceWalls/TinyRunClosure and recorded in closedBuilderTinyMaterializeWalls, so the shipped tiny-builder body has no residual parser-manifest row"⟩
  , ⟨"N4-IB4", .inputBuffer, .conditional,
      "ShippedFaultFreedom.inputCell_not_freeable / staticEmpty_not_freeable / docView_success_span_readable / fusedBoundary_span_readable / fusedBoundary_fault_free / imageOps_fusedBoundary_fault_free: conditional on InputOps.Admissible, ParserAdmissible, WF, StaticEmpty, InputLive and distinct input/empty ids, the loads boundary yields WF memory, preserves input and static cells, leaves the static cell non-freeable and any non-Zig input cell non-freeable (refused with foreignFree), and hands only readable spans to the parser"⟩
  , ⟨"N4-LA6", .localAlloc, .proved,
      "BufferGrowth.sinkGrow_fail_spec (second-allocation rollback) and BufferGrowth.sinkGrow_ok_spec (success copy/free preservation) plus noOwnerEnsure_ok_spec/fail_spec, ownerEnsure_ok_spec/fail_spec (Buffer.ensure under AllocOp/OwnerGrow contracts)"⟩
  , ⟨"N4-LA7", .localAlloc, .proved,
      "BufferGrowth.sinkGrow_ok_spec (success-branch WF, state WF, nodeCount and cap preservation)"⟩
  , ⟨"N4-LA1", .localAlloc, .proved, "LocalAlloc.m1Alloc_admissible"⟩
  , ⟨"N4-LA2", .localAlloc, .proved, "LocalAlloc.sliceAlloc_ok_spec"⟩
  , ⟨"N4-LA3", .localAlloc, .proved, "LocalAlloc.copyLoop_spec"⟩
  , ⟨"N4-LA4", .localAlloc, .proved, "LocalAlloc.scratchEnsure_ok_spec"⟩
  , ⟨"N4-LA5", .localAlloc, .proved, "LocalAlloc.scratchDeinit_spec"⟩
  , ⟨"N4-PR1", .privateResize, .conditional,
      "BytesSink.bytesSink_resize_ok_safe (PrivateBytesPre)"⟩
  , ⟨"N4-PR2", .privateResize, .conditional,
      "BytesSink.bytesSink_resize_fail_forgets (PrivateBytesPre)"⟩
  , ⟨"N4-US1", .unicodeStorage, .conditional,
      "UnicodeStorage.newAsciiString_write_bounds (UnicodeStorageAt)"⟩
  , ⟨"N4-US2", .unicodeStorage, .conditional,
      "UnicodeStorage.newUnicodeKnown_write_bounds (UnicodeStorageAt)"⟩
  , ⟨"N4-US3", .unicodeStorage, .proved,
      "UnicodeStorage.unicodeNew_failure_no_write"⟩
  , ⟨"N4-US4", .unicodeStorage, .conditional,
      "UnicodeStorage.newUnicodeFromCodes_write_bounds / newUnicodeFromCodes_stores_succeed / newUnicodeFromCodes_plan_matches_layout (UnicodeStorageAt premise)"⟩
  , ⟨"N4-US5", .unicodeStorage, .conditional,
      "UnicodeStorage.newUnicodeKnown_ascii_delegation / newUnicodeKnown_compact_write_bounds / newUnicodeKnown_plan_matches_layout (UnicodeStorageAt premise)"⟩
  , ⟨"N4-DO1", .dictOwnership, .conditional,
      "DictRefs.dictSource_pair_success (fresh unique key)"⟩
  , ⟨"N4-DO2", .dictOwnership, .conditional,
      "DictRefs.dictSource_pair_failure (private dict error)"⟩
  , ⟨"N4-DO3", .dictOwnership, .conditional,
      "DictRefs.dictSource_pair_replace (duplicate key; replaced value distinct from dict and not borrowed/exception)"⟩
  , ⟨"N4-DO4", .dictOwnership, .conditional,
      "DictRefs.dictSource_hash_failure / dictSource_hash_success_known_pre (PyObject_Hash failure and success)"⟩
  , ⟨"N4-DO5", .dictOwnership, .conditional,
      "DictRefs.dictSourceLoop_ok / dictSourceLoop_fail (pair-loop composition; distinct owned pair ids and pair-step premises)"⟩
  , ⟨"N4-DO1M", .dictOwnership, .proved,
      "DictMultiplicity.dictInsert_multiSafe / knownHashSetItem_contract_multiSafe / dictSource_pair_success_multiSafe and witness_dictInsert_multiSafe_duplicate"⟩
  , ⟨"N4-DO2M", .dictOwnership, .proved,
      "DictMultiplicity.knownHash_err_multiSafe / dictSource_pair_failure_multiSafe (one-occurrence release under MultiSafe)"⟩
  , ⟨"N4-DO3M", .dictOwnership, .proved,
      "DictMultiplicity.dictReplace_multiSafe / knownHashSetItem_replace_multiSafe / dictSource_pair_replace_multiSafe (duplicate-key replacement under MultiSafe)"⟩
  , ⟨"N4-DO5M", .dictOwnership, .proved,
      "DictMultiplicity.dictSourceLoop_ok_multiSafe / dictSourceLoop_fail_multiSafe (frame-based pair-loop composition under MultiSafe; callers supply per-step frames as in DictRefs Safe)"⟩
  , ⟨"N4-RC1", .refcounts, .wall,
      "Register.acquire_duplicate_not_safe (old Invocation.Safe owns a single Nodup set; retained unchanged)"⟩
  , ⟨"N4-RC1M", .refcounts, .proved,
      "Multiplicity.acquire_multiSafe / acquire_duplicate_multiSafe / releaseOne_multiSafe / Safe.toMultiSafe and MultiplicityChecks.witness_duplicate_singleton_multiSafe (multiplicity-owned C2 extension accepts duplicate cached references while retaining borrow and exception invariants)"⟩
  , ⟨"N4-RC2", .refcounts, .proved,
      "BytesSink.sinkRelease_safe / sinkTake_safe"⟩
  , ⟨"N4-RC3", .refcounts, .proved,
      "ShippedFaultFreedom.releaseOneAll_no_double_release (exact occurrence discharge and no double release of an exhausted id)"⟩
  , ⟨"N4-EX1", .exceptions, .proved,
      "BytesSink.sinkRelease_safe (errRefs exclusion)"⟩
  , ⟨"N4-EX2", .exceptions, .conditional,
      "DictRefs.dictSource_pair_failure (error-slot hypothesis)"⟩
  , ⟨"N4-FF1", .ffiBoundary, .wall,
      "statement wall (not proved): BoundaryWalls.inputOps_admissible_wall / bytesAsStringAndSize_raw_arbitrary / unicodeAsUTF8AndSize_raw_arbitrary retain the bytes/Unicode span slack; C3Walls.byteArrayAsString_raw_exact / byteArraySize_exact / objectGetBuffer_raw_len_exact close the bytearray and buffer-acquisition clauses; BufferTokenProvenance closes unique-token active-record removal and exact single-record release under the unique-token contract precondition; C3Interface.C3StrengthenedPostClauses names the seven clauses of InputOps.Admissible (definitionally equivalent; sampleOps_c3_clauses witnesses satisfiability, not a C3 contract instance). C3Model.Mem.ofInvocationBuffers / byteArrayPostOk_realization / getBufferPostOk_realization / releaseBufferOnePostOk_realization realize the concrete bytearray, memoryview and token-addressed release posts over the payload image, with memoryview pointer correspondence closed by Ptr.bufferPtr and Ptr.rawRepr acq.ptr = d.ptr; N4-FF2 retains the bytes/Unicode pointer gap"⟩
  , ⟨"N4-FF2", .ffiBoundary, .wall,
      "Register.bytesAsString_raw_not_tied and BoundaryWalls.bytesAsStringAndSize_raw_arbitrary / unicodeAsUTF8AndSize_raw_arbitrary (bytearray queries are exact by C3Walls.byteArrayAsString_raw_exact / byteArraySize_exact)"⟩
  , ⟨"N4-FF3", .ffiBoundary, .proved,
      "BufferTokenProvenance: objectGetBuffer and bufferRelease require a unique-token ledger (Invocation.tokensNodup); acquireBuffer_preserves_tokensNodup / releaseBufferToken_preserves_tokensNodup / bufferRelease_exact_single_record / bufferRelease_contract_exact / bufferReleaseOne_contract_exact establish exact single-record removal and unique token provenance; Register.bufferRelease_token_post_eq_register and MultiRelease.bufferRelease_token_oneOccurrence state the one-occurrence consequences"⟩
  , ⟨"N4-FF4", .ffiBoundary, .proved,
      "RawPayloadBridge: PayloadSource image, sampleSpanRead/sampleGetBuffer, exact bytearray query and buffer-acquisition contracts, descriptor-aware getBuffer pointer realization and cell-image release correspondence under ExportSurvival, and witness_rawPayload_four; rawPayloadResidualWalls is empty (lastReferenceRelease and arbitraryC3Pointer closed)"⟩
  , ⟨"N4-FF5", .ffiBoundary, .proved,
      "ShippedFaultFreedom.imageOps_c3_bridge: model-level restatement that the concrete payload-image operations satisfy InputOps.Admissible and the definitionally equivalent C3StrengthenedPostClauses; C3Model realization theorems expose the concrete C3 postOk results over the image, while N4-FF1/N4-FF2 retain the residual bytes/Unicode arbitrary-pointer weakness, N4-FF3 is closed by BufferTokenProvenance, and N4-FF4 is closed by the descriptor-aware pointer and active-export survival realizations"⟩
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

/-- C3's `PyBytes_AsString` success post returns any raw `Nat` as the borrowed
pointer; it does not tie that value to the source cell, its extent, or a
readable M1 location.  The source bridge therefore states `SpanGood` and
`Readable` itself rather than reading them out of C3. -/
theorem bytesAsString_raw_not_tied {E : Env} {s : Invocation} {o : ObjId} {p : Nat}
    (hpre : ∃ bt : Bytes, CellIs s o (.bytes bt)) :
    (bytesAsString E).postOk s [.obj (some o)] (.raw p) [] s := by
  unfold bytesAsString
  exact ⟨p, rfl, rfl⟩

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
  | allClosed | sourcePartial | sourceBlocked
deriving DecidableEq, Repr

/-- M2-M4 are deliberately not claimed complete: M2 needs the parser/encoder
source refinements, M3 the allocator/CPython buffer/private-layout contracts,
and M4 the FFI/ABI non-vacuity over the external systems. -/
def northStarStatus : NorthStarMemoryItem → NorthStarStatus
  | .M2 => .sourcePartial
  | .M3 => .sourcePartial
  | .M4 => .sourceBlocked

theorem northStar_not_complete (x : NorthStarMemoryItem) :
    northStarStatus x ≠ .allClosed := by
  cases x <;> decide

end Zjson.MemoryBridge
