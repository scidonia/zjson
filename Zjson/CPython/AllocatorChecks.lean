/-
Closed instances for the C4 allocator, resize, private-dict, layout, probe and
buffer contracts, plus the `#print axioms` census.

Each witness exercises the named hypotheses with a concrete invocation or
layout: the allocation failure on the sampled invocation, the failed and
successful resizes of the sampled bytes cell, the presized dict's empty
denotation, the known-hash agreement at the sampled string key, the pinned
layout and probe bundles, the combined-table gate, and the acquire/release
round trip.
-/
import Zjson.CPython.Allocator
import Zjson.CPython.ApiChecks

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Allocation failure -/

theorem witness_allocErrPost :
    AllocErrPost apiInvocation .null
      ⟨.memory, "No memory", none, none⟩
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩) :=
  ⟨rfl, rfl, rfl⟩

theorem witness_allocErr_unchanged :
    (.null : ApiResult) = .null ∧
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩).heap = apiInvocation.heap ∧
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩).heap.objects =
        apiInvocation.heap.objects ∧
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩).owned = apiInvocation.owned ∧
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩).borrowed = apiInvocation.borrowed ∧
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩).err =
        some ⟨.memory, "No memory", none, none⟩ :=
  AllocErrPost.unchanged witness_allocErrPost

theorem witness_allocErr_safe :
    Invocation.Safe sampleSingletons
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩) :=
  AllocErrPost.safe witness_apiInvocation_safe witness_allocErrPost
    (by intro o ho; simp at ho)

theorem witness_allocErr_ofMemoryShape :
    AllocErrPost apiInvocation .null
      ⟨.memory, "No memory", none, none⟩
      (apiInvocation.raise ⟨.memory, "No memory", none, none⟩) :=
  AllocErrPost.ofMemoryShape ⟨rfl, rfl, rfl⟩

/-! ### Allocation freshness -/

theorem witness_allocPost_fresh_lookup :
    (apiInvocation.alloc 9 (.list [])).heap.lookup 9 =
        some ⟨.list [], 1, false⟩ ∧
      (∀ x, x ≠ 9 → (apiInvocation.alloc 9 (.list [])).heap.lookup x =
        apiInvocation.heap.lookup x) := by
  obtain ⟨o, hr, hlook, hother⟩ := AllocPost.fresh_lookup witness_listNew_post.2.1
  cases hr
  exact ⟨hlook, hother⟩

theorem witness_allocPost_fresh_notErrRef :
    (9 : ObjId) ∉ apiInvocation.errRefs :=
  AllocPost.fresh_not_errRef witness_listNew_post.2.1
    (Invocation.WellFormed.exceptionRefsLive witness_apiInvocation) rfl

/-! ### Failed resize -/

theorem witness_unshared : Invocation.Unshared resizeInvocation 9 := by
  refine ⟨by decide, ?_, by decide⟩
  intro c hc
  have hl : resizeInvocation.heap.lookup 9 =
      some ⟨.bytes bytesAbcd, 1, false⟩ := rfl
  rw [hl] at hc
  have hc' : c = ⟨.bytes bytesAbcd, 1, false⟩ := (Option.some.inj hc).symm
  rw [hc']

theorem witness_bytesResize_error_forgets :
    (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).owned ∧
      (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).borrowed ∧
      ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).heap.live 9 = false ∧
      (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).errRefs :=
  bytesResize_error_forgets (E := pinnedEnv) (s := resizeInvocation)
    (o := 9) (n := 16) (r := .int (-1)) (out := [.obj none])
    (e := ⟨.memory, "resize", none, none⟩)
    witness_bytesResize_error_post.1.2 witness_bytesResize_error_post.2 (by simp)

theorem witness_bytesResize_error_safe :
    Invocation.Safe sampleSingletons
      ((resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩) :=
  bytesResize_error_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := (resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩)
    (o := 9) (n := 16) (r := .int (-1)) (out := [.obj none])
    (e := ⟨.memory, "resize", none, none⟩)
    witness_resizeInvocation_safe witness_unshared
    witness_bytesResize_error_post.1.2
    (by intro x hx; simp at hx)
    witness_bytesResize_error_post.2

/-! ### Successful resize -/

theorem witness_bytesCell_modify_wellFormed :
    Heap.WellFormed sampleSingletons
      (resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd })) := by
  have hl : resizeHeap.lookup 9 = some ⟨.bytes bytesAbcd, 1, false⟩ := rfl
  exact bytesCell_modify_wellFormed witness_resizeHeap hl rfl
    (fun a b => Heap.keyEqualB_modify_same_bytes hl rfl a b)

theorem witness_bytesResize_ok_post :
    (bytesResize pinnedEnv).postOk resizeInvocation [.obj (some 9), .num 4]
      (.int 0) []
      { resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } := by
  refine ⟨bytesAbcd, bytesAbcd, ?_, ?_, by decide, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.bytes bytesAbcd, 1, false⟩, rfl, rfl⟩
  · exact ⟨⟨.bytes bytesAbcd, 1, false⟩, rfl, rfl⟩
  · intro i hi
    rfl

theorem witness_bytesResize_ok_safe :
    Invocation.Safe sampleSingletons
      { resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } := by
  have hl : resizeHeap.lookup 9 = some ⟨.bytes bytesAbcd, 1, false⟩ := rfl
  exact (bytesResize_ok_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := { resizeInvocation with
             heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) })
    (o := 9) (n := 4) (r := .int 0) (out := [])
    witness_resizeInvocation_safe witness_bytesResize_ok_post
    (fun a b => Heap.keyEqualB_modify_same_bytes hl rfl a b)).2.2.2.2

/-! ### Presized dict -/

theorem witness_dictNewPresized_post :
    (dictNewPresized pinnedEnv).postOk apiInvocation [.num 8] (.newRef 9) []
      (apiInvocation.alloc 9 (.dict [])) :=
  ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩

theorem witness_dictNewPresized_ok :
    ∃ o, (.newRef 9 : ApiResult) = .newRef o ∧ CellIs (apiInvocation.alloc 9 (.dict [])) o (.dict []) ∧
      (∀ es, CellIs (apiInvocation.alloc 9 (.dict [])) o (.dict es) → es = []) ∧
      (apiInvocation.alloc 9 (.dict [])).owned = o :: apiInvocation.owned ∧
      (apiInvocation.alloc 9 (.dict [])).borrowed = apiInvocation.borrowed ∧
      Invocation.Safe sampleSingletons (apiInvocation.alloc 9 (.dict [])) :=
  dictNewPresized_ok witness_apiInvocation_safe witness_dictNewPresized_post

theorem witness_dictNewPresized_err_post :
    (dictNewPresized pinnedEnv).postErr apiInvocation [.num 8] .null []
      ⟨.memory, "_PyDict_NewPresized", none, none⟩
      (apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem witness_dictNewPresized_err :
    (.null : ApiResult) = .null ∧
      (apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩).heap =
        apiInvocation.heap ∧
      (apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩).owned =
        apiInvocation.owned ∧
      (apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩).borrowed =
        apiInvocation.borrowed ∧
      Invocation.Safe sampleSingletons
        (apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩) :=
  let h := dictNewPresized_err witness_apiInvocation_safe
    witness_dictNewPresized_err_post
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Known-hash insert -/

theorem witness_knownHash_pre :
    (dictSetItemKnownHash pinnedEnv).pre apiInvocation
      [.obj (some 7), .obj (some 4), .obj (some 6), .num 97] := by
  unfold dictSetItemKnownHash
  exact ⟨[(4, 6), (5, 6)],
    ⟨⟨.dict [(4, 6), (5, 6)], 1, false⟩, rfl, rfl⟩, by decide, by decide, by decide⟩

theorem witness_knownHash_agrees :
    (97 : Int) = hashScalar
      (((apiInvocation.heap.lookup 4).map (fun c => c.obj.hashModelB)).getD 0) :=
  knownHash_agrees witness_knownHash_pre

theorem witness_knownHash_err_post :
    (dictSetItemKnownHash pinnedEnv).postErr apiInvocation
      [.obj (some 7), .obj (some 4), .obj (some 6), .num 97] (.int (-1)) []
      ⟨.type, "unhashable", none, none⟩
      (apiInvocation.raise ⟨.type, "unhashable", none, none⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem witness_knownHash_err_safe :
    Invocation.Safe sampleSingletons
      (apiInvocation.raise ⟨.type, "unhashable", none, none⟩) :=
  (knownHash_err_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation) (t := apiInvocation.raise ⟨.type, "unhashable", none, none⟩)
    (d := 7) (k := 4) (v := 6) (h := 97) (r := .int (-1)) (out := [])
    (e := ⟨.type, "unhashable", none, none⟩)
    witness_apiInvocation_safe witness_knownHash_err_post).2.2.2.2

/-! ### Layouts and probes -/

theorem witness_unicodeLayout_offsets :
    CpythonLayout.pinned.unicode.Assumptions ∧
      CpythonLayout.pinned.unicode.asciiDataOffset = 40 ∧
      CpythonLayout.pinned.unicode.asciiAltDataOffset = 48 ∧
      CpythonLayout.pinned.unicode.unitsDataOffset = 56 := by
  have h := unicodeLayout_offsets (L := CpythonLayout.pinned.unicode) (by decide)
  exact ⟨by decide, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem witness_ofMaxChar_covers_ascii :
    (match StrKind.ofMaxChar 0x7F with
     | .ascii => 0x41 ≤ 0x7F
     | .latin1 => 0x41 ≤ 0xFF
     | .bmp => 0x41 ≤ 0xFFFF
     | .ucs4 => 0x41 ≤ 0x10FFFF) :=
  StrKind.ofMaxChar_covers (m := 0x7F) (c := 0x41) (by decide) (by decide)

theorem witness_ofMaxChar_covers_ucs4 :
    (match StrKind.ofMaxChar 0x10FFFF with
     | .ascii => 0x10FFFF ≤ 0x7F
     | .latin1 => 0x10FFFF ≤ 0xFF
     | .bmp => 0x10FFFF ≤ 0xFFFF
     | .ucs4 => 0x10FFFF ≤ 0x10FFFF) :=
  StrKind.ofMaxChar_covers (m := 0x10FFFF) (c := 0x10FFFF) (by decide) (by decide)

theorem witness_ofMaxChar_least :
    (StrKind.ofMaxChar 0x10000 = .ascii → 0x10000 ≤ 0x7F) ∧
    (StrKind.ofMaxChar 0x10000 = .latin1 → 0x10000 ≤ 0xFF) ∧
    (StrKind.ofMaxChar 0x10000 = .bmp → 0x10000 ≤ 0xFFFF) ∧
    (StrKind.ofMaxChar 0x10000 = .ucs4 → 0xFFFF < 0x10000) :=
  StrKind.ofMaxChar_least (m := 0x10000) (by decide)

theorem witness_unicodeReadMode_iff :
    (pinnedUnicodeProbe.readMode = .inPlace ↔
        pinnedUnicodeProbe.asciiDetected = true ∧ pinnedUnicodeProbe.unitsDetected = true) ∧
      (pinnedUnicodeProbe.readMode = .viaInterpreter ↔
        ¬ (pinnedUnicodeProbe.asciiDetected = true ∧
          pinnedUnicodeProbe.unitsDetected = true)) :=
  UnicodeProbe.readMode_iff pinnedUnicodeProbe

theorem witness_unicodeConsistent_reads :
    (pinnedUnicodeProbe.asciiDetected = true →
        pinnedUnicodeProbe.asciiOffset = 40 ∨ pinnedUnicodeProbe.asciiOffset = 48) ∧
      (pinnedUnicodeProbe.unitsDetected = true → pinnedUnicodeProbe.unitsOffset = 56) ∧
      (pinnedUnicodeProbe.asciiDetected = true ∧ pinnedUnicodeProbe.unitsDetected = true →
        pinnedUnicodeProbe.readMode = .inPlace) :=
  UnicodeProbe.Consistent.reads witness_pinnedUnicodeProbe (by decide)

theorem witness_unicodeInterpreter :
    ({ asciiDetected := false, asciiOffset := 0,
       unitsDetected := false, unitsOffset := 0 } : UnicodeProbe).readMode =
      .viaInterpreter := by decide

theorem witness_longProbe_readback :
    CpythonLayout.pinned.long.tagOf ⟨.zero, []⟩ = pinnedLongProbe.zeroTag ∧
      CpythonLayout.pinned.long.tagOf ⟨.positive, [12345]⟩ = pinnedLongProbe.positiveTag ∧
      CpythonLayout.pinned.long.tagOf ⟨.negative, [12345]⟩ = pinnedLongProbe.negativeTag ∧
      (⟨.zero, []⟩ : PyLong).toInt = 0 ∧
      (⟨.positive, [pinnedLongProbe.positiveDigit]⟩ : PyLong).toInt = 12345 ∧
      (⟨.negative, [pinnedLongProbe.negativeDigit]⟩ : PyLong).toInt = -12345 :=
  LongProbe.Consistent.readback witness_pinnedLongProbe (by decide)

theorem witness_dictGate_fields_and_offsets :
    sampleDictGate.combined = true ∧ sampleDictGate.kind ≠ 2 ∧
      3 ≤ sampleDictGate.log2IndexBytes ∧ 0 ≤ sampleDictGate.nentries ∧
      sampleDictGate.valuesPresent = false ∧
      CpythonLayout.pinned.dict.keysIndicesOffset = 32 ∧
      32 + 2 ^ 3 * 8 ≤ CpythonLayout.pinned.dict.entriesBase 3 sampleDictGate.log2IndexBytes ∧
      CpythonLayout.pinned.dict.entryOffset 3 sampleDictGate.log2IndexBytes 1
          CpythonLayout.pinned.dict.generalEntrySize =
        CpythonLayout.pinned.dict.entryOffset 3 sampleDictGate.log2IndexBytes 0
          CpythonLayout.pinned.dict.generalEntrySize + 24 ∧
      CpythonLayout.pinned.dict.entryOffset 3 sampleDictGate.log2IndexBytes 1
          CpythonLayout.pinned.dict.unicodeEntrySize =
        CpythonLayout.pinned.dict.entryOffset 3 sampleDictGate.log2IndexBytes 0
          CpythonLayout.pinned.dict.unicodeEntrySize + 16 :=
  DictTableGate.fields_and_offsets witness_sampleDictGate (by decide) 3 0

/-! ### Buffer lifetimes -/

theorem witness_buffer_roundtrip :
    ((apiInvocation.acquire 4).release 4).heap.lookup 4 =
        some ⟨.str { kind := .ascii, codePoints := [0x61] }, 1, false⟩ ∧
      ((apiInvocation.acquire 4).release 4).owned = apiInvocation.owned ∧
      ((apiInvocation.acquire 4).release 4).borrowed =
        List.removeId apiInvocation.borrowed 4 :=
  buffer_roundtrip (S := sampleSingletons) (s := apiInvocation) (o := 4)
    (c := ⟨.str { kind := .ascii, codePoints := [0x61] }, 1, false⟩)
    witness_apiHeap rfl rfl (by decide)

theorem witness_release_no_dangling :
    (3 : ObjId) ∉ (restoreInvocation.release 3).owned ∧
      (3 : ObjId) ∉ (restoreInvocation.release 3).borrowed ∧
      (3 : ObjId) ∉ (restoreInvocation.release 3).errRefs ∧
      ∀ x, x ∈ (restoreInvocation.release 3).owned → x ≠ 3 :=
  release_no_dangling witness_restoreInvocation_safe (o := 3) (by decide) (by decide)

@[reducible] def bufferWitnessHeap : Heap :=
  sampleHeap ++ [(11, { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 1, immortal := false })]

@[reducible] def bufferWitnessInvocation : Invocation :=
  { heap := bufferWitnessHeap, owned := [3], borrowed := [], err := none, buffers := [] }

theorem witness_bufferWitnessHeap :
    Heap.WellFormed sampleSingletons bufferWitnessHeap := by
  unfold bufferWitnessHeap sampleHeap
  decide

theorem witness_bufferWitnessInvocation :
    Invocation.WellFormed sampleSingletons bufferWitnessInvocation := by
  unfold bufferWitnessInvocation bufferWitnessHeap sampleHeap
  decide

theorem witness_bufferWitnessInvocation_safe :
    Invocation.Safe sampleSingletons bufferWitnessInvocation := by
  unfold bufferWitnessInvocation bufferWitnessHeap sampleHeap
  decide

@[reducible] def bufferWitnessDescriptor : BufferDescriptor :=
  { dataOwner := 11, offset := 0, ptr := bufferPtrRepr 11 0, len := 4,
    readonly := false, contiguous := true }

theorem witness_bufferWitnessDescriptor :
    bufferWitnessInvocation.bufferDescriptor? 11 = some bufferWitnessDescriptor := by
  have hl : bufferWitnessInvocation.heap.lookup 11 =
      some { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩,
             refcnt := 1, immortal := false } := by
    rfl
  have hd := bufferDescriptor?_byteArray (s := bufferWitnessInvocation)
    (o := 11)
    (c := { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩,
            refcnt := 1, immortal := false })
    (ba := ⟨[0x61, 0x62, 0x63, 0x64]⟩) hl rfl
  simpa [bufferWitnessDescriptor] using hd

theorem witness_bufferWitnessInvariant :
    BufferInvariant bufferWitnessInvocation := by
  constructor
  · simp [bufferWitnessInvocation]
  · intro b hb
    simp [bufferWitnessInvocation] at hb

theorem witness_acquired_token_lookup :
    lookupBufferToken
        (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor) 7 =
      some { token := 7, viewObj := 11, descriptor := bufferWitnessDescriptor,
             flags := 8 } := by
  simp [lookupBufferToken, Invocation.acquireBuffer, Invocation.acquire,
    bufferWitnessInvocation, lookupBufferTokenList]

theorem witness_acquired_owned :
    (11 : ObjId) ∈
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).owned := by
  unfold Invocation.acquireBuffer Invocation.acquire
  simp [bufferWitnessInvocation]

theorem witness_acquired_err :
    (11 : ObjId) ∉
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).errRefs := by
  unfold Invocation.acquireBuffer Invocation.acquire Invocation.errRefs
  simp [bufferWitnessInvocation]

theorem witness_getBuffer_pre :
    (objectGetBuffer pinnedEnv).pre bufferWitnessInvocation
      [.obj (some 11), .num 7, .num 8] := by
  unfold objectGetBuffer
  refine ⟨by decide, ?_, rfl, by simp [bufferWitnessInvocation], rfl, ?_⟩
  · simp [Invocation.tokensNodup, bufferWitnessInvocation]
  · simp [lookupBufferToken, lookupBufferTokenList, bufferWitnessInvocation]

theorem witness_getBuffer_post :
    (objectGetBuffer pinnedEnv).postOk bufferWitnessInvocation
      [.obj (some 11), .num 7, .num 8] (.int 0)
      [.num (bufferWitnessDescriptor.ptr : Int), .num bufferWitnessDescriptor.len]
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor) := by
  unfold objectGetBuffer
  refine ⟨by decide, by decide, bufferWitnessDescriptor, witness_bufferWitnessDescriptor, ?_, rfl, rfl, ?_⟩
  · decide
  · have h7 : Int.toNat 7 = 7 := by decide
    have h8 : Int.toNat 8 = 8 := by decide
    rw [h7, h8]

theorem witness_getBuffer_acquires :
    ∃ d, bufferWitnessInvocation.bufferDescriptor? 11 = some d ∧ d.contiguous = true ∧
      bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor =
        bufferWitnessInvocation.acquireBuffer 11 7 8 d ∧
      (11 : ObjId) ∉ bufferWitnessInvocation.owned ∧
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).owned =
        11 :: bufferWitnessInvocation.owned ∧
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).borrowed =
        List.removeId bufferWitnessInvocation.borrowed 11 :=
  getBuffer_acquires witness_getBuffer_pre witness_getBuffer_post

theorem witness_bufferRelease_pre :
    (bufferRelease pinnedEnv).pre
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor) [.num 7] := by
  unfold bufferRelease
  let w : BufferExport :=
    { token := 7, viewObj := 11, descriptor := bufferWitnessDescriptor, flags := 8 }
  refine ⟨by decide, ?_, w, witness_acquired_token_lookup,
    witness_acquired_owned, witness_acquired_err⟩
  simp [Invocation.tokensNodup, Invocation.acquireBuffer, Invocation.acquire,
    bufferWitnessInvocation]

theorem witness_bufferRelease_post :
    (bufferRelease pinnedEnv).postOk
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor) [.num 7]
      .null []
      ((bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).releaseBufferToken 7) := by
  unfold bufferRelease
  refine ⟨by decide, { token := 7, viewObj := 11, descriptor := bufferWitnessDescriptor, flags := 8 },
    witness_acquired_token_lookup, witness_acquired_owned, witness_acquired_err,
    rfl, rfl, ?_⟩
  have h7 : Int.toNat 7 = 7 := by decide
  rw [h7]

theorem witness_bufferReleaseCompatible :
    BufferReleaseCompatible
      (bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor) 7 := by
  refine ⟨{ token := 7, viewObj := 11, descriptor := bufferWitnessDescriptor, flags := 8 },
    witness_acquired_token_lookup, ?_⟩
  intro b' hb' htne
  simp [Invocation.acquireBuffer, Invocation.acquire, bufferWitnessInvocation] at hb'
  subst hb'
  exact absurd rfl htne

theorem witness_getBuffer_release_safe :
    Invocation.Safe sampleSingletons
      ((bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).releaseBufferToken 7) ∧
    BufferInvariant
      ((bufferWitnessInvocation.acquireBuffer 11 7 8 bufferWitnessDescriptor).releaseBufferToken 7) :=
  getBuffer_release_safe witness_bufferWitnessInvocation_safe
    witness_bufferWitnessInvariant witness_getBuffer_pre witness_getBuffer_post
    witness_bufferRelease_pre witness_bufferRelease_post witness_bufferReleaseCompatible

/-! ### Axiom census -/

#print axioms AllocErrPost
#print axioms AllocErrPost.unchanged
#print axioms AllocErrPost.safe
#print axioms AllocErrPost.ofMemoryShape
#print axioms AllocPost.fresh_lookup
#print axioms AllocPost.fresh_not_errRef
#print axioms Invocation.Unshared
#print axioms Invocation.referenceCount_resizeDiscard_le
#print axioms bytesResize_error_forgets
#print axioms bytesResize_error_safe
#print axioms Invocation.referenceCount_bytesModify
#print axioms bytesCell_modify_wellFormed
#print axioms bytesResize_ok_safe
#print axioms dictNewPresized_ok
#print axioms dictNewPresized_err
#print axioms knownHash_agrees
#print axioms knownHash_err_safe
#print axioms unicodeLayout_offsets
#print axioms StrKind.ofMaxChar_covers
#print axioms StrKind.ofMaxChar_least
#print axioms UnicodeProbe.readMode_iff
#print axioms UnicodeProbe.Consistent.reads
#print axioms LongProbe.Consistent.readback
#print axioms PyDictLayout.entriesBase
#print axioms PyDictLayout.entryOffset
#print axioms DictTableGate.fields_and_offsets
#print axioms buffer_roundtrip
#print axioms release_no_dangling
#print axioms getBuffer_acquires
#print axioms getBuffer_release_safe

/-! ### Helper and witness census -/

#print axioms List.not_mem_removeId
#print axioms resizeDiscard_safe
#print axioms Heap.edgeCount_modify_of_lookup_children
#print axioms Heap.keyEqualB_modify_same_bytes
#print axioms StrKind.ofMaxChar_ascii_iff
#print axioms StrKind.ofMaxChar_latin1_iff
#print axioms StrKind.ofMaxChar_bmp_iff
#print axioms StrKind.ofMaxChar_ucs4_iff
#print axioms Heap.incRef_dropEdge_lookup
#print axioms witness_allocErrPost
#print axioms witness_allocErr_unchanged
#print axioms witness_allocErr_safe
#print axioms witness_allocErr_ofMemoryShape
#print axioms witness_allocPost_fresh_lookup
#print axioms witness_allocPost_fresh_notErrRef
#print axioms witness_unshared
#print axioms witness_bytesResize_error_forgets
#print axioms witness_bytesResize_error_safe
#print axioms witness_bytesCell_modify_wellFormed
#print axioms witness_bytesResize_ok_post
#print axioms witness_bytesResize_ok_safe
#print axioms witness_dictNewPresized_post
#print axioms witness_dictNewPresized_ok
#print axioms witness_dictNewPresized_err_post
#print axioms witness_dictNewPresized_err
#print axioms witness_knownHash_pre
#print axioms witness_knownHash_agrees
#print axioms witness_knownHash_err_post
#print axioms witness_knownHash_err_safe
#print axioms witness_unicodeLayout_offsets
#print axioms witness_ofMaxChar_covers_ascii
#print axioms witness_ofMaxChar_covers_ucs4
#print axioms witness_ofMaxChar_least
#print axioms witness_unicodeReadMode_iff
#print axioms witness_unicodeConsistent_reads
#print axioms witness_unicodeInterpreter
#print axioms witness_longProbe_readback
#print axioms witness_dictGate_fields_and_offsets
#print axioms witness_buffer_roundtrip
#print axioms witness_release_no_dangling
#print axioms witness_getBuffer_pre
#print axioms witness_getBuffer_post
#print axioms witness_getBuffer_acquires
#print axioms witness_bufferRelease_pre
#print axioms witness_bufferRelease_post
#print axioms witness_getBuffer_release_safe

end Zjson.CPython
