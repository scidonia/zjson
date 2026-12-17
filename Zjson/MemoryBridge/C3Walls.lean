/-
C3 consequences for the input-buffer bridge.

The strengthened C3 contracts tie `PyByteArray_AsString` and
`PyByteArray_Size` to the concrete `.byteArray` cell and its exact pointer and
length, and tie `PyObject_GetBuffer` to the resolved contiguous descriptor with
exact pointer, length and `PyBUF_CONTIG_RO` flags.  The strengthened
`PyBuffer_Release` post only names a scalar token and moves to
`releaseBufferToken` for that token; because the contract does not require
unique tokens, it does not establish exact single-record removal or unique
token provenance (the residual `arbitraryC3Token` wall in `RawPayloadBridge`).
The remaining bytes/unicode arbitrary-pointer walls live in `BoundaryWalls`,
and the `InputOps.Admissible` span/length clause correspondence is in
`C3Interface`.
-/
import Zjson.MemoryBridge.BoundaryWalls
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-- The `PyByteArray_AsString` success pointer is exactly the canonical pointer
of the live `.byteArray` cell, determined by the cell identity and offset 0. -/
theorem byteArrayAsString_raw_exact {E : Env} {s : Invocation}
    {o : ObjId} {p : Nat} :
    (byteArrayAsString E).postOk s [.obj (some o)] (.raw p) [] s ↔
      ∃ ba, CellIs s o (.byteArray ba) ∧ p = bufferPtrRepr o 0 := by
  rw [byteArrayAsString_post_exact]
  constructor
  · rintro ⟨ba, hcell, hr, -, -⟩
    exact ⟨ba, hcell, by cases hr; rfl⟩
  · rintro ⟨ba, hcell, hp⟩
    exact ⟨ba, hcell, by rw [hp], rfl, rfl⟩

/-- The `PyByteArray_Size` success length is exactly the bytearray's data
length. -/
theorem byteArraySize_exact {E : Env} {s : Invocation}
    {o : ObjId} {n : Int} :
    (byteArraySize E).postOk s [.obj (some o)] (.int n) [] s ↔
      ∃ ba, CellIs s o (.byteArray ba) ∧ n = (ba.data.length : Int) := by
  rw [byteArraySize_post_exact]
  constructor
  · rintro ⟨ba, hcell, hr, -, -⟩
    exact ⟨ba, hcell, by cases hr; rfl⟩
  · rintro ⟨ba, hcell, hn⟩
    exact ⟨ba, hcell, by rw [hn], rfl, rfl⟩

/-- The `PyObject_GetBuffer` success post is exactly the resolved contiguous
descriptor's pointer and length, with the token recorded in the acquisition
state. -/
theorem objectGetBuffer_raw_len_exact {E : Env} {s : Invocation}
    {o : ObjId} {tok flags : Int} {r : ApiResult} {out : List Arg}
    {t : Invocation} :
    (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags] r out t ↔
      0 ≤ tok ∧ flags = (PyBUF_CONTIG_RO : Int) ∧
      ∃ d, s.bufferDescriptor? o = some d ∧ d.contiguous = true ∧
        r = .int 0 ∧ out = [.num (d.ptr : Int), .num d.len] ∧
        t = s.acquireBuffer o tok.toNat flags.toNat d :=
  objectGetBuffer_post_exact

/-- Every successful `PyBuffer_Release` post for scalar token `tok` moves to
`s.releaseBufferToken tok.toNat`, and two successful posts for the same token
agree on that state.  This is only the post-state equality: without a
token-uniqueness hypothesis the contract does not establish that exactly one
active recording is removed (the residual `arbitraryC3Token` wall). -/
theorem bufferRelease_token_post_eq {E : Env} {s t u u' : Invocation}
    {tok : Int} {r r' : ApiResult} {out out' : List Arg}
    (hpost : (bufferRelease E).postOk s [.num tok] r out t)
    (hpost' : (bufferRelease E).postOk s [.num tok] r' out' u')
    (hpre : (bufferRelease E).pre s [.num tok]) :
    t = s.releaseBufferToken tok.toNat ∧ t = u' := by
  rw [bufferRelease_post_exact] at hpost hpost'
  obtain ⟨-, b, htok, hown, herr, -, -, ht⟩ := hpost
  obtain ⟨-, b', htok', -, -, -, -, ht'⟩ := hpost'
  refine ⟨ht, ?_⟩
  rw [ht, ht']

/-- After a `PyObject_GetBuffer` acquisition of token `tok`, a
`PyBuffer_Release` of that token moves to `releaseBufferToken` and leaves no
ledger record carrying that token; the filter removes every matching record,
which need not be unique (the residual `arbitraryC3Token` wall). -/
theorem objectGetBuffer_release_targets_token {E : Env}
    {s t u : Invocation} {o : ObjId} {tok flags : Int}
    {r r' : ApiResult} {out out' : List Arg}
    (hpostG : (objectGetBuffer E).postOk s
      [.obj (some o), .num tok, .num flags] r out t)
    (hpostR : (bufferRelease E).postOk t [.num tok] r' out' u) :
    ∃ d, t = s.acquireBuffer o tok.toNat flags.toNat d ∧
      u = t.releaseBufferToken tok.toNat ∧
      lookupBufferToken u tok.toNat = none := by
  rw [objectGetBuffer_post_exact] at hpostG
  obtain ⟨-, -, d, hd, hcontig, -, -, ht⟩ := hpostG
  rw [bufferRelease_post_exact] at hpostR
  obtain ⟨-, b, htok, -, -, -, -, hu⟩ := hpostR
  refine ⟨d, ht, hu, ?_⟩
  rw [hu]
  exact releaseBufferToken_lookup_self t tok.toNat

end Zjson.MemoryBridge
