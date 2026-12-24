/-
C3 consequences for the input-buffer bridge.

The strengthened C3 contracts tie `PyBytes_AsString`,
`PyBytes_AsStringAndSize`, `PyUnicode_AsUTF8AndSize`,
`PyByteArray_AsString` and `PyByteArray_Size` to the concrete cell and its
exact canonical pointer/length, and tie `PyObject_GetBuffer` to the resolved
contiguous descriptor with exact pointer, length and `PyBUF_CONTIG_RO` flags.
The strengthened `PyBuffer_Release` post names a scalar token and moves to
`releaseBufferToken` for that token; the strengthened contract requires a
unique-token ledger (`Invocation.tokensNodup`), and `BufferTokenProvenance`
proves exact single-record removal and uniqueness preservation.  The
`InputOps.Admissible` span/length clause correspondence is in `C3Interface`,
and the concrete payload-image realizations are in `C3Model`.
-/
import Zjson.MemoryBridge.BoundaryWalls
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-- The `PyBytes_AsString` success pointer is exactly the canonical pointer of
the live `.bytes` cell. -/
theorem bytesAsString_raw_exact {E : Env} {s : Invocation}
    {o : ObjId} {p : Nat} :
    (bytesAsString E).postOk s [.obj (some o)] (.raw p) [] s ↔
      ∃ bt, CellIs s o (.bytes bt) ∧ p = bufferPtrRepr o 0 := by
  rw [bytesAsString_post_exact]
  constructor
  · rintro ⟨bt, hcell, hr, -, -⟩
    exact ⟨bt, hcell, by cases hr; rfl⟩
  · rintro ⟨bt, hcell, hp⟩
    exact ⟨bt, hcell, by simp [hp], rfl, rfl⟩

/-- The `PyBytes_AsStringAndSize` success out-slots are exactly the canonical
pointer of the live `.bytes` cell and its payload size. -/
theorem bytesAsStringAndSize_raw_len_exact {E : Env} {s : Invocation}
    {o : ObjId} {p : Nat} {n : Int} :
    (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
        (.int 0) [.num (p : Int), .num n] s ↔
      ∃ bt, CellIs s o (.bytes bt) ∧ p = bufferPtrRepr o 0 ∧ n = bt.size := by
  rw [bytesAsStringAndSize_post_exact]
  constructor
  · rintro ⟨bt, hcell, -, hout, -⟩
    have hp : (p : Int) = (bufferPtrRepr o 0 : Int) := by
      have h1 := congrArg (fun xs : List Arg => xs.head?) hout
      simpa using h1
    have hn : n = (bt.size : Int) := by
      have h2 := congrArg (fun xs : List Arg => xs[1]?) hout
      simp at h2
      exact h2
    have hp' : p = bufferPtrRepr o 0 := Int.ofNat.inj hp
    exact ⟨bt, hcell, hp', hn⟩
  · rintro ⟨bt, hcell, hp, hn⟩
    exact ⟨bt, hcell, rfl, by simp [hp, hn], rfl⟩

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
    exact ⟨ba, hcell, by simp [hp], rfl, rfl⟩

/-- The `PyUnicode_AsUTF8AndSize` success out-slots are exactly the canonical
pointer of the live string cell and its UTF-8 byte length. -/
theorem unicodeAsUTF8AndSize_raw_len_exact {E : Env} {s : Invocation}
    {o : ObjId} {p : Nat} {n : Int} :
    (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0]
        (.raw p) [.num n] s ↔
      ∃ st, CellIs s o (.str st) ∧ p = bufferPtrRepr o 0 ∧
        n = st.utf8Length := by
  rw [unicodeAsUTF8AndSize_post_exact]
  constructor
  · rintro ⟨st, hcell, hr, hout, -⟩
    have hp : p = bufferPtrRepr o 0 := by cases hr; rfl
    have hn : n = (st.utf8Length : Int) := by
      have h := congrArg (fun xs : List Arg => xs.head?) hout
      simpa using h
    exact ⟨st, hcell, hp, hn⟩
  · rintro ⟨st, hcell, hp, hn⟩
    exact ⟨st, hcell, by rw [hp], by simp [hn], rfl⟩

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
`releaseBufferToken tok.toNat`, and two successful posts for the same token
agree on that state.  The contract precondition now carries the unique-token
ledger (`Invocation.tokensNodup`), and `BufferTokenProvenance` establishes
exact single-record removal from that precondition. -/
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
ledger record carrying that token; under the unique-token contract
precondition the matching record is unique. -/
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
