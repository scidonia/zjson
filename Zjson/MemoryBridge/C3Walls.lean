/-
C3 boundary walls for the input-buffer bridge.

The C3 contract of `PyByteArray_AsString` admits any raw pointer for a live
bytearray, and `PyObject_GetBuffer` admits any raw pointer and signed length
with a post-state that acquires the input object.  Neither ties the returned
span to a readable cell, and `PyBuffer_Release` releases any owned object that
is not an active error reference, not necessarily the input object that
`PyObject_GetBuffer` acquired.  The C3 contracts therefore do not entail the
`InputOps.Admissible` span/length or release-token clauses; the earlier
raw-pointer and arbitrary-token walls remain in `BoundaryWalls`.
-/
import Zjson.MemoryBridge.BoundaryWalls
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-- C3's `PyByteArray_AsString` post admits any raw pointer value for a live
bytearray with a buffer length. -/
theorem byteArrayAsString_raw_arbitrary {E : Env} {s : Invocation}
    {o : ObjId} {n : Int} {p : Nat}
    (hlive : s.heap.live o = true) (hlen : BufferLength s o n) :
    (byteArrayAsString E).postOk s [.obj (some o)] (.raw p) [] s := by
  unfold byteArrayAsString
  exact ⟨p, rfl, rfl⟩

/-- C3's `PyObject_GetBuffer` post admits any raw pointer and any buffer length
for a live unowned object, acquiring the input object. -/
theorem objectGetBuffer_raw_len_arbitrary {E : Env} {s : Invocation}
    {o : ObjId} {p : Nat} {n : Int}
    (hlive : s.heap.live o = true) (hown : o ∉ s.owned)
    (hlen : BufferLength s o n) :
    (objectGetBuffer E).postOk s [.obj (some o), .num 0, .num 0]
      (.int 0) [.num (p : Int), .num n] (s.acquire o) := by
  unfold objectGetBuffer
  exact ⟨n, p, hlen, rfl, rfl, rfl⟩

/-- A `PyObject_GetBuffer` success acquires the input object `o`, and a later
`PyBuffer_Release` may release an unrelated owned object `o'` that is not an
error reference; releasing `o'` leaves the acquired `o` owned. -/
theorem objectGetBuffer_release_can_target_other {E : Env} {s t : Invocation}
    {o o' : ObjId} {r : ApiResult} {out : List Arg}
    (hpre : (objectGetBuffer E).pre s [.obj (some o), .num 0, .num 0])
    (hpost : (objectGetBuffer E).postOk s [.obj (some o), .num 0, .num 0]
      r out t)
    (ho' : o' ∈ t.owned) (hne : o' ≠ o) (ho'err : o' ∉ t.errRefs) :
    (bufferRelease E).postOk t [.num 0] .null [] (t.release o') ∧
      o ∈ (t.release o').owned := by
  dsimp [objectGetBuffer] at hpost
  obtain ⟨n, p, hlen, hr, hout, ht⟩ := hpost
  subst ht
  constructor
  · unfold bufferRelease
    exact ⟨o', ho', ho'err, rfl, rfl⟩
  · have hno : o ≠ o' := Ne.symm hne
    simp [Invocation.acquire, Invocation.release, List.removeId, hno]

end Zjson.MemoryBridge
