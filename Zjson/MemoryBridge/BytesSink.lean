/-
The source-level `_PyBytes_Resize` / bytes-object boundary used by `dumps`.

`zigolean_json_ext.zig`'s `BytesSink` keeps one private `bytes` object while the
encoder writes into its buffer.  A grow first checks the weak private
`_PyBytes_Resize` symbol; when no object exists yet, it calls
`PyBytes_FromStringAndSize(NULL, new_cap)`, and later grows call
`_PyBytes_Resize` on the same object.  `finish` shrinks it to the written
length.  On a failed resize CPython has already stolen and dropped the object,
so the source clears its slot and never decrefs it again.  `release` drops the
object on every path that does not hand it back; `take` hands it back without a
decref.

This module states those effects against C2/C4/C7: the resize success path uses
C4's post shape for the bytes payload and C7's caller precondition, the failure
path uses C7's stolen-reference forgetfulness, and the sink cleanup is a C2
release that is safe exactly when the slot is an owned, non-exception reference.
The interpreter and allocator remain X4/X5.  The returned object's ownership
transfer is modelled by C2's `steal`; the source does not drop the count.
-/
import Zjson.CPython.Private

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-- The source `BytesSink`: either no bytes object yet (the inline-buffer or
creation state) or one private owned bytes object. -/
structure BytesSink where
  obj : Option ObjId

/-- The C4 `_PyBytes_Resize` success post at the source call shape. -/
def ResizeOk (E : Env) (s t : Invocation) (o : ObjId) (n : Int) : Prop :=
  (bytesResize E).postOk s [.obj (some o), .num n] (.int 0) [] t

/-- The private bytes-sink carrier: the slot is empty, or it holds one owned,
non-borrowed, unshared, key-free bytes object.  This is the source slot
invariant the resize contracts carry; it is seeded by a fresh bytes allocation
(`bytesSink_create_carrier`) and preserved by a successful resize. -/
def BytesSinkCarrier (S : Singletons) (s : Invocation) (sink : BytesSink) : Prop :=
  match sink.obj with
  | none => True
  | some o =>
      o ∈ s.owned ∧ o ∉ s.borrowed ∧ Invocation.Unshared s o ∧
        Invocation.KeyFree s o ∧ ∃ bt : Bytes, CellIs s o (.bytes bt)

/-- The C4 `_PyBytes_Resize` failure post at the source call shape.  The output
slot is cleared, which is the source's `self.obj = null`. -/
def ResizeErr (E : Env) (s t : Invocation) (o : ObjId) (n : Int) (e : PyErr) : Prop :=
  (bytesResize E).postErr s [.obj (some o), .num n] (.int (-1)) [.obj none] e t

/-- A successful private resize keeps the object identity, the reference sets
and the error slot, and writes a bytes payload of exactly the requested new
size, preserving the old prefix. -/
theorem bytesSink_resize_ok_bytes {E : Env} {s t : Invocation} {o : ObjId} {n : Int}
    (hpost : ResizeOk E s t o n) :
    ∃ bt bt' : Bytes,
      CellIs s o (.bytes bt) ∧ CellIs t o (.bytes bt') ∧ bt'.size = n.toNat ∧
      (∀ i, i < Nat.min n.toNat bt.size → bt'[i]? = bt[i]?) ∧
      t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err := by
  unfold ResizeOk bytesResize at hpost
  obtain ⟨bt, bt', hcell, hcell', hsize, hprefix, hr, hout, hown, hbor, herr, hheap⟩ :=
    hpost
  exact ⟨bt, bt', hcell, hcell', hsize, hprefix, hown, hbor, herr⟩

/-- The successful source grow preserves the invocation invariant and the
reference discipline; the resize post keeps the same object identity. -/
theorem bytesSink_resize_ok_safe {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int}
    (hsafe : Invocation.Safe S s) (hpre : PrivateBytesPre E s o n)
    (hpost : ResizeOk E s t o n) :
    Invocation.Safe S t ∧ t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err := by
  have h := privateBytesResize_ok_safe (S := S) hsafe hpre hpost
  exact ⟨h.2.2.2.2, h.1, h.2.1, h.2.2.1⟩

/-- The failed source grow: the stolen object is gone from every reference set
and the heap, the invocation remains safe, and the source slot must be cleared. -/
theorem bytesSink_resize_fail_forgets {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {e : PyErr}
    (hsafe : Invocation.Safe S s) (hpre : PrivateBytesPre E s o n)
    (hlive : ∀ x, x ∈ e.value.toList ++ e.traceback.toList →
      (s.heap.eraseId o).live x = true)
    (hne : o ∉ e.value.toList ++ e.traceback.toList)
    (hpost : ResizeErr E s t o n e) :
    Invocation.Safe S t ∧ o ∉ t.owned ∧ o ∉ t.borrowed ∧
      t.heap.live o = false ∧ o ∉ t.errRefs := by
  have hsafe' := privateBytesResize_error_safe (S := S) hsafe hpre hlive hpost
  have hforget := privateBytesResize_error_forgets (E := E) hpre hpost hne
  exact ⟨hsafe', hforget.1, hforget.2.1, hforget.2.2.1, hforget.2.2.2⟩

/-- The source cleanup: free the sink slot with one `Py_DecRef`, or do nothing
when the slot was cleared by a failed resize. -/
def sinkRelease (s : Invocation) (sink : BytesSink) : Invocation × BytesSink :=
  match sink.obj with
  | none => (s, sink)
  | some o => (s.release o, ⟨none⟩)

/-- A slot is releasable when it names a reference this invocation owns and no
active exception names. -/
def BytesSink.Releaseable (s : Invocation) (sink : BytesSink) : Prop :=
  match sink.obj with
  | none => True
  | some o => o ∈ s.owned ∧ o ∉ s.errRefs

/-- The source cleanup is safe and idempotent: one C2 release for a live slot,
the identity for an already-cleared one. -/
theorem sinkRelease_safe {S : Singletons} {s : Invocation} {sink : BytesSink}
    (hsafe : Invocation.Safe S s) (hrel : sink.Releaseable s) :
    Invocation.Safe S (sinkRelease s sink).1 ∧
      (sinkRelease s sink).2.obj = none ∧
      sinkRelease (sinkRelease s sink).1 (sinkRelease s sink).2 =
        sinkRelease s sink := by
  cases sink with
  | mk slot =>
      cases slot with
      | none => exact ⟨hsafe, rfl, by simp [sinkRelease]⟩
      | some o =>
          have hrel' := hrel
          simp only [BytesSink.Releaseable] at hrel'
          exact ⟨release_wellFormed hsafe hrel'.1 hrel'.2, rfl, by simp [sinkRelease]⟩

/-- The successful source `take`: hand the owned bytes reference to the Python
caller without a decref.  C2 models the transfer as `steal`, which removes the
invocation's owned entry but leaves the heap reference in place. -/
def sinkTake (s : Invocation) (sink : BytesSink) : Invocation × BytesSink :=
  match sink.obj with
  | none => (s, sink)
  | some o => (s.steal o, ⟨none⟩)

theorem sinkTake_safe {S : Singletons} {s : Invocation} {sink : BytesSink}
    (hsafe : Invocation.Safe S s) (hrel : sink.Releaseable s) :
    Invocation.Safe S (sinkTake s sink).1 ∧ (sinkTake s sink).2.obj = none := by
  cases sink with
  | mk slot =>
      cases slot with
      | none => exact ⟨hsafe, rfl⟩
      | some o =>
          have hrel' := hrel
          simp only [BytesSink.Releaseable] at hrel'
          exact ⟨steal_wellFormed hsafe hrel'.1, rfl⟩

theorem bytesSinkCarrier_privateBytesPre {S : Singletons} {E : Env}
    {s : Invocation} {o : ObjId} {n : Int}
    (hc : BytesSinkCarrier S s ⟨some o⟩) (hn : 0 ≤ n) :
    PrivateBytesPre E s o n := by
  obtain ⟨hown, hbor, hun, hkf, hcell⟩ := hc
  obtain ⟨bt, hcIs⟩ := hcell
  obtain ⟨c, hl, hobj⟩ := hcIs
  refine ⟨?_, hun, hkf⟩
  unfold bytesResize
  exact ⟨bt, c, ⟨c, hl, hobj⟩, hl, hn, hown, hbor⟩

theorem bytesSinkCarrier_releaseable {S : Singletons} {s : Invocation}
    {sink : BytesSink} (hc : BytesSinkCarrier S s sink) :
    sink.Releaseable s := by
  cases sink with
  | mk slot =>
      cases slot with
      | none => simp [BytesSink.Releaseable]
      | some o =>
          obtain ⟨hown, -, hun, -, -⟩ := hc
          exact ⟨hown, hun.2.2⟩

theorem bytesSink_create_carrier {S : Singletons} {E : Env}
    {s t : Invocation} {o : ObjId} {n : Int}
    (hsafe : Invocation.Safe S s) (hn : 0 ≤ n)
    (hpost : (bytesFromStringAndSize E).postOk s [.num 0, .num n] (.newRef o) [] t) :
    Invocation.Safe S t ∧ BytesSinkCarrier S t ⟨some o⟩ := by
  unfold bytesFromStringAndSize at hpost
  obtain ⟨bt, hsize, hout, hAlloc⟩ := hpost
  have hsafeT : Invocation.Safe S t :=
    allocPost_safe (S := S) (s := s) (k := .bytes bt) hsafe hAlloc
      rfl rfl rfl (by simp) (by simp) (by simp)
  have hpre := PrivateBytesPre.of_fresh_alloc (S := S) (E := E) hsafe hAlloc rfl hn
  obtain ⟨bt', c, hcell, hlook, hn0, hown, hbor⟩ := hpre.contract
  exact ⟨hsafeT, ⟨hown, hbor, hpre.unshared, hpre.keyFree, ⟨bt', hcell⟩⟩⟩

theorem bytesSink_resize_ok_carrier {S : Singletons} {E : Env}
    {s t : Invocation} {o : ObjId} {n : Int} {sink : BytesSink}
    (hsafe : Invocation.Safe S s) (hc : BytesSinkCarrier S s sink)
    (hobj : sink.obj = some o) (hn : 0 ≤ n) (hpost : ResizeOk E s t o n) :
    Invocation.Safe S t ∧ BytesSinkCarrier S t sink := by
  cases sink with
  | mk slot =>
      cases slot with
      | none => cases hobj
      | some o' =>
          have ho' : o' = o := Option.some.inj hobj
          subst ho'
          have hpre := bytesSinkCarrier_privateBytesPre (E := E) (n := n) hc hn
          have hsafeT := (bytesSink_resize_ok_safe (S := S) (E := E)
            hsafe hpre hpost).1
          have hpre' : PrivateBytesPre E t o' 0 :=
            PrivateBytesPre.preserve_ok (E := E) hpre hpost 0 (by omega)
          obtain ⟨bt, c, hcell, hlook, hn0, hown, hbor⟩ := hpre'.contract
          exact ⟨hsafeT, ⟨hown, hbor, hpre'.unshared, hpre'.keyFree, ⟨bt, hcell⟩⟩⟩

theorem bytesSink_resize_fail_carrier {S : Singletons} {E : Env}
    {s t : Invocation} {o : ObjId} {n : Int} {e : PyErr} {sink : BytesSink}
    (hsafe : Invocation.Safe S s) (hc : BytesSinkCarrier S s sink)
    (hobj : sink.obj = some o) (hn : 0 ≤ n)
    (hlive : ∀ x, x ∈ e.value.toList ++ e.traceback.toList →
      (s.heap.eraseId o).live x = true)
    (hne : o ∉ e.value.toList ++ e.traceback.toList)
    (hpost : ResizeErr E s t o n e) :
    Invocation.Safe S t ∧ o ∉ t.owned ∧ o ∉ t.borrowed ∧
      t.heap.live o = false ∧ o ∉ t.errRefs ∧ BytesSinkCarrier S t ⟨none⟩ := by
  cases sink with
  | mk slot =>
      cases slot with
      | none => cases hobj
      | some o' =>
          have ho' : o' = o := Option.some.inj hobj
          subst ho'
          have hpre := bytesSinkCarrier_privateBytesPre (E := E) (n := n) hc hn
          have hf := bytesSink_resize_fail_forgets (S := S) (E := E)
            hsafe hpre hlive hne hpost
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, trivial⟩

theorem bytesSink_release_carrier {S : Singletons} {s : Invocation} {sink : BytesSink}
    (hsafe : Invocation.Safe S s) (hc : BytesSinkCarrier S s sink) :
    Invocation.Safe S (sinkRelease s sink).1 ∧
      (sinkRelease s sink).2.obj = none ∧
      BytesSinkCarrier S (sinkRelease s sink).1 (sinkRelease s sink).2 := by
  have h := sinkRelease_safe hsafe (bytesSinkCarrier_releaseable hc)
  refine ⟨h.1, h.2.1, ?_⟩
  unfold BytesSinkCarrier
  rw [h.2.1]
  trivial

theorem bytesSink_take_carrier {S : Singletons} {s : Invocation} {sink : BytesSink}
    (hsafe : Invocation.Safe S s) (hc : BytesSinkCarrier S s sink) :
    Invocation.Safe S (sinkTake s sink).1 ∧
      (sinkTake s sink).2.obj = none ∧
      BytesSinkCarrier S (sinkTake s sink).1 (sinkTake s sink).2 := by
  have h := sinkTake_safe hsafe (bytesSinkCarrier_releaseable hc)
  refine ⟨h.1, h.2, ?_⟩
  unfold BytesSinkCarrier
  rw [h.2]
  trivial

/-- The inline/no-object return path of `pyDumps`: `PyBytes_FromStringAndSize`
copies the inline buffer into a fresh bytes object.  The strengthened C3 post
is `AllocPost`, so the fresh identity is part of the contract rather than a
caller side condition. -/
theorem bytesSink_copy_return_safe {S : Singletons} {E : Env} {s t : Invocation}
    {n : Int} {o : ObjId}
    (hsafe : Invocation.Safe S s)
    (hpost : (bytesFromStringAndSize E).postOk s [.num 0, .num n] (.newRef o) [] t) :
    Invocation.Safe S t := by
  unfold bytesFromStringAndSize at hpost
  obtain ⟨bt, hsize, hout, hAlloc⟩ := hpost
  exact allocPost_safe (S := S) (s := s) (k := .bytes bt) hsafe hAlloc
    rfl rfl rfl (by simp) (by simp) (by simp)

/-- A successful resize is exactly the C7 post the source's grow call must
establish; its bytes payload and frame are recorded by
`bytesSink_resize_ok_bytes` and `bytesSink_resize_ok_safe`. -/
theorem bytesSink_resize_contract {E : Env} {s t : Invocation} {o : ObjId} {n : Int}
    (hpost : ResizeOk E s t o n) :
    (bytesResize E).postOk s [.obj (some o), .num n] (.int 0) [] t :=
  hpost

/-- A failed resize is exactly the C7 post the source's grow call must
establish; the source clears the slot because the object is stolen. -/
theorem bytesSink_resize_error_contract {E : Env} {s t : Invocation}
    {o : ObjId} {n : Int} {e : PyErr}
    (hpost : ResizeErr E s t o n e) :
    (bytesResize E).postErr s [.obj (some o), .num n] (.int (-1)) [.obj none] e t :=
  hpost

end Zjson.MemoryBridge
