/-
The missing-clause interface named by the source calls.

The C3 contracts in `Api` carry exact bytearray-query and contiguous
buffer-acquisition posts plus a release post that names the token and moves to
`releaseBufferToken` under a unique-token ledger precondition; their consequences
are in `C3Walls`, and the remaining bytes/Unicode arbitrary-pointer walls live in
`BoundaryWalls`.  `C3StrengthenedPostClauses` names the seven clauses of the
shipped `InputOps.Admissible` by the source call each stands for: the Unicode,
bytes, bytearray, and buffer span clauses, the buffer borrow clause, and the
release shape and totality clauses.  It is definitionally equivalent to
`InputOps.Admissible` and restates it at call granularity; the concrete C3
`postOk` span contracts are exact in `C3Walls` (canonical `bufferPtrRepr`
pointers), and `ShippedFaultFreedom.imageOpsWith_c3_bridge` realizes the clause bundle over
the payload image.  `sampleOps_c3_clauses` also witnesses satisfiability of the
clause-naming module, via `sampleOps_admissible`.
-/
import Zjson.MemoryBridge.C3Walls
import Zjson.MemoryBridge.InputBuffer

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-- The seven clauses of `InputOps.Admissible`, named by the source call each
stands for: `PyUnicode_AsUTF8AndSize` span, `PyBytes_AsStringAndSize` span,
`PyByteArray_AsString` span, `PyObject_GetBuffer` span and borrow, and
`PyBuffer_Release` shape and totality.  This is definitionally equivalent to
`InputOps.Admissible`, not a C3 `postOk` bridge. -/
structure C3StrengthenedPostClauses (ops : InputOps) : Prop where
  /-- `PyUnicode_AsUTF8AndSize` returns a readable span of the input's
  provenance. -/
  unicodeSpan :
    ∀ (m : Mem) (o p : Ptr) (len : Int),
      ops.kind o = .unicode → ops.unicodeUtf8 m o = some (p, len) →
        0 ≤ len → SpanGood m o p len.toNat
  /-- `PyBytes_AsStringAndSize` returns a non-negative length and a readable
  span of the input's provenance. -/
  bytesSpan :
    ∀ (m : Mem) (o p : Ptr) (len : Int),
      ops.kind o = .bytes → ops.bytesAsStringAndSize m o = some (p, len) →
        0 ≤ len ∧ SpanGood m o p len.toNat
  /-- `PyByteArray_AsString` returns a non-negative length and a readable span
  of the input's provenance. -/
  byteArraySpan :
    ∀ (m : Mem) (o p : Ptr) (len : Int),
      ops.kind o = .byteArray → ops.byteArrayAsStringAndSize m o = some (p, len) →
        0 ≤ len → SpanGood m o p len.toNat
  /-- `PyObject_GetBuffer` returns a readable span after borrow acquisition. -/
  bufferSpan :
    ∀ (m : Mem) (o : Ptr) (acq : BufferAcquire),
      ops.kind o = .memoryView → ops.getBuffer m o = .ok acq →
        0 ≤ acq.len → SpanReadable acq.after acq.ptr acq.len.toNat
  /-- `PyObject_GetBuffer` borrows the generation-matched input cell. -/
  bufferBorrow :
    ∀ (m : Mem) (o : Ptr) (acq : BufferAcquire),
      ops.kind o = .memoryView → ops.getBuffer m o = .ok acq →
        ∃ c : Cell, m.cells o.prov.id = some c ∧ c.gen = o.prov.gen ∧
          acq.after = m.setCell o.prov.id (addBorrow c)
  /-- `PyBuffer_Release` discharges one borrow of the generation-matched
  token cell. -/
  releaseShape :
    ∀ (m : Mem) (tok : Ptr) (m' : Mem),
      ops.releaseBuffer m tok = some m' →
        ∃ c : Cell, m.cells tok.prov.id = some c ∧ c.gen = tok.prov.gen ∧
          c.borrows ≠ 0 ∧
          m' = m.setCell tok.prov.id (subBorrow c)
  /-- `PyBuffer_Release` is available whenever a generation-matched cell holds
  a borrow. -/
  releaseTotal :
    ∀ (m : Mem) (tok : Ptr) (c : Cell),
      m.cells tok.prov.id = some c → c.gen = tok.prov.gen → c.borrows ≠ 0 →
        ∃ m' : Mem, ops.releaseBuffer m tok = some m'

/-- The missing-clause interface entails the shipped `InputOps.Admissible`
contract. -/
theorem inputOps_admissible_of_c3_clauses {ops : InputOps}
    (h : C3StrengthenedPostClauses ops) : ops.Admissible := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The shipped `InputOps.Admissible` contract provides the missing-clause
interface. -/
theorem c3_clauses_of_inputOps_admissible {ops : InputOps}
    (h : ops.Admissible) : C3StrengthenedPostClauses ops := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The concrete sample boundary satisfies the clause-naming interface for
every input kind; this witnesses satisfiability of the clause module, not a C3
contract instantiation. -/
theorem sampleOps_c3_clauses (kind : InputKind) :
    C3StrengthenedPostClauses (sampleOps kind) :=
  c3_clauses_of_inputOps_admissible (sampleOps_admissible kind)

end Zjson.MemoryBridge
