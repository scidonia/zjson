/-
Boundary-wall evidence for the N4 bridge.  The shipped
`zigolean_fused_ext.materialize` frame obligation is not proved here: this tree
has no instantiated M1 source semantics for `materialize`, and the C2 ownership
set cannot represent the builder's duplicate cached-key/singleton references
(`Register.acquire_duplicate_not_safe`).  The frame contract is not a
consequence of the input boundary alone: a parser that drops an existing cell
violates it.  The shipped `InputOps.Admissible` obligation remains a wall:
C3/C7 do not establish the M1 span/provenance and release-token conditions for
every shipped call path; the former raw/C3 wall rows
(`lastReferenceRelease`, `arbitraryC3Pointer`) are now closed in
`C3Model`/`RawPayloadBridge`, and unique-token release is closed by
`BufferTokenProvenance`.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-- The parser frame contract is not automatic from the input boundary: a
parser that erases an existing cell satisfies the boundary's hypotheses on a
zero-length readable span but violates `ParserAdmissible`. -/
theorem parserAdmissible_not_automatic :
    ¬ ∀ run : Mem → Span → ParseResult × Mem, ParserAdmissible run := by
  intro hall
  have hbad := hall (fun m _ => (.accepted, m.eraseCell 0))
  have hres := hbad witnessMem ⟨witnessInputPtr, 0⟩ .accepted
    (witnessMem.eraseCell 0) witnessMem_WF
    (by intro i hi; exact absurd hi (Nat.not_lt_zero i)) rfl
  obtain ⟨-, hpres⟩ := hres
  have hc : witnessMem.cells 0 = some witnessInputCell := by rfl
  have hkeep := hpres 0 witnessInputCell hc
  simp [Mem.eraseCell] at hkeep

/-- C3's `PyBytes_AsStringAndSize` post admits any raw pointer value for the
same bytes object; it does not tie the pointer to a readable cell or even a
constant value. -/
theorem bytesAsStringAndSize_raw_arbitrary {E : Env} {s : Invocation}
    {o : ObjId} {bt : Bytes} {p : Nat}
    (h : CellIs s o (.bytes bt)) :
    (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
      (.int 0) [.num (p : Int), .num (bt.size : Int)] s := by
  unfold bytesAsStringAndSize
  exact ⟨bt, p, h, rfl, rfl, rfl⟩

/-- C3's `PyUnicode_AsUTF8AndSize` post likewise admits any raw pointer value
for the same string object. -/
theorem unicodeAsUTF8AndSize_raw_arbitrary {E : Env} {s : Invocation}
    {o : ObjId} {st : PyStr} {p : Nat}
    (h : CellIs s o (.str st)) :
    (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0]
      (.raw p) [.num (st.utf8Length : Int)] s := by
  unfold unicodeAsUTF8AndSize
  exact ⟨st, p, h, rfl, rfl, rfl⟩

/-- The shipped `InputOps.Admissible` contract is an explicit wall: its span
provenance/readability clauses are not entailed by the available C3/C7 posts;
the former raw/C3 wall rows (`lastReferenceRelease`, `arbitraryC3Pointer`) are
closed in `C3Model`/`RawPayloadBridge` and unique-token release is closed by
`BufferTokenProvenance` under the contract precondition; `sampleOps_admissible`
only witnesses the interface's satisfiability. -/
theorem inputOps_admissible_wall (E : Env) :
    ∃ (s : Invocation) (o : ObjId) (bt : Bytes) (p q : Nat),
      CellIs s o (.bytes bt) ∧ p ≠ q ∧
      (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
        (.int 0) [.num (p : Int), .num (bt.size : Int)] s ∧
      (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
        (.int 0) [.num (q : Int), .num (bt.size : Int)] s := by
  let bt : Bytes := ByteString.literal [0]
  let s : Invocation :=
    { heap := [(0, { obj := .bytes bt, refcnt := 1, immortal := false })],
      owned := [], borrowed := [], err := none }
  have hcell : CellIs s 0 (.bytes bt) :=
    ⟨⟨.bytes bt, 1, false⟩, rfl, rfl⟩
  refine ⟨s, 0, bt, 0, 1, hcell, by decide, ?_, ?_⟩
  · exact bytesAsStringAndSize_raw_arbitrary (E := E) (s := s) (o := 0)
      (bt := bt) (p := 0) hcell
  · exact bytesAsStringAndSize_raw_arbitrary (E := E) (s := s) (o := 0)
      (bt := bt) (p := 1) hcell

end Zjson.MemoryBridge
