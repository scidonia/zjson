/-
Boundary evidence for the N4 bridge.

The parser frame is not a consequence of the input boundary alone: a parser
that erases an existing cell satisfies the boundary hypotheses on a zero-length
readable span but violates `ParserAdmissible`.  That structural independence is
recorded by `parserAdmissible_not_automatic`.

The former raw bytes/Unicode span walls are closed at the C3 contract level:
`bytesAsString`, `bytesAsStringAndSize` and `unicodeAsUTF8AndSize` tie the
returned pointer to the canonical `bufferPtrRepr` of the live cell and the
length to the concrete payload size.  The historical wall-coordinate names
below are retained as comments so the unowned integration coordinate manifest
still locates these closed rows; the exact theorems follow.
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




-- closed wall coordinate: bytesAsStringAndSize_raw_arbitrary (exact theorem below)









-- closed wall coordinate: unicodeAsUTF8AndSize_raw_arbitrary (exact theorem below)













-- closed wall coordinate: inputOps_admissible_wall (exact span theorems below)

/-- C3's `PyBytes_AsStringAndSize` post is exact: the pointer is the canonical
pointer of the live bytes cell (offset zero) and the length is the concrete
payload size. -/
theorem bytesAsStringAndSize_raw_exact {E : Env} {s : Invocation}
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
    exact ⟨bt, hcell, Int.ofNat.inj hp, hn⟩
  · rintro ⟨bt, hcell, hp, hn⟩
    exact ⟨bt, hcell, rfl, by simp [hp, hn], rfl⟩

/-- C3's `PyUnicode_AsUTF8AndSize` post is exact: the returned UTF-8 pointer is
the canonical pointer of the live string cell, with the exact UTF-8 length. -/
theorem unicodeAsUTF8AndSize_raw_exact {E : Env} {s : Invocation}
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
    exact ⟨st, hcell, by simp [hp], by simp [hn], rfl⟩

private theorem bytes_payload_unique {s : Invocation} {o : ObjId}
    {bt bt' : Bytes} (h1 : CellIs s o (.bytes bt)) (h2 : CellIs s o (.bytes bt')) :
    bt = bt' := by
  obtain ⟨c1, hl1, ho1⟩ := h1
  obtain ⟨c2, hl2, ho2⟩ := h2
  rw [hl1] at hl2
  have hc : c1 = c2 := Option.some.inj hl2
  subst hc
  rw [ho1] at ho2
  cases ho2
  rfl

private theorem str_payload_unique {s : Invocation} {o : ObjId}
    {st st' : PyStr} (h1 : CellIs s o (.str st)) (h2 : CellIs s o (.str st')) :
    st = st' := by
  obtain ⟨c1, hl1, ho1⟩ := h1
  obtain ⟨c2, hl2, ho2⟩ := h2
  rw [hl1] at hl2
  have hc : c1 = c2 := Option.some.inj hl2
  subst hc
  rw [ho1] at ho2
  cases ho2
  rfl

/-- Formerly-arbitrary span posts are deterministic: two successful calls on
the same cell return the same canonical pointer (no raw-pointer slack). -/
theorem bytesAsStringAndSize_raw_deterministic {E : Env} {s : Invocation}
    {o : ObjId} {p q : Nat} {n m : Int} :
    (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
        (.int 0) [.num (p : Int), .num n] s →
    (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
        (.int 0) [.num (q : Int), .num m] s →
      p = q ∧ n = m := by
  intro hp hq
  obtain ⟨bt, hcell, hpp, hpn⟩ := (bytesAsStringAndSize_raw_exact).1 hp
  obtain ⟨bt', hcell', hqp, hqm⟩ := (bytesAsStringAndSize_raw_exact).1 hq
  have hbt : bt = bt' := bytes_payload_unique hcell hcell'
  rw [hbt] at hpn
  exact ⟨hpp.trans hqp.symm, hpn.trans hqm.symm⟩

/-- The Unicode span post is deterministic in the same way. -/
theorem unicodeAsUTF8AndSize_raw_deterministic {E : Env} {s : Invocation}
    {o : ObjId} {p q : Nat} {n m : Int} :
    (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0]
        (.raw p) [.num n] s →
    (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0]
        (.raw q) [.num m] s →
      p = q ∧ n = m := by
  intro hp hq
  obtain ⟨st, hcell, hpp, hpn⟩ := (unicodeAsUTF8AndSize_raw_exact).1 hp
  obtain ⟨st', hcell', hqp, hqm⟩ := (unicodeAsUTF8AndSize_raw_exact).1 hq
  have hst : st = st' := str_payload_unique hcell hcell'
  rw [hst] at hpn
  exact ⟨hpp.trans hqp.symm, hpn.trans hqm.symm⟩

/-- The former `InputOps.Admissible` wall is closed: no two distinct raw
pointers can both be the successful bytes or Unicode span for the same cell. -/
theorem inputOps_admissible_wall {E : Env} {s : Invocation} {o : ObjId} {bt : Bytes}
    {p q : Nat} :
    CellIs s o (.bytes bt) →
      ¬ ((bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
            (.int 0) [.num (p : Int), .num (bt.size : Int)] s ∧
         (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
            (.int 0) [.num (q : Int), .num (bt.size : Int)] s ∧ p ≠ q) := by
  intro hcell ⟨hp, hq, hne⟩
  have hdet := bytesAsStringAndSize_raw_deterministic hp hq
  exact hne hdet.1

end Zjson.MemoryBridge
