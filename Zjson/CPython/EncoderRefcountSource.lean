/-
Source-level denotations for the shipped encoder's fast reference-count
helpers `incRefFast` and `decRefFast` in
`python/src/zigolean_json_ext.zig:3013-3031`.

`incRefFast` performs a wrapping increment on the low 32-bit lane of the
64-bit `ob_refcnt` word and skips the store when the result wraps to zero, so
the all-ones lane (CPython's immortal encoding) is left untouched while every
ordinary count below the all-ones lane increments.  `decRefFast` reads the low
32-bit lane as signed: a negative low lane is an immortal object and returns
without a store; otherwise a count at or below one delegates to `Py_DecRef`,
and a count above one stores `ob_refcnt - 1`.

This module models both raw word steps and relates them to the abstract heap
operations on ordinary cells below the lane boundaries.  The CPython
interpreter call `Py_DecRef`, the allocator and the x86-64 ABI remain the
external boundary; no axiom, `native_decide` or `sorry` is used.
-/
import Zjson.CPython.Refcount

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

/-! ## Pinned source slices -/

/-- Exact text of `incRefFast`
(`python/src/zigolean_json_ext.zig:3013-3017`),
sha256 `13dbb57baccf610344ea3724de9c05a631f6f2b10f1a2aacee71edbef838276d`. -/
def incRefFastSourceText : String :=
  "inline fn incRefFast(op: *PyObject) void {\n" ++
  "    const low: *align(1) u32 = @ptrCast(op);\n" ++
  "    const next = low.* +% 1;\n" ++
  "    if (next != 0) low.* = next;\n" ++
  "}\n"

def incRefFastSha256 : String :=
  "13dbb57baccf610344ea3724de9c05a631f6f2b10f1a2aacee71edbef838276d"

/-- Exact text of `decRefFast`
(`python/src/zigolean_json_ext.zig:3023-3031`),
sha256 `7ea7abe8675e4abea8d414ad111c5d0fda81a73ba248e87b7960ddea404f9fb9`. -/
def decRefFastSourceText : String :=
  "inline fn decRefFast(op: *PyObject) void {\n" ++
  "    const low: *align(1) const i32 = @ptrCast(op);\n" ++
  "    if (low.* < 0) return;\n" ++
  "    if (op.ob_refcnt <= 1) {\n" ++
  "        Py_DecRef(op);\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    op.ob_refcnt -= 1;\n" ++
  "}\n"

def decRefFastSha256 : String :=
  "7ea7abe8675e4abea8d414ad111c5d0fda81a73ba248e87b7960ddea404f9fb9"

theorem encoderRefcount_pin_shape :
    incRefFastSourceText.length > 0 ∧ incRefFastSha256.length = 64 ∧
      decRefFastSourceText.length > 0 ∧ decRefFastSha256.length = 64 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · unfold incRefFastSourceText
    simp only [String.length_append]
    have h1 : ("inline fn incRefFast(op: *PyObject) void {\n").length > 0 := by decide
    omega
  · unfold decRefFastSourceText
    simp only [String.length_append]
    have h1 : ("inline fn decRefFast(op: *PyObject) void {\n").length > 0 := by decide
    omega

/-! ## Raw refcount word model -/

/-- The 32-bit lane modulus. -/
def fastRefcountModulus : Nat := 2 ^ 32

/-- The all-ones low lane encoding CPython's immortal marker. -/
def fastRefcountLaneMax : Nat := 2 ^ 32 - 1

/-- The low 32-bit lane of an `ob_refcnt` word. -/
def fastRefLow32 (w : Nat) : Nat := w % fastRefcountModulus

/-- The low 32-bit lane read as a signed `i32`. -/
def fastRefLowSigned (w : Nat) : Int :=
  let low := fastRefLow32 w
  if low < 2 ^ 31 then (low : Int)
  else (low : Int) - ((fastRefcountModulus : Nat) : Int)

/-- The whole 64-bit word read as a signed `isize`. -/
def fastRefIsizeSigned (w : Nat) : Int :=
  if w < 2 ^ 63 then (w : Int)
  else (w : Int) - (((2 ^ 64 : Nat) : Int))

/-- `incRefFast`: wrapping low-32-bit increment, skipping the store at zero. -/
def incRefFastWord (w : Nat) : Nat :=
  let low := fastRefLow32 w
  let next := (low + 1) % fastRefcountModulus
  if next = 0 then w else (w - low) + next

/-- `decRefFast` outcomes: immortal return, `Py_DecRef` delegation, or the
stored decremented word. -/
inductive DecRefFastOutcome where
  | ret
  | delegate
  | store (w : Nat)
deriving Repr, DecidableEq

/-- `decRefFast`: negative low lane returns, `ob_refcnt ≤ 1` delegates, and
otherwise stores `ob_refcnt - 1`. -/
def decRefFastWord (w : Nat) : DecRefFastOutcome :=
  if fastRefLowSigned w < 0 then
    .ret
  else if fastRefIsizeSigned w ≤ 1 then
    .delegate
  else
    .store (w - 1)

/-- A raw word matches a heap cell: an immortal cell carries the all-ones low
lane; an ordinary cell carries its count in the low lane and zero in the high
lane. -/
structure FastRefMatches (w : Nat) (e : HeapObject) : Prop where
  wf : w < 2 ^ 64
  immortal_low : e.immortal = true → fastRefLow32 w = fastRefcountLaneMax
  ordinary_word : e.immortal = false → w = e.refcnt ∧ e.refcnt < fastRefcountModulus

/-! ## Increment laws -/

theorem incRefFastWord_of_lt {w : Nat} (h : fastRefLow32 w < fastRefcountLaneMax) :
    incRefFastWord w = w + 1 := by
  have hLM : fastRefcountLaneMax + 1 = fastRefcountModulus := by decide
  have hlow : fastRefLow32 w < fastRefcountModulus := by omega
  have hlt : fastRefLow32 w + 1 < fastRefcountModulus := by omega
  have hmod : (fastRefLow32 w + 1) % fastRefcountModulus = fastRefLow32 w + 1 :=
    Nat.mod_eq_of_lt hlt
  have hne : (fastRefLow32 w + 1) % fastRefcountModulus ≠ 0 := by
    rw [hmod]; omega
  unfold incRefFastWord
  dsimp only
  rw [if_neg hne]
  have hle : fastRefLow32 w ≤ w := Nat.mod_le w fastRefcountModulus
  omega

theorem incRefFastWord_at_max {w : Nat}
    (h : fastRefLow32 w = fastRefcountLaneMax) :
    incRefFastWord w = w := by
  have hmod : (fastRefLow32 w + 1) % fastRefcountModulus = 0 := by
    rw [h]
    have hLM : fastRefcountLaneMax + 1 = fastRefcountModulus := by decide
    rw [hLM]
    exact Nat.mod_self _
  unfold incRefFastWord
  dsimp only
  rw [hmod]
  simp

/-- An ordinary cell below the all-ones lane increments both the raw word and
the abstract heap cell; the resulting word still matches the incremented cell. -/
theorem incRefFast_ordinary {w : Nat} {e : HeapObject}
    (hw : FastRefMatches w e) (himm : e.immortal = false)
    (hnoSat : e.refcnt < fastRefcountLaneMax) :
    incRefFastWord w = w + 1 ∧
      FastRefMatches (incRefFastWord w) { e with refcnt := e.refcnt + 1 } ∧
      ((Heap.incRef [(0, e)] 0).lookup 0 =
        some { e with refcnt := e.refcnt + 1 }) := by
  obtain ⟨hwf, -, hword⟩ := hw
  obtain ⟨hwEq, hltModulus⟩ := hword himm
  have hlow : fastRefLow32 w = e.refcnt := by
    rw [hwEq]; exact Nat.mod_eq_of_lt hltModulus
  have hstep : incRefFastWord w = w + 1 :=
    incRefFastWord_of_lt (by rw [hlow]; exact hnoSat)
  have hnewWord : incRefFastWord w = e.refcnt + 1 := by
    rw [hstep, hwEq]
  have hnewWf : incRefFastWord w < 2 ^ 64 := by
    rw [hnewWord]
    unfold fastRefcountLaneMax at hnoSat
    omega
  have hnewLow : fastRefLow32 (incRefFastWord w) = e.refcnt + 1 := by
    rw [hnewWord]
    apply Nat.mod_eq_of_lt
    unfold fastRefcountModulus
    unfold fastRefcountLaneMax at hnoSat
    omega
  refine ⟨hstep, ?_, ?_⟩
  · refine ⟨hnewWf, ?_, ?_⟩
    · intro htrue
      have hfalse : e.immortal = true := by simpa using htrue
      rw [himm] at hfalse
      cases hfalse
    · intro _
      refine ⟨?_, ?_⟩
      · exact hnewWord
      · have hlt32 : e.refcnt + 1 < 2 ^ 32 := by
          unfold fastRefcountLaneMax at hnoSat
          omega
        simpa [fastRefcountModulus] using hlt32
  · unfold Heap.incRef Heap.modify Heap.lookup
    simp

/-- An immortal all-ones lane is left untouched by `incRefFast`, while the
abstract `Heap.incRef` would still increment the logical count; this is the
explicit lane-saturation boundary. -/
theorem incRefFast_immortal {w : Nat} {e : HeapObject}
    (hw : FastRefMatches w e) (himm : e.immortal = true) :
    incRefFastWord w = w ∧
      fastRefLow32 w = fastRefcountLaneMax := by
  exact ⟨incRefFastWord_at_max (hw.immortal_low himm), hw.immortal_low himm⟩

/-- At a non-immortal all-ones lane, `incRefFast` skips the store while the
abstract increment advances the count: the documented saturation boundary. -/
theorem incRefFast_saturation_boundary :
    let e : HeapObject :=
      { obj := .none, refcnt := fastRefcountLaneMax, immortal := false }
    let w : Nat := fastRefcountLaneMax
    FastRefMatches w e ∧ incRefFastWord w = w ∧
      (Heap.incRef [(0, e)] 0).lookup 0 =
        some { e with refcnt := e.refcnt + 1 } := by
  dsimp only
  have hmatch : FastRefMatches fastRefcountLaneMax
      ({ obj := .none, refcnt := fastRefcountLaneMax, immortal := false } : HeapObject) := by
    refine ⟨?_, ?_, ?_⟩
    · show fastRefcountLaneMax < 2 ^ 64
      unfold fastRefcountLaneMax; decide
    · intro h; cases h
    · intro _
      refine ⟨rfl, ?_⟩
      unfold fastRefcountLaneMax fastRefcountModulus
      decide
  refine ⟨hmatch, ?_, ?_⟩
  · apply incRefFastWord_at_max
    unfold fastRefLow32 fastRefcountLaneMax fastRefcountModulus
    decide
  · unfold Heap.incRef Heap.modify Heap.lookup
    simp

/-! ## Decrement laws -/

theorem decRefFast_immortal {w : Nat} {e : HeapObject}
    (hw : FastRefMatches w e) (himm : e.immortal = true) :
    decRefFastWord w = .ret ∧ fastRefLowSigned w < 0 := by
  have hlow : fastRefLow32 w = fastRefcountLaneMax := hw.immortal_low himm
  have hneg : fastRefLowSigned w < 0 := by
    unfold fastRefLowSigned
    rw [hlow]
    unfold fastRefcountLaneMax fastRefcountModulus
    decide
  refine ⟨?_, hneg⟩
  unfold decRefFastWord
  rw [if_pos hneg]

theorem decRefFast_ordinary {w : Nat} {e : HeapObject}
    (hw : FastRefMatches w e) (himm : e.immortal = false)
    (hlt : e.refcnt < 2 ^ 31) :
    decRefFastWord w =
        (if e.refcnt ≤ 1 then .delegate else .store (w - 1)) ∧
      (e.refcnt ≤ 1 → (Heap.dropEdge [(0, e)] 0).lookup 0 = none) ∧
      (1 < e.refcnt →
        (Heap.decRef [(0, e)] 0).lookup 0 =
          some { e with refcnt := e.refcnt - 1 }) := by
  obtain ⟨hwf, -, hword⟩ := hw
  obtain ⟨hwEq, hltMod⟩ := hword himm
  have hlow : fastRefLow32 w = e.refcnt := by
    rw [hwEq]; exact Nat.mod_eq_of_lt hltMod
  have hlowSigned : fastRefLowSigned w = (e.refcnt : Int) := by
    unfold fastRefLowSigned
    rw [hlow]
    rw [if_pos hlt]
  have hnonneg : ¬ fastRefLowSigned w < 0 := by
    rw [hlowSigned]; omega
  have hdelegateEq : decRefFastWord w =
      if e.refcnt ≤ 1 then .delegate else .store (w - 1) := by
    unfold decRefFastWord
    rw [if_neg hnonneg]
    by_cases hle : e.refcnt ≤ 1
    · have hisize : fastRefIsizeSigned w ≤ 1 := by
        unfold fastRefIsizeSigned
        rw [hwEq]
        have hlt64 : e.refcnt < 2 ^ 63 := by omega
        rw [if_pos hlt64]
        omega
      rw [if_pos hle, if_pos hisize]
    · have hgt : 1 < e.refcnt := by omega
      have hisize : ¬ fastRefIsizeSigned w ≤ 1 := by
        unfold fastRefIsizeSigned
        rw [hwEq]
        have hlt64 : e.refcnt < 2 ^ 63 := by omega
        rw [if_pos hlt64]
        omega
      rw [if_neg hle, if_neg hisize]
  refine ⟨hdelegateEq, ?_, ?_⟩
  · intro hle
    have hnotImm : ¬ e.immortal = true := by rw [himm]; decide
    simp [Heap.dropEdge, Heap.lookup, Heap.eraseId, hnotImm, hle]
  · intro hgt
    unfold Heap.decRef Heap.modify Heap.lookup
    simp

/-- Non-vacuity witnesses: ordinary increment, immortal saturation, final
release delegation, and ordinary decrement. -/
theorem witness_encoderRefcount :
    incRefFastWord 1 = 2 ∧
      incRefFastWord fastRefcountLaneMax = fastRefcountLaneMax ∧
      decRefFastWord fastRefcountLaneMax = .ret ∧
      decRefFastWord 1 = .delegate ∧
      decRefFastWord 2 = .store 1 ∧
      (Heap.dropEdge [(0, { obj := .none, refcnt := 1, immortal := false })] 0).lookup 0 = none := by
  decide

#print axioms encoderRefcount_pin_shape
#print axioms incRefFastWord_of_lt
#print axioms incRefFastWord_at_max
#print axioms incRefFast_ordinary
#print axioms incRefFast_immortal
#print axioms incRefFast_saturation_boundary
#print axioms decRefFast_immortal
#print axioms decRefFast_ordinary
#print axioms witness_encoderRefcount

end Zjson.CPython
