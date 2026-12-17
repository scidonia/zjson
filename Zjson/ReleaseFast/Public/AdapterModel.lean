/-
# The adapter's returned object, as a relation over the input

This module transcribes the control flow of
`Zigolean/ReleaseFast/Export/tape_native.zig`: the input guard at `:153`, the
header-only refusal at `:152-160`, and the common return at `:163-197`.  The
adapter's result is a relation with an explicit out-of-memory result, so a panic
is never mistaken for a returned object.  The model proves only what the source
writes; relating the compiled call's object to a model return is a separate ABI
realization premise.
-/
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Staging.Run
import Zjson.ReleaseFast.Pin.Entry
import LeanLLVM.JSON.ParseNative

set_option autoImplicit false

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin

namespace Zjson.ReleaseFast.Public

/-! ## Frozen definitions -/

/-- `tape_native.h`'s `tape_outcome`: six 64-bit words
(`tape_native.zig:64-71`).  The record words the producer writes are not part of
the C struct; `outcomeImage` carries them beside the register. -/
structure TapeOutcome where
  status : Nat
  reason : Nat
  found : Nat
  lit : Nat
  offset : Nat
  count : Nat
deriving Repr, DecidableEq

/-- The packed header word of the common return path:
`status | reason << 8 | found << 16 | lit << 24` (`tape_native.zig:190-193`). -/
def TapeOutcome.headerWord (o : TapeOutcome) : Nat :=
  o.status ||| (o.reason <<< 8) ||| (o.found <<< 16) ||| (o.lit <<< 24)

/-- The object one adapter return hands the caller: the logical bytes (whose
`ByteArray.size` is the value the adapter writes to `m_size`), the allocation's
element capacity, and whether the caller's input reference was released on this
path. -/
structure AdapterObject where
  out : ByteArray
  capacity : Nat
  inputReleased : Bool
deriving DecidableEq

/-- The too-long branch's returned bytes: word 0 is the status word `2`, word 1
is the input length, and there are no record words (`tape_native.zig:156-158`). -/
def refusalImage (n : Nat) : ByteArray := writeWords ByteArray.empty [2, n]

/-- The common path's returned bytes at a producer result: the packed header
word, the offset word, then the record words the producer wrote into the output
tail (`tape_native.zig:194-195`). -/
def outcomeImage (o : TapeOutcome) (recs : List Nat) : ByteArray :=
  writeWords ByteArray.empty (o.headerWord :: o.offset :: recs)

/-- The adapter's result: a returned object, or the Lean runtime's out-of-memory
panic.  There is deliberately no total `ByteArray` result. -/
inductive AdapterResult where
  | returned (o : AdapterObject)
  | panicOutOfMemory
deriving DecidableEq

/-- `tape_native.zig`'s control flow as a relation.  The allocator is not modeled
as a predicate on the host: it may fail on any input, so `allocPanic` carries no
input-side guard, the same treatment `StageRun` gives its allocation branches
(`Staging/Run.lean:158-170`).  The common return carries the producer's write
bound `o.count ≤ a.cap` because the adapter publishes `16 + 8 * o.count` and never
checks the count itself. -/
inductive AdapterRun (a : AdapterInput) : AdapterResult → Prop where
  | inputTooLong (h : ¬ adapterCheckPasses a) :
      AdapterRun a (.returned ⟨refusalImage a.n, 16, true⟩)
  | capGuardPanic (h₁ : adapterCheckPasses a) (h : ¬ capGuardPasses a) :
      AdapterRun a .panicOutOfMemory
  | allocPanic : AdapterRun a .panicOutOfMemory
  | producerPanic (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (o : TapeOutcome) (hstat : o.status = 5) :
      AdapterRun a .panicOutOfMemory
  | returnedOutcome (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (o : TapeOutcome) (recs : List Nat) (hlen : recs.length = o.count)
      (hstat : o.status ≠ 5) (hcount : o.count ≤ a.cap) :
      AdapterRun a (.returned ⟨outcomeImage o recs, 16 + 8 * a.cap, true⟩)

/-- One byte past the default input limit: the guard holds through its first arm. -/
def tooLongInput : AdapterInput :=
  { data := List.replicate (Limits.default.maxInput + 1) 0
    maxInput := Limits.default.maxInput
    maxDepth := Limits.default.maxDepth
    maxTokens := Limits.default.maxTokens }

/-- An in-limit one-byte input, for the common-branch control. -/
def commonInput : AdapterInput :=
  { data := [0x31]
    maxInput := Limits.default.maxInput
    maxDepth := Limits.default.maxDepth
    maxTokens := Limits.default.maxTokens }

/-- The producer result that writes no records and succeeds. -/
def emptyOutcome : TapeOutcome :=
  { status := 0, reason := 0, found := 0, lit := 0, offset := 0, count := 0 }

/-! ## Statements -/

theorem modelGuard_iff (a : AdapterInput) :
    ¬ adapterCheckPasses a ↔ a.maxInput < a.n ∨ inputBound < a.n := by
  unfold adapterCheckPasses
  constructor
  · intro h
    by_cases hn : a.n ≤ a.maxInput
    · right
      have hni : ¬ a.n ≤ inputBound := fun h2 => h ⟨hn, h2⟩
      omega
    · left
      omega
  · rintro (h | h) ⟨h1, h2⟩
    · omega
    · omega

theorem refusalImage_size (n : Nat) : (refusalImage n).size = 16 := by
  rw [refusalImage, writeWords_size]
  simp

theorem refusalImage_word_zero (n : Nat) :
    (readWord (refusalImage n) 0 &&& (255 : UInt64)).toNat = 2 := by
  have hread : readWord (refusalImage n) 0 = UInt64.ofNat 2 := by
    rw [refusalImage]
    have h := readWord_writeWords (b := ByteArray.empty) (ws := [2, n]) (i := 0) (by simp)
    simpa using h
  rw [hread, toNat_and_255_ofNat]

theorem refusalImage_word_one (n : Nat) : readWord (refusalImage n) 8 = UInt64.ofNat n := by
  rw [refusalImage]
  have h := readWord_writeWords (b := ByteArray.empty) (ws := [2, n]) (i := 1) (by simp)
  simpa using h

theorem outcomeImage_size (o : TapeOutcome) (recs : List Nat) (hlen : recs.length = o.count) :
    (outcomeImage o recs).size = 16 + 8 * o.count := by
  rw [outcomeImage, writeWords_size]
  have hempty : ByteArray.empty.size = 0 := by decide
  rw [hempty]
  have hlen' : (o.headerWord :: o.offset :: recs).length = recs.length + 2 := by simp
  rw [hlen']
  omega

theorem adapterRun_inputTooLong {a : AdapterInput} {o : AdapterObject}
    (hguard : ¬ adapterCheckPasses a) (hrun : AdapterRun a (.returned o)) :
    o = ⟨refusalImage a.n, 16, true⟩ := by
  cases hrun with
  | inputTooLong _ => rfl
  | returnedOutcome h1 _ _ _ _ _ _ => exact absurd h1 hguard

theorem adapterRun_inputTooLong_fields {a : AdapterInput} {o : AdapterObject}
    (hguard : ¬ adapterCheckPasses a) (hrun : AdapterRun a (.returned o)) :
    o.out.size = 16 ∧ (readWord o.out 0 &&& (255 : UInt64)).toNat = 2 ∧
      readWord o.out 8 = UInt64.ofNat a.n ∧ o.capacity = 16 ∧ o.inputReleased = true := by
  rw [adapterRun_inputTooLong hguard hrun]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact refusalImage_size a.n
  · exact refusalImage_word_zero a.n
  · exact refusalImage_word_one a.n
  · rfl
  · rfl

theorem adapterRun_inputTooLong_result {a : AdapterInput} {r : AdapterResult}
    (hguard : ¬ adapterCheckPasses a) (hrun : AdapterRun a r) :
    r = .returned ⟨refusalImage a.n, 16, true⟩ ∨ r = .panicOutOfMemory := by
  cases hrun with
  | inputTooLong _ => exact Or.inl rfl
  | capGuardPanic h1 _ => exact absurd h1 hguard
  | allocPanic => exact Or.inr rfl
  | producerPanic h1 _ _ _ => exact absurd h1 hguard
  | returnedOutcome h1 _ _ _ _ _ _ => exact absurd h1 hguard

theorem adapterRun_returned_common {a : AdapterInput} {o : AdapterObject}
    (hcheck : adapterCheckPasses a) (hrun : AdapterRun a (.returned o)) :
    ∃ (t : TapeOutcome) (recs : List Nat),
      o.out = outcomeImage t recs ∧ o.capacity = 16 + 8 * a.cap ∧
        o.inputReleased = true ∧ t.status ≠ 5 ∧ recs.length = t.count ∧
          t.count ≤ a.cap := by
  cases hrun with
  | inputTooLong h => exact absurd hcheck h
  | returnedOutcome _ _ t recs hlen hstat hcount =>
      exact ⟨t, recs, rfl, rfl, rfl, hstat, hlen, hcount⟩

theorem capGuardPasses_of_adapterCheckPasses {a : AdapterInput}
    (h : adapterCheckPasses a) : capGuardPasses a := by
  have hb : a.n ≤ 1073741823 := by simpa [inputBound_eq] using h.2
  show a.cap ≤ (sizeMax64 - 16) / 8
  rw [show a.cap = a.n from rfl, sizeMax64_capBound]
  omega

theorem tooLongInput_guard : ¬ adapterCheckPasses tooLongInput := by
  intro h
  have h1 : tooLongInput.n ≤ tooLongInput.maxInput := h.1
  simp [tooLongInput, AdapterInput.n] at h1
  omega

theorem tooLongInput_run :
    AdapterRun tooLongInput (.returned ⟨refusalImage tooLongInput.n, 16, true⟩) := by
  exact AdapterRun.inputTooLong tooLongInput_guard

theorem tooLongInput_panic : AdapterRun tooLongInput .panicOutOfMemory := by
  exact AdapterRun.allocPanic

theorem tooLongInput_fields :
    ∃ o : AdapterObject, AdapterRun tooLongInput (.returned o) ∧ o.out.size = 16 ∧
      (readWord o.out 0 &&& (255 : UInt64)).toNat = 2 ∧
        readWord o.out 8 = UInt64.ofNat tooLongInput.n ∧ o.capacity = 16 ∧
          o.inputReleased = true := by
  refine ⟨⟨refusalImage tooLongInput.n, 16, true⟩, tooLongInput_run, ?_, ?_, ?_, ?_, ?_⟩
  · exact refusalImage_size tooLongInput.n
  · exact refusalImage_word_zero tooLongInput.n
  · exact refusalImage_word_one tooLongInput.n
  · rfl
  · rfl

theorem commonInput_run :
    AdapterRun commonInput
      (.returned ⟨outcomeImage emptyOutcome [], 16 + 8 * commonInput.cap, true⟩) := by
  exact AdapterRun.returnedOutcome (by unfold adapterCheckPasses; decide)
    (by unfold capGuardPasses; decide) emptyOutcome [] (by rfl) (by decide) (by decide)

theorem commonImage_ne_refusal : outcomeImage emptyOutcome [] ≠ refusalImage 0 := by
  intro h
  have hL : readWord (outcomeImage emptyOutcome []) 0 = UInt64.ofNat 0 := by
    rw [outcomeImage]
    have hw : emptyOutcome.headerWord = 0 := by decide
    have hread := readWord_writeWords (b := ByteArray.empty)
      (ws := emptyOutcome.headerWord :: emptyOutcome.offset :: []) (i := 0) (by simp)
    simpa [hw] using hread
  have hR : readWord (refusalImage 0) 0 = UInt64.ofNat 2 := by
    rw [refusalImage]
    have hread := readWord_writeWords (b := ByteArray.empty) (ws := [2, 0]) (i := 0) (by simp)
    simpa using hread
  rw [h] at hL
  exact absurd (hL.symm.trans hR) (by decide)

/-! ## Axiom report -/

#check modelGuard_iff
#print axioms modelGuard_iff

#check refusalImage_size
#print axioms refusalImage_size

#check refusalImage_word_zero
#print axioms refusalImage_word_zero

#check refusalImage_word_one
#print axioms refusalImage_word_one

#check outcomeImage_size
#print axioms outcomeImage_size

#check adapterRun_inputTooLong
#print axioms adapterRun_inputTooLong

#check adapterRun_inputTooLong_fields
#print axioms adapterRun_inputTooLong_fields

#check adapterRun_inputTooLong_result
#print axioms adapterRun_inputTooLong_result

#check adapterRun_returned_common
#print axioms adapterRun_returned_common

#check capGuardPasses_of_adapterCheckPasses
#print axioms capGuardPasses_of_adapterCheckPasses

#check tooLongInput_guard
#print axioms tooLongInput_guard

#check tooLongInput_run
#print axioms tooLongInput_run

#check tooLongInput_panic
#print axioms tooLongInput_panic

#check tooLongInput_fields
#print axioms tooLongInput_fields

#check commonInput_run
#print axioms commonInput_run

#check commonImage_ne_refusal
#print axioms commonImage_ne_refusal

end Zjson.ReleaseFast.Public
