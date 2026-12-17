import Zjson.ReleaseFast.Pin.Entry
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.StringBytes.Composition
import LeanLLVM.JSON.Parse

set_option autoImplicit false

namespace Zjson.ReleaseFast.Staging

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ReleaseFast.Pin

/-- 64-bit `SIZE_MAX`, the adapter and staging allocation bound. -/
def sizeMax64 : Nat := 2 ^ 64 - 1

/-- `TAPE_PAD_BEFORE` (`tape_flat.c:64`). -/
def padBefore : Nat := 3

/-- `TAPE_PAD_AFTER` (`tape_flat.c:65`). -/
def padAfter : Nat := 128

/-- `nblk = (n + 63) >> 6`. -/
def blockCount (n : Nat) : Nat := (n + 63) / 64

/-- The staging allocation's byte count (`tape_flat.c:357-372`). -/
def stageBytes (n : Nat) : Nat :=
  let nblk := blockCount n
  let epWords := nblk * 64 + 8
  let xpWords := nblk * 64 + 72
  let entWords := nblk + 8
  let scratchBytes := n + 64
  let windowBytes := padBefore + n + padAfter
  (epWords + xpWords) * 4 + entWords * 8 + scratchBytes + windowBytes + 32

/-- The walk's padded base view: the document's bytes, then `TAPE_PAD_AFTER`
zeros. The three `TAPE_PAD_BEFORE` zeros are written before the base pointer
and are outside the model's nonnegative index range. -/
def paddedWindow (data : List Nat) (n : Nat) : List Nat :=
  data.take n ++ List.replicate padAfter 0

/-- The staged document is all-ASCII on its logical bytes (the OR of the
classifier's loaded lanes; padding is zero, hence ASCII). -/
def asciiDocument (data : List Nat) (n : Nat) : Bool :=
  (data.take n).all (fun c => c < 0x80)

#guard stageBytes 4 == 1139
#guard paddedWindow [0x74] 1 == [0x74] ++ List.replicate 128 0

theorem paddedWindow_length {data : List Nat} {n : Nat} (hn : n ≤ data.length) :
    (paddedWindow data n).length = n + padAfter := by
  simp [paddedWindow, padAfter, List.length_take, Nat.min_eq_left hn]

set_option linter.unusedVariables false in
theorem paddedWindow_getD_pad {data : List Nat} {n j : Nat} (h1 : n ≤ j)
    (h2 : j < n + padAfter) : (paddedWindow data n).getD j 0 = 0 := by
  have hlen : (data.take n).length ≤ j := by
    have h := List.length_take_le (l := data) (i := n)
    omega
  rw [paddedWindow, List.getD_eq_getElem?_getD, List.getElem?_append_right hlen]
  rw [List.getElem?_replicate]
  split <;> rfl

theorem paddedWindow_take {data : List Nat} {n : Nat} (hn : n ≤ data.length) :
    (paddedWindow data n).take n = data.take n := by
  have hlen : (data.take n).length = n := by
    simp [List.length_take, Nat.min_eq_left hn]
  rw [paddedWindow]
  exact List.take_left' hlen

/-- The adapter's raw input: the caller's bytes and the limits it was handed. -/
structure AdapterInput where
  data : List Nat
  maxInput : Nat
  maxDepth : Nat
  maxTokens : Nat
deriving Repr, DecidableEq

/-- The logical input length, `lean_sarray_size(input)`. -/
def AdapterInput.n (a : AdapterInput) : Nat := a.data.length

/-- The adapter's record capacity, `cap = n`. -/
def AdapterInput.cap (a : AdapterInput) : Nat := a.data.length

/-- The adapter's public precondition: a byte-valued input within the
reference limit, with the default limits. -/
structure AdapterPre (a : AdapterInput) : Prop where
  bytesWf : ∀ j, j < a.data.length → a.data.getD j 0 < 256
  maxInputEq : a.maxInput = Limits.default.maxInput
  maxDepthEq : a.maxDepth = Limits.default.maxDepth
  maxTokensEq : a.maxTokens = Limits.default.maxTokens
  fits : a.n ≤ a.maxInput

/-- What the staging run produced: the document, its padded base view, the
entry array, the escape list, the ASCII probe and noncharacter-prefilter
carry, the dispatch carry, and the two limits the walk receives. -/
structure Staged where
  n : Nat
  doc : List Nat
  win : List Nat
  ep : List Nat
  xp : List Nat
  nxp : Nat
  asciiOk : Bool
  noncharHi : Bool
  anyHi : Bool
  capacity : Nat
  depthLimit : Nat
deriving Repr, DecidableEq

/-- The staging run's outcome, one constructor per C branch. -/
inductive StageOutcome where
  | adapterInputTooLong (off : Nat)
  | adapterCapGuard
  | adapterNoMemory
  | capacityFallback
  | stagingInputTooLong (off : Nat)
  | byteOrderMark
  | badUtf8 (off : Nat)
  | allocOverflow
  | allocFail
  | staged (st : Staged)
deriving Repr, DecidableEq

/-- The adapter's pre-check passed: `n <= max_input` and `n <= TAPE_INPUT_BOUND`. -/
def adapterCheckPasses (a : AdapterInput) : Prop :=
  a.n ≤ a.maxInput ∧ a.n ≤ inputBound

/-- The adapter's capacity-overflow guard passed. -/
def capGuardPasses (a : AdapterInput) : Prop :=
  a.cap ≤ (sizeMax64 - 16) / 8

/-- The staged capacity fallback is not taken. -/
def fallbackPasses (a : AdapterInput) : Prop :=
  a.n ≤ a.cap ∧ a.n ≤ a.maxTokens

/-- The staging entry's own input check passed (the second compiled site,
same condition as the adapter's). -/
def stagingCheckPasses (a : AdapterInput) : Prop :=
  a.n ≤ a.maxInput ∧ a.n ≤ inputBound

/-- The staging allocation's byte count fits `size_t`. -/
def allocPasses (a : AdapterInput) : Prop :=
  stageBytes a.n ≤ sizeMax64

/-- The staged control flow as a relation. Each guard-carrying constructor is
the C branch that reaches it; the allocator branches (`adapterNoMemory`,
`allocFail`) carry no guard because allocation can fail on any input. The
`staged` constructor's equalities are the derivation's premises: its `ep` is
the pin's stage-1 producer array, and its `xp`/`nxp` are constrained only by
length (the escape-list build is not modeled here). -/
inductive StageRun (a : AdapterInput) : StageOutcome → Prop
  | adapterInputTooLong (h : ¬ adapterCheckPasses a) :
      StageRun a (.adapterInputTooLong a.n)
  | adapterCapGuard (h₁ : adapterCheckPasses a) (h : ¬ capGuardPasses a) :
      StageRun a .adapterCapGuard
  | adapterNoMemory (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a) :
      StageRun a .adapterNoMemory
  | capacityFallback (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h : ¬ fallbackPasses a) : StageRun a .capacityFallback
  | stagingInputTooLong (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h₃ : fallbackPasses a) (h : ¬ stagingCheckPasses a) :
      StageRun a (.stagingInputTooLong a.n)
  | byteOrderMark (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h₃ : fallbackPasses a) (h₄ : stagingCheckPasses a)
      (h : HasBOMB (bytesOf (a.data.take a.n)) = true) :
      StageRun a .byteOrderMark
  | allocOverflow (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h₃ : fallbackPasses a) (h₄ : stagingCheckPasses a)
      (h₅ : HasBOMB (bytesOf (a.data.take a.n)) = false)
      (h : ¬ allocPasses a) : StageRun a .allocOverflow
  | allocFail (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h₃ : fallbackPasses a) (h₄ : stagingCheckPasses a)
      (h₅ : HasBOMB (bytesOf (a.data.take a.n)) = false)
      (h₆ : allocPasses a) : StageRun a .allocFail
  | badUtf8 (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h₃ : fallbackPasses a) (h₄ : stagingCheckPasses a)
      (h₅ : HasBOMB (bytesOf (a.data.take a.n)) = false)
      (h₆ : allocPasses a)
      (h : Zjson.ParserProof.StringBytes.utf8Ok (a.data.take a.n) = false) :
      StageRun a (.badUtf8 a.n)
  | staged (st : Staged) (h₁ : adapterCheckPasses a) (h₂ : capGuardPasses a)
      (h₃ : fallbackPasses a) (h₄ : stagingCheckPasses a)
      (h₅ : HasBOMB (bytesOf (a.data.take a.n)) = false)
      (h₆ : allocPasses a)
      (h₇ : Zjson.ParserProof.StringBytes.utf8Ok (a.data.take a.n) = true)
      (hn : st.n = a.n) (hdoc : st.doc = a.data.take a.n)
      (hwin : st.win = paddedWindow a.data a.n)
      (hep : st.ep = entryArray (a.data.take a.n) a.n)
      (hxp : st.nxp ≤ st.xp.length)
      (hascii : st.asciiOk = asciiDocument a.data a.n)
      (hany : st.anyHi = (!st.asciiOk && st.noncharHi))
      (hcap : st.capacity = a.maxTokens)
      (hdepth : st.depthLimit = a.maxDepth) :
      StageRun a (.staged st)

structure StagedFields (a : AdapterInput) (st : Staged) : Prop where
  nEq : st.n = a.n
  docEq : st.doc = a.data.take a.n
  winEq : st.win = paddedWindow a.data a.n
  epEq : st.ep = entryArray (a.data.take a.n) a.n
  xpLen : st.nxp ≤ st.xp.length
  asciiEq : st.asciiOk = asciiDocument a.data a.n
  anyHiEq : st.anyHi = (!st.asciiOk && st.noncharHi)
  capEq : st.capacity = a.maxTokens
  depthEq : st.depthLimit = a.maxDepth
  bomFalse : HasBOMB (bytesOf (a.data.take a.n)) = false
  utf8True : Zjson.ParserProof.StringBytes.utf8Ok (a.data.take a.n) = true

theorem staged_fields {a : AdapterInput} {st : Staged} (h : StageRun a (.staged st)) :
    StagedFields a st := by
  cases h with
  | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact ⟨hn, hdoc, hwin, hep, hxp, hascii, hany, hcap, hdepth, h5, h7⟩

theorem adapterPre_inputBound {a : AdapterInput} (h : AdapterPre a) : a.n ≤ inputBound := by
  have h1 : a.n ≤ Limits.default.maxInput := by
    rw [← h.maxInputEq]
    exact h.fits
  exact Nat.le_trans h1 inputBound_compatible

theorem adapter_too_long_excluded {a : AdapterInput} (h : AdapterPre a) {off : Nat} :
    ¬ StageRun a (.adapterInputTooLong off) := by
  intro hrun
  cases hrun with
  | adapterInputTooLong hg => exact hg ⟨h.fits, adapterPre_inputBound h⟩

theorem sizeMax64_capBound : (sizeMax64 - 16) / 8 = 2305843009213693949 := by
  decide

theorem adapter_cap_guard_uninhabited {a : AdapterInput} : ¬ StageRun a .adapterCapGuard := by
  intro hrun
  cases hrun with
  | adapterCapGuard h1 h2 =>
      apply h2
      have hb : a.n ≤ 1073741823 := by simpa [inputBound_eq] using h1.2
      show a.cap ≤ (sizeMax64 - 16) / 8
      rw [show a.cap = a.n from rfl, sizeMax64_capBound]
      omega

theorem staging_fallback_excluded {a : AdapterInput} (h : AdapterPre a) :
    ¬ StageRun a .capacityFallback := by
  intro hrun
  cases hrun with
  | capacityFallback h1 h2 h3 =>
      apply h3
      refine ⟨?_, ?_⟩
      · show a.n ≤ a.cap
        exact Nat.le_refl _
      · show a.n ≤ a.maxTokens
        have hm : a.maxTokens = Limits.default.maxInput := by
          rw [h.maxTokensEq, default_limits_maxTokens]
        rw [hm]
        simpa [h.maxInputEq] using h.fits

theorem staging_input_too_long_uninhabited {a : AdapterInput} {off : Nat} :
    ¬ StageRun a (.stagingInputTooLong off) := by
  intro hrun
  cases hrun with
  | stagingInputTooLong h1 h2 h3 h4 => exact h4 h1

theorem stageBytes_le {n : Nat} (hn : n ≤ inputBound) : stageBytes n ≤ 2 ^ 40 := by
  have hn' : n ≤ 1073741823 := by simpa [inputBound_eq] using hn
  have hb : blockCount n ≤ 2 ^ 24 := by
    unfold blockCount
    rw [Nat.div_le_iff_le_mul (by decide : 0 < 64)]
    show n + 63 ≤ 1073741887
    omega
  have hEq : stageBytes n = 520 * blockCount n + 2 * n + 611 := by
    simp only [stageBytes, padBefore, padAfter]
    omega
  rw [hEq]
  show 520 * blockCount n + 2 * n + 611 ≤ 1099511627776
  omega

theorem alloc_overflow_uninhabited {a : AdapterInput} : ¬ StageRun a .allocOverflow := by
  intro hrun
  cases hrun with
  | allocOverflow h1 h2 h3 h4 h5 h6 =>
      apply h6
      unfold allocPasses
      exact Nat.le_trans (stageBytes_le h1.2) (by decide)

theorem stageRun_outcomes_of_adapterPre {a : AdapterInput} (h : AdapterPre a) {o : StageOutcome}
    (hrun : StageRun a o) :
    (∃ st, o = .staged st) ∨ o = .byteOrderMark ∨ (∃ off, o = .badUtf8 off) ∨
      o = .allocFail ∨ o = .adapterNoMemory := by
  cases hrun with
  | adapterInputTooLong hg => exact absurd ⟨h.fits, adapterPre_inputBound h⟩ hg
  | adapterCapGuard h1 h2 =>
      exact absurd (StageRun.adapterCapGuard h1 h2) (adapter_cap_guard_uninhabited (a := a))
  | adapterNoMemory h1 h2 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | capacityFallback h1 h2 h3 =>
      exact absurd (StageRun.capacityFallback h1 h2 h3) (staging_fallback_excluded h)
  | stagingInputTooLong h1 h2 h3 h4 =>
      exact absurd (StageRun.stagingInputTooLong h1 h2 h3 h4)
        (staging_input_too_long_uninhabited (a := a))
  | byteOrderMark h1 h2 h3 h4 h5 => exact Or.inr (Or.inl rfl)
  | allocOverflow h1 h2 h3 h4 h5 h6 =>
      exact absurd (StageRun.allocOverflow h1 h2 h3 h4 h5 h6) (alloc_overflow_uninhabited (a := a))
  | allocFail h1 h2 h3 h4 h5 h6 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | badUtf8 h1 h2 h3 h4 h5 h6 h7 => exact Or.inr (Or.inr (Or.inl ⟨a.n, rfl⟩))
  | staged st h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact Or.inl ⟨st, rfl⟩

theorem byteOrderMark_refuses {a : AdapterInput} (hpre : AdapterPre a)
    (hrun : StageRun a .byteOrderMark) :
    parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid .byteOrderMark) := by
  cases hrun with
  | byteOrderMark h1 h2 h3 h4 h5 =>
    have hlen : (bytesOf (a.data.take a.n)).length = a.n := by
      simp [bytesOf, AdapterInput.n]
    have hfit : a.n ≤ Limits.default.maxInput := by
      simpa [hpre.maxInputEq] using hpre.fits
    have hnot : ¬ (bytesOf (a.data.take a.n)).length > Limits.default.maxInput := by
      rw [hlen]
      exact Nat.not_lt.mpr hfit
    unfold parseBytes
    rw [ite_eq_right hnot, ite_eq_left h5]

end Zjson.ReleaseFast.Staging
