/-
# Policy refusal and validation ordering

Over an admitted string span, the policy step's refusals follow the pinned
order: the body verdict's outcome first, then the policy noncharacter abort,
which records the refusal offset `quote+1+at` and the internal sink-abort
offset `quote+1` in distinct cells.
-/
import Zjson.ReleaseFast.Policy.Defs
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.StringBytes.PolicyScan
import Zjson.ParserProof.StringBody.Domains
import Zjson.ParserProof.ModelFull.Strings

set_option autoImplicit false

namespace Zjson.ReleaseFast.Policy

open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.JsonSurface.Writer (packedWord)

/-- On an admitted span whose body validation accepts, a policy noncharacter
makes the body step abort at `quote+1+at` with internal offset `quote+1`. -/
theorem policyBodyFull_of_noncharacter {base : PhaseInput} {s : PhaseState}
    {quote close k «at» surIdx : Nat} {sur : Bool}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hscan : policyScan s.doc quote close = ⟨true, sur, «at», surIdx⟩) :
    policyBodyFull base quote close k s = abortOut s k (quote + 1 + «at») (quote + 1) := by
  simp [policyBodyFull, hspan.2.2.1, hb, hscan]

/-- Body validation precedes the policy scan: a rejecting verdict returns the
model's invalid reason and offset and the scan is never consulted. -/
theorem policyBodyFull_of_invalid {base : PhaseInput} {s : PhaseState}
    {quote close k : Nat} {reason : LoadsReason} {off : Nat}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = some (reason, off)) :
    policyBodyFull base quote close k s = invOut s k reason off := by
  simp [policyBodyFull, hspan.2.2.1, hb]

/-- On a clean admitted body the policy step is inert and the body step is
exactly the existing model body. -/
theorem policyBodyFull_of_clean {base : PhaseInput} {s : PhaseState}
    {quote close k : Nat}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hnc : (policyScan s.doc quote close).nonchar = false) :
    policyBodyFull base quote close k s = stringCoreFull base quote close k s := by
  simp [policyBodyFull, stringCoreFull, hspan.2.2.1, hb, hnc]

/-- A closing position at or past the logical length is the pinned
`unexpectedEnd` at the opening position. -/
theorem policyBodyFull_of_unterminated {base : PhaseInput} {s : PhaseState}
    {quote close k : Nat} (h : base.n ≤ close) :
    policyBodyFull base quote close k s = invOut s k .unexpectedEnd quote := by
  simp [policyBodyFull, Nat.not_lt.mpr h]

/-- The policy refusal is an internal `aborted/sinkAbort` at `quote+1` carrying
the separate tape refusal pair `(noncharacter, quote+1+at)`. -/
theorem policyBodyFull_noncharacter_outcome {base : PhaseInput} {s : PhaseState}
    {quote close k «at» surIdx : Nat} {sur : Bool}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hscan : policyScan s.doc quote close = ⟨true, sur, «at», surIdx⟩) :
    (policyBodyFull base quote close k s).res = .aborted ∧
      (policyBodyFull base quote close k s).state.error =
        some ⟨.aborted, .sinkAbort, quote + 1⟩ ∧
      (policyBodyFull base quote close k s).state.refusal =
        some ⟨TAPE_REJECT_NONCHARACTER, quote + 1 + «at»⟩ := by
  rw [policyBodyFull_of_noncharacter hspan hb hscan]
  simp [abortOut]

/-- The validation rejection branch writes only `loads_error`; it never writes
the refusal cells. -/
theorem policyBodyFull_invalid_preserves_refusal {base : PhaseInput} {s : PhaseState}
    {quote close k : Nat} {reason : LoadsReason} {off : Nat}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = some (reason, off)) :
    (policyBodyFull base quote close k s).state.refusal = s.refusal := by
  rw [policyBodyFull_of_invalid hspan hb]
  simp [invOut]

/-- The `TAG_STRING` push is reached only after validation and the policy scan
accept; a clean guarded push is the ordinary ok outcome. -/
theorem policyBodyFull_ok_of_clean_push {base : PhaseInput} {s : PhaseState}
    {quote close k : Nat}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hnc : (policyScan s.doc quote close).nonchar = false)
    (hp : (pushWord s (packedWord TAG_STRING quote (close + 1))).2 = true) :
    policyBodyFull base quote close k s =
      okOut (pushWord s (packedWord TAG_STRING quote (close + 1))).1 k := by
  simp [policyBodyFull, hspan.2.2.1, hb, hnc, hp]

/-- A noncharacter after a one-byte ASCII prefix, witnessing that the refusal
offset and the internal offset are distinct (`at = 1`). -/
def atPosData : List Nat := [0x22, 0x61, 0xEF, 0xB7, 0x90, 0x22]

def atPosBase : PhaseInput :=
  { n := 6, ep := [], xp := [], nxp := 0, depthLimit := 0 }

def atPosState : PhaseState :=
  { doc := atPosData, win := atPosData, scratch := [], tape := [], count := 0,
    capacity := 7, anyHi := true, error := none, refusal := none }

theorem policyBodyFull_offset_separation_witness :
    RawSpanOk atPosData atPosBase.n 0 5 ∧
    ModelFull.bodyVerdict atPosData 0 5 = none ∧
    policyScan atPosData 0 5 = ⟨true, false, 1, 18446744073709551615⟩ ∧
    policyBodyFull atPosBase 0 5 0 atPosState = abortOut atPosState 0 2 1 ∧
    (policyBodyFull atPosBase 0 5 0 atPosState).state.error =
      some ⟨.aborted, .sinkAbort, 1⟩ ∧
    (policyBodyFull atPosBase 0 5 0 atPosState).state.refusal =
      some ⟨TAPE_REJECT_NONCHARACTER, 2⟩ ∧
    1 < 2 := by
  have hspan : RawSpanOk atPosData atPosBase.n 0 5 := by
    have hn : atPosBase.n = 6 := rfl
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    rw [hn] at hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | k + 6 => omega
  have hb : ModelFull.bodyVerdict atPosData 0 5 = none := by decide
  have hscan : policyScan atPosData 0 5 = ⟨true, false, 1, 18446744073709551615⟩ := by
    have hbl : bodyList atPosData 0 5 = [0x61, 0xEF, 0xB7, 0x90] := by decide
    unfold policyScan twBodyScan
    rw [hbl,
      twScanFrom_skip (b := 0x61) (t := [0xEF, 0xB7, 0x90]) (base := 0)
        (found := false) (nc := 0) (by decide),
      twScanFrom_three (b0 := 0xEF) (b1 := 0xB7) (b2 := 0x90) (t := [])
        (base := 1) (found := false) (nc := 0) (by decide) (by decide) (by decide)]
    have hnc : LeanLLVM.JSON.IsNoncharacter (cp3 0xEF 0xB7 0x90) = true := by decide
    simp [hnc, twScanFrom_nil]
  have habort : policyBodyFull atPosBase 0 5 0 atPosState = abortOut atPosState 0 2 1 := by
    rw [policyBodyFull_of_noncharacter hspan hb hscan]
  refine ⟨hspan, hb, hscan, habort, ?_, ?_, by decide⟩
  · rw [habort]; simp [abortOut]
  · rw [habort]; simp [abortOut]

/-- A malformed escape before a raw noncharacter: the body verdict rejects at
the backslash, so validation precedes the policy scan. -/
def escapeBeforeNoncharData : List Nat :=
  [0x22, 0x61, 0x5C, 0x71, 0xEF, 0xBF, 0xBE, 0x22]

def escapeBeforeNoncharBase : PhaseInput :=
  { n := 8, ep := [], xp := [], nxp := 0, depthLimit := 0 }

def escapeBeforeNoncharState : PhaseState :=
  { doc := escapeBeforeNoncharData, win := escapeBeforeNoncharData, scratch := [],
    tape := [], count := 0, capacity := 9, anyHi := true, error := none,
    refusal := none }

theorem malformedEscape_precedes_policy :
    RawSpanOk escapeBeforeNoncharData 8 0 7 ∧
    ModelFull.bodyVerdict escapeBeforeNoncharData 0 7 = some (.badEscape, 2) ∧
    (policyScan escapeBeforeNoncharData 0 7).nonchar = true ∧
    (policyScan escapeBeforeNoncharData 0 7).nc = 3 ∧
    policyBodyFull escapeBeforeNoncharBase 0 7 0 escapeBeforeNoncharState =
      invOut escapeBeforeNoncharState 0 .badEscape 2 ∧
    (policyBodyFull escapeBeforeNoncharBase 0 7 0 escapeBeforeNoncharState).state.refusal =
      escapeBeforeNoncharState.refusal := by
  have hspan : RawSpanOk escapeBeforeNoncharData 8 0 7 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | k + 8 => omega
  have hb : ModelFull.bodyVerdict escapeBeforeNoncharData 0 7 = some (.badEscape, 2) := by
    decide
  have hscan : policyScan escapeBeforeNoncharData 0 7 =
      ⟨true, false, 3, 18446744073709551615⟩ := by
    have hbl : bodyList escapeBeforeNoncharData 0 7 =
        [0x61, 0x5C, 0x71, 0xEF, 0xBF, 0xBE] := by decide
    unfold policyScan twBodyScan
    rw [hbl,
      twScanFrom_skip (b := 0x61) (t := [0x5C, 0x71, 0xEF, 0xBF, 0xBE]) (by decide),
      twScanFrom_skip (b := 0x5C) (t := [0x71, 0xEF, 0xBF, 0xBE]) (by decide),
      twScanFrom_skip (b := 0x71) (t := [0xEF, 0xBF, 0xBE]) (by decide),
      twScanFrom_three (b0 := 0xEF) (b1 := 0xBF) (b2 := 0xBE) (t := [])
        (base := 3) (found := false) (nc := 0) (by decide) (by decide) (by decide)]
    have hnc : LeanLLVM.JSON.IsNoncharacter (cp3 0xEF 0xBF 0xBE) = true := by decide
    simp [hnc, twScanFrom_nil]
  have hinv : policyBodyFull escapeBeforeNoncharBase 0 7 0 escapeBeforeNoncharState =
      invOut escapeBeforeNoncharState 0 .badEscape 2 := by
    simpa using policyBodyFull_of_invalid
      (s := escapeBeforeNoncharState) (base := escapeBeforeNoncharBase) hspan hb
  refine ⟨hspan, hb, ?_, ?_, hinv, ?_⟩
  · simp [hscan]
  · simp [hscan]
  · rw [hinv]; simp [invOut]

end Zjson.ReleaseFast.Policy
