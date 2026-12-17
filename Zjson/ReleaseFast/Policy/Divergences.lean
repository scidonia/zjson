/-
# Raw-noncharacter divergence targets

The three recorded divergence targets — `rawNoncharacterFffe`,
`rawNoncharacterFdd0` and `rawNoncharacterKey` — each pair the new policy
step's abort with the old body step's continuing acceptance. They record the
targets, not an agreement claim.
-/
import Zjson.ReleaseFast.Policy.Adapter
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.StringBytes.PolicyScan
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

/-- The phase input for a fixture document of logical length `n`. -/
def fixtureBase (_doc : List Nat) (n : Nat) : PhaseInput :=
  { n := n, ep := [], xp := [], nxp := 0, depthLimit := 0 }

/-- The initial phase state for a fixture document, with the given `any_hi`. -/
def fixtureState (doc : List Nat) (anyHi : Bool) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0,
    capacity := doc.length + 1, anyHi := anyHi, error := none, refusal := none }

/-- One recorded divergence target: the new policy step's pair, with `expected`
bound to `quote+1+nc`, and the old body step's continuing acceptance. -/
structure DivergenceTarget (doc : List Nat) (n quote close expected : Nat) : Prop where
  spanOk : RawSpanOk doc n quote close
  modelAccepts : ModelFull.bodyVerdict doc quote close = none
  scanNoncharacter : (policyScan doc quote close).nonchar = true
  scanIndex : (policyScan doc quote close).nc = 0
  expectedEq : expected = quote + 1 + (policyScan doc quote close).nc
  policyAborts :
    (policyBodyFull (fixtureBase doc n) quote close 0 (fixtureState doc true)).res = .aborted
  internalError :
    (policyBodyFull (fixtureBase doc n) quote close 0 (fixtureState doc true)).state.error =
      some ⟨.aborted, .sinkAbort, quote + 1⟩
  publicRefusal_eq :
    publicRefusal (policyBodyFull (fixtureBase doc n) quote close 0 (fixtureState doc true)) =
      some ⟨TAPE_REJECT_NONCHARACTER, expected⟩
  exposedPair_eq :
    adapterOut (policyBodyFull (fixtureBase doc n) quote close 0 (fixtureState doc true)) =
      some ⟨.invalid, .noncharacter, expected⟩
  modelStepAccepts :
    (stringCoreFull (fixtureBase doc n) quote close 0 (fixtureState doc true)).res = .ok

/-- The `raw-noncharacter-fffe` fixture is named against the new lemma. -/
theorem rawNoncharacterFffe_target :
    DivergenceTarget [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5 0 4 1 := by
  have hspan : RawSpanOk [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5 0 4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  have hb : ModelFull.bodyVerdict [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 = none := by decide
  have hscan : policyScan [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 =
      ⟨true, false, 0, 18446744073709551615⟩ := by
    have hbl : bodyList [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 = [0xEF, 0xBF, 0xBE] := by
      decide
    unfold policyScan twBodyScan
    rw [hbl,
      twScanFrom_three (b0 := 0xEF) (b1 := 0xBF) (b2 := 0xBE) (t := []) (base := 0)
        (found := false) (nc := 0) (by decide) (by decide) (by decide)]
    have hnc : LeanLLVM.JSON.IsNoncharacter (cp3 0xEF 0xBF 0xBE) = true := by decide
    simp [hnc, twScanFrom_nil]
  have habort :
      policyBodyFull (fixtureBase [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5) 0 4 0
          (fixtureState [0x22, 0xEF, 0xBF, 0xBE, 0x22] true) =
        abortOut (fixtureState [0x22, 0xEF, 0xBF, 0xBE, 0x22] true) 0 1 1 := by
    simpa using policyBodyFull_of_noncharacter
      (s := fixtureState [0x22, 0xEF, 0xBF, 0xBE, 0x22] true)
      (base := fixtureBase [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5) hspan hb hscan
  refine ⟨hspan, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hscan]
  · simp [hscan]
  · simp [hscan]
  · rw [habort]; rfl
  · rw [habort]; simp [abortOut]
  · rw [habort]; simp [publicRefusal, abortOut]
  · rw [habort]
    simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]
  · decide

/-- The `raw-noncharacter-fdd0` fixture is named against the new lemma. -/
theorem rawNoncharacterFdd0_target :
    DivergenceTarget [0x22, 0xEF, 0xB7, 0x90, 0x22] 5 0 4 1 := by
  have hspan : RawSpanOk [0x22, 0xEF, 0xB7, 0x90, 0x22] 5 0 4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  have hb : ModelFull.bodyVerdict [0x22, 0xEF, 0xB7, 0x90, 0x22] 0 4 = none := by decide
  have hscan : policyScan [0x22, 0xEF, 0xB7, 0x90, 0x22] 0 4 =
      ⟨true, false, 0, 18446744073709551615⟩ := by
    have hbl : bodyList [0x22, 0xEF, 0xB7, 0x90, 0x22] 0 4 = [0xEF, 0xB7, 0x90] := by
      decide
    unfold policyScan twBodyScan
    rw [hbl,
      twScanFrom_three (b0 := 0xEF) (b1 := 0xB7) (b2 := 0x90) (t := []) (base := 0)
        (found := false) (nc := 0) (by decide) (by decide) (by decide)]
    have hnc : LeanLLVM.JSON.IsNoncharacter (cp3 0xEF 0xB7 0x90) = true := by decide
    simp [hnc, twScanFrom_nil]
  have habort :
      policyBodyFull (fixtureBase [0x22, 0xEF, 0xB7, 0x90, 0x22] 5) 0 4 0
          (fixtureState [0x22, 0xEF, 0xB7, 0x90, 0x22] true) =
        abortOut (fixtureState [0x22, 0xEF, 0xB7, 0x90, 0x22] true) 0 1 1 := by
    simpa using policyBodyFull_of_noncharacter
      (s := fixtureState [0x22, 0xEF, 0xB7, 0x90, 0x22] true)
      (base := fixtureBase [0x22, 0xEF, 0xB7, 0x90, 0x22] 5) hspan hb hscan
  refine ⟨hspan, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hscan]
  · simp [hscan]
  · simp [hscan]
  · rw [habort]; rfl
  · rw [habort]; simp [abortOut]
  · rw [habort]; simp [publicRefusal, abortOut]
  · rw [habort]
    simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]
  · decide

/-- The `raw-noncharacter-key` fixture is named against the new lemma. -/
theorem rawNoncharacterKey_target :
    DivergenceTarget [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 9 1 5 2 := by
  have hspan :
      RawSpanOk [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 9 1 5 := by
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
    | 8 => decide
    | k + 9 => omega
  have hb :
      ModelFull.bodyVerdict [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 1 5 =
        none := by decide
  have hscan :
      policyScan [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 1 5 =
        ⟨true, false, 0, 18446744073709551615⟩ := by
    have hbl : bodyList [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 1 5 =
        [0xEF, 0xB7, 0x90] := by decide
    unfold policyScan twBodyScan
    rw [hbl,
      twScanFrom_three (b0 := 0xEF) (b1 := 0xB7) (b2 := 0x90) (t := []) (base := 0)
        (found := false) (nc := 0) (by decide) (by decide) (by decide)]
    have hnc : LeanLLVM.JSON.IsNoncharacter (cp3 0xEF 0xB7 0x90) = true := by decide
    simp [hnc, twScanFrom_nil]
  have habort :
      policyBodyFull (fixtureBase [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 9)
          1 5 0
          (fixtureState [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] true) =
        abortOut (fixtureState [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] true)
          0 2 2 := by
    simpa using policyBodyFull_of_noncharacter
      (s := fixtureState [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] true)
      (base := fixtureBase [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 9)
      hspan hb hscan
  refine ⟨hspan, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hscan]
  · simp [hscan]
  · simp [hscan]
  · rw [habort]; rfl
  · rw [habort]; simp [abortOut]
  · rw [habort]; simp [publicRefusal, abortOut]
  · rw [habort]
    simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]
  · decide

/-- The three recorded divergences, named as the new lemma's targets. -/
inductive NamedDivergence where
  | rawNoncharacterFffe
  | rawNoncharacterFdd0
  | rawNoncharacterKey
deriving Repr, DecidableEq

def NamedDivergence.name : NamedDivergence → String
  | .rawNoncharacterFffe => "raw-noncharacter-fffe"
  | .rawNoncharacterFdd0 => "raw-noncharacter-fdd0"
  | .rawNoncharacterKey => "raw-noncharacter-key"

def NamedDivergence.target : NamedDivergence → Prop
  | .rawNoncharacterFffe => DivergenceTarget [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5 0 4 1
  | .rawNoncharacterFdd0 => DivergenceTarget [0x22, 0xEF, 0xB7, 0x90, 0x22] 5 0 4 1
  | .rawNoncharacterKey =>
      DivergenceTarget [0x7B, 0x22, 0xEF, 0xB7, 0x90, 0x22, 0x3A, 0x31, 0x7D] 9 1 5 2

def namedDivergences : List NamedDivergence :=
  [.rawNoncharacterFffe, .rawNoncharacterFdd0, .rawNoncharacterKey]

/-- Every named divergence is actually a target of the new lemma. -/
theorem namedDivergences_targeted :
    NamedDivergence.target .rawNoncharacterFffe ∧
    NamedDivergence.target .rawNoncharacterFdd0 ∧
    NamedDivergence.target .rawNoncharacterKey := by
  exact ⟨rawNoncharacterFffe_target, rawNoncharacterFdd0_target, rawNoncharacterKey_target⟩

/-- The named list has exactly the three recorded divergences. -/
theorem namedDivergences_length : namedDivergences.length = 3 := by
  rfl

end Zjson.ReleaseFast.Policy
