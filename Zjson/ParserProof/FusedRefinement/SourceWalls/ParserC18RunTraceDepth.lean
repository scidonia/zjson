/-
Concrete `Parser.run` trace helpers for the C18 non-vacuity witnesses:
nested-document depth refusal witness, instantiated from the symbolic core.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceDepthCore
import Zjson.ParserProof.ModelFused.DepthLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

private theorem parserRunSourceInv_error_of_valueHere_error
    {H : ParserInvOps sampleSingletons} {s s3 s4 : ParserState} {e : ScanError}
    (hinit : parserRunInitInv s = s3)
    (hval : parseValueHereSourceInv H 0 s3 = .error s4 e) :
    parserRunSourceInv H s = .error s4 e := by
  unfold parserRunSourceInv
  change ((match parseValueHereSourceInv H 0 (parserRunInitInv s) with
    | .error s5 e5 => .error s5 e5
    | .outOfFuel s5 => .outOfFuel s5
    | .ok s5 =>
        let s6 := parserSkipWs s5
        if s6.i < s6.n then
          returnErrorOutcome
            (parserFailSource s6 sinkReasonTrailingData s6.i)
        else .ok s6 : ScanOutcome ParserState)) = .error s4 e
  rw [hinit, hval]

/-- Concrete run refusal on the 1026-open nested document. -/
theorem witness_c18_run_refuse_depth :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ModelFused.nestedDoc 1025
    let s0 := witnessState doc 0 witnessRootSink
    ∃ t : ParserState,
      parserRunSourceInv H s0 = .error t .refused ∧
      t.refusal.depth = true ∧
      t.refusal.reason = sinkReasonDepthExceeded ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ModelFused.nestedDoc 1025
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  have hinv0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hdocTower : ModelFused.nestedDoc 1025 =
      ModelFused.tower 1026 1026 :=
    ModelFused.nestedDoc_eq_tower 1025
  have hdocSize : doc.size = 2052 := by
    rw [show doc = ModelFused.tower 1026 1026 by exact hdocTower,
      ← ByteString.length_eq_size, ModelFused.tower_len]
  have hle : doc.size ≤ keyCacheDocLimit := by
    rw [hdocSize]; decide
  have hnw : Zjson.ParserProof.Core.isWsSpace
      ((doc[0]?).getD 0).toNat = false := by
    have hb : doc[0]? = some 0x5B := by
      rw [show doc = ModelFused.tower 1026 1026 by exact hdocTower]
      exact ModelFused.tower_get_open 1026 0 1026 (by decide)
    rw [hb]
    decide
  have hs3eq : s3 =
      { s0 with cacheOn := true, keyCache := initialKeyCache } := by
    exact parserRunInitInv_witnessState_eq doc hle hnw
  have hinv3 : ParserInv sampleSingletons s3 :=
    (parserRunInitInv_parserInv (S := sampleSingletons) hinv0).1
  let sH : ParserState := { s0 with cacheOn := true }
  have hs3H : s3 = sH := by
    rw [hs3eq]; rfl
  have hsHdoc : sH.doc = ModelFused.nestedDoc 1025 := by
    change doc = ModelFused.nestedDoc 1025
    rfl
  have hsHn : sH.n = 2052 := by
    have h1 : sH.n = s0.n := rfl
    have h2 : s0.n = doc.size := rfl
    exact h1.trans (h2.trans hdocSize)
  have hsHi : sH.i = 0 := rfl
  have hsHsnk : sH.snk = witnessRootSink := by
    have h1 : sH.snk = s0.snk := rfl
    have h2 : s0.snk = witnessRootSink := rfl
    exact h1.trans h2
  have hsHsize : sH.doc.size = 2052 := by
    have h1 : sH.doc = doc := rfl
    rw [h1]
    exact hdocSize
  have hsHstack : sH.snk.base.refs.stack = [] := by
    rw [hsHsnk]
    rfl
  have hsHframes : sH.snk.base.frames = [] := by
    rw [hsHsnk]
    rfl
  have hbyte : ∀ i, i < 1026 -> sH.doc[i]? = some 0x5B := by
    intro i hi
    rw [hsHdoc]
    rw [show ModelFused.nestedDoc 1025 = ModelFused.tower 1026 1026 from
      ModelFused.nestedDoc_eq_tower 1025]
    exact ModelFused.tower_get_open 1026 i 1026 hi
  have hbase0 : c18DepthState sH 0 = sH :=
    c18DepthState_zero_eq hsHi hsHframes
  have harr : parseArrayAuxInv H 4106 0 sH =
      .error (c18DepthErr sH) .refused :=
    c18DepthAuxRefuse sH hbyte hsHn hsHsize hsHstack hbase0
  have hbyte0 : sH.doc[sH.i]? = some 0x5B := by
    rw [hsHi]
    exact hbyte 0 (by decide)
  have hnotempty0 : ¬ (sH.i + 1 < sH.n ∧ sH.doc[sH.i + 1]? = some 0x5D) := by
    intro h
    rw [hsHi] at h
    have hb : sH.doc[1]? = some 0x5B := hbyte 1 (by decide)
    rw [hb] at h
    exact absurd h.2 (by decide)
  have hvalue : parseValueHereSourceInv H 0 sH =
      .error (c18DepthErr sH) .refused := by
    unfold parseValueHereSourceInv
    rw [show 2 * (sH.n - sH.i + 1) + 1 = 4106 + 1 by
      rw [hsHn, hsHi]]
    exact parseValueHereAuxInv_array_step (H := H) (f := 4106) (depth := 0)
      (s := sH) (out := .error (c18DepthErr sH) .refused)
      (by rw [hsHi, hsHn]; omega) hbyte0 hnotempty0
      (by decide : ¬ (0 : Nat) ≥ sinkMaxDepth) harr
  have hrun : parserRunSourceInv H s0 = .error (c18DepthErr sH) .refused := by
    refine parserRunSourceInv_error_of_valueHere_error
      (H := H) (s := s0) (s3 := s3) (s4 := c18DepthErr sH)
      (e := ScanError.refused) ?_ ?_
    · rfl
    · rw [hs3H]
      exact hvalue
  have hinvErr : ParserInv sampleSingletons (c18DepthErr sH) := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    rw [hrun] at h
    simpa only [ScanOutcome.state] using h
  refine ⟨c18DepthErr sH, hrun, ?_, ?_, hinvErr⟩
  · rfl
  · rfl

end Zjson.ParserProof.FusedRefinement
