/-
Concrete `Parser.run` trace helpers for the C18 non-vacuity witnesses:
staged escaped-string witness.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase
import Zjson.MemoryBridge.TinySourcePilot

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

private def c18StepValue {src : Nat} :
    ModelFused.Step (ModelFused.Parsed src) -> Option LeanLLVM.JSON.Value
  | .done p => some p.value
  | _ => none

private def c18StepNext {src : Nat} :
    ModelFused.Step (ModelFused.Parsed src) -> Option Nat
  | .done p => some p.next
  | _ => none

private theorem stringAt_done_of {bs : Bytes} {q : Nat} {cs : List Nat}
    {next : Nat}
    (hv : c18StepValue (ModelFused.stringAt bs q) = some (.string cs))
    (hn : c18StepNext (ModelFused.stringAt bs q) = some next) :
    ∃ p : ModelFused.Parsed q, ModelFused.stringAt bs q = .done p ∧
      p.value = .string cs ∧ p.next = next := by
  cases h : ModelFused.stringAt bs q with
  | done p =>
      refine ⟨p, rfl, ?_, ?_⟩
      · simpa [c18StepValue, h] using hv
      · simpa [c18StepNext, h] using hn
  | bad r => simp [c18StepValue, h] at hv
  | depth o => simp [c18StepValue, h] at hv
  | exhausted => simp [c18StepValue, h] at hv

private theorem ParserNewUnicodeFromCodesOk_frames_pending_saw
    {S : Singletons} {E : Env} {s s' : ParserState}
    {codes : List Nat} {nchars maxchar : Nat} {o : ObjId}
    (h : ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o) :
    s'.snk.base.frames = s.snk.base.frames ∧
      s'.snk.base.pending = s.snk.base.pending ∧
      s'.sawHigh = s.sawHigh := by
  unfold ParserNewUnicodeFromCodesOk at h
  rcases h with ⟨codesPtr, mCode, r, out, st, hsucc, hr, hclen, hcplen,
    hvals, hcps, hkind, hmax, hw, hqne, hread, hmcode, hcells, hcell, hms,
    himg, hinv, hpi, href, hsaw, hkc, hcacheOn, hframes, hrecv⟩
  refine ⟨hframes, ?_, hsaw⟩
  rcases hrecv with ⟨hsp, hcp, hce, hsc, hoh, hcap, hcen, hroot, hstack,
    hcache, hpending, hkey⟩
  exact hpending

/-- Concrete run acceptance of the staged escaped-string document `"\u0041"`. -/
theorem witness_c18_run_accept_string_escaped :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31,
      0x22]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string [0x41]) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31,
    0x22]
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  have hinv0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hle : doc.size ≤ keyCacheDocLimit := by decide
  have hnw : Zjson.ParserProof.Core.isWsSpace
      ((doc[0]?).getD 0).toNat = false := by decide
  have hs3eq : s3 = { s0 with cacheOn := true, keyCache := initialKeyCache } :=
    parserRunInitInv_witnessState_eq doc hle hnw
  have hinv3 : ParserInv sampleSingletons s3 :=
    (parserRunInitInv_parserInv (S := sampleSingletons) hinv0).1
  let sH : ParserState := { s0 with cacheOn := true }
  have hs3H : s3 = sH := by
    rw [hs3eq]
    simp [sH, s0, witnessState]
  have hinvH : ParserInv sampleSingletons sH := by
    simpa [hs3H] using hinv3
  have hsHdoc : sH.doc = doc := rfl
  have hsHn : sH.n = 8 := by
    simp [sH, s0, doc, witnessState, ByteString.size_literal]
  have hsHi : sH.i = 0 := rfl
  have hsHsnk : sH.snk = witnessRootSink := by simp [sH, s0, witnessState]
  have hsHmem : sH.mem = Mem.empty := by simp [sH, s0, witnessState]
  have hsHsaw : sH.sawHigh = false := rfl
  have hsHsimple : C18SimpleState sH := by
    refine ⟨hsHmem, ?_⟩
    rw [hsHsnk]
    simp [C18SimpleSink, witnessRootSink, witnessSink]
  have hsHframes : sH.snk.base.frames = [] := by
    rw [hsHsnk]; simp [witnessRootSink, witnessSink]
  have hsHpending : sH.snk.base.pending = none := by
    rw [hsHsnk]; simp [witnessRootSink, witnessSink]
  obtain ⟨s0w, o0w, hOk0⟩ :=
    parserNewUnicodeFromCodesOk_exists_simple (s := sH) hinvH hsHsimple
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewUnicodeFromCodesOk sampleSingletons dictEnv sH s'
        [0x41] 1 0 o :=
    ⟨s0w, o0w, hOk0⟩
  let p : ParserState × ObjId :=
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  have hp : ParserNewUnicodeFromCodesOk sampleSingletons dictEnv sH p.1
      [0x41] 1 0 p.2 := by
    dsimp only [p]
    exact Classical.choose_spec (Classical.choose_spec hex)
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeFromCodes
      sH [0x41] 1 0 = .ok (p.1, p.2) := by
    unfold sourceStringEffects
    dsimp only
    change chooseEffectCall
      (fun s' o => ParserNewUnicodeFromCodesOk sampleSingletons dictEnv sH s'
        [0x41] 1 0 o) sH = .ok (p.1, p.2)
    unfold chooseEffectCall
    rw [dif_pos hex]
  have hfp := ParserNewUnicodeFromCodesOk_frames_pending_saw hp
  have hframes2 : p.1.snk.base.frames = [] := by
    rw [hfp.1, hsHframes]
  have hpending2 : p.1.snk.base.pending = none := by
    rw [hfp.2.1, hsHpending]
  have hsaw2 : p.1.sawHigh = false := by
    rw [hfp.2.2, hsHsaw]
  let sPush : ParserState := { p.1 with snk := p.1.snk.setRoot (some p.2) }
  have hpush : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) =
      (sPush, .ok ()) := by
    unfold sinkPushBuiltCall FusedPushBuiltDenotes
    dsimp only
    rw [FusedPushDenotes_simple_root (A := m1Alloc) (E := dictEnv)
      (m := p.1.mem) (st := p.1.snk) (o := p.2) hframes2]
  have hpushPending : sPush.snk.base.pending = none := by
    simp [sPush, FusedDomState.setRoot, hpending2]
  have hsPushSaw : sPush.sawHigh = false := by
    simp [sPush, hsaw2]
  let sAcc : ParserState := { sPush with i := 8, sawHigh := false }
  have hnewExp : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeFromCodes
      { doc := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).doc,
        n := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).n,
        i := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).i,
        snk := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).snk,
        mem := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).mem,
        sawHigh := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).sawHigh,
        refusal := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).refusal,
        cacheOn := true,
        keyCache := (witnessState (ByteString.literal
            [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink).keyCache }
      [0x41] 1 0 = .ok (p.1, p.2) := by
    simpa [sH, s0, doc] using hnew
  have hpushExp : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
      p.1 (.ok p.2) = (sPush, .ok ()) := by
    simpa [sourceStringEffects] using hpush
  have hfastSource : fastEscapedSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH 0 =
      fastEscapedAux (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        0 9 sH 1 0 0 [] false := by
    unfold fastEscapedSource
    rw [hsHn]
  have hfast1 : fastEscapedAux
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      0 9 sH 1 0 0 [] false =
      fastEscapedAux (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        0 8 sH 7 1 0 [0x41] false := by
    have hnc : LeanLLVM.JSON.IsNoncharacter 0x41 = false := by
      rw [← tinyIsNoncharacter_eq_IsNoncharacter]
      decide
    have hhex : parserHex4At sH 3 = some 0x41 := by
      unfold parserHex4At
      rw [hsHdoc]
      decide
    conv => lhs; unfold fastEscapedAux; simp only [hnc, hsHn, hsHdoc, parserDocByte, hhex]
    rfl
  have hfast2 : fastEscapedAux
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      0 8 sH 7 1 0 [0x41] false = .accepted sAcc := by
    change
      (match (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeFromCodes
        sH [0x41] 1 0 with
      | .error f =>
          match (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
              sH (.error f) with
          | (s2, .error f2) =>
              FastEscapedResult.failed s2 (ScanError.ofFail f2)
          | (s2, .ok ()) =>
              FastEscapedResult.accepted
                { s2 with i := 7 + 1, sawHigh := s2.sawHigh || false }
      | .ok (s1, obj) =>
          match (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
              s1 (.ok obj) with
          | (s2, .error f) =>
              FastEscapedResult.failed s2 (ScanError.ofFail f)
          | (s2, .ok ()) =>
              FastEscapedResult.accepted
                { s2 with i := 7 + 1, sawHigh := s2.sawHigh || false })
      = .accepted sAcc
    rw [hnew]
    dsimp only
    rw [hpushExp]
    simp [sAcc, hsPushSaw]
  have hblock : parserBlockScan
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) 0
      (sH.n + 1) sH 1 false false =
      parserTailScan (sourceStringEffects sampleSingletons m1Alloc dictEnv) 0
        (sH.n + 1) sH 1 false false := by
    rw [hsHn]
    unfold parserBlockScan
    dsimp only
    rw [if_neg (by decide)]
    rw [hsHn]
  have htail : parserTailScan
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) 0
      (sH.n + 1) sH 1 false false = .accepted sAcc := by
    rw [hsHn]
    unfold parserTailScan
    dsimp only
    rw [if_neg (by decide)]
    rw [if_neg (by decide)]
    rw [if_pos (by decide)]
    rw [hfastSource, hfast1, hfast2]
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH 0 =
      .accepted sAcc := by
    unfold parserStringScanSource
    rw [hblock, htail]
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH false =
      .ok sAcc := by
    unfold parseStringSource
    dsimp only
    rw [hsHi, hscan]
  have htAccPending : sAcc.snk.base.pending = none := by
    simpa [sAcc] using hpushPending
  have heff := parseStringEffects_realization (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  have hsHkc : sH.keyCache = initialKeyCache := by
    simp [sH, s0, witnessState]
  have hcacheContent : ParserKeyCacheContent sH :=
    parserKeyCacheContent_initial hsHkc (by rw [hsHsnk]; rfl)
  have hcacheHit : ParserCacheStringHitAgreement sampleSingletons
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH :=
    sourceStringEffects_cacheLookup_hit_agreement (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) hinvH hcacheContent
  have hspec := parseStringSource_denotation (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions) heff hinvH false
    hcacheContent hcacheHit (.ok sAcc) hsource
  have hden := hspec.2
  obtain ⟨pModel, hpstr, hpval, hpnext⟩ :=
    stringAt_done_of (bs := ByteString.literal
      [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22])
      (q := 0) (cs := [0x41]) (next := 8)
      (by decide +kernel) (by decide +kernel)
  let pVal : ModelFused.Parsed sH.i := pModel
  have hmodel : ModelFused.stringAt sH.doc sH.i = .done pVal := by
    rw [hsHdoc]
    change ModelFused.stringAt
      (ByteString.literal [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31,
        0x22]) 0 = .done pVal
    simpa [pVal] using hpstr
  rw [hmodel] at hden
  simp only [ParseStringOutcomeDenotes] at hden
  rcases hden with ⟨hcs, hti, hsaw, hdoc', hn', href, hco, hkc, hinvT,
    slot, hrootT, hvalOrNull⟩
  have hvalT : ParserValueDenotes sampleSingletons sAcc.mem sAcc.snk
      slot (.string [0x41]) := by
    rcases hvalOrNull with hval | hnull
    · simpa [pVal, hpval] using hval
    · exact absurd htAccPending hnull.pending_ne_none
  have hparseH : H.ops.parseString sH false = .ok sAcc := by
    simpa [H, sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using hsource
  have hbyte : sH.doc[sH.i]? = some 0x22 := by
    rw [hsHdoc, hsHi]; decide
  have hvalue : parseValueHereSourceInv H 0 sH = .ok sAcc := by
    unfold parseValueHereSourceInv
    rw [show 2 * (sH.n - sH.i + 1) + 1 = 18 + 1 by
      rw [hsHn, hsHi]]
    exact parseValueHereAuxInv_string_step (H := H) (f := 18) (depth := 0)
      (s := sH) (t := sAcc) (by rw [hsHi, hsHn]; decide) hbyte hparseH
  have hti8 : sAcc.i = 8 := by
    have htiP : sAcc.i = pModel.next := by simpa [pVal] using hti
    exact htiP.trans hpnext
  have htn8 : sAcc.n = 8 := by
    rw [hn', hsHn]
  have hnot : ¬ sAcc.i < sAcc.n := by rw [hti8, htn8]; omega
  have hskip : parserSkipWs sAcc = sAcc := by
    unfold parserSkipWs; simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok sAcc := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hs3H, hvalue]
    dsimp only
    rw [hskip]
    simp [hnot]
  exact ⟨sAcc, slot, hrun, hinvT, hrootT, hvalT⟩

end Zjson.ParserProof.FusedRefinement
