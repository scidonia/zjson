/-
Concrete `Parser.run` trace helpers for the C18 non-vacuity witnesses:
high-byte raw UTF-8 string witness.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase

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

private theorem parserInv_of_set_sawHigh {S : Singletons} {s : ParserState}
    (b : Bool) (hinv : ParserInv S s) :
    ParserInv S { s with sawHigh := b } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hinv.docShape
  · simpa using hinv.cursorBound
  · simpa [ParserRefusalWellFormed] using hinv.refusalWellFormed
  · simpa using hinv.dom
  · simpa using hinv.keyCacheValid
  · simpa using hinv.combinedOwned

private theorem ParserNewUnicodeKnownOk_frames_pending {S : Singletons}
    {E : Env} {s s' : ParserState} {bytes : List UInt8}
    {nchars maxchar : Nat} {o : ObjId}
    (h : ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o) :
    s'.snk.base.frames = s.snk.base.frames ∧
      s'.snk.base.pending = s.snk.base.pending := by
  unfold ParserNewUnicodeKnownOk at h
  rcases h with ⟨r, out, st, cs, hsucc, hr, hdec, hnc, hmax, hmaxle,
    hbound, hkind, hcps, hcpslen, hcell, hms, himg, hinv, hpi, href,
    hsaw, hkc, hcacheOn, hframes, hrecv⟩
  refine ⟨hframes, ?_⟩
  rcases hrecv with ⟨hsp, hcp, hce, hsc, hoh, hcap, hcen, hroot, hstack,
    hcache, hpending, hkey⟩
  exact hpending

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

private theorem c18_parserBodyBytes_high (s : ParserState)
    (hdoc : s.doc = ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) :
    parserBodyBytes s 1 3 = [0xC3, 0xA9] := by
  unfold parserBodyBytes
  rw [hdoc, ByteString.toList_eq_data_toList,
    ByteString.data_toList_take, ByteString.data_toList_drop,
    ByteString.data_toList_literal]
  rfl

private theorem c18_bodyNonchar_high :
    ModelFused.bodyNonchar
      (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 1 3 = none := by
  decide +kernel

/-- Concrete run acceptance of the high-byte string document `"é"`. -/
theorem witness_c18_run_accept_string_high :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal [0x22, 0xC3, 0xA9, 0x22]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string [0xE9]) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal [0x22, 0xC3, 0xA9, 0x22]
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
  have hsHn : sH.n = 4 := by simp [sH, s0, doc, witnessState, ByteString.size_literal]
  have hsHi : sH.i = 0 := rfl
  have hsHsnk : sH.snk = witnessRootSink := by simp [sH, s0, witnessState]
  have hsHmem : sH.mem = Mem.empty := by simp [sH, s0, witnessState]
  have hsHsimple : C18SimpleState sH := by
    refine ⟨hsHmem, ?_⟩
    rw [hsHsnk]
    simp [C18SimpleSink, witnessRootSink, witnessSink]
  have hsHframes : sH.snk.base.frames = [] := by
    rw [hsHsnk]; simp [witnessRootSink, witnessSink]
  have hsHpending : sH.snk.base.pending = none := by
    rw [hsHsnk]; simp [witnessRootSink, witnessSink]
  let s1 : ParserState := { sH with sawHigh := true }
  have hs1exp : s1 =
      { doc := doc, n := sH.n, i := sH.i, snk := sH.snk, mem := sH.mem,
        sawHigh := true, refusal := sH.refusal, cacheOn := sH.cacheOn,
        keyCache := sH.keyCache } := by
    simp [s1, hsHdoc]
  have hinv1 : ParserInv sampleSingletons s1 :=
    parserInv_of_set_sawHigh true hinvH
  have hs1simple : C18SimpleState s1 := by
    refine ⟨hsHmem, ?_⟩
    simpa [s1] using hsHsimple.2
  obtain ⟨s0w, o0w, hOk0⟩ :=
    parserNewUnicodeKnownOk_exists_simple (s := s1) hinv1 hs1simple
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewUnicodeKnownOk sampleSingletons dictEnv s1 s'
        [0xC3, 0xA9] 1 0xE9 o :=
    ⟨s0w, o0w, hOk0⟩
  let p : ParserState × ObjId :=
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  have hp : ParserNewUnicodeKnownOk sampleSingletons dictEnv s1 p.1
      [0xC3, 0xA9] 1 0xE9 p.2 := by
    dsimp only [p]
    exact Classical.choose_spec (Classical.choose_spec hex)
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeKnown
      s1 [0xC3, 0xA9] 1 0xE9 = .ok (p.1, p.2) := by
    unfold sourceStringEffects
    dsimp only
    change chooseEffectCall
      (fun s' o => ParserNewUnicodeKnownOk sampleSingletons dictEnv s1 s'
        [0xC3, 0xA9] 1 0xE9 o) s1 = .ok (p.1, p.2)
    unfold chooseEffectCall
    rw [dif_pos hex]
  have hfp := ParserNewUnicodeKnownOk_frames_pending hp
  have hframes2 : p.1.snk.base.frames = [] := by
    have h1 : s1.snk.base.frames = [] := by
      simp [s1, hsHframes]
    rw [hfp.1, h1]
  have hpending2 : p.1.snk.base.pending = none := by
    have h1 : s1.snk.base.pending = none := by
      simp [s1, hsHpending]
    rw [hfp.2, h1]
  let sPush : ParserState := { p.1 with snk := p.1.snk.setRoot (some p.2) }
  have hpush : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) =
      (sPush, .ok ()) := by
    unfold sinkPushBuiltCall FusedPushBuiltDenotes
    dsimp only
    rw [FusedPushDenotes_simple_root (A := m1Alloc) (E := dictEnv)
      (m := p.1.mem) (st := p.1.snk) (o := p.2) hframes2]
  have hpushPending : sPush.snk.base.pending = none := by
    simp [sPush, FusedDomState.setRoot, hpending2]
  let tFinal : ParserState := { sPush with i := 4 }
  have htFinalPending : tFinal.snk.base.pending = none := by
    simpa [tFinal] using hpushPending
  have hdecode : ModelFused.decodeBody doc 1 3 = some [0xE9] := by decide
  have hnonchar : ModelFused.bodyNonchar doc 1 3 = none := by
    simpa [doc] using c18_bodyNonchar_high
  have hbody1 : parserBodyBytes s1 1 3 = [0xC3, 0xA9] := by
    exact c18_parserBodyBytes_high s1 rfl
  have hhigh : parseStringHighSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH 1 3 false =
      .ok sPush := by
    unfold parseStringHighSource
    dsimp only
    rw [hsHdoc, hdecode, hnonchar]
    dsimp only
    have hbody : parserBodyBytes s1 1 3 = [0xC3, 0xA9] := hbody1
    have hbodyExp : parserBodyBytes
        { doc := doc, n := sH.n, i := sH.i, snk := sH.snk,
          mem := sH.mem, sawHigh := true, refusal := sH.refusal,
          cacheOn := sH.cacheOn, keyCache := sH.keyCache } 1 3 =
        [0xC3, 0xA9] := by
      simpa [hs1exp] using hbody
    have hnewExp : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeKnown
        { doc := doc, n := sH.n, i := sH.i, snk := sH.snk,
          mem := sH.mem, sawHigh := true, refusal := sH.refusal,
          cacheOn := sH.cacheOn, keyCache := sH.keyCache }
        [0xC3, 0xA9] 1 0xE9 = .ok (p.1, p.2) := by
      simpa [hs1exp] using hnew
    have hmax : parserMaxCodePoint [0xE9] = 0xE9 := by decide
    have hpush' : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
        p.1 (.ok p.2) = (sPush, .ok ()) := by
      simpa [sourceStringEffects] using hpush
    simp only [Nat.zero_add, hbodyExp, hmax,
      show ([0xE9] : List Nat).length = 1 from rfl, hnewExp, hpush']
    rfl
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH 0 =
      .done sH 3 false true := by
    rfl
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH false =
      .ok tFinal := by
    unfold parseStringSource
    dsimp only
    rw [hsHi, hscan]
    dsimp only
    have hbody : parserBodyBytes sH 1 3 = [0xC3, 0xA9] := by
      exact c18_parserBodyBytes_high sH rfl
    have hplain : parseStringPlainSource
        (sourceStringEffects sampleSingletons m1Alloc dictEnv) sH false true 3 1
        2 [0xC3, 0xA9] = .ok tFinal := by
      unfold parseStringPlainSource parseStringPlainAfterFind
        parseStringPlainConstruct
      dsimp only
      simp only [Bool.false_eq_true, if_false, hhigh]
      rfl
    simp [Bool.not_false, if_true, Nat.zero_add,
      show (3 : Nat) - (0 + 1) = 2 from rfl, hbody, hplain]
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
    hcacheContent hcacheHit (.ok tFinal) hsource
  have hden := hspec.2
  obtain ⟨pModel, hpstr, hpval, hpnext⟩ :=
    stringAt_done_of (bs := ByteString.literal [0x22, 0xC3, 0xA9, 0x22])
      (q := 0) (cs := [0xE9]) (next := 4)
      (by decide +kernel) (by decide +kernel)
  let pVal : ModelFused.Parsed sH.i := pModel
  have hmodel : ModelFused.stringAt sH.doc sH.i = .done pVal := by
    rw [hsHdoc]
    change ModelFused.stringAt
      (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0 = .done pVal
    simpa [pVal] using hpstr
  rw [hmodel] at hden
  simp only [ParseStringOutcomeDenotes] at hden
  rcases hden with ⟨hcs, hti, hsaw, hdoc', hn', href, hco, hkc, hinvT,
    slot, hrootT, hvalOrNull⟩
  have hvalT : ParserValueDenotes sampleSingletons tFinal.mem tFinal.snk
      slot (.string [0xE9]) := by
    rcases hvalOrNull with hval | hnull
    · simpa [pVal, hpval] using hval
    · exact absurd htFinalPending hnull.pending_ne_none
  have hparseH : H.ops.parseString sH false = .ok tFinal := by
    simpa [H, sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using hsource
  have hbyte : sH.doc[sH.i]? = some 0x22 := by
    rw [hsHdoc, hsHi]; decide
  have hvalue : parseValueHereSourceInv H 0 sH = .ok tFinal := by
    unfold parseValueHereSourceInv
    rw [show 2 * (sH.n - sH.i + 1) + 1 = 10 + 1 by
      rw [hsHn, hsHi]]
    exact parseValueHereAuxInv_string_step (H := H) (f := 10) (depth := 0)
      (s := sH) (t := tFinal) (by rw [hsHi, hsHn]; decide) hbyte hparseH
  have hti4 : tFinal.i = 4 := by
    have htiP : tFinal.i = pModel.next := by simpa [pVal] using hti
    exact htiP.trans hpnext
  have htn4 : tFinal.n = 4 := by
    rw [hn', hsHn]
  have hnot : ¬ tFinal.i < tFinal.n := by
    rw [hti4, htn4]; omega
  have hskip : parserSkipWs tFinal = tFinal := by
    unfold parserSkipWs
    simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok tFinal := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hs3H, hvalue]
    dsimp only
    rw [hskip]
    simp [hnot]
  exact ⟨tFinal, slot, hrun, hinvT, hrootT, hvalT⟩

end Zjson.ParserProof.FusedRefinement
