/-
Missing-premise evidence for the retained parser method rows
(`Parser.run`, `Parser.parseValueHere`, `Parser.parseArray`, `Parser.parseObject`,
`Parser.parseString`, and `Parser.parseNumber`).

The concrete cursor adapters for `parseString` and `parseNumber` preserve the
sink receiver, memory and key cache; the total `parseLiteralRun` adapter runs
the closed `parseLiteral` slice on an empty frame stack; and the concrete
`sourceInvOps` helper bundle is therefore cursor-only.  The exact source pins
and the concrete adapters/obstructions establish the missing premises that keep
these rows walled rather than closed.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.ParserProof.FusedRefinement.ParserSourceSlices
import Zjson.ParserProof.FusedRefinement.ParserHelperSourcePins
import Zjson.ParserProof.FusedRefinement.ParserSourceCursorAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvOpsWiring
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserPrereqWitnesses
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.Theory.ZigSubset.SourceClosure.Walls.RetainedSourceGaps

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.Theory.ZigSubset (BinOp SVal Val evalBin SemFault)

/-- The concrete string helper adapter leaves the sink receiver, memory and
key cache unchanged on every outcome. -/
def CursorOnlyParseString (f : ParserState → Bool → ScanOutcome ParserState) : Prop :=
  ∀ (s : ParserState) (b : Bool) (r : ScanOutcome ParserState), f s b = r →
    r.state.snk = s.snk ∧ r.state.mem = s.mem ∧ r.state.keyCache = s.keyCache

/-- The concrete number helper adapter leaves the sink receiver, memory and
key cache unchanged on every outcome. -/
def CursorOnlyParseNumber (f : ParserState → ScanOutcome ParserState) : Prop :=
  ∀ (s : ParserState) (r : ScanOutcome ParserState), f s = r →
    r.state.snk = s.snk ∧ r.state.mem = s.mem ∧ r.state.keyCache = s.keyCache

theorem parseStringCursorAdapter_cursorOnly :
    CursorOnlyParseString parseStringCursorAdapter := by
  unfold CursorOnlyParseString
  intro s b r h
  unfold parseStringCursorAdapter at h
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt] at h
    cases hst : ModelFused.stringAt s.doc s.i with
    | done p =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
    | bad rr =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
    | depth o =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
    | exhausted =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
  · rw [if_neg hlt] at h
    rw [← h]
    simp [ScanOutcome.state]

theorem parseNumberCursorAdapter_cursorOnly :
    CursorOnlyParseNumber parseNumberCursorAdapter := by
  unfold CursorOnlyParseNumber
  intro s r h
  unfold parseNumberCursorAdapter at h
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt] at h
    cases hst : ModelFused.numberAt s.doc s.i with
    | done p =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
    | bad rr =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
    | depth o =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
    | exhausted =>
        rw [hst] at h
        simp only at h
        rw [← h]
        simp [ScanOutcome.state]
  · rw [if_neg hlt] at h
    rw [← h]
    simp [ScanOutcome.state]

theorem parseLiteralRunTotalAdapter_empty_frames
    (A : AllocOp) (objTrue objFalse objNull : ObjId) (s : ParserState)
    (hf : s.snk.base.frames = []) :
    parseLiteralRunTotalAdapter A objTrue objFalse objNull s =
      parseLiteralAdapter A objTrue objFalse objNull s := by
  unfold parseLiteralRunTotalAdapter
  rw [if_pos hf]

theorem sourceInvOps_cursorOnly {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) :
    CursorOnlyParseString (sourceInvOps S A E hA hL).ops.parseString ∧
    CursorOnlyParseNumber (sourceInvOps S A E hA hL).ops.parseNumber ∧
    (∀ (s : ParserState), s.snk.base.frames = [] →
      (sourceInvOps S A E hA hL).ops.parseLiteralRun s =
        parseLiteralAdapter A S.true S.false S.none s) := by
  unfold sourceInvOps sourceCursorOps
  dsimp only
  exact ⟨parseStringCursorAdapter_cursorOnly, parseNumberCursorAdapter_cursorOnly,
    fun s hf => parseLiteralRunTotalAdapter_empty_frames A S.true S.false S.none s hf⟩

theorem parserRun_missing_premise {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) :
    (parserSourceSlices.any (fun p =>
      decide (p.symbol = "Parser.run" ∧
        p.path = "python/src/zigolean_fused_ext.zig" ∧
        p.startLine = 233 ∧ p.endLine = 240)) = true) ∧
    CursorOnlyParseString (sourceInvOps S A E hA hL).ops.parseString ∧
    CursorOnlyParseNumber (sourceInvOps S A E hA hL).ops.parseNumber := by
  have hsrc := sourceInvOps_cursorOnly (S := S) (A := A) (E := E) hA hL
  exact ⟨by decide, hsrc.1, hsrc.2.1⟩

theorem parseValueHere_missing_premise {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) :
    (parserSourceSlices.any (fun p =>
      decide (p.symbol = "Parser.parseValueHere" ∧
        p.path = "python/src/zigolean_fused_ext.zig" ∧
        p.startLine = 244 ∧ p.endLine = 269)) = true) ∧
    CursorOnlyParseString (sourceInvOps S A E hA hL).ops.parseString ∧
    CursorOnlyParseNumber (sourceInvOps S A E hA hL).ops.parseNumber := by
  have hsrc := sourceInvOps_cursorOnly (S := S) (A := A) (E := E) hA hL
  exact ⟨by decide, hsrc.1, hsrc.2.1⟩

theorem parseArray_missing_premise {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) :
    (parserSourceSlices.any (fun p =>
      decide (p.symbol = "Parser.parseArray" ∧
        p.path = "python/src/zigolean_fused_ext.zig" ∧
        p.startLine = 271 ∧ p.endLine = 336)) = true) ∧
    CursorOnlyParseString (sourceInvOps S A E hA hL).ops.parseString ∧
    CursorOnlyParseNumber (sourceInvOps S A E hA hL).ops.parseNumber ∧
    (∀ (s : ParserState), s.snk.base.frames = [] →
      (sourceInvOps S A E hA hL).ops.parseLiteralRun s =
        parseLiteralAdapter A S.true S.false S.none s) := by
  have hsrc := sourceInvOps_cursorOnly (S := S) (A := A) (E := E) hA hL
  exact ⟨by decide, hsrc.1, hsrc.2.1, hsrc.2.2⟩

theorem parseObject_missing_premise {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) :
    (parserSourceSlices.any (fun p =>
      decide (p.symbol = "Parser.parseObject" ∧
        p.path = "python/src/zigolean_fused_ext.zig" ∧
        p.startLine = 338 ∧ p.endLine = 441)) = true) ∧
    CursorOnlyParseString (sourceInvOps S A E hA hL).ops.parseString ∧
    CursorOnlyParseNumber (sourceInvOps S A E hA hL).ops.parseNumber := by
  have hsrc := sourceInvOps_cursorOnly (S := S) (A := A) (E := E) hA hL
  exact ⟨by decide, hsrc.1, hsrc.2.1⟩

theorem parseString_missing_premise :
    (parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseString" ∧
      p.path = "python/src/zigolean_fused_ext.zig" ∧
      p.startLine = 659 ∧ p.endLine = 767)) = true) ∧
    CursorOnlyParseString parseStringCursorAdapter ∧
    (let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink;
     ∃ t, parseStringCursorAdapter s0 false = .ok t ∧
       t.snk = s0.snk ∧ t.mem = s0.mem ∧ t.keyCache = s0.keyCache) := by
  refine ⟨by decide, parseStringCursorAdapter_cursorOnly, ?_⟩
  dsimp only
  let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink
  have hacc : ∃ t, parseStringCursorAdapter s0 false = .ok t ∧
      t.i = 3 ∧ t.sawHigh = false ∧ ParserInv sampleSingletons t := by
    simpa [s0] using witness_parseStringCursorAdapter_accept
  obtain ⟨t, hout, -, -, -⟩ := hacc
  have hc := parseStringCursorAdapter_cursorOnly s0 false (.ok t) hout
  exact ⟨t, hout, hc.1, hc.2.1, hc.2.2⟩

theorem parseNumber_missing_premise :
    (parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseNumber" ∧
      p.path = "python/src/zigolean_fused_ext.zig" ∧
      p.startLine = 1215 ∧ p.endLine = 1231)) = true) ∧
    CursorOnlyParseNumber parseNumberCursorAdapter ∧
    (let s0 := witnessState (ByteString.literal [0x31, 0x32, 0x33]) 0 witnessRootSink;
     ∃ t, parseNumberCursorAdapter s0 = .ok t ∧
       t.snk = s0.snk ∧ t.mem = s0.mem ∧ t.keyCache = s0.keyCache) ∧
    (∀ (op : BinOp) (f g : UInt64),
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .mulWrap ∨
        op = .addWrap ∨ op = .subWrap ∨ op = .lt ∨ op = .le ∨
        op = .gt ∨ op = .ge) →
      evalBin op (.scalar (.f64 f)) (.scalar (.f64 g)) = .error .typeMismatch) := by
  refine ⟨by decide, parseNumberCursorAdapter_cursorOnly, ?_, ?_⟩
  · dsimp only
    let s0 := witnessState (ByteString.literal [0x31, 0x32, 0x33]) 0 witnessRootSink
    have hacc : ∃ t, parseNumberCursorAdapter s0 = .ok t ∧
        t.i = 3 ∧ ParserInv sampleSingletons t := by
      simpa [s0] using witness_parseNumberCursorAdapter_accept
    obtain ⟨t, hout, -, -⟩ := hacc
    have hc := parseNumberCursorAdapter_cursorOnly s0 (.ok t) hout
    exact ⟨t, hout, hc.1, hc.2.1, hc.2.2⟩
  · intro op f g hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl

end Zjson.ParserProof.FusedRefinement
