/-
Concrete document-level adapters for the `Parser.parseString` and
`Parser.parseNumber` helper calls.

The adapters consume the existing `ModelFused.stringAt`/`ModelFused.numberAt`
document verdicts, advance the parser cursor on success, write the model
refusal (offset bounded by the document) on a document refusal, and set
`saw_high` from the raw high-byte presence in a successfully scanned string
body.  They preserve the fused receiver, sink, memory and key cache: the
source-side DOM construction/push/policy/key-cache effects of the helper
methods are deliberately not performed here and remain the recorded wall for
the full `parseString`/`parseNumber` source denotations.

This module establishes the concrete cursor/refusal adapter contracts
`parseStringCursorAdapter_spec` and `parseNumberCursorAdapter_spec` with the
full `ParserComposedOutcome`, cursor, refusal, `saw_high`, key-cache and sink
memory obligations.
-/
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.ModelFused.Numbers
import Zjson.ParserProof.ModelFused.NumberLaws
import Zjson.ParserProof.ModelFused.Strings
import Zjson.ParserProof.ModelFused.StringLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.ParserProof.ModelFused

/-! ## Concrete receiver helpers -/

theorem parserInv_set_i {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {i' : Nat} (hi : i' ≤ s.n) :
    ParserInv S { s with i := i' } := by
  refine ⟨?_, hi, ?_, ?_, ?_, ?_⟩
  · simpa using hinv.docShape
  · simpa [ParserRefusalWellFormed] using hinv.refusalWellFormed
  · simpa using hinv.dom
  · simpa using hinv.keyCacheValid
  · intro o
    simpa using hinv.combinedOwned o

theorem parserInv_set_i_sawHigh {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {i' : Nat} {high : Bool} (hi : i' ≤ s.n) :
    ParserInv S { s with i := i', sawHigh := s.sawHigh || high } := by
  refine ⟨?_, hi, ?_, ?_, ?_, ?_⟩
  · simpa using hinv.docShape
  · simpa [ParserRefusalWellFormed] using hinv.refusalWellFormed
  · simpa using hinv.dom
  · simpa using hinv.keyCacheValid
  · intro o
    simpa using hinv.combinedOwned o

theorem parserInv_set_refusal {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {reason offset : Nat} {depth : Bool}
    (hoff : offset ≤ s.n)
    (hdr : depth = true → reason = sinkReasonDepthExceeded) :
    ParserInv S { s with refusal :=
      { reason := reason, offset := offset, depth := depth } } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hinv.docShape
  · simpa using hinv.cursorBound
  · unfold ParserRefusalWellFormed
    exact ⟨hoff, hdr⟩
  · simpa using hinv.dom
  · simpa using hinv.keyCacheValid
  · intro o
    simpa using hinv.combinedOwned o

theorem sink_memory_of_inv {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    FusedDomInv S s.mem s.snk ∧
      Invocation.MultiSafe S s.snk.base.refs.inv :=
  ⟨hinv.dom, hinv.dom.valid.1.1⟩

/-! ## Document-verdict helpers -/

/-- `sink.reason_bad_utf8` (`python/src/zigolean_sink.zig`). -/
def sinkReasonBadUtf8 : Nat := 7

/-- `sink.reason_control_character` (`python/src/zigolean_sink.zig`). -/
def sinkReasonControlCharacter : Nat := 9

/-- `sink.reason_byte_order_mark` (`python/src/zigolean_sink.zig`). -/
def sinkReasonByteOrderMark : Nat := 15

theorem sinkReasonOfModel_codes :
    sinkReasonBadUtf8 = 7 ∧ sinkReasonControlCharacter = 9 ∧
      sinkReasonByteOrderMark = 15 ∧
      sinkReasonControlCharacter =
        Zjson.ParserProof.Core.LoadsReason.controlCharacter.toCInt ∧
      sinkReasonExpectedColon =
        Zjson.ParserProof.Core.LoadsReason.expectedColon.toCInt ∧
      sinkReasonExpectedComma =
        Zjson.ParserProof.Core.LoadsReason.expectedComma.toCInt := by
  decide

def sinkReasonOfModel : RefusalReason → Nat
  | .unexpectedEnd => sinkReasonUnexpectedEnd
  | .unexpectedByte => sinkReasonUnexpectedByte
  | .badLiteral => sinkReasonBadLiteral
  | .badNumber => sinkReasonBadNumber
  | .badEscape => sinkReasonBadEscape
  | .badUtf8 => sinkReasonBadUtf8
  | .unpairedSurrogate => sinkReasonUnpairedSurrogate
  | .noncharacter => sinkReasonNoncharacter
  | .controlCharacter => sinkReasonControlCharacter
  | .expectedColon => sinkReasonExpectedColon
  | .expectedComma => sinkReasonExpectedComma
  | .trailingData => sinkReasonTrailingData
  | .byteOrderMark => sinkReasonByteOrderMark

/-- A model refusal record, clamped to the document bound. -/
def parserRefusalOfModel (s : ParserState) (r : Refusal) : ParserRefusal :=
  { reason := sinkReasonOfModel r.reason,
    offset := Nat.min r.offset s.n,
    depth := false }

def parserDepthRefusalOfModel (s : ParserState) (o : Nat) : ParserRefusal :=
  { reason := sinkReasonDepthExceeded,
    offset := Nat.min o s.n,
    depth := true }

/-- Whether the body bytes of a successfully scanned string contain a high
byte.  The body spans `s.i + 1` up to the closing quote at `next - 1`. -/
def stringBodyHasHigh (s : ParserState) (next : Nat) : Bool :=
  (List.range (next - (s.i + 1))).any
    (fun k => decide (0x80 ≤ ((s.doc[s.i + 1 + k]?).getD 0).toNat))

/-! ## Document bounds for the model scans -/

theorem stringAt_done_next_le {bs : Bytes} {q : Nat} {p : ModelFused.Parsed q}
    (h : ModelFused.stringAt bs q = .done p) : p.next ≤ bs.length := by
  unfold ModelFused.stringAt at h
  split at h
  · cases h
  · rename_i close hfind
    dsimp only at h
    have hclen : close < bs.length :=
      ModelFused.findCloseFrom_close_lt hfind
    by_cases hsp : ModelFused.hasSpecial bs (q + 1) close
    · rw [if_pos hsp] at h
      cases hdec : ModelFused.decodeEscaped bs q (q + 1) close with
      | done cs =>
          simp only [hdec] at h
          injection h with hp
          rw [← hp]
          change close + 1 ≤ bs.length
          omega
      | bad r => simp [hdec] at h
      | depth o => simp [hdec] at h
      | exhausted => simp [hdec] at h
    · rw [if_neg hsp] at h
      cases hdec : ModelFused.decodeBody bs (q + 1) close with
      | none => simp [hdec] at h
      | some cs =>
          simp only [hdec] at h
          cases hbn : ModelFused.bodyNonchar bs (q + 1) close with
          | some k => simp [hbn] at h
          | none =>
              simp only [hbn] at h
              injection h with hp
              rw [← hp]
              change close + 1 ≤ bs.length
              omega

/-! ## Concrete cursor adapters -/

/-- The document-level `Parser.parseString` cursor/refusal adapter. -/
def parseStringCursorAdapter (s : ParserState) (_cacheKeys : Bool) :
    ScanOutcome ParserState :=
  if s.i < s.n then
    match ModelFused.stringAt s.doc s.i with
    | .done p =>
        .ok { s with i := p.next, sawHigh := s.sawHigh || stringBodyHasHigh s p.next }
    | .bad r =>
        .error { s with refusal := parserRefusalOfModel s r } .refused
    | .depth o =>
        .error { s with refusal := parserDepthRefusalOfModel s o } .refused
    | .exhausted => .error s .refused
  else .error s .refused

/-- The document-level `Parser.parseNumber` cursor/refusal adapter. -/
def parseNumberCursorAdapter (s : ParserState) : ScanOutcome ParserState :=
  if s.i < s.n then
    match ModelFused.numberAt s.doc s.i with
    | .done p => .ok { s with i := p.next }
    | .bad r =>
        .error { s with refusal := parserRefusalOfModel s r } .refused
    | .depth o =>
        .error { s with refusal := parserDepthRefusalOfModel s o } .refused
    | .exhausted => .error s .refused
  else .error s .refused

/-! ## Cursor adapter contracts -/

theorem parseStringCursorAdapter_spec {S : Singletons} {s : ParserState}
    {cacheKeys : Bool} {r : ScanOutcome ParserState}
    (hinv : ParserInv S s) (h : parseStringCursorAdapter s cacheKeys = r) :
    ParseStringCallSpec S s cacheKeys r := by
  unfold parseStringCursorAdapter at h
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt] at h
    cases hst : ModelFused.stringAt s.doc s.i with
    | done p =>
        rw [hst] at h
        simp only at h
        have hnext : p.next ≤ s.n := by
          have hle := stringAt_done_next_le hst
          rw [hinv.docShape]
          simpa [ByteString.length_eq_size] using hle
        have hgt : s.i < p.next := p.consumed
        let t : ParserState :=
          { s with i := p.next,
                   sawHigh := s.sawHigh || stringBodyHasHigh s p.next }
        rw [← h]
        change ParseStringCallSpec S s cacheKeys (.ok t)
        have hinvT : ParserInv S t :=
          parserInv_set_i_sawHigh (S := S) hinv hnext
        have hcomp : ParserComposedOutcome S s (.ok t) :=
          ParserComposedOutcome.of_ok (S := S) (s := s) (t := t)
            rfl rfl rfl (Nat.le_of_lt hgt) hnext hinvT rfl
            (fun hs => by
              show (s.sawHigh || stringBodyHasHigh s p.next) = true
              simp [hs])
        have hcok : ∀ t', (ScanOutcome.ok t : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          injection ht' with hEq
          rw [← hEq]
          exact ⟨by simpa [t] using hgt, by simpa [t] using hnext⟩
        have hcerr : ∀ t' e,
            (ScanOutcome.ok t : ScanOutcome ParserState) = .error t' e →
            t'.i = s.i := by
          intro t' e ht'
          cases ht'
        have hrefok : ∀ t',
            (ScanOutcome.ok t : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          injection ht' with hEq
          rw [← hEq]
        have hsaw : ParserSawHighMonotone s (ScanOutcome.ok t).state := by
          intro hs
          dsimp only [ScanOutcome.state]
          show (s.sawHigh || stringBodyHasHigh s p.next) = true
          simp [hs]
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s (ScanOutcome.ok t).state := by
          dsimp only [ScanOutcome.state]
          cases cacheKeys with
          | false => rfl
          | true =>
              refine ⟨rfl, (fun hfalse => hfalse), ?_, ?_⟩
              · simpa [t, ScanOutcome.state] using hinv.keyCacheValid.single_len
              · simpa [t, ScanOutcome.state] using hinv.keyCacheValid.table_len
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          by simpa [t, ScanOutcome.state] using sink_memory_of_inv hinv⟩
    | bad rr =>
        rw [hst] at h
        simp only at h
        let t : ParserState :=
          { s with refusal := parserRefusalOfModel s rr }
        rw [← h]
        change ParseStringCallSpec S s cacheKeys (.error t .refused)
        have hoff : (parserRefusalOfModel s rr).offset ≤ s.n :=
          Nat.min_le_right _ _
        have hinvT : ParserInv S t :=
          parserInv_set_refusal (S := S) hinv hoff (by simp [parserRefusalOfModel])
        have hcomp : ParserComposedOutcome S s (.error t .refused) :=
          ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := t)
            rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT
            hinvT.refusalWellFormed (fun hs => hs)
        have hcok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          cases ht'
        have hcerr : ∀ t' e,
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .error t' e →
            t'.i = s.i := by
          intro t' e ht'
          injection ht' with hEq he
          rw [← hEq]
        have hrefok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          cases ht'
        have hsaw : ParserSawHighMonotone s (ScanOutcome.error t ScanError.refused).state := by
          intro hs
          dsimp only [ScanOutcome.state]
          exact hs
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s
            (ScanOutcome.error t ScanError.refused).state := by
          dsimp only [ScanOutcome.state]
          cases cacheKeys with
          | false => rfl
          | true =>
              refine ⟨rfl, (fun hfalse => hfalse), ?_, ?_⟩
              · simpa [t, ScanOutcome.state] using hinv.keyCacheValid.single_len
              · simpa [t, ScanOutcome.state] using hinv.keyCacheValid.table_len
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          by simpa [t, ScanOutcome.state] using sink_memory_of_inv hinv⟩
    | depth o =>
        rw [hst] at h
        simp only at h
        let t : ParserState :=
          { s with refusal := parserDepthRefusalOfModel s o }
        rw [← h]
        change ParseStringCallSpec S s cacheKeys (.error t .refused)
        have hoff : (parserDepthRefusalOfModel s o).offset ≤ s.n :=
          Nat.min_le_right _ _
        have hdr : (parserDepthRefusalOfModel s o).depth = true →
            (parserDepthRefusalOfModel s o).reason = sinkReasonDepthExceeded :=
          fun _ => rfl
        have hinvT : ParserInv S t :=
          parserInv_set_refusal (S := S) hinv hoff hdr
        have hcomp : ParserComposedOutcome S s (.error t .refused) :=
          ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := t)
            rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT
            hinvT.refusalWellFormed (fun hs => hs)
        have hcok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          cases ht'
        have hcerr : ∀ t' e,
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .error t' e →
            t'.i = s.i := by
          intro t' e ht'
          injection ht' with hEq he
          rw [← hEq]
        have hrefok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          cases ht'
        have hsaw : ParserSawHighMonotone s (ScanOutcome.error t ScanError.refused).state := by
          intro hs
          dsimp only [ScanOutcome.state]
          exact hs
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s
            (ScanOutcome.error t ScanError.refused).state := by
          dsimp only [ScanOutcome.state]
          cases cacheKeys with
          | false => rfl
          | true =>
              refine ⟨rfl, (fun hfalse => hfalse), ?_, ?_⟩
              · simpa [t, ScanOutcome.state] using hinv.keyCacheValid.single_len
              · simpa [t, ScanOutcome.state] using hinv.keyCacheValid.table_len
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          by simpa [t, ScanOutcome.state] using sink_memory_of_inv hinv⟩
    | exhausted =>
        rw [hst] at h
        simp only at h
        rw [← h]
        change ParseStringCallSpec S s cacheKeys (.error s .refused)
        have hcomp : ParserComposedOutcome S s (.error s .refused) :=
          ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := s)
            rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinv
            hinv.refusalWellFormed (fun hs => hs)
        have hcok : ∀ t',
            (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          cases ht'
        have hcerr : ∀ t' e,
            (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .error t' e →
            t'.i = s.i := by
          intro t' e ht'
          injection ht' with hEq he
          rw [← hEq]
        have hrefok : ∀ t',
            (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          cases ht'
        have hsaw : ParserSawHighMonotone s (ScanOutcome.error s ScanError.refused).state := by
          intro hs
          exact hs
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s
            (ScanOutcome.error s ScanError.refused).state := by
          dsimp only [ScanOutcome.state]
          cases cacheKeys with
          | false => rfl
          | true =>
              refine ⟨rfl, (fun hfalse => hfalse), ?_, ?_⟩
              · simpa using hinv.keyCacheValid.single_len
              · simpa using hinv.keyCacheValid.table_len
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          sink_memory_of_inv hinv⟩
  · rw [if_neg hlt] at h
    rw [← h]
    change ParseStringCallSpec S s cacheKeys (.error s .refused)
    have hcomp : ParserComposedOutcome S s (.error s .refused) :=
      ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := s)
        rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinv
        hinv.refusalWellFormed (fun hs => hs)
    have hcok : ∀ t',
        (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
        s.i < t'.i ∧ t'.i ≤ s.n := by
      intro t' ht'
      cases ht'
    have hcerr : ∀ t' e,
        (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .error t' e →
        t'.i = s.i := by
      intro t' e ht'
      injection ht' with hEq he
      rw [← hEq]
    have hrefok : ∀ t',
        (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
        t'.refusal = s.refusal := by
      intro t' ht'
      cases ht'
    have hsaw : ParserSawHighMonotone s (ScanOutcome.error s ScanError.refused).state := by
      intro hs
      exact hs
    have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s
        (ScanOutcome.error s ScanError.refused).state := by
      dsimp only [ScanOutcome.state]
      cases cacheKeys with
      | false => rfl
      | true =>
          refine ⟨rfl, (fun hfalse => hfalse), ?_, ?_⟩
          · simpa using hinv.keyCacheValid.single_len
          · simpa using hinv.keyCacheValid.table_len
    exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
      sink_memory_of_inv hinv⟩

theorem parseNumberCursorAdapter_spec {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState}
    (hinv : ParserInv S s) (h : parseNumberCursorAdapter s = r) :
    ParseNumberCallSpec S s r := by
  unfold parseNumberCursorAdapter at h
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt] at h
    cases hst : ModelFused.numberAt s.doc s.i with
    | done p =>
        rw [hst] at h
        simp only at h
        have hnext : p.next ≤ s.n := by
          have hle := ModelFused.numberAt_done_le hst
          rw [hinv.docShape]
          simpa [ByteString.length_eq_size] using hle
        have hgt : s.i < p.next := p.consumed
        let t : ParserState := { s with i := p.next }
        rw [← h]
        change ParseNumberCallSpec S s (.ok t)
        have hinvT : ParserInv S t :=
          parserInv_set_i (S := S) hinv hnext
        have hcomp : ParserComposedOutcome S s (.ok t) :=
          ParserComposedOutcome.of_ok (S := S) (s := s) (t := t)
            rfl rfl rfl (Nat.le_of_lt hgt) hnext hinvT rfl
            (fun hs => hs)
        have hcok : ∀ t', (ScanOutcome.ok t : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          injection ht' with hEq
          rw [← hEq]
          exact ⟨by simpa [t] using hgt, by simpa [t] using hnext⟩
        have hcerr : ∀ t' e,
            (ScanOutcome.ok t : ScanOutcome ParserState) = .error t' e →
            s.i ≤ t'.i ∧ t'.i ≤ s.n := by
          intro t' e ht'
          cases ht'
        have hrefok : ∀ t',
            (ScanOutcome.ok t : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          injection ht' with hEq
          rw [← hEq]
        have hsaw : (ScanOutcome.ok t).state.sawHigh = s.sawHigh := by
          simpa [t, ScanOutcome.state]
        have hkc : (ScanOutcome.ok t).state.keyCache = s.keyCache := by
          simpa [t, ScanOutcome.state]
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          by simpa [t, ScanOutcome.state] using sink_memory_of_inv hinv⟩
    | bad rr =>
        rw [hst] at h
        simp only at h
        let t : ParserState :=
          { s with refusal := parserRefusalOfModel s rr }
        rw [← h]
        change ParseNumberCallSpec S s (.error t .refused)
        have hoff : (parserRefusalOfModel s rr).offset ≤ s.n :=
          Nat.min_le_right _ _
        have hinvT : ParserInv S t :=
          parserInv_set_refusal (S := S) hinv hoff (by simp [parserRefusalOfModel])
        have hcomp : ParserComposedOutcome S s (.error t .refused) :=
          ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := t)
            rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT
            hinvT.refusalWellFormed (fun hs => hs)
        have hcok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          cases ht'
        have hcerr : ∀ t' e,
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .error t' e →
            s.i ≤ t'.i ∧ t'.i ≤ s.n := by
          intro t' e ht'
          injection ht' with hEq he
          rw [← hEq]
          refine ⟨?_, ?_⟩
          · simpa [t]
          · simpa [t] using hinv.cursorBound
        have hrefok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          cases ht'
        have hsaw : (ScanOutcome.error t ScanError.refused).state.sawHigh = s.sawHigh := by
          simpa [t, ScanOutcome.state]
        have hkc : (ScanOutcome.error t ScanError.refused).state.keyCache = s.keyCache := by
          simpa [t, ScanOutcome.state]
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          by simpa [t, ScanOutcome.state] using sink_memory_of_inv hinv⟩
    | depth o =>
        rw [hst] at h
        simp only at h
        let t : ParserState :=
          { s with refusal := parserDepthRefusalOfModel s o }
        rw [← h]
        change ParseNumberCallSpec S s (.error t .refused)
        have hoff : (parserDepthRefusalOfModel s o).offset ≤ s.n :=
          Nat.min_le_right _ _
        have hdr : (parserDepthRefusalOfModel s o).depth = true →
            (parserDepthRefusalOfModel s o).reason = sinkReasonDepthExceeded :=
          fun _ => rfl
        have hinvT : ParserInv S t :=
          parserInv_set_refusal (S := S) hinv hoff hdr
        have hcomp : ParserComposedOutcome S s (.error t .refused) :=
          ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := t)
            rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT
            hinvT.refusalWellFormed (fun hs => hs)
        have hcok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          cases ht'
        have hcerr : ∀ t' e,
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .error t' e →
            s.i ≤ t'.i ∧ t'.i ≤ s.n := by
          intro t' e ht'
          injection ht' with hEq he
          rw [← hEq]
          refine ⟨?_, ?_⟩
          · simpa [t]
          · simpa [t] using hinv.cursorBound
        have hrefok : ∀ t',
            (ScanOutcome.error t ScanError.refused : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          cases ht'
        have hsaw : (ScanOutcome.error t ScanError.refused).state.sawHigh = s.sawHigh := by
          simpa [t, ScanOutcome.state]
        have hkc : (ScanOutcome.error t ScanError.refused).state.keyCache = s.keyCache := by
          simpa [t, ScanOutcome.state]
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          by simpa [t, ScanOutcome.state] using sink_memory_of_inv hinv⟩
    | exhausted =>
        rw [hst] at h
        simp only at h
        rw [← h]
        change ParseNumberCallSpec S s (.error s .refused)
        have hcomp : ParserComposedOutcome S s (.error s .refused) :=
          ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := s)
            rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinv
            hinv.refusalWellFormed (fun hs => hs)
        have hcok : ∀ t',
            (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
            s.i < t'.i ∧ t'.i ≤ s.n := by
          intro t' ht'
          cases ht'
        have hcerr : ∀ t' e,
            (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .error t' e →
            s.i ≤ t'.i ∧ t'.i ≤ s.n := by
          intro t' e ht'
          injection ht' with hEq he
          rw [← hEq]
          exact ⟨Nat.le_refl s.i, hinv.cursorBound⟩
        have hrefok : ∀ t',
            (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
            t'.refusal = s.refusal := by
          intro t' ht'
          cases ht'
        have hsaw : (ScanOutcome.error s ScanError.refused).state.sawHigh = s.sawHigh := rfl
        have hkc : (ScanOutcome.error s ScanError.refused).state.keyCache = s.keyCache := rfl
        exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
          sink_memory_of_inv hinv⟩
  · rw [if_neg hlt] at h
    rw [← h]
    change ParseNumberCallSpec S s (.error s .refused)
    have hcomp : ParserComposedOutcome S s (.error s .refused) :=
      ParserComposedOutcome.of_error_refused (S := S) (s := s) (t := s)
        rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinv
        hinv.refusalWellFormed (fun hs => hs)
    have hcok : ∀ t',
        (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
        s.i < t'.i ∧ t'.i ≤ s.n := by
      intro t' ht'
      cases ht'
    have hcerr : ∀ t' e,
        (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .error t' e →
        s.i ≤ t'.i ∧ t'.i ≤ s.n := by
      intro t' e ht'
      injection ht' with hEq he
      rw [← hEq]
      exact ⟨Nat.le_refl s.i, hinv.cursorBound⟩
    have hrefok : ∀ t',
        (ScanOutcome.error s ScanError.refused : ScanOutcome ParserState) = .ok t' →
        t'.refusal = s.refusal := by
      intro t' ht'
      cases ht'
    have hsaw : (ScanOutcome.error s ScanError.refused).state.sawHigh = s.sawHigh := rfl
    have hkc : (ScanOutcome.error s ScanError.refused).state.keyCache = s.keyCache := rfl
    exact ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc,
      sink_memory_of_inv hinv⟩

end Zjson.ParserProof.FusedRefinement
