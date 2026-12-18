/-
Helper-call specifications and literal-parser adapter refinement.

The fused parser method contracts take the four helper methods
(`parseString`, `parseNumber`, `parseLiteral`, `parseLiteralRun`) and the
nondeterministic DOM/close calls as oracle operations.  This module records
the helper call specifications against `ParserInv`, defines the adapter from
the closed source-level `ParseMethodOutcome` slices to `ScanOutcome ParserState`,
and proves the literal adapters satisfy `LiteralCallSpec`.
-/
import Zjson.ParserProof.FusedRefinement.ParserDomInvContracts
import Zjson.ParserProof.FusedRefinement.ParserKeyCacheInv
import Zjson.ParserProof.FusedRefinement.ParserMethodsContracts
import Zjson.Theory.ZigSubset.SourceClosure.ParserMethodClosures
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures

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

/-! ## Helper call specifications -/

/-- Full contract of a `parseString` helper call.  `cacheKeys` records whether
the method may update the key cache. -/
structure ParseStringCallSpec (S : Singletons) (s : ParserState)
    (cacheKeys : Bool) (r : ScanOutcome ParserState) : Prop where
  composed : ParserComposedOutcome S s r
  cursor_ok : ∀ t, r = .ok t → s.i < t.i ∧ t.i ≤ s.n
  cursor_error : ∀ t e, r = .error t e → t.i = s.i
  refusal_ok : ∀ t, r = .ok t → t.refusal = s.refusal
  sawHigh : ParserSawHighMonotone s r.state
  keyCache : ParserKeyCacheFrameOrUpdate cacheKeys s r.state
  sink_memory : FusedDomInv S r.state.mem r.state.snk ∧
    Invocation.MultiSafe S r.state.snk.base.refs.inv

/-- Full contract of a `parseNumber` helper call. -/
structure ParseNumberCallSpec (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop where
  composed : ParserComposedOutcome S s r
  cursor_ok : ∀ t, r = .ok t → s.i < t.i ∧ t.i ≤ s.n
  cursor_error : ∀ t e, r = .error t e → s.i ≤ t.i ∧ t.i ≤ s.n
  refusal_ok : ∀ t, r = .ok t → t.refusal = s.refusal
  sawHigh_frame : r.state.sawHigh = s.sawHigh
  keyCache_frame : r.state.keyCache = s.keyCache
  sink_memory : FusedDomInv S r.state.mem r.state.snk ∧
    Invocation.MultiSafe S r.state.snk.base.refs.inv

/-- Contract of a literal helper call: composed parser outcome plus framings
of `saw_high` and the key cache. -/
structure LiteralCallSpec (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop where
  composed : ParserComposedOutcome S s r
  cursor_ok : ∀ t, r = .ok t → s.i < t.i
  sawHigh_frame : r.state.sawHigh = s.sawHigh
  keyCache_frame : r.state.keyCache = s.keyCache

/-- Contract of a container-close call: the applied end result is composed and
leaves the key cache unchanged. -/
def EndOutcomeSpec (S : Singletons) (s : ParserState)
    (out : FusedEndResult) : Prop :=
  ParserComposedOutcome S s (applyEndResult s out) ∧
    (applyEndResult s out).state.keyCache = s.keyCache

/-- An oracle instance for the parser's helper methods with its closed
specifications.  The allocator and environment are fixed for the DOM/close
calls; `rememberKey` is the corrected key-cache insertion step. -/
structure ParserInvOps (S : Singletons) where
  A : AllocOp
  E : Env
  ops : ParserOps
  rememberKey : ParserState → List UInt8 → Nat → ObjId → ParserState
  parseString_spec : ∀ s b r, ParserInv S s →
    ops.parseString s b = r → ParseStringCallSpec S s b r
  parseNumber_spec : ∀ s r, ParserInv S s →
    ops.parseNumber s = r → ParseNumberCallSpec S s r
  parseLiteral_spec : ∀ s r, ParserInv S s → s.i < s.n →
    ops.parseLiteral s = r → LiteralCallSpec S s r
  parseLiteralRun_spec : ∀ s r, ParserInv S s → s.i < s.n →
    ops.parseLiteralRun s = r → LiteralCallSpec S s r
  newEmptyList_spec : ∀ s s' built, ParserInv S s →
    ops.newEmptyList s = (s', built) → NewEmptyListCall E s s' built
  newEmptyDict_spec : ∀ s s' built, ParserInv S s →
    ops.newEmptyDict s = (s', built) → NewEmptyDictCall E s s' built
  endArray_spec : ∀ s out, ParserInv S s →
    ops.endArray s = out → EndOutcomeSpec S s out
  endObject_spec : ∀ s out, ParserInv S s →
    ops.endObject s = out → EndOutcomeSpec S s out
  rememberKey_spec : ∀ s bytes len obj, ParserInv S s →
    s.snk.base.refs.inv.heap.live obj = true →
    ParserInv S (rememberKey s bytes len obj) ∧
      (rememberKey s bytes len obj).doc = s.doc ∧
      (rememberKey s bytes len obj).n = s.n ∧
      (rememberKey s bytes len obj).i = s.i ∧
      (rememberKey s bytes len obj).refusal = s.refusal ∧
      (rememberKey s bytes len obj).sawHigh = s.sawHigh ∧
      (rememberKey s bytes len obj).cacheOn = s.cacheOn ∧
      (rememberKey s bytes len obj).keyCache = s.keyCache

/-! ## Source-outcome adapters -/

/-- Map a closed literal-method outcome into a parser `ScanOutcome` over the
entry state `s`. -/
def adaptParseMethodOutcome (s : ParserState) :
    ParseMethodOutcome → ScanOutcome ParserState
  | .ok cursor st mem refusal =>
      .ok { s with i := cursor, snk := st, mem := mem, refusal := refusal }
  | .refused cursor st mem refusal =>
      .error { s with i := cursor, snk := st, mem := mem, refusal := refusal } .refused
  | .noMemory cursor st mem refusal =>
      .error { s with i := cursor, snk := st, mem := mem, refusal := refusal } .noMemory
  | .outOfFuel cursor st mem refusal =>
      .outOfFuel { s with i := cursor, snk := st, mem := mem, refusal := refusal }

/-- The source `Parser.parseLiteral` slice adapted to a parser outcome from
`s`. -/
def parseLiteralAdapter (A : AllocOp) (objTrue objFalse objNull : ObjId)
    (s : ParserState) : ScanOutcome ParserState :=
  adaptParseMethodOutcome s
    (parseLiteralSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull)

/-- The source `Parser.parseLiteralRun` slice adapted to a parser outcome from
`s`. -/
def parseLiteralRunAdapter (A : AllocOp) (objTrue objFalse objNull : ObjId)
    (s : ParserState) : ScanOutcome ParserState :=
  adaptParseMethodOutcome s
    (parseLiteralRunSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull)

/-! ## Literal offset bound -/

private theorem literalCheck_some_le (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8) (off : Nat),
      start + e ≤ bs.size →
      literalCheck bs start e text = some off → off ≤ bs.size := by
  intro e text
  induction text generalizing e with
  | nil =>
      intro off hbe h
      simp [literalCheck] at h
  | cons b t ih =>
      intro off hbe h
      unfold literalCheck at h
      cases hb : bs[start + e]? with
      | none =>
          simp only [hb] at h
          injection h with hoff
          rw [← hoff]
          exact hbe
      | some c =>
          simp only [hb] at h
          have hlt : start + e < bs.size :=
            (ByteString.getElem?_eq_some_iff.mp hb).1
          by_cases hc : c = b
          · simp only [if_pos hc] at h
            exact ih (e + 1) off (by omega) h
          · simp only [if_neg hc] at h
            injection h with hoff
            rw [← hoff]
            omega

private theorem literalWordSource_bad_offset_le {bs : Bytes} {start : Nat}
    {text : List UInt8} {word obj off : Nat}
    (hstart : start < bs.size) (htext : text.length ≤ 7)
    (h : literalWordSource bs start text word obj = .badLiteral off) :
    off ≤ bs.size := by
  by_cases hfast : start + 8 ≤ bs.size
  · rw [literalWordSource_fast bs start text word obj hfast] at h
    dsimp only at h
    split at h
    · cases hck : literalCheck bs start 0 text with
      | some okOff =>
          simp only [hck] at h
          injection h with hoff
          rw [← hoff]
          exact literalCheck_some_le bs start 0 text okOff (by omega) hck
      | none =>
          simp only [hck] at h
          split at h
          · cases h
          · injection h with hoff
            rw [← hoff]
            omega
    · split at h
      · cases h
      · injection h with hoff
        rw [← hoff]
        omega
  · have hslow : ¬ start + 8 ≤ bs.size := hfast
    rw [literalWordSource_slow bs start text word obj hslow] at h
    cases hck : literalCheck bs start 0 text with
    | some okOff =>
        simp only [hck] at h
        injection h with hoff
        rw [← hoff]
        exact literalCheck_some_le bs start 0 text okOff (by omega) hck
    | none =>
        simp only [hck] at h
        by_cases hlt : start + text.length < bs.size
        · rw [if_pos hlt] at h
          split at h
          · cases h
          · injection h with hoff
            rw [← hoff]
            omega
        · rw [if_neg hlt] at h
          cases h

/-- A rejected literal always reports an offset inside the document. -/
theorem literalAtSource_bad_offset_le {bs : Bytes} {start : Nat}
    {objTrue objFalse objNull off : ObjId}
    (hstart : start < bs.size)
    (h : literalAtSource bs start objTrue objFalse objNull = .badLiteral off) :
    off ≤ bs.size := by
  unfold literalAtSource at h
  by_cases ht : bs[start]? = some 0x74
  · rw [if_pos ht] at h
    exact literalWordSource_bad_offset_le (text := [0x74, 0x72, 0x75, 0x65])
      (word := 0x65757274) (obj := objTrue) (off := off)
      hstart (by decide) h
  · rw [if_neg ht] at h
    by_cases hf : bs[start]? = some 0x66
    · rw [if_pos hf] at h
      exact literalWordSource_bad_offset_le
        (text := [0x66, 0x61, 0x6C, 0x73, 0x65])
        (word := 0x65736C6166) (obj := objFalse) (off := off)
        hstart (by decide) h
    · rw [if_neg hf] at h
      exact literalWordSource_bad_offset_le
        (text := [0x6E, 0x75, 0x6C, 0x6C])
        (word := 0x6C6C756E) (obj := objNull) (off := off)
        hstart (by decide) h

/-! ## Parser-invariant glue -/

private theorem parserInv_of_like {S : Singletons} {s t : ParserState}
    (h : ParserInv S s) (hdoc : t.doc = s.doc) (hn : t.n = s.n)
    (hi : t.i ≤ s.n) (hwm : ParserRefusalWellFormed t)
    (hdom : FusedDomInv S t.mem t.snk)
    (hkc : KeyCacheValid S t.keyCache t.snk.base.refs.inv)
    (hcomb : ∀ o, t.snk.trackedOccurs o + t.keyCache.ids.occurs o ≤
      t.snk.base.refs.inv.owned.occurs o) :
    ParserInv S t :=
  { docShape := by rw [hdoc, hn]; exact h.docShape
    cursorBound := by rw [hn]; exact hi
    refusalWellFormed := hwm
    dom := hdom
    keyCacheValid := hkc
    combinedOwned := hcomb }

private theorem parserInv_of_pushCached_call {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    {obj : ObjId} (hlive : s.snk.base.refs.inv.heap.live obj = true)
    {res : ParserState × Except Fail Unit}
    (hcall : sinkPushCachedCall A s obj = res) :
    ParserInv S res.1 := by
  have hres := sinkPushCachedCallInv (S := S) (A := A) hA hinv obj hlive
  rw [hcall] at hres
  exact hres.1

/-! ## Literal-run post-state contracts -/

/-- The two `ParserInv` components of a run post-state: key-cache validity
against the post-run invocation and the combined tracked-plus-key-cache
ownership bound.  `literalRunKeyCachePost_of_run` derives both from the
strengthened `RunCore`/`RunPushed` summaries and the pre-run `ParserInv`. -/
def LiteralRunKeyCachePost (S : Singletons) (s : ParserState)
    (st' : FusedDomState) : Prop :=
  KeyCacheValid S s.keyCache st'.base.refs.inv ∧
    ∀ o, st'.trackedOccurs o + s.keyCache.ids.occurs o ≤
      st'.base.refs.inv.owned.occurs o

private theorem filterMap_some_id (p : List ObjId) :
    (p.map (some : ObjId → Option ObjId)).filterMap id = p := by
  induction p with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem runPushed_trackedOccurs {st st' : FusedDomState}
    {pushed : List ObjId} (hp : RunPushed st st' pushed)
    (hroot : st'.base.refs.root = st.base.refs.root)
    (hkey : st'.base.keyCache = st.base.keyCache) (o : ObjId) :
    st'.trackedOccurs o = st.trackedOccurs o + pushed.occurs o := by
  rw [parserDom_trackedOccurs_eq_components st' o,
    parserDom_trackedOccurs_eq_components st o]
  have hstack : st'.base.refs.stackIds.occurs o =
      st.base.refs.stackIds.occurs o + pushed.occurs o := by
    unfold FusedRefs.stackIds
    rw [hp.1, List.filterMap_append, parserDom_occurs_append,
      filterMap_some_id pushed]
  rw [hstack, hroot, hkey]
  omega

/-- The post-run key-cache validity and combined ownership bound follow from
the strengthened `RunCore`/`RunPushed` facts and the pre-run `ParserInv`. -/
theorem literalRunKeyCachePost_of_run {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {st' : FusedDomState} {m' : Mem}
    {pushed : List ObjId}
    (hcore : RunCore S s.snk s.mem st' m')
    (hpushed : RunPushed s.snk st' pushed) :
    LiteralRunKeyCachePost S s st' := by
  have hmulti : Invocation.MultiSafe S st'.base.refs.inv := hcore.2.2.1
  have hroot : st'.base.refs.root = s.snk.base.refs.root :=
    hcore.2.2.2.2.1
  have hkcslot : st'.base.keyCache = s.snk.base.keyCache :=
    hcore.2.2.2.2.2.1
  have herrEq : st'.base.refs.inv.errRefs =
      s.snk.base.refs.inv.errRefs := hcore.2.2.2.2.2.2
  have hocc := hpushed.2
  have hkv : KeyCacheValid S s.keyCache st'.base.refs.inv := by
    refine parserDom_keyCacheValid_congr_inv (hv := hinv.keyCacheValid)
      (hsafe := hmulti) ?_ ?_
    · intro o
      have hc := hinv.combinedOwned o
      have hown := hocc o
      omega
    · intro o ho hmem
      rw [herrEq] at hmem
      exact hinv.keyCacheValid.err_disjoint o ho hmem
  refine ⟨hkv, ?_⟩
  intro o
  have htr := runPushed_trackedOccurs hpushed hroot hkcslot o
  have hc := hinv.combinedOwned o
  have hown := hocc o
  rw [htr, hown]
  omega

private theorem literalRunTraceAux_ok_gt (bs : Bytes)
    (objTrue objFalse objNull : ObjId) :
    ∀ (fuel start : Nat) (acc pushed : List ObjId) (cur : Nat),
      start < bs.size →
      literalRunTraceAux bs objTrue objFalse objNull fuel start acc =
        .ok cur pushed → start < cur := by
  intro fuel
  induction fuel with
  | zero =>
      intro start acc pushed cur hstart h
      simp [literalRunTraceAux] at h
  | succ fuel ih =>
      intro start acc pushed cur hstart h
      simp only [literalRunTraceAux] at h
      cases hlit : literalAtSource bs start objTrue objFalse objNull with
      | badLiteral off =>
          simp only [hlit] at h
          cases h
      | ok after obj =>
          simp only [hlit] at h
          have hfacts := literalAtSource_ok_facts hlit
          have hafterGt : start < after := by
            rcases hfacts.2.1 with hEq | hEq <;> rw [hEq] <;> omega
          have hafterLe : after ≤ bs.size := hfacts.2.2.2
          cases hnext : literalRunNext bs after with
          | stop stopCur =>
              simp only [hnext] at h
              injection h with hcur hpushed
              rw [← hcur]
              obtain ⟨hafterStop, -⟩ := literalRunNext_stop_facts hafterLe hnext
              omega
          | cont k =>
              simp only [hnext] at h
              have hcont := literalRunNext_cont_facts hnext
              have hrec := ih k (acc ++ [obj]) pushed cur hcont.2 h
              omega

private theorem literalRunTraceAux_refused_offset_le (bs : Bytes)
    (objTrue objFalse objNull : ObjId) :
    ∀ (fuel start : Nat) (acc pushed : List ObjId) (off : Nat),
      start < bs.size →
      literalRunTraceAux bs objTrue objFalse objNull fuel start acc =
        .refused off pushed → off ≤ bs.size := by
  intro fuel
  induction fuel with
  | zero =>
      intro start acc pushed off hstart h
      simp [literalRunTraceAux] at h
  | succ fuel ih =>
      intro start acc pushed off hstart h
      simp only [literalRunTraceAux] at h
      cases hlit : literalAtSource bs start objTrue objFalse objNull with
      | badLiteral off' =>
          simp only [hlit] at h
          injection h with hoff hpushed
          rw [← hoff]
          exact literalAtSource_bad_offset_le hstart hlit
      | ok after obj =>
          simp only [hlit] at h
          cases hnext : literalRunNext bs after with
          | stop stopCur =>
              simp only [hnext] at h
              cases h
          | cont k =>
              simp only [hnext] at h
              exact ih k (acc ++ [obj]) pushed off
                (literalRunNext_cont_facts hnext).2 h

/-! ## `parseLiteral` adapter -/

private theorem parseLiteralAdapter_ok_gt {A : AllocOp}
    {objTrue objFalse objNull : ObjId} {s t : ParserState}
    (h : parseLiteralAdapter A objTrue objFalse objNull s = .ok t) :
    s.i < t.i := by
  cases hlit : literalAtSource s.doc s.i objTrue objFalse objNull with
  | badLiteral off =>
      simp only [parseLiteralAdapter, adaptParseMethodOutcome,
        parseLiteralSource, hlit] at h
      cases h
  | ok after obj =>
      have hafterGt : s.i < after := by
        rcases (literalAtSource_ok_facts hlit).2.1 with hEq | hEq <;>
          rw [hEq] <;> omega
      cases hpush : FusedPushCachedDenotes A s.mem s.snk obj with
      | ok st' m' =>
          simp only [parseLiteralAdapter, adaptParseMethodOutcome,
            parseLiteralSource, hlit, hpush] at h
          injection h with ht
          rw [← ht]
          exact hafterGt
      | error e st' m' =>
          simp only [parseLiteralAdapter, adaptParseMethodOutcome,
            parseLiteralSource, hlit, hpush] at h
          cases h

/-- The closed `parseLiteral` source slice adapted from `s` satisfies
`LiteralCallSpec` whenever the three cached singletons reached by a successful
literal check are live and the allocator is admissible. -/
theorem parseLiteralAdapter_spec {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (objTrue objFalse objNull : ObjId)
    (hlive : ∀ after obj,
      literalAtSource s.doc s.i objTrue objFalse objNull = .ok after obj →
      s.snk.base.refs.inv.heap.live obj = true) :
    LiteralCallSpec S s (parseLiteralAdapter A objTrue objFalse objNull s) := by
  have hstartDoc : s.i < s.doc.size := by
    rw [← hinv.docShape]
    exact hstart
  cases hlit : literalAtSource s.doc s.i objTrue objFalse objNull with
  | badLiteral off =>
      simp only [parseLiteralAdapter, adaptParseMethodOutcome,
        parseLiteralSource, hlit]
      have hoffLeDoc : off ≤ s.doc.size :=
        literalAtSource_bad_offset_le hstartDoc hlit
      have hoffLe : off ≤ s.n := by
        rw [hinv.docShape]
        exact hoffLeDoc
      have hwm : ParserRefusalWellFormed
          { s with refusal := badLiteralRefusal off } := by
        unfold ParserRefusalWellFormed
        refine ⟨?_, ?_⟩
        · simpa [badLiteralRefusal] using hoffLe
        · intro hd
          exact absurd hd (by simp [badLiteralRefusal])
      have hinvT : ParserInv S
          { s with refusal := badLiteralRefusal off } :=
        parserInv_of_like hinv rfl rfl hinv.cursorBound hwm
          (by simpa using hinv.dom)
          (by simpa using hinv.keyCacheValid)
          (fun o => by simpa using hinv.combinedOwned o)
      refine ⟨?_, ?_, rfl, rfl⟩
      · exact ParserComposedOutcome.of_error_refused (s := s)
          (t := { s with refusal := badLiteralRefusal off })
          rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT hwm
          (fun hs => by simpa using hs)
      · intro t ht
        cases ht
  | ok after obj =>
      obtain ⟨_, hafterCase, hiLtDoc, hafterLeDoc⟩ :=
        literalAtSource_ok_facts hlit
      have hobjLive : s.snk.base.refs.inv.heap.live obj = true :=
        hlive after obj hlit
      have hafterGt : s.i < after := by
        rcases hafterCase with hEq | hEq <;> rw [hEq] <;> omega
      have hafterLe : after ≤ s.n := by
        rw [hinv.docShape]
        exact hafterLeDoc
      cases hpush : FusedPushCachedDenotes A s.mem s.snk obj with
      | ok st' m' =>
          simp only [parseLiteralAdapter, adaptParseMethodOutcome,
            parseLiteralSource, hlit, hpush]
          have hcall : sinkPushCachedCall A s obj =
              ({ s with snk := st', mem := m' }, .ok ()) := by
            rw [parserDom_sinkPushCachedCall_eq, hpush]
          have hinvBase : ParserInv S { s with snk := st', mem := m' } :=
            parserInv_of_pushCached_call (S := S) (A := A) hA hinv hobjLive hcall
          have hinvT : ParserInv S
              { s with i := after, snk := st', mem := m', refusal := s.refusal } :=
            parserInv_of_like hinvBase rfl rfl hafterLe
              (by simpa [ParserRefusalWellFormed] using hinvBase.refusalWellFormed)
              (by simpa using hinvBase.dom)
              (by simpa using hinvBase.keyCacheValid)
              (fun o => by simpa using hinvBase.combinedOwned o)
          refine ⟨?_, ?_, rfl, rfl⟩
          · exact ParserComposedOutcome.of_ok (s := s)
              (t := { s with i := after, snk := st', mem := m', refusal := s.refusal })
              rfl rfl rfl (Nat.le_of_lt hafterGt) hafterLe hinvT rfl
              (fun hs => by simpa using hs)
          · intro t ht
            cases ht
            exact hafterGt
      | error e st' m' =>
          simp only [parseLiteralAdapter, adaptParseMethodOutcome,
            parseLiteralSource, hlit, hpush]
          have hcall : sinkPushCachedCall A s obj =
              ({ s with snk := st', mem := m' }, .error e) := by
            rw [parserDom_sinkPushCachedCall_eq, hpush]
          have hinvBase : ParserInv S { s with snk := st', mem := m' } :=
            parserInv_of_pushCached_call (S := S) (A := A) hA hinv hobjLive hcall
          have hinvT : ParserInv S
              { s with i := after, snk := st', mem := m', refusal := s.refusal } :=
            parserInv_of_like hinvBase rfl rfl hafterLe
              (by simpa [ParserRefusalWellFormed] using hinvBase.refusalWellFormed)
              (by simpa using hinvBase.dom)
              (by simpa using hinvBase.keyCacheValid)
              (fun o => by simpa using hinvBase.combinedOwned o)
          refine ⟨?_, ?_, rfl, rfl⟩
          · exact ParserComposedOutcome.of_error (s := s)
              (t := { s with i := after, snk := st', mem := m', refusal := s.refusal })
              (e := .noMemory) (by decide)
              rfl rfl rfl (Nat.le_of_lt hafterGt) hafterLe hinvT rfl
              (fun hs => by simpa using hs)
          · intro t ht
            cases ht

/-- Singleton-specialized `parseLiteral` adapter contract: cached-literal
liveness comes from `Heap.WellFormed` for the runtime singletons. -/
theorem parseLiteralAdapter_singletons {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) :
    LiteralCallSpec S s (parseLiteralAdapter A S.true S.false S.none s) := by
  have hms : Invocation.MultiSafe S s.snk.base.refs.inv := hinv.dom.valid.1.1
  have hwf : s.snk.base.refs.inv.heap.WellFormed S := hms.1
  have hliveOf : ∀ {o : ObjId} {k : PyObject},
      s.snk.base.refs.inv.heap.singletonShape o k →
      s.snk.base.refs.inv.heap.live o = true := by
    intro o k hs
    obtain ⟨e, hl, _, _⟩ := Heap.singletonShape_some hs
    unfold Heap.live
    rw [hl]
    rfl
  apply parseLiteralAdapter_spec (S := S) (A := A) hA hinv hstart
    S.true S.false S.none
  intro after obj hlit
  rcases literalAtSource_ok_mem hlit with h | h | h
  · rw [h]; exact hliveOf hwf.singleton_true
  · rw [h]; exact hliveOf hwf.singleton_false
  · rw [h]; exact hliveOf hwf.singleton_none

/-! ## `parseLiteralRun` adapter -/

private theorem parseLiteralRunAdapter_ok_gt {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (hframes : s.snk.base.frames ≠ [])
    (objTrue objFalse objNull : ObjId)
    (hlive : CachedLiteralsLive s.snk objTrue objFalse objNull)
    {t : ParserState}
    (h : parseLiteralRunAdapter A objTrue objFalse objNull s = .ok t) :
    s.i < t.i := by
  have hstartDoc : s.i < s.doc.size := by
    rw [← hinv.docShape]
    exact hstart
  unfold parseLiteralRunAdapter at h
  cases hres : parseLiteralRunSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull with
  | outOfFuel cur st' m' ref' =>
      rw [hres] at h
      simp only [adaptParseMethodOutcome] at h
      cases h
  | ok cur st' m' ref' =>
      rw [hres] at h
      simp only [adaptParseMethodOutcome] at h
      injection h with ht
      rw [← ht]
      have hchar := parseLiteralRunSource_characteristic (S := S) (A := A) hA
        hinv.dom hframes s.doc s.i s.refusal objTrue objFalse objNull
        hstartDoc hlive
      simp only [hres] at hchar
      obtain ⟨pushed, htrace, hpushed⟩ := hchar
      exact literalRunTraceAux_ok_gt s.doc objTrue objFalse objNull
        (s.doc.size + 1) s.i [] pushed cur hstartDoc htrace
  | refused cur st' m' ref' =>
      rw [hres] at h
      simp only [adaptParseMethodOutcome] at h
      cases h
  | noMemory cur st' m' ref' =>
      rw [hres] at h
      simp only [adaptParseMethodOutcome] at h
      cases h

/-- The closed `parseLiteralRun` source slice adapted from `s` satisfies
`LiteralCallSpec`, given the cached-literal liveness of the source run contract;
the post-run key-cache and combined-ownership facts follow from the strengthened
`RunCore`/`RunPushed` summaries. -/
theorem parseLiteralRunAdapter_spec {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (hframes : s.snk.base.frames ≠ [])
    (objTrue objFalse objNull : ObjId)
    (hlive : CachedLiteralsLive s.snk objTrue objFalse objNull) :
    LiteralCallSpec S s (parseLiteralRunAdapter A objTrue objFalse objNull s) := by
  have hstartDoc : s.i < s.doc.size := by
    rw [← hinv.docShape]
    exact hstart
  have hcontract := parseLiteralRunSource_contract (S := S) (A := A) hA
    hinv.dom hframes s.doc s.i s.refusal objTrue objFalse objNull hstartDoc hlive
  have hchar := parseLiteralRunSource_characteristic (S := S) (A := A) hA
    hinv.dom hframes s.doc s.i s.refusal objTrue objFalse objNull hstartDoc hlive
  cases hres : parseLiteralRunSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull with
  | outOfFuel cur st' m' ref' =>
      unfold parseLiteralRunAdapter
      rw [hres]
      simp only [adaptParseMethodOutcome]
      exact False.elim (by simpa only [hres] using hcontract)
  | ok cur st' m' ref' =>
      unfold parseLiteralRunAdapter
      rw [hres]
      simp only [adaptParseMethodOutcome]
      have hcontract' := hcontract
      simp only [hres] at hcontract'
      obtain ⟨hcurLeDoc, href, hcore, ⟨pushed, hpushed⟩⟩ := hcontract'
      have hchar' := hchar
      simp only [hres] at hchar'
      obtain ⟨pushedC, htrace, hpushedC⟩ := hchar'
      have hcurGt : s.i < cur :=
        literalRunTraceAux_ok_gt s.doc objTrue objFalse objNull
          (s.doc.size + 1) s.i [] pushedC cur hstartDoc htrace
      have hcurLe : cur ≤ s.n := by
        rw [hinv.docShape]
        exact hcurLeDoc
      obtain ⟨hkv, hcomb⟩ :=
        literalRunKeyCachePost_of_run (S := S) (s := s) hinv hcore hpushed
      have hwm : ParserRefusalWellFormed
          { s with i := cur, snk := st', mem := m', refusal := ref' } := by
        simpa [ParserRefusalWellFormed, href] using hinv.refusalWellFormed
      have hinvT : ParserInv S
          { s with i := cur, snk := st', mem := m', refusal := ref' } :=
        parserInv_of_like hinv rfl rfl hcurLe hwm hcore.2.1 hkv hcomb
      refine ⟨?_, ?_, rfl, rfl⟩
      · exact ParserComposedOutcome.of_ok (s := s)
          (t := { s with i := cur, snk := st', mem := m', refusal := ref' })
          rfl rfl rfl (Nat.le_of_lt hcurGt) hcurLe hinvT href
          (fun hs => by simpa using hs)
      · intro t ht
        exact parseLiteralRunAdapter_ok_gt hA hinv hstart hframes
          objTrue objFalse objNull hlive (by
            unfold parseLiteralRunAdapter
            rw [hres]
            simp only [adaptParseMethodOutcome]
            exact ht)
  | refused cur st' m' ref' =>
      unfold parseLiteralRunAdapter
      rw [hres]
      simp only [adaptParseMethodOutcome]
      have hcontract' := hcontract
      simp only [hres] at hcontract'
      obtain ⟨hcurStart, hcore, _oldOff, ⟨pushed, hpushed⟩⟩ := hcontract'
      have hchar' := hchar
      simp only [hres] at hchar'
      obtain ⟨off, pushedC, hcurStartC, hrefC, htrace, hpushedC⟩ := hchar'
      have hoffLeDoc : off ≤ s.doc.size :=
        literalRunTraceAux_refused_offset_le s.doc objTrue objFalse objNull
          (s.doc.size + 1) s.i [] pushedC off hstartDoc htrace
      have hoffLe : off ≤ s.n := by
        rw [hinv.docShape]
        exact hoffLeDoc
      have hcurLe : cur ≤ s.n := by
        rw [hcurStart]
        exact hinv.cursorBound
      have hcurGe : s.i ≤ cur := by
        rw [hcurStart]
        exact Nat.le_refl s.i
      obtain ⟨hkv, hcomb⟩ :=
        literalRunKeyCachePost_of_run (S := S) (s := s) hinv hcore hpushed
      have hwm : ParserRefusalWellFormed
          { s with i := cur, snk := st', mem := m', refusal := ref' } := by
        have hwm' : ParserRefusalWellFormed { s with refusal := badLiteralRefusal off } := by
          unfold ParserRefusalWellFormed
          refine ⟨?_, ?_⟩
          · simpa [badLiteralRefusal] using hoffLe
          · intro hd
            exact absurd hd (by simp [badLiteralRefusal])
        simpa [ParserRefusalWellFormed, hrefC] using hwm'
      have hinvT : ParserInv S
          { s with i := cur, snk := st', mem := m', refusal := ref' } :=
        parserInv_of_like hinv rfl rfl hcurLe hwm hcore.2.1 hkv hcomb
      refine ⟨?_, ?_, rfl, rfl⟩
      · exact ParserComposedOutcome.of_error_refused (s := s)
          (t := { s with i := cur, snk := st', mem := m', refusal := ref' })
          rfl rfl rfl hcurGe hcurLe hinvT hwm
          (fun hs => by simpa using hs)
      · intro t ht
        cases ht
  | noMemory cur st' m' ref' =>
      unfold parseLiteralRunAdapter
      rw [hres]
      simp only [adaptParseMethodOutcome]
      have hcontract' := hcontract
      simp only [hres] at hcontract'
      obtain ⟨hcurStart, href, hcore, ⟨pushed, hpushed⟩⟩ := hcontract'
      have hcurLe : cur ≤ s.n := by
        rw [hcurStart]
        exact hinv.cursorBound
      have hcurGe : s.i ≤ cur := by
        rw [hcurStart]
        exact Nat.le_refl s.i
      obtain ⟨hkv, hcomb⟩ :=
        literalRunKeyCachePost_of_run (S := S) (s := s) hinv hcore hpushed
      have hwm : ParserRefusalWellFormed
          { s with i := cur, snk := st', mem := m', refusal := ref' } := by
        simpa [ParserRefusalWellFormed, href] using hinv.refusalWellFormed
      have hinvT : ParserInv S
          { s with i := cur, snk := st', mem := m', refusal := ref' } :=
        parserInv_of_like hinv rfl rfl hcurLe hwm hcore.2.1 hkv hcomb
      refine ⟨?_, ?_, rfl, rfl⟩
      · exact ParserComposedOutcome.of_error (s := s)
          (t := { s with i := cur, snk := st', mem := m', refusal := ref' })
          (e := .noMemory) (by decide)
          rfl rfl rfl hcurGe hcurLe hinvT href
          (fun hs => by simpa using hs)
      · intro t ht
        cases ht

/-- Singleton-specialized `parseLiteralRun` adapter contract. -/
theorem parseLiteralRunAdapter_singletons {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (hframes : s.snk.base.frames ≠ []) :
    LiteralCallSpec S s (parseLiteralRunAdapter A S.true S.false S.none s) := by
  have hms : Invocation.MultiSafe S s.snk.base.refs.inv := hinv.dom.valid.1.1
  have hwf : s.snk.base.refs.inv.heap.WellFormed S := hms.1
  have hliveOf : ∀ {o : ObjId} {k : PyObject},
      s.snk.base.refs.inv.heap.singletonShape o k →
      s.snk.base.refs.inv.heap.live o = true := by
    intro o k hs
    obtain ⟨e, hl, _, _⟩ := Heap.singletonShape_some hs
    unfold Heap.live
    rw [hl]
    rfl
  have hlive : CachedLiteralsLive s.snk S.true S.false S.none :=
    ⟨hliveOf hwf.singleton_true, hliveOf hwf.singleton_false,
      hliveOf hwf.singleton_none⟩
  exact parseLiteralRunAdapter_spec (S := S) (A := A) hA hinv hstart hframes
    S.true S.false S.none hlive

/-! ## `HelperOutcomeSpec` derivations -/

/-- A `ParseStringCallSpec` yields the source helper progress/frame shape. -/
theorem parseStringCallSpec_helperOutcome {S : Singletons} {s : ParserState}
    {cacheKeys : Bool} {r : ScanOutcome ParserState}
    (hinv : ParserInv S s) (h : ParseStringCallSpec S s cacheKeys r) :
    HelperOutcomeSpec s r := by
  rcases h with ⟨hcomp, hcok, hcerr, hrefok, hsaw, hkc, hsm⟩
  unfold HelperOutcomeSpec
  refine ⟨hcomp.doc_frame, hcomp.n_frame, hcomp.cacheOn_frame, ?_⟩
  cases r with
  | ok t =>
      exact ⟨(hcok t rfl).1, (hcok t rfl).2, hrefok t rfl⟩
  | error t e =>
      dsimp only
      rw [hcerr t e rfl]
      exact hinv.cursorBound
  | outOfFuel t =>
      exact hcomp.outOfFuel_false

/-- A `ParseNumberCallSpec` yields the source helper progress/frame shape. -/
theorem parseNumberCallSpec_helperOutcome {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState}
    (h : ParseNumberCallSpec S s r) :
    HelperOutcomeSpec s r := by
  rcases h with ⟨hcomp, hcok, hcerr, hrefok, hsh, hkc, hsm⟩
  unfold HelperOutcomeSpec
  refine ⟨hcomp.doc_frame, hcomp.n_frame, hcomp.cacheOn_frame, ?_⟩
  cases r with
  | ok t =>
      exact ⟨(hcok t rfl).1, (hcok t rfl).2, hrefok t rfl⟩
  | error t e =>
      exact (hcerr t e rfl).2
  | outOfFuel t =>
      exact hcomp.outOfFuel_false

/-- A `LiteralCallSpec` yields the source helper progress/frame shape using
its strict-cursor field. -/
theorem literalCallSpec_helperOutcome {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState} (h : LiteralCallSpec S s r) :
    HelperOutcomeSpec s r := by
  rcases h with ⟨hcomp, hcok, hsaw, hkc⟩
  unfold HelperOutcomeSpec
  refine ⟨hcomp.doc_frame, hcomp.n_frame, hcomp.cacheOn_frame, ?_⟩
  cases r with
  | ok t =>
      exact ⟨hcok t rfl, hcomp.cursor_upper, hcomp.refusal_ok⟩
  | error t e =>
      exact hcomp.cursor_upper
  | outOfFuel t =>
      exact hcomp.outOfFuel_false

/-- The concrete `parseLiteral` adapter helper outcome. -/
theorem parseLiteralAdapter_helperOutcome {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (objTrue objFalse objNull : ObjId)
    (hlive : ∀ after obj,
      literalAtSource s.doc s.i objTrue objFalse objNull = .ok after obj →
      s.snk.base.refs.inv.heap.live obj = true) :
    HelperOutcomeSpec s (parseLiteralAdapter A objTrue objFalse objNull s) :=
  literalCallSpec_helperOutcome
    (parseLiteralAdapter_spec hA hinv hstart objTrue objFalse objNull hlive)

/-- The concrete `parseLiteralRun` adapter helper outcome. -/
theorem parseLiteralRunAdapter_helperOutcome {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (hframes : s.snk.base.frames ≠ [])
    (objTrue objFalse objNull : ObjId)
    (hlive : CachedLiteralsLive s.snk objTrue objFalse objNull) :
    HelperOutcomeSpec s (parseLiteralRunAdapter A objTrue objFalse objNull s) :=
  literalCallSpec_helperOutcome
    (parseLiteralRunAdapter_spec hA hinv hstart hframes
      objTrue objFalse objNull hlive)

end Zjson.ParserProof.FusedRefinement
