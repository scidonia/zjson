/-
Invariant and refusal-threading contracts for the composed parser method
semantics in `ParserComposedModel`.

The main results are:

* `ParserStepOutcome` and `ParserComposedMethodOutcome`: step outcomes allow the
  bounded loop sentinel `.outOfFuel`, while composed method outcomes exclude
  it and carry strict cursor progress on success;
* `pushBuiltDom_failCall_composed`, `parseObjectKeyInv_stepGood`,
  `parseObjectColon_stepGood`, the container tail specs and the value
  dispatch specs;
* `runParserMethodInv_spec`: under the linear fuel bound every method satisfies
  `ParserStepGood` (step outcome and no `.outOfFuel`);
* `parseValueHereSourceInv_contract`, `parseArraySourceInv_contract`,
  `parseObjectSourceInv_contract`, `parserRunInitInv_parserInv`, and
  `parserRunSourceInv_contract`: the public entry points over the composed
  model and the run-specific `ParserRunComposedOutcome`.
-/
import Zjson.ParserProof.FusedRefinement.ParserComposedModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Step outcomes -/

/-- Refusal threading through a parser step outcome, with the fuel sentinel
preserving the refusal record like an ordinary step. -/
def ParserRefusalStepThread (s : ParserState) (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok t => t.refusal = s.refusal
  | .error t e => ParserRefusalThread s (.error t e)
  | .outOfFuel t => t.refusal = s.refusal

theorem ParserRefusalThread.of_refusal_eq {s0 s : ParserState}
    {r : ScanOutcome ParserState}
    (href : s0.refusal = s.refusal)
    (h : ParserRefusalThread s0 r) :
    ParserRefusalThread s r := by
  cases r with
  | ok t =>
      exact h.trans href
  | error t e =>
      cases e with
      | pyError =>
          exact h.trans href
      | noMemory =>
          exact h.trans href
      | badTape =>
          exact h.trans href
      | refused => exact h
      | other err =>
          exact h.trans href
  | outOfFuel t =>
      exact False.elim h

theorem ParserRefusalStepThread.of_refusal_eq {s0 s : ParserState}
    {r : ScanOutcome ParserState}
    (href : s0.refusal = s.refusal)
    (h : ParserRefusalStepThread s0 r) :
    ParserRefusalStepThread s r := by
  cases r with
  | ok t =>
      exact h.trans href
  | error t e =>
      exact ParserRefusalThread.of_refusal_eq href h
  | outOfFuel t =>
      exact h.trans href

theorem ParserRefusalThread.toStepThread {s : ParserState}
    {r : ScanOutcome ParserState} (h : ParserRefusalThread s r) :
    ParserRefusalStepThread s r := by
  cases r with
  | ok t => exact h
  | error t e => exact h
  | outOfFuel t => exact False.elim h

/-- A single composed-model step allowing `.outOfFuel` during fuel induction:
control fields are framed, the cursor stays within the document, the state
invariant holds, `saw_high` is monotone, successful steps advance the cursor
strictly, and the refusal record is threaded. -/
structure ParserStepOutcome (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop where
  doc_frame : r.state.doc = s.doc
  n_frame : r.state.n = s.n
  cacheOn_frame : r.state.cacheOn = s.cacheOn
  cursor_lower : s.i ≤ r.state.i
  cursor_upper : r.state.i ≤ s.n
  inv : ParserInv S r.state
  sawHigh_mono : ParserSawHighMonotone s r.state
  cursor_ok : ∀ t, r = .ok t → s.i < t.i
  refusal_thread : ParserRefusalStepThread s r

/-- A composed method outcome: a composed outcome (no `.outOfFuel`) plus
strict cursor progress on success. -/
def ParserComposedMethodOutcome (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop :=
  ParserComposedOutcome S s r ∧ (∀ t, r = .ok t → s.i < t.i)

/-- An outcome that is not the fuel sentinel. -/
def ParserOutcomeNotOutOfFuel (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok _ => True
  | .error _ _ => True
  | .outOfFuel _ => False

/-- A step outcome together with fuel adequacy from the method's fuel bound. -/
def ParserStepGood (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop :=
  ParserStepOutcome S s r ∧ ParserOutcomeNotOutOfFuel r

theorem ParserComposedOutcome.not_outOfFuel {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserComposedOutcome S s r) : ParserOutcomeNotOutOfFuel r := by
  cases r with
  | ok t => trivial
  | error t e => trivial
  | outOfFuel t => exact h.outOfFuel_false

theorem ParserComposedOutcome.toStepOutcome {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserComposedOutcome S s r)
    (hprog : ∀ t, r = .ok t → s.i < t.i) :
    ParserStepOutcome S s r := by
  cases r with
  | ok t =>
      refine
        { doc_frame := h.doc_frame
          n_frame := h.n_frame
          cacheOn_frame := h.cacheOn_frame
          cursor_lower := h.cursor_lower
          cursor_upper := h.cursor_upper
          inv := h.inv
          sawHigh_mono := h.sawHigh_mono
          cursor_ok := hprog
          refusal_thread := h.refusal_thread.toStepThread }
  | error t e =>
      refine
        { doc_frame := h.doc_frame
          n_frame := h.n_frame
          cacheOn_frame := h.cacheOn_frame
          cursor_lower := h.cursor_lower
          cursor_upper := h.cursor_upper
          inv := h.inv
          sawHigh_mono := h.sawHigh_mono
          cursor_ok := hprog
          refusal_thread := h.refusal_thread.toStepThread }
  | outOfFuel t =>
      exact False.elim h.refusal_thread

theorem ParserComposedOutcome.toStepOutcome_of_frames {S : Singletons}
    {s s0 : ParserState} {r : ScanOutcome ParserState}
    (h : ParserComposedOutcome S s0 r)
    (hd : s0.doc = s.doc) (hn : s0.n = s.n) (hco : s0.cacheOn = s.cacheOn)
    (href : s0.refusal = s.refusal) (hsh : s0.sawHigh = s.sawHigh)
    (hlo : s.i ≤ s0.i)
    (hprog : ∀ t, r = .ok t → s.i < t.i) :
    ParserStepOutcome S s r := by
  refine
    { doc_frame := h.doc_frame.trans hd
      n_frame := h.n_frame.trans hn
      cacheOn_frame := h.cacheOn_frame.trans hco
      cursor_lower := Nat.le_trans hlo h.cursor_lower
      cursor_upper := by
        have hle := h.cursor_upper
        rw [← hn]
        exact hle
      inv := h.inv
      sawHigh_mono := ?_
      cursor_ok := hprog
      refusal_thread :=
        ParserRefusalStepThread.of_refusal_eq href h.refusal_thread.toStepThread }
  intro hs
  have hs0 : s0.sawHigh = true := by
    rw [hsh]
    exact hs
  exact h.sawHigh_mono hs0

theorem ParserStepOutcome.toComposedMethod {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserStepOutcome S s r) (hno : ParserOutcomeNotOutOfFuel r) :
    ParserComposedMethodOutcome S s r := by
  cases r with
  | ok t =>
      refine ⟨?_, h.cursor_ok⟩
      exact
        { doc_frame := h.doc_frame
          n_frame := h.n_frame
          cacheOn_frame := h.cacheOn_frame
          cursor_lower := h.cursor_lower
          cursor_upper := h.cursor_upper
          inv := h.inv
          refusal_thread := h.refusal_thread
          sawHigh_mono := h.sawHigh_mono }
  | error t e =>
      refine ⟨?_, h.cursor_ok⟩
      exact
        { doc_frame := h.doc_frame
          n_frame := h.n_frame
          cacheOn_frame := h.cacheOn_frame
          cursor_lower := h.cursor_lower
          cursor_upper := h.cursor_upper
          inv := h.inv
          refusal_thread := h.refusal_thread
          sawHigh_mono := h.sawHigh_mono }
  | outOfFuel t =>
      exact False.elim hno

theorem ParserStepOutcome.toComposedOutcome {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserStepOutcome S s r) (hno : ParserOutcomeNotOutOfFuel r) :
    ParserComposedOutcome S s r :=
  (h.toComposedMethod hno).1

theorem ParserStepGood.toComposedMethod {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserStepGood S s r) : ParserComposedMethodOutcome S s r :=
  h.1.toComposedMethod h.2

theorem ParserStepOutcome.of_prefix {S : Singletons}
    {s s0 : ParserState} {r : ScanOutcome ParserState}
    (h : ParserStepOutcome S s0 r)
    (hd : s0.doc = s.doc) (hn : s0.n = s.n) (hco : s0.cacheOn = s.cacheOn)
    (href : s0.refusal = s.refusal) (hsh : s0.sawHigh = s.sawHigh)
    (hle : s.i ≤ s0.i) :
    ParserStepOutcome S s r := by
  refine
    { doc_frame := h.doc_frame.trans hd
      n_frame := h.n_frame.trans hn
      cacheOn_frame := h.cacheOn_frame.trans hco
      cursor_lower := Nat.le_trans hle h.cursor_lower
      cursor_upper := by
        have hle' := h.cursor_upper
        rw [← hn]
        exact hle'
      inv := h.inv
      sawHigh_mono := ?_
      cursor_ok := ?_
      refusal_thread :=
        ParserRefusalStepThread.of_refusal_eq href h.refusal_thread }
  · intro hs
    have hs0 : s0.sawHigh = true := by
      rw [hsh]
      exact hs
    exact h.sawHigh_mono hs0
  · intro t ht
    exact Nat.lt_of_le_of_lt hle (h.cursor_ok t ht)

theorem ParserStepOutcome.trans_ok {S : Singletons}
    {s t : ParserState} {r : ScanOutcome ParserState}
    (h1 : ParserStepOutcome S s (.ok t))
    (h2 : ParserStepOutcome S t r) :
    ParserStepOutcome S s r := by
  have htreq : t.refusal = s.refusal := h1.refusal_thread
  refine
    { doc_frame := h2.doc_frame.trans h1.doc_frame
      n_frame := h2.n_frame.trans h1.n_frame
      cacheOn_frame := h2.cacheOn_frame.trans h1.cacheOn_frame
      cursor_lower := Nat.le_trans h1.cursor_lower h2.cursor_lower
      cursor_upper := by
        have hle := h2.cursor_upper
        rw [← h1.n_frame]
        exact hle
      inv := h2.inv
      sawHigh_mono := fun hs => h2.sawHigh_mono (h1.sawHigh_mono hs)
      cursor_ok := ?_
      refusal_thread :=
        ParserRefusalStepThread.of_refusal_eq htreq h2.refusal_thread }
  intro u hu
  exact Nat.lt_trans (h1.cursor_ok t rfl) (h2.cursor_ok u hu)

theorem ParserStepOutcome.ok_of {S : Singletons} {s t : ParserState}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (hlo : s.i ≤ t.i) (hhi : t.i ≤ s.n) (hinv : ParserInv S t)
    (href : t.refusal = s.refusal)
    (hsaw : ParserSawHighMonotone s t)
    (hprog : s.i < t.i) :
    ParserStepOutcome S s (.ok t) :=
  { doc_frame := hd
    n_frame := hn
    cacheOn_frame := hco
    cursor_lower := hlo
    cursor_upper := hhi
    inv := hinv
    sawHigh_mono := hsaw
    cursor_ok := by
      intro u hu
      injection hu with hEq
      rw [← hEq]
      exact hprog
    refusal_thread := href }

theorem ParserStepOutcome.error_of {S : Singletons} {s t : ParserState}
    {e : ScanError}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (hlo : s.i ≤ t.i) (hhi : t.i ≤ s.n) (hinv : ParserInv S t)
    (hthread : ParserRefusalThread s (.error t e))
    (hsaw : ParserSawHighMonotone s t) :
    ParserStepOutcome S s (.error t e) :=
  { doc_frame := hd
    n_frame := hn
    cacheOn_frame := hco
    cursor_lower := hlo
    cursor_upper := hhi
    inv := hinv
    sawHigh_mono := hsaw
    cursor_ok := by
      intro u hu
      cases hu
    refusal_thread := hthread }

theorem parserStepGood_error_self {S : Singletons} {s : ParserState}
    {e : ScanError} (hinv : ParserInv S s) (hne : e ≠ .refused) :
    ParserStepGood S s (.error s e) := by
  have hthread : ParserRefusalThread s (.error s e) :=
    ParserRefusalThread.of_error hne rfl
  have hstep : ParserStepOutcome S s (.error s e) :=
    { doc_frame := rfl
      n_frame := rfl
      cacheOn_frame := rfl
      cursor_lower := Nat.le_refl s.i
      cursor_upper := hinv.cursorBound
      inv := hinv
      sawHigh_mono := (fun hs => hs)
      cursor_ok := by
        intro t ht
        cases ht
      refusal_thread := hthread }
  exact ⟨hstep, trivial⟩

/-! ## State-prefix and continuation facts -/

/-- Control-field facts for an intermediate state `s'` reached from `s`
without an outcome: the invariant holds, control fields are framed, and the
cursor advances within the document bound. -/
structure ParserPrefixFacts (S : Singletons) (s s' : ParserState) : Prop where
  inv : ParserInv S s'
  doc_frame : s'.doc = s.doc
  n_frame : s'.n = s.n
  cacheOn_frame : s'.cacheOn = s.cacheOn
  refusal_frame : s'.refusal = s.refusal
  sawHigh_frame : s'.sawHigh = s.sawHigh
  cursor_lower : s.i ≤ s'.i
  cursor_upper : s'.i ≤ s.n

theorem ParserPrefixFacts.cursor_upper_self {S : Singletons}
    {s s' : ParserState} (h : ParserPrefixFacts S s s') :
    s'.i ≤ s'.n := by
  rw [h.n_frame]
  exact h.cursor_upper

theorem ParserPrefixFacts.trans {S : Singletons} {s s0 s' : ParserState}
    (h1 : ParserPrefixFacts S s s0)
    (h2 : ParserPrefixFacts S s0 s') :
    ParserPrefixFacts S s s' :=
  { inv := h2.inv
    doc_frame := h2.doc_frame.trans h1.doc_frame
    n_frame := h2.n_frame.trans h1.n_frame
    cacheOn_frame := h2.cacheOn_frame.trans h1.cacheOn_frame
    refusal_frame := h2.refusal_frame.trans h1.refusal_frame
    sawHigh_frame := h2.sawHigh_frame.trans h1.sawHigh_frame
    cursor_lower := Nat.le_trans h1.cursor_lower h2.cursor_lower
    cursor_upper := by
      have hle := h2.cursor_upper
      rw [← h1.n_frame]
      exact hle }

theorem ParserStepOutcome.of_prefix_facts {S : Singletons}
    {s s0 : ParserState} {r : ScanOutcome ParserState}
    (h : ParserStepOutcome S s0 r)
    (hpre : ParserPrefixFacts S s s0) :
    ParserStepOutcome S s r :=
  h.of_prefix hpre.doc_frame hpre.n_frame hpre.cacheOn_frame
    hpre.refusal_frame hpre.sawHigh_frame hpre.cursor_lower

theorem ParserStepGood.of_prefix_facts {S : Singletons}
    {s s0 : ParserState} {r : ScanOutcome ParserState}
    (h : ParserStepGood S s0 r) (hpre : ParserPrefixFacts S s s0) :
    ParserStepGood S s r :=
  ⟨h.1.of_prefix_facts hpre, h.2⟩

theorem ParserStepGood.trans_ok {S : Singletons}
    {s t : ParserState} {r : ScanOutcome ParserState}
    (h1 : ParserStepOutcome S s (.ok t)) (h2 : ParserStepGood S t r) :
    ParserStepGood S s r :=
  ⟨h1.trans_ok h2.1, h2.2⟩

/-- Facts for a state after a strict container-loop continuation step. -/
structure ParserContFacts (S : Singletons) (s s' : ParserState) : Prop where
  pre : ParserPrefixFacts S s s'
  cursor_progress : s.i < s'.i

theorem ParserContFacts.of_prefix {S : Singletons} {s s0 s' : ParserState}
    (hpre : ParserPrefixFacts S s s0)
    (hcont : ParserContFacts S s0 s') :
    ParserContFacts S s s' :=
  { pre := hpre.trans hcont.pre
    cursor_progress :=
      Nat.lt_of_le_of_lt hpre.cursor_lower hcont.cursor_progress }

/-! ## Invariant update helpers -/

theorem ParserInv.set_i {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {k : Nat} (hk : k ≤ s.n) :
    ParserInv S { s with i := k } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · simpa using hk
  · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
  · simpa using h.dom
  · simpa using h.keyCacheValid
  · intro o
    simpa using h.combinedOwned o

theorem ParserInv.set_cacheOn {S : Singletons} {s : ParserState}
    (h : ParserInv S s) (b : Bool) :
    ParserInv S { s with cacheOn := b } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · simpa using h.cursorBound
  · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
  · simpa using h.dom
  · simpa using h.keyCacheValid
  · intro o
    simpa using h.combinedOwned o

theorem ParserInv.set_refusal {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {r : ParserRefusal}
    (hwm : ParserRefusalWellFormed { s with refusal := r }) :
    ParserInv S { s with refusal := r } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · simpa using h.cursorBound
  · exact hwm
  · simpa using h.dom
  · simpa using h.keyCacheValid
  · intro o
    simpa using h.combinedOwned o

/-- Prefix facts for a pure cursor shift. -/
theorem prefixFacts_set_i {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {k : Nat} (hk : k ≤ s.n) (hlo : s.i ≤ k) :
    ParserPrefixFacts S s { s with i := k } :=
  { inv := ParserInv.set_i hinv hk
    doc_frame := rfl
    n_frame := rfl
    cacheOn_frame := rfl
    refusal_frame := rfl
    sawHigh_frame := rfl
    cursor_lower := hlo
    cursor_upper := hk }

/-! ## `parserSkipWs` and `openState` -/

theorem parserSkipWs_prefixFacts {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    ParserPrefixFacts S s (parserSkipWs s) := by
  obtain ⟨hinv', hsaw, href, hiGe, hiLe, hdoc, hn, hco⟩ :=
    parserSkipWsInv (S := S) hinv
  have hsawEq : (parserSkipWs s).sawHigh = s.sawHigh := hsaw
  exact
    { inv := hinv'
      doc_frame := hdoc
      n_frame := hn
      cacheOn_frame := hco
      refusal_frame := href
      sawHigh_frame := hsawEq
      cursor_lower := hiGe
      cursor_upper := hiLe }

theorem skipWs_continue_contFacts {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (hlt : s.i < s.n) :
    ParserContFacts S s (parserSkipWs { s with i := s.i + 1 }) := by
  have hk : s.i + 1 ≤ s.n := Nat.succ_le_of_lt hlt
  have hpre1 : ParserPrefixFacts S s { s with i := s.i + 1 } :=
    prefixFacts_set_i hinv hk (Nat.le_succ s.i)
  have hpre2 : ParserPrefixFacts S { s with i := s.i + 1 }
      (parserSkipWs { s with i := s.i + 1 }) :=
    parserSkipWs_prefixFacts hpre1.inv
  refine ⟨hpre1.trans hpre2, ?_⟩
  have hge : ({ s with i := s.i + 1 } : ParserState).i ≤
      (parserSkipWs { s with i := s.i + 1 }).i := hpre2.cursor_lower
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s.i) hge

theorem openState_contFacts {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (hlt : s.i < s.n) :
    ParserContFacts S s (openState s) :=
  skipWs_continue_contFacts hinv hlt

/-! ## Refusal-writer step helpers -/

theorem parserFailSource_stepGood {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {reason offset : Nat} (hoff : offset ≤ s.n) :
    ParserStepGood S s
      (returnErrorOutcome (parserFailSource s reason offset)) := by
  have hcomp := (parserFailSource_composed (S := S) hinv hoff (reason := reason)).1
  have hprog : ∀ t,
      returnErrorOutcome (parserFailSource s reason offset) = .ok t →
      s.i < t.i := by
    intro t ht
    rw [parserFailSource_outcome] at ht
    cases ht
  exact ⟨hcomp.toStepOutcome hprog, hcomp.not_outOfFuel⟩

theorem parserFailDepthSource_stepGood {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {offset : Nat} (hoff : offset ≤ s.n) :
    ParserStepGood S s
      (returnErrorOutcome (parserFailDepthSource s offset)) := by
  have hcomp := (parserFailDepthSource_composed (S := S) hinv hoff (offset := offset)).1
  have hprog : ∀ t,
      returnErrorOutcome (parserFailDepthSource s offset) = .ok t →
      s.i < t.i := by
    intro t ht
    rw [parserFailDepthSource_outcome] at ht
    cases ht
  exact ⟨hcomp.toStepOutcome hprog, hcomp.not_outOfFuel⟩

/-! ## Helper call-spec conversions -/

theorem parseStringCallSpec_stepGood {S : Singletons} {s : ParserState}
    {cacheKeys : Bool} {r : ScanOutcome ParserState}
    (h : ParseStringCallSpec S s cacheKeys r) :
    ParserStepGood S s r := by
  refine ⟨h.composed.toStepOutcome ?_, h.composed.not_outOfFuel⟩
  intro t ht
  exact (h.cursor_ok t ht).1

theorem parseNumberCallSpec_stepGood {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState}
    (h : ParseNumberCallSpec S s r) :
    ParserStepGood S s r := by
  refine ⟨h.composed.toStepOutcome ?_, h.composed.not_outOfFuel⟩
  intro t ht
  exact (h.cursor_ok t ht).1

theorem literalCallSpec_stepGood {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState}
    (h : LiteralCallSpec S s r) :
    ParserStepGood S s r :=
  ⟨h.composed.toStepOutcome h.cursor_ok, h.composed.not_outOfFuel⟩

/-! ## `pushBuiltDom` composition -/

private theorem NewEmptyListCall.errRefs_eq_of_ok {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyListCall E s s' built) {o : ObjId}
    (ho : built = .ok o) :
    s'.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | error e => cases ho
  | ok o' =>
      unfold DomNewEmptyListCall at hden
      unfold newEmptyListDenotes at hden
      rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
      · unfold listNew at hok
        obtain ⟨hpost, -⟩ := hok
        obtain ⟨o0, hr, hfresh, hown, hbor, ht⟩ := hpost
        rw [ht]
        rfl
      · unfold listNew at herr
        obtain ⟨hrnull, -, heq, ht⟩ := herr
        cases hrnull

private theorem NewEmptyDictCall.errRefs_eq_of_ok {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyDictCall E s s' built) {o : ObjId}
    (ho : built = .ok o) :
    s'.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | error e => cases ho
  | ok o' =>
      unfold DomNewEmptyDictCall at hden
      unfold newEmptyDictDenotes at hden
      rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
      · unfold dictNew at hok
        obtain ⟨hpost, -⟩ := hok
        obtain ⟨o0, hr, hfresh, hown, hbor, ht⟩ := hpost
        rw [ht]
        rfl
      · unfold dictNew at herr
        obtain ⟨hrnull, -, heq, ht⟩ := herr
        cases hrnull

/-- Compose a DOM empty-constructor call and the following `sinkPushBuiltCall`
into a step outcome, a fuel-adequacy fact, and a composed outcome. -/
private theorem pushBuilt_aux_step {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) {t u1 : ParserState} {j : Nat}
    (hj : 0 < j) (hb : t.i + j ≤ t.n)
    (hinv1 : ParserInv S u1)
    (hdoc1 : u1.doc = t.doc) (hn1 : u1.n = t.n) (hi1 : u1.i = t.i + j)
    (hsh1 : u1.sawHigh = t.sawHigh) (href1 : u1.refusal = t.refusal)
    (hco1 : u1.cacheOn = t.cacheOn)
    {built : Except Fail ObjId}
    (herr : ∀ o, built = .ok o → o ∉ u1.snk.base.refs.inv.errRefs)
    (hslack : ∀ o, built = .ok o →
      u1.snk.trackedOccurs o + 1 ≤ u1.snk.base.refs.inv.owned.occurs o)
    (hkc : ∀ o, built = .ok o → o ∉ u1.keyCache.ids) :
    ParserStepGood S t (failCallOutcome (sinkPushBuiltCall A E u1 built)) ∧
      ParserComposedOutcome S t (failCallOutcome (sinkPushBuiltCall A E u1 built)) := by
  have hpush := sinkPushBuiltCallInv (S := S) (A := A) (E := E) hA hinv1 built
    herr hslack hkc
  obtain ⟨hinvC, hdocC, hnC, hiC, hrefC, hshC, hcoC, hkcC, hresC⟩ := hpush
  have hdocC' : (sinkPushBuiltCall A E u1 built).1.doc = t.doc :=
    hdocC.trans hdoc1
  have hnC' : (sinkPushBuiltCall A E u1 built).1.n = t.n :=
    hnC.trans hn1
  have hiC' : (sinkPushBuiltCall A E u1 built).1.i = t.i + j :=
    hiC.trans hi1
  have hrefC' : (sinkPushBuiltCall A E u1 built).1.refusal = t.refusal :=
    hrefC.trans href1
  have hshC' : (sinkPushBuiltCall A E u1 built).1.sawHigh = t.sawHigh :=
    hshC.trans hsh1
  have hcoC' : (sinkPushBuiltCall A E u1 built).1.cacheOn = t.cacheOn :=
    hcoC.trans hco1
  cases hres : (sinkPushBuiltCall A E u1 built).2 with
  | ok u =>
      cases u
      have hout : failCallOutcome (sinkPushBuiltCall A E u1 built) =
          .ok (sinkPushBuiltCall A E u1 built).1 := by
        unfold failCallOutcome
        rw [hres]
      have hstep : ParserStepOutcome S t
          (.ok (sinkPushBuiltCall A E u1 built).1) :=
        ParserStepOutcome.ok_of hdocC' hnC' hcoC'
          (by rw [hiC']; omega)
          (by rw [hiC']; exact hb)
          hinvC
          hrefC'
          (by
            intro hs
            rw [hshC']
            exact hs)
          (by rw [hiC']; omega)
      rw [hout]
      exact ⟨⟨hstep, trivial⟩, hstep.toComposedOutcome trivial⟩
  | error e =>
      have hout : failCallOutcome (sinkPushBuiltCall A E u1 built) =
          .error (sinkPushBuiltCall A E u1 built).1 (ScanError.ofFail e) := by
        unfold failCallOutcome
        rw [hres]
      have hthread : ParserRefusalThread t
          (.error (sinkPushBuiltCall A E u1 built).1 (ScanError.ofFail e)) :=
        ParserRefusalThread.of_error (ScanError.ofFail_ne_refused e) hrefC'
      have hstep : ParserStepOutcome S t
          (.error (sinkPushBuiltCall A E u1 built).1 (ScanError.ofFail e)) :=
        ParserStepOutcome.error_of hdocC' hnC' hcoC'
          (by rw [hiC']; omega)
          (by rw [hiC']; exact hb)
          hinvC hthread
          (by
            intro hs
            rw [hshC']
            exact hs)
      rw [hout]
      exact ⟨⟨hstep, trivial⟩, hstep.toComposedOutcome trivial⟩

theorem pushBuiltDom_failCall_stepGood {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) {t : ParserState} (hinv : ParserInv S t)
    (isDict : Bool) {j : Nat} (hj : 0 < j) (hb : t.i + j ≤ t.n) :
    ParserStepGood S t
      (failCallOutcome (pushBuiltDom H.ops H.A H.E isDict
        { t with i := t.i + j })) ∧
    ParserComposedOutcome S t
      (failCallOutcome (pushBuiltDom H.ops H.A H.E isDict
        { t with i := t.i + j })) := by
  have hinvU : ParserInv S { t with i := t.i + j } :=
    ParserInv.set_i hinv hb
  cases isDict with
  | true =>
      unfold pushBuiltDom
      rcases hnew : H.ops.newEmptyDict { t with i := t.i + j } with ⟨u1, built⟩
      simp only [hnew]
      have hnewCall := H.newEmptyDict_spec { t with i := t.i + j } u1 built
        hinvU hnew
      obtain ⟨hu1Inv, hdoc1, hn1, hi1, hsh1, href1, hco1, hkc1,
        hok, herrE⟩ := NewEmptyDictCall.inv_and_facts (S := S) hnewCall hinvU
      have herr : ∀ o, built = .ok o →
          o ∉ u1.snk.base.refs.inv.errRefs := by
        intro o ho
        rw [NewEmptyDictCall.errRefs_eq_of_ok hnewCall ho]
        exact (hok o ho).2.2.2.1
      have hslack : ∀ o, built = .ok o →
          u1.snk.trackedOccurs o + 1 ≤
            u1.snk.base.refs.inv.owned.occurs o := by
        intro o ho
        exact (hok o ho).2.2.2.2.1
      have hkc : ∀ o, built = .ok o → o ∉ u1.keyCache.ids := by
        intro o ho
        rw [hkc1]
        exact (hok o ho).2.2.2.2.2.1
      exact pushBuilt_aux_step (S := S) (A := H.A) (E := H.E) hA
        (t := t) (u1 := u1) (j := j) hj hb hu1Inv
        hdoc1 hn1 hi1 hsh1 href1 hco1 herr hslack hkc
  | false =>
      unfold pushBuiltDom
      rcases hnew : H.ops.newEmptyList { t with i := t.i + j } with ⟨u1, built⟩
      simp only [hnew]
      have hnewCall := H.newEmptyList_spec { t with i := t.i + j } u1 built
        hinvU hnew
      obtain ⟨hu1Inv, hdoc1, hn1, hi1, hsh1, href1, hco1, hkc1,
        hok, herrE⟩ := NewEmptyListCall.inv_and_facts (S := S) hnewCall hinvU
      have herr : ∀ o, built = .ok o →
          o ∉ u1.snk.base.refs.inv.errRefs := by
        intro o ho
        rw [NewEmptyListCall.errRefs_eq_of_ok hnewCall ho]
        exact (hok o ho).2.2.2.1
      have hslack : ∀ o, built = .ok o →
          u1.snk.trackedOccurs o + 1 ≤
            u1.snk.base.refs.inv.owned.occurs o := by
        intro o ho
        exact (hok o ho).2.2.2.2.1
      have hkc : ∀ o, built = .ok o → o ∉ u1.keyCache.ids := by
        intro o ho
        rw [hkc1]
        exact (hok o ho).2.2.2.2.2.1
      exact pushBuilt_aux_step (S := S) (A := H.A) (E := H.E) hA
        (t := t) (u1 := u1) (j := j) hj hb hu1Inv
        hdoc1 hn1 hi1 hsh1 href1 hco1 herr hslack hkc

theorem pushBuiltDom_failCall_composed {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) {t : ParserState} (hinv : ParserInv S t)
    (isDict : Bool) {j : Nat} (hj : 0 < j) (hb : t.i + j ≤ t.n) :
    ParserComposedOutcome S t
      (failCallOutcome (pushBuiltDom H.ops H.A H.E isDict
        { t with i := t.i + j })) :=
  (pushBuiltDom_failCall_stepGood H hA hinv isDict hj hb).2

theorem pushBuiltDom_failCall_spec_inv {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) {t : ParserState} (hinv : ParserInv S t)
    (isDict : Bool) (hbound : t.i + 2 ≤ t.n) :
    ParserStepGood S t
        (failCallOutcome (pushBuiltDom H.ops H.A H.E isDict
          { t with i := t.i + 2 })) ∧
      ParserComposedOutcome S t
        (failCallOutcome (pushBuiltDom H.ops H.A H.E isDict
          { t with i := t.i + 2 })) :=
  pushBuiltDom_failCall_stepGood H hA hinv isDict (by decide) hbound

/-! ## `parseObjectKey` -/

private theorem ok_shift_stepGood {S : Singletons} {s t : ParserState}
    (hinv : ParserInv S t)
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (href : t.refusal = s.refusal) (hsh : t.sawHigh = s.sawHigh)
    {k : Nat} (hprog : s.i < k) (hk : k ≤ t.n) :
    ParserStepGood S s (.ok { t with i := k }) := by
  have hinv' : ParserInv S { t with i := k } := ParserInv.set_i hinv hk
  have hup : k ≤ s.n := by
    rw [← hn]
    exact hk
  have hstep : ParserStepOutcome S s (.ok { t with i := k }) :=
    ParserStepOutcome.ok_of
      (show ({ t with i := k } : ParserState).doc = s.doc from hd)
      (show ({ t with i := k } : ParserState).n = s.n from hn)
      (show ({ t with i := k } : ParserState).cacheOn = s.cacheOn from hco)
      (Nat.le_of_lt hprog) hup hinv'
      (show ({ t with i := k } : ParserState).refusal = s.refusal from href)
      (fun hs => by
        show ({ t with i := k } : ParserState).sawHigh = true
        rw [show ({ t with i := k } : ParserState).sawHigh = t.sawHigh from rfl,
          hsh]
        exact hs)
      hprog
  exact ⟨hstep, trivial⟩

theorem parseObjectKeyInv_stepGood {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) {s : ParserState} (hinv : ParserInv S s) :
    ParserStepGood S s (parseObjectKeyInv H s) := by
  unfold parseObjectKeyInv
  by_cases hcond : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · rw [if_pos hcond]
    cases hb : s.doc[s.i + 1]? with
    | none =>
        dsimp only
        exact parseStringCallSpec_stepGood
          (H.parseString_spec s true (H.ops.parseString s true) hinv rfl)
    | some kc =>
        dsimp only
        by_cases hkcCond : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · rw [if_pos hkcCond]
          let lookup := keyCacheLookup s.keyCache [kc] 1
          let s_lookup : ParserState := { s with keyCache := lookup.2 }
          have hkl := keyCacheLookupInv_contract (S := S) hinv [kc] 1 (by simp)
          dsimp only [keyCacheLookupInv] at hkl
          obtain ⟨hklInv0, hklSingle, hklTable, hklIds0, hklTorn,
            hklGateOff, hklGateOn⟩ := hkl
          cases hlook : lookup.1 with
          | none =>
              dsimp only [s_lookup, lookup] at hlook ⊢
              have hklInv : ParserInv S s_lookup := hklInv0
              have hsp := H.parseString_spec s_lookup true
                (H.ops.parseString s_lookup true) hklInv rfl
              have hgoodLookup := parseStringCallSpec_stepGood hsp
              have hpreSL : ParserPrefixFacts S s s_lookup :=
                { inv := hklInv
                  doc_frame := rfl
                  n_frame := rfl
                  cacheOn_frame := rfl
                  refusal_frame := rfl
                  sawHigh_frame := rfl
                  cursor_lower := Nat.le_refl s.i
                  cursor_upper := hklInv.cursorBound }
              exact ParserStepGood.of_prefix_facts hgoodLookup hpreSL
          | some key =>
              dsimp only [s_lookup, lookup] at hlook ⊢
              have hklInv : ParserInv S s_lookup := hklInv0
              have hidsEq : s_lookup.keyCache.ids = s.keyCache.ids := hklIds0
              have hGate := hklGateOn hcond.1 (by decide : 1 ≤ keyCacheMaxLen)
              obtain ⟨hHitFacts, hMissFacts⟩ := hGate
              have hkeyMem : key ∈ s.keyCache.ids := (hHitFacts key hlook).1
              have hkeyMemLookup : key ∈ s_lookup.keyCache.ids := by
                rw [hidsEq]
                exact hkeyMem
              have hliveKey : s_lookup.snk.base.refs.inv.heap.live key = true :=
                hklInv.keyCacheValid.live key hkeyMemLookup
              have hpush := sinkPushCachedCallInv (S := S) (A := H.A) hA
                hklInv key hliveKey
              obtain ⟨hinvPushed, hpushDoc, hpushN, hpushI, hpushRef,
                hpushSaw, hpushCo, hpushKc, -⟩ := hpush
              let pushed := sinkPushCachedCall H.A s_lookup key
              cases hp : pushed.2 with
              | error e =>
                  dsimp only
                  have hdoc : pushed.1.doc = s.doc := hpushDoc
                  have hn : pushed.1.n = s.n := hpushN
                  have hco : pushed.1.cacheOn = s.cacheOn := hpushCo
                  have hlo : s.i ≤ pushed.1.i := by
                    rw [hpushI]
                    exact Nat.le_refl s.i
                  have hhi : pushed.1.i ≤ s.n := by
                    rw [hpushI]
                    exact hklInv.cursorBound
                  have href : pushed.1.refusal = s.refusal := hpushRef
                  have hsaw : ParserSawHighMonotone s pushed.1 := by
                    intro hs
                    rw [hpushSaw]
                    exact hs
                  have hthread : ParserRefusalThread s
                      (.error pushed.1 (ScanError.ofFail e)) :=
                    ParserRefusalThread.of_error (ScanError.ofFail_ne_refused e) href
                  have hstep : ParserStepOutcome S s
                      (.error pushed.1 (ScanError.ofFail e)) :=
                    ParserStepOutcome.error_of hdoc hn hco hlo hhi
                      hinvPushed hthread hsaw
                  exact ⟨hstep, trivial⟩
              | ok u =>
                  cases u
                  dsimp only
                  have hlivePushed : pushed.1.snk.base.refs.inv.heap.live key = true := by
                    have hmemPushed : key ∈ pushed.1.keyCache.ids := by
                      rw [hpushKc]
                      exact hkeyMemLookup
                    exact hinvPushed.keyCacheValid.live key hmemPushed
                  by_cases hcache : parserCacheUsable pushed.1
                  · rw [if_pos hcache]
                    obtain ⟨hremInv, hremDoc, hremN, hremI, hremRef,
                      hremSaw, hremCo, hremKc⟩ :=
                      H.rememberKey_spec pushed.1 [kc] 1 key hinvPushed hlivePushed
                    have hd : (H.rememberKey pushed.1 [kc] 1 key).doc = s.doc :=
                      hremDoc.trans hpushDoc
                    have hn : (H.rememberKey pushed.1 [kc] 1 key).n = s.n :=
                      hremN.trans hpushN
                    have hco : (H.rememberKey pushed.1 [kc] 1 key).cacheOn = s.cacheOn :=
                      hremCo.trans hpushCo
                    have href : (H.rememberKey pushed.1 [kc] 1 key).refusal = s.refusal :=
                      hremRef.trans hpushRef
                    have hsh : (H.rememberKey pushed.1 [kc] 1 key).sawHigh = s.sawHigh :=
                      hremSaw.trans hpushSaw
                    have hk : s.i + 3 ≤ (H.rememberKey pushed.1 [kc] 1 key).n := by
                      have hnRem : (H.rememberKey pushed.1 [kc] 1 key).n = s.n :=
                        hremN.trans hpushN
                      rw [hnRem]
                      have := hcond.2.1
                      omega
                    have hprog : s.i < s.i + 3 := by omega
                    change ParserStepGood S s
                      (.ok { H.rememberKey pushed.1 [kc] 1 key with
                        i := s.i + 3 })
                    exact ok_shift_stepGood (S := S) (s := s)
                      (t := H.rememberKey pushed.1 [kc] 1 key)
                      hremInv hd hn hco href hsh hprog hk
                  · rw [if_neg hcache]
                    have hd : pushed.1.doc = s.doc := hpushDoc
                    have hn : pushed.1.n = s.n := hpushN
                    have hco : pushed.1.cacheOn = s.cacheOn := hpushCo
                    have href : pushed.1.refusal = s.refusal := hpushRef
                    have hsh : pushed.1.sawHigh = s.sawHigh := hpushSaw
                    have hk : s.i + 3 ≤ pushed.1.n := by
                      have hnP : pushed.1.n = s.n := hpushN
                      rw [hnP]
                      have := hcond.2.1
                      omega
                    have hprog : s.i < s.i + 3 := by omega
                    change ParserStepGood S s
                      (.ok { pushed.1 with i := s.i + 3 })
                    exact ok_shift_stepGood (S := S) (s := s) (t := pushed.1)
                      hinvPushed hd hn hco href hsh hprog hk
        · rw [if_neg hkcCond]
          exact parseStringCallSpec_stepGood
            (H.parseString_spec s true (H.ops.parseString s true) hinv rfl)
  · rw [if_neg hcond]
    exact parseStringCallSpec_stepGood
      (H.parseString_spec s true (H.ops.parseString s true) hinv rfl)

/-! ## `parseObjectColon` -/

theorem parseObjectColon_stepGood {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    ParserStepGood S s (parseObjectColon s) := by
  unfold parseObjectColon
  by_cases hcond : s.i < s.n ∧ s.doc[s.i]? = some 0x3A
  · rw [if_pos hcond]
    have hk : s.i + 1 ≤ s.n := Nat.succ_le_of_lt hcond.1
    have hinv' : ParserInv S { s with i := s.i + 1 } :=
      ParserInv.set_i hinv hk
    have hstep : ParserStepOutcome S s (.ok { s with i := s.i + 1 }) :=
      ParserStepOutcome.ok_of rfl rfl rfl (Nat.le_succ s.i) hk hinv' rfl
        (fun hs => hs) (Nat.lt_succ_self s.i)
    exact ⟨hstep, trivial⟩
  · rw [if_neg hcond]
    let s_ws := parserSkipWs s
    have hpre : ParserPrefixFacts S s s_ws :=
      parserSkipWs_prefixFacts (S := S) hinv
    have hi_ws : s_ws.i ≤ s_ws.n := hpre.cursor_upper_self
    by_cases hslow : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x3A
    · rw [if_pos hslow]
      have hk : s_ws.i + 1 ≤ s_ws.n := Nat.succ_le_of_lt hslow.1
      have hinv' : ParserInv S { s_ws with i := s_ws.i + 1 } :=
        ParserInv.set_i hpre.inv hk
      have hstepWS : ParserStepOutcome S s_ws
          (.ok { s_ws with i := s_ws.i + 1 }) :=
        ParserStepOutcome.ok_of rfl rfl rfl (Nat.le_succ s_ws.i) hk hinv' rfl
          (fun hs => hs) (Nat.lt_succ_self s_ws.i)
      exact ⟨hstepWS.of_prefix_facts hpre, trivial⟩
    · rw [if_neg hslow]
      have hgood := parserFailSource_stepGood (S := S) hpre.inv
        (reason := sinkReasonExpectedColon) (offset := s_ws.i) hi_ws
      exact ⟨hgood.1.of_prefix_facts hpre, hgood.2⟩

/-! ## Container-tail step specifications -/

/-- The container tail is either a continuation state with strict progress and
framed control fields, or a terminal outcome with a step contract. -/
def ParserTailSpec (S : Singletons) (s : ParserState) : LoopStep → Prop
  | .cont s' => ParserContFacts S s s'
  | .finish out => ParserStepOutcome S s out

/-- Fuel adequacy of a container tail: continuations place no obligation,
finished outcomes are not the fuel sentinel. -/
def ParserTailNonFuel : LoopStep → Prop
  | .cont _ => True
  | .finish out => ParserOutcomeNotOutOfFuel out

theorem endArray_shift_stepGood {S : Singletons} (H : ParserInvOps S)
    {s : ParserState} (hinv : ParserInv S s) {k : Nat}
    (hk : s.i < k) (hb : k ≤ s.n) :
    ParserStepGood S s
      (applyEndResult { s with i := k }
        (H.ops.endArray { s with i := k })) := by
  have hinv0 : ParserInv S { s with i := k } := ParserInv.set_i hinv hb
  obtain ⟨hcomp, hkc⟩ :=
    H.endArray_spec { s with i := k } (H.ops.endArray { s with i := k })
      hinv0 rfl
  have hprog : ∀ t, applyEndResult { s with i := k }
      (H.ops.endArray { s with i := k }) = .ok t → s.i < t.i := by
    intro t ht
    cases hout : H.ops.endArray { s with i := k } with
    | ok st' m' =>
        rw [hout] at ht
        simp only [applyEndResult] at ht
        injection ht with htEq
        rw [← htEq]
        change s.i < k
        exact hk
    | error e st' m' =>
        rw [hout] at ht
        simp only [applyEndResult] at ht
        cases ht
  refine ⟨?_, hcomp.not_outOfFuel⟩
  exact hcomp.toStepOutcome_of_frames (s := s) (s0 := { s with i := k })
    (hd := rfl) (hn := rfl) (hco := rfl) (href := rfl) (hsh := rfl)
    (hlo := Nat.le_of_lt hk) (hprog := hprog)

theorem endObject_shift_stepGood {S : Singletons} (H : ParserInvOps S)
    {s : ParserState} (hinv : ParserInv S s) {k : Nat}
    (hk : s.i < k) (hb : k ≤ s.n) :
    ParserStepGood S s
      (applyEndResult { s with i := k }
        (H.ops.endObject { s with i := k })) := by
  have hinv0 : ParserInv S { s with i := k } := ParserInv.set_i hinv hb
  obtain ⟨hcomp, hkc⟩ :=
    H.endObject_spec { s with i := k } (H.ops.endObject { s with i := k })
      hinv0 rfl
  have hprog : ∀ t, applyEndResult { s with i := k }
      (H.ops.endObject { s with i := k }) = .ok t → s.i < t.i := by
    intro t ht
    cases hout : H.ops.endObject { s with i := k } with
    | ok st' m' =>
        rw [hout] at ht
        simp only [applyEndResult] at ht
        injection ht with htEq
        rw [← htEq]
        change s.i < k
        exact hk
    | error e st' m' =>
        rw [hout] at ht
        simp only [applyEndResult] at ht
        cases ht
  refine ⟨?_, hcomp.not_outOfFuel⟩
  exact hcomp.toStepOutcome_of_frames (s := s) (s0 := { s with i := k })
    (hd := rfl) (hn := rfl) (hco := rfl) (href := rfl) (hsh := rfl)
    (hlo := Nat.le_of_lt hk) (hprog := hprog)

theorem arraySlowTailInv_spec {S : Singletons} (H : ParserInvOps S)
    {s : ParserState} (hinv : ParserInv S s) :
    ParserTailSpec S s (arraySlowTailInv H s) ∧
      ParserTailNonFuel (arraySlowTailInv H s) := by
  unfold arraySlowTailInv
  let s_ws := parserSkipWs s
  have hpre : ParserPrefixFacts S s s_ws :=
    parserSkipWs_prefixFacts (S := S) hinv
  have hi_ws : s_ws.i ≤ s_ws.n := hpre.cursor_upper_self
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x5D
  · rw [if_pos hclose]
    dsimp only [ParserTailSpec, ParserTailNonFuel]
    have hgood := endArray_shift_stepGood (S := S) H hpre.inv
      (k := s_ws.i + 1) (Nat.lt_succ_self s_ws.i)
      (Nat.succ_le_of_lt hclose.1)
    exact ⟨hgood.1.of_prefix_facts hpre, hgood.2⟩
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      dsimp only [ParserTailSpec, ParserTailNonFuel]
      have hcontWS : ParserContFacts S s_ws
          (parserSkipWs { s_ws with i := s_ws.i + 1 }) :=
        skipWs_continue_contFacts hpre.inv hcomma.1
      exact ⟨ParserContFacts.of_prefix hpre hcontWS, trivial⟩
    · rw [if_neg hcomma]
      dsimp only [ParserTailSpec, ParserTailNonFuel]
      have hgood := parserFailSource_stepGood (S := S) hpre.inv
        (reason := sinkReasonExpectedComma) (offset := s_ws.i) hi_ws
      exact ⟨hgood.1.of_prefix_facts hpre, hgood.2⟩

theorem arrayTailChoiceInv_spec {S : Singletons} (H : ParserInvOps S)
    {s : ParserState} (hinv : ParserInv S s) :
    ParserTailSpec S s (arrayTailChoiceInv H s) ∧
      ParserTailNonFuel (arrayTailChoiceInv H s) := by
  unfold arrayTailChoiceInv
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x5D
  · rw [if_pos hclose]
    dsimp only [ParserTailSpec, ParserTailNonFuel]
    have hgood := endArray_shift_stepGood (S := S) H hinv
      (k := s.i + 1) (Nat.lt_succ_self s.i)
      (Nat.succ_le_of_lt hclose.1)
    exact ⟨hgood.1, hgood.2⟩
  · rw [if_neg hclose]
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma]
      dsimp only [ParserTailSpec, ParserTailNonFuel]
      have hcont := skipWs_continue_contFacts hinv hcomma.1
      exact ⟨hcont, trivial⟩
    · rw [if_neg hcomma]
      exact arraySlowTailInv_spec H hinv

theorem objectSlowTailInv_spec {S : Singletons} (H : ParserInvOps S)
    {s : ParserState} (hinv : ParserInv S s) :
    ParserTailSpec S s (objectSlowTailInv H s) ∧
      ParserTailNonFuel (objectSlowTailInv H s) := by
  unfold objectSlowTailInv
  let s_ws := parserSkipWs s
  have hpre : ParserPrefixFacts S s s_ws :=
    parserSkipWs_prefixFacts (S := S) hinv
  have hi_ws : s_ws.i ≤ s_ws.n := hpre.cursor_upper_self
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x7D
  · rw [if_pos hclose]
    dsimp only [ParserTailSpec, ParserTailNonFuel]
    have hgood := endObject_shift_stepGood (S := S) H hpre.inv
      (k := s_ws.i + 1) (Nat.lt_succ_self s_ws.i)
      (Nat.succ_le_of_lt hclose.1)
    exact ⟨hgood.1.of_prefix_facts hpre, hgood.2⟩
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      let s2 := parserSkipWs { s_ws with i := s_ws.i + 1 }
      have hcontWS : ParserContFacts S s_ws s2 :=
        skipWs_continue_contFacts hpre.inv hcomma.1
      have hpre2 : ParserPrefixFacts S s s2 := hpre.trans hcontWS.pre
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        dsimp only [ParserTailSpec, ParserTailNonFuel]
        exact ⟨ParserContFacts.of_prefix hpre hcontWS, trivial⟩
      · rw [if_neg hq]
        dsimp only [ParserTailSpec, ParserTailNonFuel]
        have hoff : s2.i ≤ s2.n := hpre2.cursor_upper_self
        have hgood := parserFailSource_stepGood (S := S) hpre2.inv
          (reason := sinkReasonUnexpectedByte) (offset := s2.i) hoff
        exact ⟨hgood.1.of_prefix_facts hpre2, hgood.2⟩
    · rw [if_neg hcomma]
      dsimp only [ParserTailSpec, ParserTailNonFuel]
      have hgood := parserFailSource_stepGood (S := S) hpre.inv
        (reason := sinkReasonExpectedComma) (offset := s_ws.i) hi_ws
      exact ⟨hgood.1.of_prefix_facts hpre, hgood.2⟩

theorem objectTailChoiceInv_spec {S : Singletons} (H : ParserInvOps S)
    {s : ParserState} (hinv : ParserInv S s) :
    ParserTailSpec S s (objectTailChoiceInv H s) ∧
      ParserTailNonFuel (objectTailChoiceInv H s) := by
  unfold objectTailChoiceInv
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x7D
  · rw [if_pos hclose]
    dsimp only [ParserTailSpec, ParserTailNonFuel]
    have hgood := endObject_shift_stepGood (S := S) H hinv
      (k := s.i + 1) (Nat.lt_succ_self s.i)
      (Nat.succ_le_of_lt hclose.1)
    exact ⟨hgood.1, hgood.2⟩
  · rw [if_neg hclose]
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma]
      let s2 := parserSkipWs { s with i := s.i + 1 }
      have hcont : ParserContFacts S s s2 :=
        skipWs_continue_contFacts hinv hcomma.1
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        dsimp only [ParserTailSpec, ParserTailNonFuel]
        exact ⟨hcont, trivial⟩
      · rw [if_neg hq]
        dsimp only [ParserTailSpec, ParserTailNonFuel]
        have hoff : s2.i ≤ s2.n := hcont.pre.cursor_upper_self
        have hgood := parserFailSource_stepGood (S := S) hcont.pre.inv
          (reason := sinkReasonUnexpectedByte) (offset := s2.i) hoff
        exact ⟨hgood.1.of_prefix_facts hcont.pre, hgood.2⟩
    · rw [if_neg hcomma]
      exact objectSlowTailInv_spec H hinv

/-! ## `sinkBeginCall` / `tryFailCall` composition -/

theorem sinkBeginCall_sawHigh (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.sawHigh = s.sawHigh := by
  unfold sinkBeginCall
  split <;> rfl

theorem tryFailCall_sinkBegin_stepGood {S : Singletons} {s0 : ParserState}
    (hinv0 : ParserInv S s0) {isObject : Bool}
    {k : ParserState → ScanOutcome ParserState}
    (hk : ∀ s1, sinkBeginCall isObject s0 = (s1, .ok ()) →
      ParserStepGood S s1 (k s1)) :
    ParserStepGood S s0 (tryFailCall (sinkBeginCall isObject) k s0) := by
  have hsaw := sinkBeginCall_sawHigh isObject s0
  unfold tryFailCall
  cases hcall : sinkBeginCall isObject s0 with
  | mk s1 res =>
      cases res with
      | ok u =>
          cases u
          have hgood := hk s1 hcall
          have hinv1 : ParserInv S s1 := by
            have h := (sinkBeginCallInv (S := S) hinv0 isObject).1
            rw [hcall] at h
            simpa using h
          have hdoc : s1.doc = s0.doc := by
            have h := sinkBeginCall_doc isObject s0
            rw [hcall] at h
            simpa using h
          have hn : s1.n = s0.n := by
            have h := sinkBeginCall_n isObject s0
            rw [hcall] at h
            simpa using h
          have hiEq : s1.i = s0.i := by
            have h := sinkBeginCall_i isObject s0
            rw [hcall] at h
            simpa using h
          have hco : s1.cacheOn = s0.cacheOn := by
            have h := sinkBeginCall_cacheOn isObject s0
            rw [hcall] at h
            simpa using h
          have href : s1.refusal = s0.refusal := by
            have h := sinkBeginCall_refusal isObject s0
            rw [hcall] at h
            simpa using h
          have hsh : s1.sawHigh = s0.sawHigh := by
            have h := hsaw
            rw [hcall] at h
            simpa using h
          have hpre : ParserPrefixFacts S s0 s1 :=
            { inv := hinv1
              doc_frame := hdoc
              n_frame := hn
              cacheOn_frame := hco
              refusal_frame := href
              sawHigh_frame := hsh
              cursor_lower := by
                rw [hiEq]
                exact Nat.le_refl s0.i
              cursor_upper := by
                rw [hiEq]
                exact hinv0.cursorBound }
          exact ParserStepGood.of_prefix_facts hgood hpre
      | error e =>
          obtain ⟨-, -, -, -, -, -, -, -, hmatch⟩ :=
            sinkBeginCallInv (S := S) hinv0 isObject
          have hmatch' : e = .badTape ∧ s1 = s0 := by
            have h := hmatch
            rw [hcall] at h
            simpa using h
          rw [hmatch'.1, hmatch'.2]
          exact parserStepGood_error_self hinv0
            (ScanError.ofFail_ne_refused .badTape)

/-! ## Method index and induction hypothesis -/

/-- The method-index compatibility conditions for the composed semantics:
document shape, cursor bound, and the strict container-entry guard. -/
def methodPreInv (m : ParserMethod) (s : ParserState) : Prop :=
  s.n = s.doc.size ∧
    match m with
    | .arrayAux => s.i < s.n
    | .objectAux => s.i < s.n
    | _ => s.i ≤ s.n

/-- The composed parser method semantics indexed by `ParserMethod`. -/
def runParserMethodInv {S : Singletons} (m : ParserMethod) (H : ParserInvOps S)
    (fuel depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  match m with
  | .valueHere => parseValueHereAuxInv H fuel depth s
  | .arrayAux => parseArrayAuxInv H fuel depth s
  | .arrayLoop => parseArrayLoopInv H fuel depth s
  | .objectAux => parseObjectAuxInv H fuel depth s
  | .objectLoop => parseObjectLoopInv H fuel depth s

abbrev ParserStepIH (S : Singletons) (H : ParserInvOps S) (fuel : Nat) : Prop :=
  ∀ (m : ParserMethod) (depth : Nat) (s : ParserState),
    ParserInv S s →
    methodPreInv m s →
    2 * (s.n - s.i + 1) + methodFuelOffset m ≤ fuel →
    ParserStepGood S s (runParserMethodInv m H fuel depth s)

/-! ## Value dispatch inside container loops -/

def arrayAfterValueInv {S : Singletons} (H : ParserInvOps S)
    (f depth : Nat) (s : ParserState) (lead : UInt8) :
    ScanOutcome ParserState :=
  if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
    H.ops.parseLiteralRun s
  else if lead = 0x2D then H.ops.parseNumber s
  else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
  else if lead = 0x22 then H.ops.parseString s false
  else if lead = 0x7B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D then
      failCallOutcome (pushBuiltDom H.ops H.A H.E true { s with i := s.i + 2 })
    else parseObjectAuxInv H f (depth + 1) s
  else if lead = 0x5B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D then
      failCallOutcome (pushBuiltDom H.ops H.A H.E false { s with i := s.i + 2 })
    else parseArrayAuxInv H f (depth + 1) s
  else
    returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte s.i)

theorem arrayAfterValueInv_stepGood {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n) (lead : UInt8)
    (hf : 2 * (s.n - s.i + 1) ≤ f) :
    ParserStepGood S s (arrayAfterValueInv H f depth s lead) := by
  unfold arrayAfterValueInv
  by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
  · rw [if_pos hlit]
    exact literalCallSpec_stepGood
      (H.parseLiteralRun_spec s (H.ops.parseLiteralRun s) hinv hlt rfl)
  · rw [if_neg hlit]
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash]
      exact parseNumberCallSpec_stepGood
        (H.parseNumber_spec s (H.ops.parseNumber s) hinv rfl)
    · rw [if_neg hdash]
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig]
        exact parseNumberCallSpec_stepGood
          (H.parseNumber_spec s (H.ops.parseNumber s) hinv rfl)
      · rw [if_neg hdig]
        by_cases hquote : lead = 0x22
        · rw [if_pos hquote]
          exact parseStringCallSpec_stepGood
            (H.parseString_spec s false (H.ops.parseString s false) hinv rfl)
        · rw [if_neg hquote]
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace]
            by_cases hdepth : depth + 1 ≥ sinkMaxDepth
            · rw [if_pos hdepth]
              exact parserFailDepthSource_stepGood hinv (Nat.le_of_lt hlt)
            · rw [if_neg hdepth]
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty]
                exact (pushBuiltDom_failCall_stepGood (S := S) H hA hinv true
                  (j := 2) (by decide) (by have := hempty.1; omega)).1
              · rw [if_neg hempty]
                have hb : 2 * (s.n - s.i + 1) + methodFuelOffset .objectAux ≤ f := by
                  simp only [methodFuelOffset]
                  exact hf
                have hih := ih .objectAux (depth + 1) s hinv
                  ⟨hshape, hlt⟩ hb
                simpa [runParserMethodInv] using hih
          · rw [if_neg hbrace]
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack]
              by_cases hdepth : depth + 1 ≥ sinkMaxDepth
              · rw [if_pos hdepth]
                exact parserFailDepthSource_stepGood hinv (Nat.le_of_lt hlt)
              · rw [if_neg hdepth]
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty]
                  exact (pushBuiltDom_failCall_stepGood (S := S) H hA hinv false
                    (j := 2) (by decide) (by have := hempty.1; omega)).1
                · rw [if_neg hempty]
                  have hb : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayAux ≤ f := by
                    simp only [methodFuelOffset]
                    exact hf
                  have hih := ih .arrayAux (depth + 1) s hinv
                    ⟨hshape, hlt⟩ hb
                  simpa [runParserMethodInv] using hih
            · rw [if_neg hbrack]
              exact parserFailSource_stepGood hinv (Nat.le_of_lt hlt)

def objectAfterValueInv {S : Singletons} (H : ParserInvOps S)
    (f depth : Nat) (s : ParserState) (lead : UInt8) :
    ScanOutcome ParserState :=
  if lead = 0x22 then H.ops.parseString s false
  else if lead = 0x2D then H.ops.parseNumber s
  else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
  else if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
    H.ops.parseLiteral s
  else if lead = 0x7B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D then
      failCallOutcome (pushBuiltDom H.ops H.A H.E true { s with i := s.i + 2 })
    else parseObjectAuxInv H f (depth + 1) s
  else if lead = 0x5B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D then
      failCallOutcome (pushBuiltDom H.ops H.A H.E false { s with i := s.i + 2 })
    else parseArrayAuxInv H f (depth + 1) s
  else
    returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte s.i)

theorem objectAfterValueInv_stepGood {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n) (lead : UInt8)
    (hf : 2 * (s.n - s.i + 1) ≤ f) :
    ParserStepGood S s (objectAfterValueInv H f depth s lead) := by
  unfold objectAfterValueInv
  by_cases hquote : lead = 0x22
  · rw [if_pos hquote]
    exact parseStringCallSpec_stepGood
      (H.parseString_spec s false (H.ops.parseString s false) hinv rfl)
  · rw [if_neg hquote]
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash]
      exact parseNumberCallSpec_stepGood
        (H.parseNumber_spec s (H.ops.parseNumber s) hinv rfl)
    · rw [if_neg hdash]
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig]
        exact parseNumberCallSpec_stepGood
          (H.parseNumber_spec s (H.ops.parseNumber s) hinv rfl)
      · rw [if_neg hdig]
        by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
        · rw [if_pos hlit]
          exact literalCallSpec_stepGood
            (H.parseLiteral_spec s (H.ops.parseLiteral s) hinv hlt rfl)
        · rw [if_neg hlit]
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace]
            by_cases hdepth : depth + 1 ≥ sinkMaxDepth
            · rw [if_pos hdepth]
              exact parserFailDepthSource_stepGood hinv (Nat.le_of_lt hlt)
            · rw [if_neg hdepth]
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty]
                exact (pushBuiltDom_failCall_stepGood (S := S) H hA hinv true
                  (j := 2) (by decide) (by have := hempty.1; omega)).1
              · rw [if_neg hempty]
                have hb : 2 * (s.n - s.i + 1) + methodFuelOffset .objectAux ≤ f := by
                  simp only [methodFuelOffset]
                  exact hf
                have hih := ih .objectAux (depth + 1) s hinv
                  ⟨hshape, hlt⟩ hb
                simpa [runParserMethodInv] using hih
          · rw [if_neg hbrace]
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack]
              by_cases hdepth : depth + 1 ≥ sinkMaxDepth
              · rw [if_pos hdepth]
                exact parserFailDepthSource_stepGood hinv (Nat.le_of_lt hlt)
              · rw [if_neg hdepth]
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty]
                  exact (pushBuiltDom_failCall_stepGood (S := S) H hA hinv false
                    (j := 2) (by decide) (by have := hempty.1; omega)).1
                · rw [if_neg hempty]
                  have hb : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayAux ≤ f := by
                    simp only [methodFuelOffset]
                    exact hf
                  have hih := ih .arrayAux (depth + 1) s hinv
                    ⟨hshape, hlt⟩ hb
                  simpa [runParserMethodInv] using hih
            · rw [if_neg hbrack]
              exact parserFailSource_stepGood hinv (Nat.le_of_lt hlt)

/-! ## Per-method step specifications -/

theorem valueHereInv_step_spec {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .valueHere ≤ f + 1) :
    ParserStepGood S s (parseValueHereAuxInv H (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hf : 2 * (s.n - s.i + 1) ≤ f := by omega
  simp only [parseValueHereAuxInv]
  by_cases hge : s.i ≥ s.n
  · rw [if_pos hge]
    exact parserFailSource_stepGood hinv hi
  · rw [if_neg hge]
    have hlt : s.i < s.n := by omega
    have hpreObj : methodPreInv .objectAux s := ⟨hshape, hlt⟩
    have hpreArr : methodPreInv .arrayAux s := ⟨hshape, hlt⟩
    cases hb : s.doc[s.i]? with
    | none =>
        dsimp only
        exact parserFailSource_stepGood hinv hi
    | some b =>
        dsimp only
        by_cases h7b : b = 0x7B
        · rw [if_pos h7b]
          by_cases hdepth : depth ≥ sinkMaxDepth
          · rw [if_pos hdepth]
            exact parserFailDepthSource_stepGood hinv hi
          · rw [if_neg hdepth]
            by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
            · rw [if_pos hempty]
              exact (pushBuiltDom_failCall_stepGood (S := S) H hA hinv true
                (j := 2) (by decide) (by have := hempty.1; omega)).1
            · rw [if_neg hempty]
              have hb2 : 2 * (s.n - s.i + 1) + methodFuelOffset .objectAux ≤ f := by
                simp only [methodFuelOffset]
                exact hf
              have hih := ih .objectAux depth s hinv hpreObj hb2
              simpa [runParserMethodInv] using hih
        · rw [if_neg h7b]
          by_cases h5b : b = 0x5B
          · rw [if_pos h5b]
            by_cases hdepth : depth ≥ sinkMaxDepth
            · rw [if_pos hdepth]
              exact parserFailDepthSource_stepGood hinv hi
            · rw [if_neg hdepth]
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
              · rw [if_pos hempty]
                exact (pushBuiltDom_failCall_stepGood (S := S) H hA hinv false
                  (j := 2) (by decide) (by have := hempty.1; omega)).1
              · rw [if_neg hempty]
                have hb2 : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayAux ≤ f := by
                  simp only [methodFuelOffset]
                  exact hf
                have hih := ih .arrayAux depth s hinv hpreArr hb2
                simpa [runParserMethodInv] using hih
          · rw [if_neg h5b]
            by_cases hq : b = 0x22
            · rw [if_pos hq]
              exact parseStringCallSpec_stepGood
                (H.parseString_spec s false (H.ops.parseString s false) hinv rfl)
            · rw [if_neg hq]
              by_cases hdash : b = 0x2D
              · rw [if_pos hdash]
                exact parseNumberCallSpec_stepGood
                  (H.parseNumber_spec s (H.ops.parseNumber s) hinv rfl)
              · rw [if_neg hdash]
                by_cases hdig : 0x30 ≤ b ∧ b ≤ 0x39
                · rw [if_pos hdig]
                  exact parseNumberCallSpec_stepGood
                    (H.parseNumber_spec s (H.ops.parseNumber s) hinv rfl)
                · rw [if_neg hdig]
                  by_cases hlit : b = 0x74 ∨ b = 0x66 ∨ b = 0x6E
                  · rw [if_pos hlit]
                    exact literalCallSpec_stepGood
                      (H.parseLiteral_spec s (H.ops.parseLiteral s) hinv hlt rfl)
                  · rw [if_neg hlit]
                    exact parserFailSource_stepGood hinv hi

theorem arrayAuxInv_step_spec {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayAux ≤ f + 1) :
    ParserStepGood S s (parseArrayAuxInv H (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hcont := openState_contFacts (S := S) (s := s) hinv hlt
  have hpre0 : ParserPrefixFacts S s (openState s) := hcont.pre
  have hshape0 : (openState s).n = (openState s).doc.size := by
    rw [hpre0.n_frame, hpre0.doc_frame]
    exact hshape
  have hi0 : (openState s).i ≤ (openState s).n := hpre0.cursor_upper_self
  have hprog0 : s.i < (openState s).i := hcont.cursor_progress
  have hn0 : (openState s).n = s.n := hpre0.n_frame
  have hboundLoop : 2 * ((openState s).n - (openState s).i + 1) +
      methodFuelOffset .arrayLoop ≤ f := by
    simp only [methodFuelOffset]
    omega
  simp only [parseArrayAuxInv]
  by_cases hempty : (openState s).i < (openState s).n ∧
      (openState s).doc[(openState s).i]? = some 0x5D
  · rw [if_pos hempty]
    have hgood := (pushBuiltDom_failCall_stepGood (S := S) H hA hpre0.inv false
      (j := 1) (by decide) (by have := hempty.1; omega)).1
    exact ParserStepGood.of_prefix_facts hgood hpre0
  · rw [if_neg hempty]
    have htry : ParserStepGood S (openState s)
        (tryFailCall (sinkBeginCall false)
          (fun s2 => parseArrayLoopInv H f depth s2) (openState s)) := by
      refine tryFailCall_sinkBegin_stepGood (S := S) (s0 := openState s)
        hpre0.inv (isObject := false)
        (k := fun s2 => parseArrayLoopInv H f depth s2) ?_
      intro s2 hcall
      have hdoc : s2.doc = (openState s).doc := by
        have h := sinkBeginCall_doc false (openState s)
        rw [hcall] at h
        simpa using h
      have hn : s2.n = (openState s).n := by
        have h := sinkBeginCall_n false (openState s)
        rw [hcall] at h
        simpa using h
      have hi : s2.i = (openState s).i := by
        have h := sinkBeginCall_i false (openState s)
        rw [hcall] at h
        simpa using h
      have hinv2 : ParserInv S s2 := by
        have h := (sinkBeginCallInv (S := S) hpre0.inv false).1
        rw [hcall] at h
        simpa using h
      have hshape2 : s2.n = s2.doc.size := by
        rw [hn, hdoc]
        exact hshape0
      have hicur2 : s2.i ≤ s2.n := by
        rw [hi, hn]
        exact hi0
      have hb2 : 2 * (s2.n - s2.i + 1) + methodFuelOffset .arrayLoop ≤ f := by
        rw [hi, hn]
        exact hboundLoop
      have hih := ih .arrayLoop depth s2 hinv2 ⟨hshape2, hicur2⟩ hb2
      simpa [runParserMethodInv] using hih
    exact ParserStepGood.of_prefix_facts htry hpre0

theorem objectAuxInv_step_spec {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .objectAux ≤ f + 1) :
    ParserStepGood S s (parseObjectAuxInv H (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hcont := openState_contFacts (S := S) (s := s) hinv hlt
  have hpre0 : ParserPrefixFacts S s (openState s) := hcont.pre
  have hshape0 : (openState s).n = (openState s).doc.size := by
    rw [hpre0.n_frame, hpre0.doc_frame]
    exact hshape
  have hi0 : (openState s).i ≤ (openState s).n := hpre0.cursor_upper_self
  have hprog0 : s.i < (openState s).i := hcont.cursor_progress
  have hn0 : (openState s).n = s.n := hpre0.n_frame
  have hboundLoop : 2 * ((openState s).n - (openState s).i + 1) +
      methodFuelOffset .objectLoop ≤ f := by
    simp only [methodFuelOffset]
    omega
  simp only [parseObjectAuxInv]
  by_cases hge : (openState s).i ≥ (openState s).n
  · rw [if_pos hge]
    have hgood := parserFailSource_stepGood (S := S) hpre0.inv
      (reason := sinkReasonUnexpectedByte) (offset := (openState s).i) hi0
    exact ParserStepGood.of_prefix_facts hgood hpre0
  · rw [if_neg hge]
    have hlt1 : (openState s).i < (openState s).n := by omega
    by_cases hempty : (openState s).doc[(openState s).i]? = some 0x7D
    · rw [if_pos hempty]
      have hgood := (pushBuiltDom_failCall_stepGood (S := S) H hA hpre0.inv true
        (j := 1) (by decide) (by omega)).1
      exact ParserStepGood.of_prefix_facts hgood hpre0
    · rw [if_neg hempty]
      by_cases hquote : (openState s).doc[(openState s).i]? = some 0x22
      · rw [if_pos hquote]
        have htry : ParserStepGood S (openState s)
            (tryFailCall (sinkBeginCall true)
              (fun s2 => parseObjectLoopInv H f depth s2) (openState s)) := by
          refine tryFailCall_sinkBegin_stepGood (S := S) (s0 := openState s)
            hpre0.inv (isObject := true)
            (k := fun s2 => parseObjectLoopInv H f depth s2) ?_
          intro s2 hcall
          have hdoc : s2.doc = (openState s).doc := by
            have h := sinkBeginCall_doc true (openState s)
            rw [hcall] at h
            simpa using h
          have hn : s2.n = (openState s).n := by
            have h := sinkBeginCall_n true (openState s)
            rw [hcall] at h
            simpa using h
          have hi : s2.i = (openState s).i := by
            have h := sinkBeginCall_i true (openState s)
            rw [hcall] at h
            simpa using h
          have hinv2 : ParserInv S s2 := by
            have h := (sinkBeginCallInv (S := S) hpre0.inv true).1
            rw [hcall] at h
            simpa using h
          have hshape2 : s2.n = s2.doc.size := by
            rw [hn, hdoc]
            exact hshape0
          have hicur2 : s2.i ≤ s2.n := by
            rw [hi, hn]
            exact hi0
          have hb2 : 2 * (s2.n - s2.i + 1) + methodFuelOffset .objectLoop ≤ f := by
            rw [hi, hn]
            exact hboundLoop
          have hih := ih .objectLoop depth s2 hinv2 ⟨hshape2, hicur2⟩ hb2
          simpa [runParserMethodInv] using hih
        exact ParserStepGood.of_prefix_facts htry hpre0
      · rw [if_neg hquote]
        have hgood := parserFailSource_stepGood (S := S) hpre0.inv
          (reason := sinkReasonUnexpectedByte) (offset := (openState s).i) hi0
        exact ParserStepGood.of_prefix_facts hgood hpre0

theorem arrayLoopInv_step_spec {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayLoop ≤ f + 1) :
    ParserStepGood S s (parseArrayLoopInv H (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hf : 2 * (s.n - s.i + 1) ≤ f := by omega
  simp only [parseArrayLoopInv]
  by_cases hge : s.i ≥ s.n
  · rw [if_pos hge]
    exact parserFailSource_stepGood hinv hi
  · rw [if_neg hge]
    have hlt : s.i < s.n := by omega
    cases hb : s.doc[s.i]? with
    | none =>
        dsimp only
        exact parserFailSource_stepGood hinv hi
    | some lead =>
        dsimp only
        change ParserStepGood S s
          (match arrayAfterValueInv H f depth s lead with
           | .ok s1 =>
               match arrayTailChoiceInv H s1 with
               | .cont s2 => parseArrayLoopInv H f depth s2
               | .finish out => out
           | .error s1 e => .error s1 e
           | .outOfFuel s1 => .outOfFuel s1)
        have hafter := arrayAfterValueInv_stepGood (S := S) H hA f depth s ih
          hinv hshape hlt lead hf
        cases hcase : arrayAfterValueInv H f depth s lead with
        | error s1 e =>
            rw [hcase] at hafter
            dsimp only
            simpa only [hcase] using hafter
        | outOfFuel s1 =>
            rw [hcase] at hafter
            exact False.elim hafter.2
        | ok s1 =>
            rw [hcase] at hafter
            dsimp only
            have hval : ParserStepOutcome S s (.ok s1) := hafter.1
            have hvalN : s1.n = s.n := by
              simpa [ScanOutcome.state] using hval.n_frame
            have hvalD : s1.doc = s.doc := by
              simpa [ScanOutcome.state] using hval.doc_frame
            have hvalInv : ParserInv S s1 := by
              simpa [ScanOutcome.state] using hval.inv
            have hshape1 : s1.n = s1.doc.size := by
              rw [hvalN, hvalD]
              exact hshape
            have hi1 : s1.i ≤ s1.n := by
              have hcu : s1.i ≤ s.n := by
                simpa [ScanOutcome.state] using hval.cursor_upper
              rw [hvalN]
              exact hcu
            cases htailCase : arrayTailChoiceInv H s1 with
            | finish out =>
                dsimp only
                have hspec := arrayTailChoiceInv_spec H hvalInv
                rw [htailCase] at hspec
                change ParserStepOutcome S s1 out ∧
                  ParserOutcomeNotOutOfFuel out at hspec
                have hstep := hval.trans_ok hspec.1
                refine ⟨?_, ?_⟩
                · simpa only [hcase, htailCase] using hstep
                · simpa only [hcase, htailCase] using hspec.2
            | cont s2 =>
                dsimp only
                have hspec := arrayTailChoiceInv_spec H hvalInv
                rw [htailCase] at hspec
                change ParserContFacts S s1 s2 ∧ True at hspec
                have hcont : ParserContFacts S s1 s2 := hspec.1
                have hshape2 : s2.n = s2.doc.size := by
                  have hn2 : s2.n = s1.n := hcont.pre.n_frame
                  have hd2 : s2.doc = s1.doc := hcont.pre.doc_frame
                  rw [hn2, hd2]
                  exact hshape1
                have hi2 : s2.i ≤ s2.n := hcont.pre.cursor_upper_self
                have hprog : s.i < s2.i :=
                  Nat.lt_trans (hval.cursor_ok s1 rfl) hcont.cursor_progress
                have hn2s : s2.n = s.n := hcont.pre.n_frame.trans hvalN
                have hb2 : 2 * (s2.n - s2.i + 1) +
                    methodFuelOffset .arrayLoop ≤ f := by
                  simp only [methodFuelOffset]
                  omega
                have hrec := ih .arrayLoop depth s2 hcont.pre.inv
                  ⟨hshape2, hi2⟩ hb2
                have hrecStep : ParserStepOutcome S s2
                    (parseArrayLoopInv H f depth s2) := by
                  simpa [runParserMethodInv] using hrec.1
                have hrecNot : ParserOutcomeNotOutOfFuel
                    (parseArrayLoopInv H f depth s2) := by
                  simpa [runParserMethodInv] using hrec.2
                have hrecFrom : ParserStepOutcome S s1
                    (parseArrayLoopInv H f depth s2) :=
                  hrecStep.of_prefix_facts hcont.pre
                have hfinal : ParserStepOutcome S s
                    (parseArrayLoopInv H f depth s2) :=
                  hval.trans_ok hrecFrom
                refine ⟨?_, ?_⟩
                · simpa only [hcase, htailCase] using hfinal
                · simpa only [hcase, htailCase] using hrecNot

theorem objectLoopInv_step_spec {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (f depth : Nat) (s : ParserState)
    (ih : ParserStepIH S H f) (hinv : ParserInv S s)
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .objectLoop ≤ f + 1) :
    ParserStepGood S s (parseObjectLoopInv H (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hf : 2 * (s.n - s.i + 1) ≤ f := by omega
  simp only [parseObjectLoopInv]
  have hkeyGood := parseObjectKeyInv_stepGood (S := S) H hA hinv
  cases hk : parseObjectKeyInv H s with
  | error s1 e =>
      rw [hk] at hkeyGood
      dsimp only
      exact hkeyGood
  | outOfFuel s1 =>
      rw [hk] at hkeyGood
      exact False.elim hkeyGood.2
  | ok s_key =>
      rw [hk] at hkeyGood
      dsimp only
      have hkeyStep : ParserStepOutcome S s (.ok s_key) := hkeyGood.1
      have hkeyN : s_key.n = s.n := by
        simpa [ScanOutcome.state] using hkeyStep.n_frame
      have hkeyD : s_key.doc = s.doc := by
        simpa [ScanOutcome.state] using hkeyStep.doc_frame
      have hkeyInv : ParserInv S s_key := by
        simpa [ScanOutcome.state] using hkeyStep.inv
      have hshapeKey : s_key.n = s_key.doc.size := by
        rw [hkeyN, hkeyD]
        exact hinv.docShape
      have hiKey : s_key.i ≤ s_key.n := by
        have hcu : s_key.i ≤ s.n := hkeyStep.cursor_upper
        rw [hkeyN]
        exact hcu
      have hcolGood := parseObjectColon_stepGood (S := S) hkeyInv
      cases hc : parseObjectColon s_key with
      | error s1 e =>
          rw [hc] at hcolGood
          dsimp only
          have hfinal : ParserStepGood S s (.error s1 e) :=
            ⟨hkeyStep.trans_ok hcolGood.1, hcolGood.2⟩
          simpa only [hk, hc] using hfinal
      | outOfFuel s1 =>
          rw [hc] at hcolGood
          exact False.elim hcolGood.2
      | ok s_colon =>
          rw [hc] at hcolGood
          dsimp only
          have hvalColon : ParserStepOutcome S s (.ok s_colon) :=
            hkeyStep.trans_ok hcolGood.1
          have hvalColonN : s_colon.n = s.n := by
            simpa [ScanOutcome.state] using hvalColon.n_frame
          have hvalColonD : s_colon.doc = s.doc := by
            simpa [ScanOutcome.state] using hvalColon.doc_frame
          have hvalColonInv : ParserInv S s_colon := by
            simpa [ScanOutcome.state] using hvalColon.inv
          have hpreWS : ParserPrefixFacts S s_colon (parserSkipWs s_colon) :=
            parserSkipWs_prefixFacts (S := S) hvalColonInv
          have hshapeColon : s_colon.n = s_colon.doc.size := by
            rw [hvalColonN, hvalColonD]
            exact hinv.docShape
          have hshapeWS : (parserSkipWs s_colon).n =
              (parserSkipWs s_colon).doc.size := by
            rw [hpreWS.n_frame, hpreWS.doc_frame]
            exact hshapeColon
          have hiWS : (parserSkipWs s_colon).i ≤
              (parserSkipWs s_colon).n := hpreWS.cursor_upper_self
          have liftWS : ∀ {r : ScanOutcome ParserState},
              ParserStepGood S (parserSkipWs s_colon) r →
                ParserStepGood S s r := by
            intro r h
            have h1 : ParserStepGood S s_colon r :=
              ParserStepGood.of_prefix_facts h hpreWS
            exact ParserStepGood.trans_ok hvalColon h1
          by_cases hge : (parserSkipWs s_colon).i ≥
              (parserSkipWs s_colon).n
          · rw [if_pos hge]
            have hgood := parserFailSource_stepGood (S := S) hpreWS.inv
              (reason := sinkReasonUnexpectedByte)
              (offset := (parserSkipWs s_colon).i) hiWS
            have hfinal := liftWS hgood
            simpa only [hk, hc] using hfinal
          · rw [if_neg hge]
            have hltW : (parserSkipWs s_colon).i <
                (parserSkipWs s_colon).n := by omega
            cases hb : (parserSkipWs s_colon).doc[(parserSkipWs s_colon).i]? with
            | none =>
                dsimp only
                have hgood := parserFailSource_stepGood (S := S) hpreWS.inv
                  (reason := sinkReasonUnexpectedByte)
                  (offset := (parserSkipWs s_colon).i) hiWS
                have hfinal := liftWS hgood
                simpa only [hk, hc] using hfinal
            | some lead =>
                dsimp only
                change ParserStepGood S s
                  (match objectAfterValueInv H f depth
                      (parserSkipWs s_colon) lead with
                   | .ok s1 =>
                       match objectTailChoiceInv H s1 with
                       | .cont s2 => parseObjectLoopInv H f depth s2
                       | .finish out => out
                   | .error s1 e => .error s1 e
                   | .outOfFuel s1 => .outOfFuel s1)
                have hprogWS : s.i < (parserSkipWs s_colon).i := by
                  have h1 : s.i < s_colon.i := hvalColon.cursor_ok s_colon rfl
                  have h2 : s_colon.i ≤ (parserSkipWs s_colon).i :=
                    hpreWS.cursor_lower
                  exact Nat.lt_of_lt_of_le h1 h2
                have hnWS : (parserSkipWs s_colon).n = s.n :=
                  hpreWS.n_frame.trans hvalColonN
                have hfWS : 2 * ((parserSkipWs s_colon).n -
                    (parserSkipWs s_colon).i + 1) ≤ f := by
                  omega
                have hafter := objectAfterValueInv_stepGood (S := S) H hA f depth
                  (parserSkipWs s_colon) ih hpreWS.inv hshapeWS hltW lead hfWS
                cases hcase : objectAfterValueInv H f depth
                    (parserSkipWs s_colon) lead with
                | error s1 e =>
                    rw [hcase] at hafter
                    dsimp only
                    have hfinal := liftWS hafter
                    simpa only [hcase] using hfinal
                | outOfFuel s1 =>
                    rw [hcase] at hafter
                    exact False.elim hafter.2
                | ok s1 =>
                    rw [hcase] at hafter
                    dsimp only
                    have hval : ParserStepOutcome S (parserSkipWs s_colon) (.ok s1) :=
                      hafter.1
                    have hvalN : s1.n = (parserSkipWs s_colon).n := by
                      simpa [ScanOutcome.state] using hval.n_frame
                    have hvalD : s1.doc = (parserSkipWs s_colon).doc := by
                      simpa [ScanOutcome.state] using hval.doc_frame
                    have hvalInv : ParserInv S s1 := by
                      simpa [ScanOutcome.state] using hval.inv
                    have hshape1 : s1.n = s1.doc.size := by
                      rw [hvalN, hvalD]
                      exact hshapeWS
                    have hi1 : s1.i ≤ s1.n := by
                      have hcu : s1.i ≤ (parserSkipWs s_colon).n := by
                        simpa [ScanOutcome.state] using hval.cursor_upper
                      rw [hvalN]
                      exact hcu
                    cases htailCase : objectTailChoiceInv H s1 with
                    | finish out =>
                        dsimp only
                        have hspec := objectTailChoiceInv_spec H hvalInv
                        rw [htailCase] at hspec
                        change ParserStepOutcome S s1 out ∧
                          ParserOutcomeNotOutOfFuel out at hspec
                        have hstepWS : ParserStepOutcome S (parserSkipWs s_colon) out :=
                          hval.trans_ok hspec.1
                        have hfinal := liftWS ⟨hstepWS, hspec.2⟩
                        simpa only [hcase, htailCase] using hfinal
                    | cont s2 =>
                        dsimp only
                        have hspec := objectTailChoiceInv_spec H hvalInv
                        rw [htailCase] at hspec
                        change ParserContFacts S s1 s2 ∧ True at hspec
                        have hcont : ParserContFacts S s1 s2 := hspec.1
                        have hshape2 : s2.n = s2.doc.size := by
                          have hn2 : s2.n = s1.n := hcont.pre.n_frame
                          have hd2 : s2.doc = s1.doc := hcont.pre.doc_frame
                          rw [hn2, hd2]
                          exact hshape1
                        have hi2 : s2.i ≤ s2.n := hcont.pre.cursor_upper_self
                        have hprog2 : (parserSkipWs s_colon).i < s2.i :=
                          Nat.lt_trans (hval.cursor_ok s1 rfl)
                            hcont.cursor_progress
                        have hn2s : s2.n = (parserSkipWs s_colon).n :=
                          hcont.pre.n_frame.trans hvalN
                        have hb2 : 2 * (s2.n - s2.i + 1) +
                            methodFuelOffset .objectLoop ≤ f := by
                          simp only [methodFuelOffset]
                          omega
                        have hrec := ih .objectLoop depth s2 hcont.pre.inv
                          ⟨hshape2, hi2⟩ hb2
                        have hrecStep : ParserStepOutcome S s2
                            (parseObjectLoopInv H f depth s2) := by
                          simpa [runParserMethodInv] using hrec.1
                        have hrecNot : ParserOutcomeNotOutOfFuel
                            (parseObjectLoopInv H f depth s2) := by
                          simpa [runParserMethodInv] using hrec.2
                        have hrecFrom : ParserStepOutcome S s1
                            (parseObjectLoopInv H f depth s2) :=
                          hrecStep.of_prefix_facts hcont.pre
                        have hstepWS : ParserStepOutcome S (parserSkipWs s_colon)
                            (parseObjectLoopInv H f depth s2) :=
                          hval.trans_ok hrecFrom
                        have hfinal := liftWS ⟨hstepWS, hrecNot⟩
                        simpa only [hcase, htailCase] using hfinal

theorem runParserMethodInv_spec {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) :
    ∀ (fuel : Nat) (m : ParserMethod) (depth : Nat) (s : ParserState),
      ParserInv S s →
      methodPreInv m s →
      2 * (s.n - s.i + 1) + methodFuelOffset m ≤ fuel →
      ParserStepGood S s (runParserMethodInv m H fuel depth s) := by
  intro fuel
  induction fuel with
  | zero =>
      intro m depth s hinv hpre hbound
      rcases hpre with ⟨hshape, hcur⟩
      have hi : s.i ≤ s.n := by
        cases m with
        | valueHere => exact hcur
        | arrayAux => omega
        | arrayLoop => exact hcur
        | objectAux => omega
        | objectLoop => exact hcur
      have hpos : 0 < s.n - s.i + 1 := by omega
      exfalso
      cases m <;> simp only [methodFuelOffset] at hbound <;> omega
  | succ f ih =>
      intro m depth s hinv hpre hbound
      rcases hpre with ⟨hshape, hcur⟩
      cases m with
      | valueHere =>
          have hres := valueHereInv_step_spec (S := S) H hA f depth s ih
            hinv hshape hcur hbound
          simpa [runParserMethodInv] using hres
      | arrayAux =>
          have hres := arrayAuxInv_step_spec (S := S) H hA f depth s ih
            hinv hshape hcur hbound
          simpa [runParserMethodInv] using hres
      | arrayLoop =>
          have hres := arrayLoopInv_step_spec (S := S) H hA f depth s ih
            hinv hshape hcur hbound
          simpa [runParserMethodInv] using hres
      | objectAux =>
          have hres := objectAuxInv_step_spec (S := S) H hA f depth s ih
            hinv hshape hcur hbound
          simpa [runParserMethodInv] using hres
      | objectLoop =>
          have hres := objectLoopInv_step_spec (S := S) H hA f depth s ih
            hinv hshape hcur hbound
          simpa [runParserMethodInv] using hres

/-! ## Public method contracts -/

theorem parseValueHereSourceInv_contract {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (depth : Nat) {s : ParserState}
    (hinv : ParserInv S s) :
    ParserComposedMethodOutcome S s (parseValueHereSourceInv H depth s) := by
  have hpre : methodPreInv .valueHere s := ⟨hinv.docShape, hinv.cursorBound⟩
  have hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .valueHere ≤
      2 * (s.n - s.i + 1) + 1 := by
    simp [methodFuelOffset]
  have hgood := runParserMethodInv_spec (S := S) H hA
    (2 * (s.n - s.i + 1) + 1) .valueHere depth s hinv hpre hbound
  have hres : ParserStepGood S s (parseValueHereSourceInv H depth s) := by
    simpa [parseValueHereSourceInv, runParserMethodInv] using hgood
  exact hres.toComposedMethod

theorem parseArraySourceInv_contract {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (depth : Nat) {s : ParserState}
    (hinv : ParserInv S s) (hlt : s.i < s.n) :
    ParserComposedMethodOutcome S s (parseArraySourceInv H depth s) := by
  have hpre : methodPreInv .arrayAux s := ⟨hinv.docShape, hlt⟩
  have hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayAux ≤
      2 * (s.n - s.i + 1) := by
    simp [methodFuelOffset]
  have hgood := runParserMethodInv_spec (S := S) H hA
    (2 * (s.n - s.i + 1)) .arrayAux depth s hinv hpre hbound
  have hres : ParserStepGood S s (parseArraySourceInv H depth s) := by
    simpa [parseArraySourceInv, runParserMethodInv] using hgood
  exact hres.toComposedMethod

theorem parseObjectSourceInv_contract {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) (depth : Nat) {s : ParserState}
    (hinv : ParserInv S s) (hlt : s.i < s.n) :
    ParserComposedMethodOutcome S s (parseObjectSourceInv H depth s) := by
  have hpre : methodPreInv .objectAux s := ⟨hinv.docShape, hlt⟩
  have hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .objectAux ≤
      2 * (s.n - s.i + 1) := by
    simp [methodFuelOffset]
  have hgood := runParserMethodInv_spec (S := S) H hA
    (2 * (s.n - s.i + 1)) .objectAux depth s hinv hpre hbound
  have hres : ParserStepGood S s (parseObjectSourceInv H depth s) := by
    simpa [parseObjectSourceInv, runParserMethodInv] using hgood
  exact hres.toComposedMethod

theorem parserRunInitInv_parserInv {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    ParserInv S (parserRunInitInv s) ∧
    (parserRunInitInv s).doc = s.doc ∧
    (parserRunInitInv s).n = s.n ∧
    (parserRunInitInv s).refusal = s.refusal ∧
    (parserRunInitInv s).sawHigh = s.sawHigh ∧
    (parserRunInitInv s).cacheOn = parserCacheUsable s ∧
    (parserRunInitInv s).keyCache = keyCacheBegin s.keyCache s.n ∧
    s.i ≤ (parserRunInitInv s).i ∧
    (parserRunInitInv s).i ≤ s.n ∧
    (parserRunInitInv s).n = (parserRunInitInv s).doc.size := by
  let s1 : ParserState := { s with cacheOn := parserCacheUsable s }
  let s2 : ParserState :=
    { s1 with keyCache := keyCacheBegin s1.keyCache s1.n }
  unfold parserRunInitInv
  change ParserInv S (parserSkipWs s2) ∧
    (parserSkipWs s2).doc = s.doc ∧
    (parserSkipWs s2).n = s.n ∧
    (parserSkipWs s2).refusal = s.refusal ∧
    (parserSkipWs s2).sawHigh = s.sawHigh ∧
    (parserSkipWs s2).cacheOn = parserCacheUsable s ∧
    (parserSkipWs s2).keyCache = keyCacheBegin s.keyCache s.n ∧
    s.i ≤ (parserSkipWs s2).i ∧
    (parserSkipWs s2).i ≤ s.n ∧
    (parserSkipWs s2).n = (parserSkipWs s2).doc.size
  have hkcInv : ParserInv S (keyCacheBeginInv s) :=
    (keyCacheBeginInv_contract (S := S) hinv).1
  have hEq : s2 = { keyCacheBeginInv s with cacheOn := parserCacheUsable s } :=
    rfl
  have hinv2 : ParserInv S s2 := by
    rw [hEq]
    exact ParserInv.set_cacheOn hkcInv (parserCacheUsable s)
  obtain ⟨hinvOut, hsaw, href, hiGe, hiLe, hdoc, hn, hco⟩ :=
    parserSkipWsInv (S := S) hinv2
  have hsawEq : (parserSkipWs s2).sawHigh = s2.sawHigh := hsaw
  have hkeyOut : (parserSkipWs s2).keyCache = s2.keyCache :=
    (parserSkipWs_frame s2).2.2.2.2.2.2.2
  have hs2doc : s2.doc = s.doc := rfl
  have hs2n : s2.n = s.n := rfl
  have hs2i : s2.i = s.i := rfl
  have hs2ref : s2.refusal = s.refusal := rfl
  have hs2saw : s2.sawHigh = s.sawHigh := rfl
  have hs2co : s2.cacheOn = parserCacheUsable s := rfl
  have hs2kc : s2.keyCache = keyCacheBegin s.keyCache s.n := rfl
  refine ⟨hinvOut, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdoc.trans hs2doc
  · exact hn.trans hs2n
  · exact href.trans hs2ref
  · exact hsawEq.trans hs2saw
  · exact hco.trans hs2co
  · exact hkeyOut.trans hs2kc
  · rw [← hs2i]
    exact hiGe
  · exact hs2n ▸ hiLe
  · exact hinvOut.docShape

/-! ## Run outcome and run contract -/

/-- The composed outcome of `Parser.run`: the controller starts from an
arbitrary parser state, initializes `cache_on` to `parserCacheUsable s`, and on
success consumes the whole document so the cursor equals `s.n`. -/
structure ParserRunComposedOutcome (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop where
  doc_frame : r.state.doc = s.doc
  n_frame : r.state.n = s.n
  cacheOn_frame : r.state.cacheOn = parserCacheUsable s
  cursor_lower : s.i ≤ r.state.i
  cursor_upper : r.state.i ≤ s.n
  inv : ParserInv S r.state
  refusal_thread : ParserRefusalThread s r
  sawHigh_mono : ParserSawHighMonotone s r.state
  cursor_ok : ∀ t, r = .ok t → s.i < t.i
  cursor_success : ∀ t, r = .ok t → t.i = s.n

theorem parserRunSourceInv_valueHere_contract {S : Singletons}
    (H : ParserInvOps S) (hA : H.A.Admissible) {s : ParserState}
    (hinv : ParserInv S s) :
    ParserComposedMethodOutcome S (parserRunInitInv s)
      (parseValueHereSourceInv H 0 (parserRunInitInv s)) :=
  parseValueHereSourceInv_contract H hA 0
    (parserRunInitInv_parserInv (S := S) hinv).1

theorem parserRunSourceInv_trailing_data_error {S : Singletons}
    (H : ParserInvOps S) {s s4 : ParserState}
    (hstep : parseValueHereSourceInv H 0 (parserRunInitInv s) = .ok s4)
    (htrail : (parserSkipWs s4).i < (parserSkipWs s4).n) :
    parserRunSourceInv H s =
      .error
        { parserSkipWs s4 with
          refusal :=
            { reason := sinkReasonTrailingData,
              offset := (parserSkipWs s4).i, depth := false } }
        .refused := by
  unfold parserRunSourceInv
  dsimp only
  rw [hstep]
  dsimp only
  unfold returnErrorOutcome parserFailSource
  rw [if_pos htrail]

theorem parserRunSourceInv_ok_of_value_ok {S : Singletons}
    (H : ParserInvOps S) {s s4 : ParserState}
    (hstep : parseValueHereSourceInv H 0 (parserRunInitInv s) = .ok s4)
    (hnotrail : ¬ (parserSkipWs s4).i < (parserSkipWs s4).n) :
    parserRunSourceInv H s = .ok (parserSkipWs s4) := by
  unfold parserRunSourceInv
  dsimp only
  rw [hstep]
  dsimp only
  rw [if_neg hnotrail]

theorem parserRunSourceInv_contract {S : Singletons} (H : ParserInvOps S)
    (hA : H.A.Admissible) {s : ParserState} (hinv : ParserInv S s) :
    ParserRunComposedOutcome S s (parserRunSourceInv H s) ∧
    (∀ t, parserRunSourceInv H s = .ok t →
      t.cacheOn = parserCacheUsable s ∧ t.i = s.n ∧
        t.refusal = s.refusal) ∧
    (∀ t e, parserRunSourceInv H s = .error t e →
      t.cacheOn = parserCacheUsable s ∧
        (e ≠ .refused → t.refusal = s.refusal)) ∧
    ParserOutcomeNotOutOfFuel (parserRunSourceInv H s) := by
  obtain ⟨hinv3, hd3, hn3, href3, hsh3, hco3, hkc3, hle3, hle3n,
    hshape3⟩ := parserRunInitInv_parserInv (S := S) hinv
  have hvalComp := parseValueHereSourceInv_contract (S := S) H hA 0 hinv3
  obtain ⟨hcomp3, hprog3⟩ := hvalComp
  unfold parserRunSourceInv
  dsimp only
  cases hval : parseValueHereSourceInv H 0 (parserRunInitInv s) with
  | error s4 e =>
      rw [hval] at hcomp3
      dsimp only
      have hd4 : s4.doc = s.doc := hcomp3.doc_frame.trans hd3
      have hn4 : s4.n = s.n := hcomp3.n_frame.trans hn3
      have hco4 : s4.cacheOn = parserCacheUsable s :=
        hcomp3.cacheOn_frame.trans hco3
      have hlo4 : s.i ≤ s4.i := Nat.le_trans hle3 hcomp3.cursor_lower
      have hhi4 : s4.i ≤ s.n := by
        have hcu := hcomp3.cursor_upper
        simp only [ScanOutcome.state] at hcu
        rw [hn3] at hcu
        exact hcu
      have hrel4 : ParserRefusalThread s (.error s4 e) :=
        ParserRefusalThread.of_refusal_eq href3 hcomp3.refusal_thread
      have hmono4 : ParserSawHighMonotone s s4 := by
        intro hs
        have hs3 : (parserRunInitInv s).sawHigh = true := by
          rw [hsh3]
          exact hs
        simpa [ScanOutcome.state] using hcomp3.sawHigh_mono hs3
      have hout : ParserRunComposedOutcome S s (.error s4 e) :=
        { doc_frame := hd4
          n_frame := hn4
          cacheOn_frame := hco4
          cursor_lower := hlo4
          cursor_upper := hhi4
          inv := hcomp3.inv
          refusal_thread := hrel4
          sawHigh_mono := hmono4
          cursor_ok := by
            intro t ht
            cases ht
          cursor_success := by
            intro t ht
            cases ht }
      refine ⟨hout, ?_, ?_, trivial⟩
      · intro t ht
        cases ht
      · intro t e' ht
        injection ht with htState htErr
        rw [← htState, ← htErr]
        refine ⟨hco4, ?_⟩
        intro hne
        exact ParserRefusalThread.error_eq hne hrel4
  | outOfFuel s4 =>
      rw [hval] at hcomp3
      exact False.elim hcomp3.outOfFuel_false
  | ok s4 =>
      rw [hval] at hcomp3
      dsimp only
      have hd4 : s4.doc = s.doc := hcomp3.doc_frame.trans hd3
      have hn4 : s4.n = s.n := hcomp3.n_frame.trans hn3
      have hco4 : s4.cacheOn = parserCacheUsable s :=
        hcomp3.cacheOn_frame.trans hco3
      have hinv4 : ParserInv S s4 := hcomp3.inv
      have hlo4 : s.i ≤ s4.i := Nat.le_trans hle3 hcomp3.cursor_lower
      have hhi4 : s4.i ≤ s.n := by
        have hcu := hcomp3.cursor_upper
        simp only [ScanOutcome.state] at hcu
        rw [hn3] at hcu
        exact hcu
      have hrel4 : s4.refusal = s.refusal := by
        have href : s4.refusal = (parserRunInitInv s).refusal :=
          ParserComposedOutcome.refusal_ok hcomp3
        exact href.trans href3
      have hprogVal : (parserRunInitInv s).i < s4.i := hprog3 s4 hval
      let s5 := parserSkipWs s4
      have hpreWS : ParserPrefixFacts S s4 s5 :=
        parserSkipWs_prefixFacts (S := S) hinv4
      have hdoc5 : s5.doc = s.doc := hpreWS.doc_frame.trans hd4
      have hn5 : s5.n = s.n := hpreWS.n_frame.trans hn4
      have hco5 : s5.cacheOn = parserCacheUsable s :=
        hpreWS.cacheOn_frame.trans hco4
      have hlo5 : s.i ≤ s5.i := Nat.le_trans hlo4 hpreWS.cursor_lower
      have hle5 : s5.i ≤ s5.n := hpreWS.cursor_upper_self
      have hhi5 : s5.i ≤ s.n := by
        rw [← hn5]
        exact hle5
      have hrel5 : s5.refusal = s.refusal :=
        hpreWS.refusal_frame.trans hrel4
      have hstrict5 : s.i < s5.i :=
        Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hle3 hprogVal)
          hpreWS.cursor_lower
      have hmono5 : ParserSawHighMonotone s s5 := by
        intro hs
        have hs3 : (parserRunInitInv s).sawHigh = true := by
          rw [hsh3]
          exact hs
        have hs4 := hcomp3.sawHigh_mono hs3
        show s5.sawHigh = true
        rw [hpreWS.sawHigh_frame]
        simpa [ScanOutcome.state] using hs4
      by_cases htrail : (parserSkipWs s4).i < (parserSkipWs s4).n
      · simp only [if_pos htrail]
        dsimp only [returnErrorOutcome, parserFailSource]
        let s_trail : ParserState :=
          { s5 with
            refusal :=
              { reason := sinkReasonTrailingData,
                offset := s5.i, depth := false } }
        have hwfTrail : ParserRefusalWellFormed s_trail := by
          refine ⟨?_, ?_⟩
          · show s5.i ≤ s5.n
            exact hle5
          · intro hd
            cases hd
        have hinvTrail : ParserInv S s_trail :=
          ParserInv.set_refusal (S := S) (s := s5) hpreWS.inv
            (r := { reason := sinkReasonTrailingData,
                    offset := s5.i, depth := false })
            hwfTrail
        have hdocT : s_trail.doc = s.doc := by
          show s5.doc = s.doc
          exact hdoc5
        have hnT : s_trail.n = s.n := by
          show s5.n = s.n
          exact hn5
        have hcoT : s_trail.cacheOn = parserCacheUsable s := by
          show s5.cacheOn = parserCacheUsable s
          exact hco5
        have hout : ParserRunComposedOutcome S s
            (.error s_trail .refused) :=
          { doc_frame := hdocT
            n_frame := hnT
            cacheOn_frame := hcoT
            cursor_lower := by
              show s.i ≤ s5.i
              exact hlo5
            cursor_upper := by
              show s5.i ≤ s.n
              exact hhi5
            inv := hinvTrail
            refusal_thread := hwfTrail
            sawHigh_mono := by
              intro hs
              show s_trail.sawHigh = true
              exact hmono5 hs
            cursor_ok := by
              intro t ht
              cases ht
            cursor_success := by
              intro t ht
              cases ht }
        refine ⟨hout, ?_, ?_, trivial⟩
        · intro t ht
          cases ht
        · intro t e' ht
          injection ht with htState htErr
          rw [← htState, ← htErr]
          refine ⟨hcoT, ?_⟩
          intro hne
          exact absurd rfl hne
      · simp only [if_neg htrail]
        have hsucc : s5.i = s.n :=
          (Nat.le_antisymm hle5 (Nat.le_of_not_lt htrail)).trans hn5
        have hout : ParserRunComposedOutcome S s (.ok s5) :=
          { doc_frame := hdoc5
            n_frame := hn5
            cacheOn_frame := hco5
            cursor_lower := hlo5
            cursor_upper := hhi5
            inv := hpreWS.inv
            refusal_thread := hrel5
            sawHigh_mono := hmono5
            cursor_ok := by
              intro t ht
              injection ht with hEq
              rw [← hEq]
              exact hstrict5
            cursor_success := by
              intro t ht
              injection ht with hEq
              rw [← hEq]
              exact hsucc }
        refine ⟨hout, ?_, ?_, trivial⟩
        · intro t ht
          injection ht with hEq
          rw [← hEq]
          exact ⟨hco5, hsucc, hrel5⟩
        · intro t e' ht
          cases ht

end Zjson.ParserProof.FusedRefinement
