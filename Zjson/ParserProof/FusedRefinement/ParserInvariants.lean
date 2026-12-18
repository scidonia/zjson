/-
Parser-state invariants, refusal threading, and composed-outcome facts for
the fused parser refinement.

The refusal hypotheses are the source-level shape: the recorded offset lies
inside the document bound, and a depth refusal carries the depth-exceeded
reason code.  Reason-code bounds are intentionally left out here because the
recursion theorem only needs the offset and depth-reason facts.
-/
import Zjson.ParserProof.FusedRefinement.ParserSinkContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Refusal well-formedness -/

/-- A refusal record is well formed when its offset stays inside the document
bound and a depth refusal carries the depth-exceeded reason constant. -/
def ParserRefusalWellFormed (s : ParserState) : Prop :=
  s.refusal.offset ≤ s.n ∧
    (s.refusal.depth = true → s.refusal.reason = sinkReasonDepthExceeded)

theorem ParserRefusalWellFormed.offset_le {s : ParserState}
    (h : ParserRefusalWellFormed s) : s.refusal.offset ≤ s.n := h.1

theorem ParserRefusalWellFormed.depth_reason {s : ParserState}
    (h : ParserRefusalWellFormed s) :
    s.refusal.depth = true → s.refusal.reason = sinkReasonDepthExceeded := h.2

/-! ## Refusal threading through a method outcome -/

/-- How the refusal record is threaded through a parser method call: an `.ok`
outcome preserves the record, a `Refused` error produces a well-formed
refusal, any other error preserves the record (the source only returns the
carried error), and `.outOfFuel` is excluded. -/
def ParserRefusalThread (s : ParserState) (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok t => t.refusal = s.refusal
  | .error t .refused =>
      t.refusal.offset ≤ t.n ∧
        (t.refusal.depth = true → t.refusal.reason = sinkReasonDepthExceeded)
  | .error t _ => t.refusal = s.refusal
  | .outOfFuel _ => False

theorem ParserRefusalThread.ok_iff {s t : ParserState} :
    ParserRefusalThread s (.ok t) ↔ t.refusal = s.refusal := Iff.rfl

theorem ParserRefusalThread.error_refused_iff {s t : ParserState} :
    ParserRefusalThread s (.error t .refused) ↔
      (t.refusal.offset ≤ t.n ∧
        (t.refusal.depth = true → t.refusal.reason = sinkReasonDepthExceeded)) :=
  Iff.rfl

theorem ParserRefusalThread.error_refused_wellFormed {s t : ParserState}
    (h : ParserRefusalThread s (.error t .refused)) :
    ParserRefusalWellFormed t := h

theorem ParserRefusalThread.error_eq {s t : ParserState} {e : ScanError}
    (hne : e ≠ .refused) (h : ParserRefusalThread s (.error t e)) :
    t.refusal = s.refusal := by
  cases e with
  | pyError => exact h
  | noMemory => exact h
  | badTape => exact h
  | refused => exact absurd rfl hne
  | other err => exact h

theorem ParserRefusalThread.outOfFuel_false {s t : ParserState}
    (h : ParserRefusalThread s (.outOfFuel t)) : False := h

theorem ParserRefusalThread.of_ok {s t : ParserState}
    (h : t.refusal = s.refusal) : ParserRefusalThread s (.ok t) := h

theorem ParserRefusalThread.of_error_refused {s t : ParserState}
    (h : ParserRefusalWellFormed t) :
    ParserRefusalThread s (.error t .refused) := h

theorem ParserRefusalThread.of_error {s t : ParserState} {e : ScanError}
    (hne : e ≠ .refused) (h : t.refusal = s.refusal) :
    ParserRefusalThread s (.error t e) := by
  cases e with
  | pyError => exact h
  | noMemory => exact h
  | badTape => exact h
  | refused => exact absurd rfl hne
  | other err => exact h

/-- Threading through an `.ok` step followed by another threaded outcome. -/
theorem ParserRefusalThread.trans_ok {s t : ParserState}
    {r : ScanOutcome ParserState}
    (h1 : ParserRefusalThread s (.ok t))
    (h2 : ParserRefusalThread t r) :
    ParserRefusalThread s r := by
  have hs : t.refusal = s.refusal := h1
  cases r with
  | ok u =>
      have h2' : u.refusal = t.refusal := h2
      exact Eq.trans h2' hs
  | error u e =>
      cases e with
      | pyError =>
          have h2' : u.refusal = t.refusal := h2
          exact Eq.trans h2' hs
      | noMemory =>
          have h2' : u.refusal = t.refusal := h2
          exact Eq.trans h2' hs
      | badTape =>
          have h2' : u.refusal = t.refusal := h2
          exact Eq.trans h2' hs
      | refused => exact h2
      | other err =>
          have h2' : u.refusal = t.refusal := h2
          exact Eq.trans h2' hs
  | outOfFuel u => exact h2

/-! ## `sawHigh` and key-cache frame relations -/

/-- `saw_high` never returns from `true` to `false`. -/
def ParserSawHighMonotone (s t : ParserState) : Prop :=
  s.sawHigh = true → t.sawHigh = true

/-- `saw_high` is left unchanged. -/
def ParserSawHighFrame (s t : ParserState) : Prop :=
  t.sawHigh = s.sawHigh

theorem ParserSawHighMonotone.refl (s : ParserState) :
    ParserSawHighMonotone s s := fun h => h

theorem ParserSawHighMonotone.trans {a b c : ParserState}
    (h1 : ParserSawHighMonotone a b) (h2 : ParserSawHighMonotone b c) :
    ParserSawHighMonotone a c := fun h => h2 (h1 h)

theorem ParserSawHighFrame.of_eq {s t : ParserState}
    (h : t.sawHigh = s.sawHigh) : ParserSawHighFrame s t := h

theorem ParserSawHighFrame.symm {s t : ParserState}
    (h : ParserSawHighFrame s t) : ParserSawHighFrame t s := by
  show s.sawHigh = t.sawHigh
  exact Eq.symm h

theorem ParserSawHighFrame.monotone {s t : ParserState}
    (h : ParserSawHighFrame s t) : ParserSawHighMonotone s t := by
  intro hs
  rw [h]
  exact hs

/-- The key-cache effect of a parser method: when the method does not touch
the key cache (`cacheKeys = false`) the cache is unchanged; when it does
(`cacheKeys = true`) the torn-down flag is preserved, a disabled cache stays
disabled, and the single-slot and table lengths are the initial sizes. -/
def ParserKeyCacheFrameOrUpdate (cacheKeys : Bool) (s t : ParserState) : Prop :=
  match cacheKeys with
  | false => t.keyCache = s.keyCache
  | true =>
      t.keyCache.tornDown = s.keyCache.tornDown ∧
        (s.keyCache.enabled = false → t.keyCache.enabled = false) ∧
        t.keyCache.single.length = keyCacheSingleLen ∧
        t.keyCache.table.length = keyCacheSlots

theorem ParserKeyCacheFrameOrUpdate.false_eq {s t : ParserState}
    (h : ParserKeyCacheFrameOrUpdate false s t) : t.keyCache = s.keyCache := h

theorem ParserKeyCacheFrameOrUpdate.true_components {s t : ParserState}
    (h : ParserKeyCacheFrameOrUpdate true s t) :
    t.keyCache.tornDown = s.keyCache.tornDown ∧
      (s.keyCache.enabled = false → t.keyCache.enabled = false) ∧
      t.keyCache.single.length = keyCacheSingleLen ∧
      t.keyCache.table.length = keyCacheSlots := h

theorem ParserKeyCacheFrameOrUpdate.true_tornDown {s t : ParserState}
    (h : ParserKeyCacheFrameOrUpdate true s t) :
    t.keyCache.tornDown = s.keyCache.tornDown := h.1

theorem ParserKeyCacheFrameOrUpdate.true_enabled_false {s t : ParserState}
    (h : ParserKeyCacheFrameOrUpdate true s t)
    (hen : s.keyCache.enabled = false) : t.keyCache.enabled = false :=
  h.2.1 hen

theorem ParserKeyCacheFrameOrUpdate.true_single_len {s t : ParserState}
    (h : ParserKeyCacheFrameOrUpdate true s t) :
    t.keyCache.single.length = keyCacheSingleLen := h.2.2.1

theorem ParserKeyCacheFrameOrUpdate.true_table_len {s t : ParserState}
    (h : ParserKeyCacheFrameOrUpdate true s t) :
    t.keyCache.table.length = keyCacheSlots := h.2.2.2

theorem ParserKeyCacheFrameOrUpdate.refl_false (s : ParserState) :
    ParserKeyCacheFrameOrUpdate false s s := rfl

/-! ## Parser-state invariant -/

/-- The parser-state invariant carried through the method semantics:
document shape, cursor bound, refusal well-formedness, the fused DOM
invariant, key-cache validity, and the combined ownership bound for objects
tracked by the sink or by the key cache. -/
structure ParserInv (S : Singletons) (s : ParserState) : Prop where
  docShape : s.n = s.doc.size
  cursorBound : s.i ≤ s.n
  refusalWellFormed : ParserRefusalWellFormed s
  dom : FusedDomInv S s.mem s.snk
  keyCacheValid : KeyCacheValid S s.keyCache s.snk.base.refs.inv
  combinedOwned : ∀ o, s.snk.trackedOccurs o + s.keyCache.ids.occurs o ≤
    s.snk.base.refs.inv.owned.occurs o

theorem ParserInv.cursor_le_doc_size {S : Singletons} {s : ParserState}
    (h : ParserInv S s) : s.i ≤ s.doc.size := by
  rw [← h.docShape]
  exact h.cursorBound

theorem ParserInv.refusal_offset_le {S : Singletons} {s : ParserState}
    (h : ParserInv S s) : s.refusal.offset ≤ s.n :=
  h.refusalWellFormed.offset_le

theorem ParserInv.refusal_depth_reason {S : Singletons} {s : ParserState}
    (h : ParserInv S s) :
    s.refusal.depth = true → s.refusal.reason = sinkReasonDepthExceeded :=
  h.refusalWellFormed.depth_reason

/-- `combinedOwned` in particular bounds the key-cache ids by the owneds that
the sink invariant tracks. -/
theorem ParserInv.keyCache_owned_bound {S : Singletons} {s : ParserState}
    (h : ParserInv S s) :
    ∀ o, s.keyCache.ids.occurs o ≤
      s.snk.base.refs.inv.owned.occurs o := by
  intro o
  have hc := h.combinedOwned o
  omega

theorem ParserInv.keyCache_single_len {S : Singletons} {s : ParserState}
    (h : ParserInv S s) :
    s.keyCache.single.length = keyCacheSingleLen :=
  h.keyCacheValid.single_len

theorem ParserInv.keyCache_table_len {S : Singletons} {s : ParserState}
    (h : ParserInv S s) :
    s.keyCache.table.length = keyCacheSlots :=
  h.keyCacheValid.table_len

/-! ## Composed outcomes -/

/-- The post-state facts produced by any parser method call from a state
satisfying `ParserInv`: control fields are framed, the cursor advances within
the document bound, the invariant holds again, the refusal record is threaded,
and `saw_high` is monotone. -/
structure ParserComposedOutcome (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState) : Prop where
  doc_frame : r.state.doc = s.doc
  n_frame : r.state.n = s.n
  cacheOn_frame : r.state.cacheOn = s.cacheOn
  cursor_lower : s.i ≤ r.state.i
  cursor_upper : r.state.i ≤ s.n
  inv : ParserInv S r.state
  refusal_thread : ParserRefusalThread s r
  sawHigh_mono : ParserSawHighMonotone s r.state

theorem ParserComposedOutcome.state_doc {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState} (h : ParserComposedOutcome S s r) :
    r.state.doc = s.doc := h.doc_frame

theorem ParserComposedOutcome.state_n {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState} (h : ParserComposedOutcome S s r) :
    r.state.n = s.n := h.n_frame

theorem ParserComposedOutcome.state_cacheOn {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState} (h : ParserComposedOutcome S s r) :
    r.state.cacheOn = s.cacheOn := h.cacheOn_frame

theorem ParserComposedOutcome.state_cursor_lower {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserComposedOutcome S s r) : s.i ≤ r.state.i := h.cursor_lower

theorem ParserComposedOutcome.state_cursor_upper {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserComposedOutcome S s r) : r.state.i ≤ s.n := h.cursor_upper

theorem ParserComposedOutcome.state_inv {S : Singletons} {s : ParserState}
    {r : ScanOutcome ParserState} (h : ParserComposedOutcome S s r) :
    ParserInv S r.state := h.inv

theorem ParserComposedOutcome.state_sawHigh_mono {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    (h : ParserComposedOutcome S s r) :
    ParserSawHighMonotone s r.state := h.sawHigh_mono

theorem ParserComposedOutcome.refusal_ok {S : Singletons} {s t : ParserState}
    (h : ParserComposedOutcome S s (.ok t)) : t.refusal = s.refusal :=
  h.refusal_thread

theorem ParserComposedOutcome.refusal_error_refused {S : Singletons}
    {s t : ParserState} (h : ParserComposedOutcome S s (.error t .refused)) :
    ParserRefusalWellFormed t := h.refusal_thread

theorem ParserComposedOutcome.refusal_error_other {S : Singletons}
    {s t : ParserState} {e : ScanError} (hne : e ≠ .refused)
    (h : ParserComposedOutcome S s (.error t e)) :
    t.refusal = s.refusal :=
  ParserRefusalThread.error_eq hne h.refusal_thread

theorem ParserComposedOutcome.outOfFuel_false {S : Singletons}
    {s t : ParserState} (h : ParserComposedOutcome S s (.outOfFuel t)) :
    False := h.refusal_thread

theorem ParserComposedOutcome.of_state (S : Singletons) {s : ParserState}
    (h : ParserInv S s) : ParserComposedOutcome S s (.ok s) :=
  { doc_frame := rfl
    n_frame := rfl
    cacheOn_frame := rfl
    cursor_lower := Nat.le_refl s.i
    cursor_upper := h.cursorBound
    inv := h
    refusal_thread := rfl
    sawHigh_mono := fun hs => hs }

theorem ParserComposedOutcome.of_ok {S : Singletons} {s t : ParserState}
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (hcacheOn : t.cacheOn = s.cacheOn)
    (hlo : s.i ≤ t.i) (hhi : t.i ≤ s.n)
    (hinv : ParserInv S t) (hrefusal : t.refusal = s.refusal)
    (hsaw : ParserSawHighMonotone s t) :
    ParserComposedOutcome S s (.ok t) :=
  { doc_frame := hdoc
    n_frame := hn
    cacheOn_frame := hcacheOn
    cursor_lower := hlo
    cursor_upper := hhi
    inv := hinv
    refusal_thread := hrefusal
    sawHigh_mono := hsaw }

theorem ParserComposedOutcome.of_error_refused {S : Singletons}
    {s t : ParserState}
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (hcacheOn : t.cacheOn = s.cacheOn)
    (hlo : s.i ≤ t.i) (hhi : t.i ≤ s.n)
    (hinv : ParserInv S t) (hrefusal : ParserRefusalWellFormed t)
    (hsaw : ParserSawHighMonotone s t) :
    ParserComposedOutcome S s (.error t .refused) :=
  { doc_frame := hdoc
    n_frame := hn
    cacheOn_frame := hcacheOn
    cursor_lower := hlo
    cursor_upper := hhi
    inv := hinv
    refusal_thread := hrefusal
    sawHigh_mono := hsaw }

theorem ParserComposedOutcome.of_error {S : Singletons}
    {s t : ParserState} {e : ScanError} (hne : e ≠ .refused)
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (hcacheOn : t.cacheOn = s.cacheOn)
    (hlo : s.i ≤ t.i) (hhi : t.i ≤ s.n)
    (hinv : ParserInv S t) (hrefusal : t.refusal = s.refusal)
    (hsaw : ParserSawHighMonotone s t) :
    ParserComposedOutcome S s (.error t e) :=
  { doc_frame := hdoc
    n_frame := hn
    cacheOn_frame := hcacheOn
    cursor_lower := hlo
    cursor_upper := hhi
    inv := hinv
    refusal_thread := ParserRefusalThread.of_error hne hrefusal
    sawHigh_mono := hsaw }

/-- Composition of an `.ok` composed outcome with the next composed outcome:
the framed fields, cursor bounds, refusal thread, and `saw_high` monotonicity
compose transitively. -/
theorem ParserComposedOutcome.trans_ok {S : Singletons}
    {s t : ParserState} {r : ScanOutcome ParserState}
    (h1 : ParserComposedOutcome S s (.ok t))
    (h2 : ParserComposedOutcome S t r) :
    ParserComposedOutcome S s r :=
  { doc_frame := by
      rw [h2.doc_frame]
      simpa [ScanOutcome.state] using h1.doc_frame
    n_frame := by
      rw [h2.n_frame]
      simpa [ScanOutcome.state] using h1.n_frame
    cacheOn_frame := by
      rw [h2.cacheOn_frame]
      simpa [ScanOutcome.state] using h1.cacheOn_frame
    cursor_lower := by
      have h1lo : s.i ≤ t.i := by
        simpa [ScanOutcome.state] using h1.cursor_lower
      exact Nat.le_trans h1lo h2.cursor_lower
    cursor_upper := by
      have h1n : t.n = s.n := by
        simpa [ScanOutcome.state] using h1.n_frame
      rw [← h1n]
      exact h2.cursor_upper
    inv := h2.inv
    refusal_thread :=
      ParserRefusalThread.trans_ok h1.refusal_thread h2.refusal_thread
    sawHigh_mono := fun hs =>
      h2.sawHigh_mono (by simpa [ScanOutcome.state] using h1.sawHigh_mono hs) }

end Zjson.ParserProof.FusedRefinement
