import Zjson.Writer.Callers.Defs
import Zjson.JsonSurface.Writer.Contract
import Zjson.JsonSurface.DenoteExt.IR
import Zjson.JsonSurface.DenoteExt.Core

namespace Zjson.Writer.Callers

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.Writer (packedWord room)
open Zjson.JsonSurface.DenoteExt (EEnv EConfig ESteps toEStmt)

/-- `List.getD` of an append, on the left of the split point. -/
private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (a : α) {i : Nat}
    (h : i < l₁.length) : (l₁ ++ l₂).getD i a = l₁.getD i a := by
  induction l₁ generalizing i with
  | nil => exact absurd h (by simp)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using ih (by simpa using h)

/-- `List.getD` of an append, at or beyond the split point. -/
private theorem getD_append_right_of_le {α : Type} (l₁ l₂ : List α) (a : α)
    {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i a = l₂.getD (i - l₁.length) a := by
  induction l₁ generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact absurd h (by simp)
    | succ i => simpa using ih (by simpa using h)

/-- The derived bounds of `valueAtToken`'s opening-object site
(`walk.zig:453`): the writer's field fits and the span ordering follow from
`pu < n < 2^30`. -/
theorem openObject_bounds {pu n : Nat} (hpu : pu < n) (hn : n < 2 ^ 30) :
    TAG_OPEN_OBJECT < 2 ^ 4 ∧ pu < 2 ^ 30 ∧ pu + 1 < 2 ^ 30 ∧
      pu < pu + 1 ∧ pu + 1 ≤ n := by
  refine ⟨by decide, Nat.lt_trans hpu hn, by omega, by omega, by omega⟩

/-- The derived bounds of `objectLoop`'s close/separator sites
(`walk.zig:511`, `538`, `553`, `559`): one of the three kinds fits the four-bit
field, and the span ordering follows from `pu < n < 2^30`. -/
theorem objectLoop_bounds {tag pu n : Nat}
    (htag : tag = TAG_CLOSE_OBJECT ∨ tag = TAG_COLON ∨ tag = TAG_COMMA)
    (hpu : pu < n) (hn : n < 2 ^ 30) :
    tag < 2 ^ 4 ∧ pu < 2 ^ 30 ∧ pu + 1 < 2 ^ 30 ∧
      pu < pu + 1 ∧ pu + 1 ≤ n := by
  have htag' : tag < 2 ^ 4 := by
    rcases htag with rfl | rfl | rfl <;> decide
  exact ⟨htag', Nat.lt_trans hpu hn, by omega, by omega, by omega⟩

/-- The writer contract at a satisfied precondition: the pinned entry body runs
to a normal void completion with the postcondition. -/
theorem run_post {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  obtain ⟨_, n, h', _, _, _, _, hsteps, hpost⟩ :=
    pushRec_total_correct env h rec cnt tag start stop k capacity ws hpre
  exact ⟨n, h', hsteps, hpost⟩

/-- The writer's postcondition advances the count by one. -/
theorem post_count {h h' : Heap} {rec cnt : PtrDesc}
    {tag start stop k : Nat} {ws : List Nat}
    (hp : PushRecPost h h' rec cnt tag start stop k ws) :
    Ptr.read? cnt h' 0 = .ok (k + 1) :=
  hp.countAdvanced

/-- The slot the writer wrote holds the packed record for the caller's tag and
span. -/
theorem post_slot {h h' : Heap} {rec cnt : PtrDesc}
    {tag start stop k : Nat} {ws : List Nat}
    (hp : PushRecPost h h' rec cnt tag start stop k ws)
    (hlen : ws.length = k) :
    Ptr.read? rec h' k = .ok (packedWord tag start stop) := by
  have hk : k < (ws ++ [packedWord tag start stop]).length := by
    rw [List.length_append, hlen]
    simp
  have hread := hp.prefixRecords k hk
  rw [getD_append_right_of_le (h := by omega)] at hread
  simpa [hlen] using hread

/-- The initialised prefix words are unchanged by the writer. -/
theorem post_prefix {h h' : Heap} {rec cnt : PtrDesc}
    {tag start stop k : Nat} {ws : List Nat}
    (hp : PushRecPost h h' rec cnt tag start stop k ws)
    (hpre : TapePrefix h rec ws) (hlen : ws.length = k) :
    ∀ i, i < k → Ptr.read? rec h' i = Ptr.read? rec h i := by
  intro i hi
  have hiws : i < ws.length := by omega
  have hi' : i < (ws ++ [packedWord tag start stop]).length := by
    rw [List.length_append, hlen]
    omega
  rw [hp.prefixRecords i hi', getD_append_left _ _ _ hiws]
  exact (hpre i hiws).symm

/-- Every byte and initialisation bit outside the written slot and the count
cell is unchanged. -/
theorem post_frame {h h' : Heap} {rec cnt : PtrDesc}
    {tag start stop k : Nat} {ws : List Nat}
    (hp : PushRecPost h h' rec cnt tag start stop k ws) :
    ∀ id off, ¬ (InElem rec k id off ∨ InElem cnt 0 id off) →
      h'.byte? id off = h.byte? id off ∧
      Heap.initialized h' id off = Heap.initialized h id off :=
  fun id off hnot => ⟨hp.frame.1 id off hnot, hp.frame.2 id off hnot⟩

/-- `valueAtToken` at `walk.zig:453` calls the pinned writer at the
opening-object kind, span `[pu, pu+1)`, for a position inside the input and a
tape with room; the body then completes with the writer's postcondition. -/
theorem openObject_contract {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {pu n k capacity : Nat} {ws : List Nat}
    (hs : CallerState env h rec cnt TAG_OPEN_OBJECT pu (pu + 1) k capacity ws)
    (hpu : pu < n) (hn : n < 2 ^ 30) (hroom : room k capacity) :
    ∃ (nsteps : Nat) (h' : Heap),
      ESteps nsteps (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt TAG_OPEN_OBJECT pu (pu + 1) k ws := by
  have hb := openObject_bounds hpu hn
  exact run_post (callerState_pre hs hroom hb.1 hb.2.1 hb.2.2.1)

/-- `objectLoop`'s close/separator emitter (`walk.zig:511`, `538`, `553`, `559`)
calls the pinned writer at one of the three object kinds, span `[pu, pu+1)`,
for a position inside the input and a tape with room; the body then completes
with the writer's postcondition. -/
theorem objectLoop_contract {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag pu n k capacity : Nat} {ws : List Nat}
    (hs : CallerState env h rec cnt tag pu (pu + 1) k capacity ws)
    (htag : tag = TAG_CLOSE_OBJECT ∨ tag = TAG_COLON ∨ tag = TAG_COMMA)
    (hpu : pu < n) (hn : n < 2 ^ 30) (hroom : room k capacity) :
    ∃ (nsteps : Nat) (h' : Heap),
      ESteps nsteps (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag pu (pu + 1) k ws := by
  have hb := objectLoop_bounds htag hpu hn
  exact run_post (callerState_pre hs hroom hb.1 hb.2.1 hb.2.2.1)

end Zjson.Writer.Callers
