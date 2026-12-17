/-
# Full walk model: machine vocabulary and the guarded push

Shared result type, guarded tape push, transition composition, the outcome
shape used by the container and entry proofs, and the representative numeric
and literal decisions.

The machine is a total abstract machine over `PhaseState`: reads use total
`List.getD`, and every tape write goes through `pushWord`, whose guard is
`count < capacity`. `FullOut` carries the abstract state, the entry cursor the
phase leaves behind, and the public `LoadsResult`. `Shape` is the internal post
family used by the container, string, and dispatch proofs; the root walk has
its own final/reject lemmas because its success resets the count and the public
error.

Source anchors (pinned `kernel/json/zig/walk.zig`, Lean-LLVM 89250da):
`isWs` 187-189, `num_grammar` 209-260, `ne_lit` 264-288.
-/
import Zjson.ParserProof.Core.Phases

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Result and outcome constructors -/

/-- One step of the internal machine: the state it produced, the entry cursor it
leaves, and the public result. -/
structure FullOut where
  state : PhaseState
  k : Nat
  res : LoadsResult
deriving Repr, DecidableEq

def okOut (s : PhaseState) (k : Nat) : FullOut := ⟨s, k, .ok⟩

def invOut (s : PhaseState) (k : Nat) (reason : LoadsReason) (off : Nat) : FullOut :=
  { state := { s with error := some ⟨.invalid, reason, off⟩ }, k := k, res := .invalid }

def limOut (s : PhaseState) (k : Nat) (off : Nat) : FullOut :=
  { state := { s with error := some ⟨.limit, .depthExceeded, off⟩ }, k := k, res := .limit }

def abortOut (s : PhaseState) (k : Nat) (refuseOff errOff : Nat) : FullOut :=
  { state := { s with error := some ⟨.aborted, .sinkAbort, errOff⟩, refusal := some ⟨TAPE_REJECT_NONCHARACTER, refuseOff⟩ },
    k := k, res := .aborted }

/-- The guarded tape push: append one packed word and advance the count only
when a slot remains, else leave the state unchanged and report failure. -/
def pushWord (s : PhaseState) (w : Nat) : PhaseState × Bool :=
  if s.count < s.capacity then
    ({ s with tape := s.tape ++ [w], count := s.count + 1 }, true)
  else (s, false)

/-- The fuel passed at the root: two units per staged entry plus six
(`2 * ep.length + 6`). The operand is the staged entry count, not the depth
limit: a spine step spends one unit on the value frame and one on the loop
frame, and the depth check is reached because the fuel dominates the spine. Universal fuel adequacy for every
covered input is not proved; `Depth.machineFuel_covers_nesting` is the
arithmetic bound and the witnesses there are the semantic evidence. -/
def machineFuel (base : PhaseInput) : Nat :=
  2 * (base.ep.length + 1) + 4

/-! ## Transition composition -/

/-- Tape extension, frame preservation, and untouched error and refusal. -/
structure Step (s s' : PhaseState) : Prop where
  ext : TapeExtends s s'
  frame : Frame s s'
  err : s'.error = s.error
  ref : s'.refusal = s.refusal

theorem tapeExtends_trans {a b c : PhaseState}
    (h₁ : TapeExtends a b) (h₂ : TapeExtends b c) : TapeExtends a c := by
  obtain ⟨e₁, ht₁, hc₁⟩ := h₁
  obtain ⟨e₂, ht₂, hc₂⟩ := h₂
  refine ⟨e₁ ++ e₂, ?_, ?_⟩
  · rw [ht₂, ht₁, List.append_assoc]
  · rw [hc₂, hc₁, List.length_append]
    omega

theorem frame_trans {a b c : PhaseState}
    (h₁ : Frame a b) (h₂ : Frame b c) : Frame a c := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
  exact ⟨a₂.trans a₁, b₂.trans b₁, c₂.trans c₁, d₂.trans d₁⟩

theorem step_refl (s : PhaseState) : Step s s :=
  ⟨⟨[], by simp, by simp⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem step_trans {a b c : PhaseState}
    (h₁ : Step a b) (h₂ : Step b c) : Step a c :=
  ⟨tapeExtends_trans h₁.ext h₂.ext, frame_trans h₁.frame h₂.frame,
    h₂.err.trans h₁.err, h₂.ref.trans h₁.ref⟩

/-! ## Push specification and projections -/

theorem pushWord_spec (s : PhaseState) (w : Nat) :
    ((pushWord s w).2 = true ↔ s.count < s.capacity) ∧
    ((pushWord s w).2 = true →
      (pushWord s w).1 = { s with tape := s.tape ++ [w], count := s.count + 1 }) ∧
    ((pushWord s w).2 = false → (pushWord s w).1 = s) := by
  by_cases h : s.count < s.capacity
  · refine ⟨?_, ?_, ?_⟩
    · simp [pushWord, h]
    · simp [pushWord, h]
    · simp [pushWord, h]
  · refine ⟨?_, ?_, ?_⟩
    · simp [pushWord, h]
    · intro hh
      have hfalse : (false : Bool) = true := by
        rw [pushWord] at hh
        rw [if_neg h] at hh
        exact hh
      exact absurd hfalse (by simp)
    · simp [pushWord, h]

theorem pushWord_step_true {s s' : PhaseState} {w : Nat}
    (h : pushWord s w = (s', true)) : Step s s' := by
  have hfst : (pushWord s w).1 = s' := congrArg Prod.fst h
  have hsl : (pushWord s w).1 = { s with tape := s.tape ++ [w], count := s.count + 1 } :=
    (pushWord_spec s w).2.1 (by rw [h])
  have hst : s' = { s with tape := s.tape ++ [w], count := s.count + 1 } :=
    hfst.symm.trans hsl
  subst hst
  exact ⟨⟨[w], by simp, by simp⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem pushWord_state_false {s s' : PhaseState} {w : Nat}
    (h : pushWord s w = (s', false)) : s' = s := by
  have hfst : (pushWord s w).1 = s' := congrArg Prod.fst h
  have hsl : (pushWord s w).1 = s := (pushWord_spec s w).2.2 (by rw [h])
  exact hfst.symm.trans hsl

theorem pushWord_tape_true {s s' : PhaseState} {w : Nat}
    (h : pushWord s w = (s', true)) :
    s'.tape = s.tape ++ [w] ∧ s'.count = s.count + 1 := by
  have hfst : (pushWord s w).1 = s' := congrArg Prod.fst h
  have hsl : (pushWord s w).1 = { s with tape := s.tape ++ [w], count := s.count + 1 } :=
    (pushWord_spec s w).2.1 (by rw [h])
  have hst : s' = { s with tape := s.tape ++ [w], count := s.count + 1 } :=
    hfst.symm.trans hsl
  subst hst
  exact ⟨rfl, rfl⟩

/-- A successful push is exactly the appended record with the count advanced. -/
theorem pushWord_state_true {s s' : PhaseState} {w : Nat}
    (h : pushWord s w = (s', true)) :
    s' = { s with tape := s.tape ++ [w], count := s.count + 1 } := by
  have hfst : (pushWord s w).1 = s' := congrArg Prod.fst h
  have hsl : (pushWord s w).1 = { s with tape := s.tape ++ [w], count := s.count + 1 } :=
    (pushWord_spec s w).2.1 (by rw [h])
  exact hfst.symm.trans hsl

/-- The `Bool` face of `pushWord_state_true`: a successful push's state is the
appended record. -/
theorem pushWord_step_true' {s : PhaseState} {w : Nat}
    (h : (pushWord s w).2 = true) : Step s (pushWord s w).1 := by
  cases hw : pushWord s w with
  | mk s' b =>
    have hb : b = true := by simpa [hw] using h
    rw [hb] at hw
    exact pushWord_step_true hw

/-- A successful push is an `AcceptPushBody` at the pushed word's span. -/
theorem pushWord_acceptPushBody {s s' : PhaseState} {tag start stop : Nat}
    (h : pushWord s (packedWord tag start stop) = (s', true)) :
    AcceptPushBody s s' tag start stop := by
  have hst := pushWord_state_true h
  rw [hst]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl, by simp [Frame]⟩

/-- The `Bool` face of `pushWord_acceptPushBody`. -/
theorem pushWord_acceptPushBody' {s : PhaseState} {tag start stop : Nat}
    (h : (pushWord s (packedWord tag start stop)).2 = true) :
    AcceptPushBody s (pushWord s (packedWord tag start stop)).1 tag start stop := by
  cases hw : pushWord s (packedWord tag start stop) with
  | mk s' b =>
    have hb : b = true := by simpa [hw] using h
    rw [hb] at hw
    exact pushWord_acceptPushBody hw

/-! ## The internal outcome shape -/

/-- The ok/invalid/limit/aborted post family over an internal `FullOut`. The
`ok` clause is a full `Step`; the `invalid` and `limit` clauses permit an
extending tape (an outer record may already be pushed); the limit offset is
below the phase's logical length. -/
def Shape (n : Nat) (s : PhaseState) (o : FullOut) : Prop :=
  match o.res with
  | .ok => Step s o.state
  | .invalid =>
      ∃ reason off, o.state.error = some ⟨.invalid, reason, off⟩ ∧
        TapeExtends s o.state ∧ o.state.refusal = s.refusal ∧ Frame s o.state
  | .limit =>
      ∃ off, off < n ∧ o.state.error = some ⟨.limit, .depthExceeded, off⟩ ∧
        TapeExtends s o.state ∧ o.state.refusal = s.refusal ∧ Frame s o.state
  | .aborted => ∃ refuseOff errOff, Abort s o.state refuseOff errOff

/-- Compose a shape from a later state with a step reaching that state. -/
theorem Shape.mono {n : Nat} {s₀ s₁ : PhaseState} {o : FullOut}
    (h : Shape n s₁ o) (st : Step s₀ s₁) : Shape n s₀ o := by
  rcases o with ⟨s', k, r⟩
  cases r with
  | ok =>
      simp only [Shape] at h ⊢
      exact step_trans st h
  | invalid =>
      simp only [Shape] at h ⊢
      obtain ⟨reason, off, he, hx, hr, hf⟩ := h
      exact ⟨reason, off, he, tapeExtends_trans st.ext hx, hr.trans st.ref,
        frame_trans st.frame hf⟩
  | limit =>
      simp only [Shape] at h ⊢
      obtain ⟨off, ho, he, hx, hr, hf⟩ := h
      exact ⟨off, ho, he, tapeExtends_trans st.ext hx, hr.trans st.ref,
        frame_trans st.frame hf⟩
  | aborted =>
      simp only [Shape] at h ⊢
      obtain ⟨ro, eo, he, hr, hx, hf⟩ := h
      exact ⟨ro, eo, he, hr, tapeExtends_trans st.ext hx, frame_trans st.frame hf⟩

theorem Shape.of_ok {n : Nat} {s s' : PhaseState} {k : Nat} (st : Step s s') :
    Shape n s (okOut s' k) := st

theorem Shape.of_invalid {n : Nat} {s s' : PhaseState} {k : Nat}
    {reason : LoadsReason} {off : Nat} (st : Step s s') :
    Shape n s (invOut s' k reason off) := by
  refine ⟨reason, off, rfl, st.ext, st.ref, st.frame⟩

theorem Shape.of_limit {n : Nat} {s s' : PhaseState} {k : Nat} {off : Nat}
    (ho : off < n) (st : Step s s') : Shape n s (limOut s' k off) := by
  refine ⟨off, ho, rfl, st.ext, st.ref, st.frame⟩

theorem Shape.of_abort {n : Nat} {s s' : PhaseState} {k : Nat}
    {refuseOff errOff : Nat} (st : Step s s') :
    Shape n s (abortOut s' k refuseOff errOff) := by
  refine ⟨refuseOff, errOff, ?_⟩
  unfold Abort
  exact ⟨rfl, rfl, st.ext, st.frame⟩

theorem Shape.step_of_ok {n : Nat} {s : PhaseState} {o : FullOut}
    (h : Shape n s o) (hr : o.res = .ok) : Step s o.state := by
  rcases o with ⟨s', k, r⟩
  cases r <;> simp [Shape] at h hr ⊢ <;> exact h

theorem Shape.facts_of_invalid {n : Nat} {s : PhaseState} {o : FullOut}
    (h : Shape n s o) (hr : o.res = .invalid) :
    ∃ reason off, o.state.error = some ⟨.invalid, reason, off⟩ ∧
      TapeExtends s o.state ∧ o.state.refusal = s.refusal ∧ Frame s o.state := by
  rcases o with ⟨s', k, r⟩
  cases r <;> simp [Shape] at h hr ⊢
  exact h

theorem Shape.facts_of_limit {n : Nat} {s : PhaseState} {o : FullOut}
    (h : Shape n s o) (hr : o.res = .limit) :
    ∃ off, off < n ∧ o.state.error = some ⟨.limit, .depthExceeded, off⟩ ∧
      TapeExtends s o.state ∧ o.state.refusal = s.refusal ∧ Frame s o.state := by
  rcases o with ⟨s', k, r⟩
  cases r <;> simp [Shape] at h hr ⊢
  exact h

theorem Shape.facts_of_abort {n : Nat} {s : PhaseState} {o : FullOut}
    (h : Shape n s o) (hr : o.res = .aborted) :
    ∃ refuseOff errOff, Abort s o.state refuseOff errOff := by
  rcases o with ⟨s', k, r⟩
  cases r <;> simp [Shape] at h hr ⊢
  exact h

/-! ## Guarded-push witness -/

private def pwEmpty : PhaseState :=
  { doc := [], win := [], scratch := [], tape := [], count := 0, capacity := 1,
    anyHi := false, error := none, refusal := none }

private def pwFull : PhaseState :=
  { doc := [], win := [], scratch := [], tape := [0], count := 1, capacity := 1,
    anyHi := false, error := none, refusal := none }

/-- At `count = 0, capacity = 1` the push succeeds and appends the word; at
`count = 1, capacity = 1` it fails and leaves the state identical. -/
theorem pushWord_witness :
    (pushWord pwEmpty 42).2 = true ∧
    (pushWord pwEmpty 42).1 = { pwEmpty with tape := [42], count := 1 } ∧
    (pushWord pwFull 42).2 = false ∧
    (pushWord pwFull 42).1 = pwFull := by
  decide

/-! ## Representative lexical decisions -/

theorem numGrammar_accept_123 :
    numGrammarRef { fastNum := false, p := [0x31, 0x32, 0x33], n := 3 } = (true, none) := by
  decide

theorem numGrammar_accept_decimal :
    numGrammarRef { fastNum := false, p := [0x31, 0x32, 0x2E, 0x35, 0x65, 0x33], n := 6 } =
      (true, none) := by
  decide

theorem numGrammar_reject_leading_zero :
    numGrammarRef { fastNum := false, p := [0x30, 0x31], n := 2 } = (false, some 1) := by
  decide

theorem numGrammar_reject_bare_minus :
    numGrammarRef { fastNum := false, p := [0x2D], n := 1 } = (false, some 1) := by
  decide

theorem neLit_accept_true :
    neLitRef { paddedBase := false, q := [0x74, 0x72, 0x75, 0x65], n := 4, lit := LIT_TRUE, ln := 4 } = (true, none) := by
  decide

theorem neLit_reject_truncated :
    neLitRef { paddedBase := false, q := [0x74, 0x72, 0x75], n := 3, lit := LIT_TRUE, ln := 4 } = (false, some 3) := by
  decide

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.tapeExtends_trans
#print axioms Zjson.ParserProof.ModelFull.frame_trans
#print axioms Zjson.ParserProof.ModelFull.step_refl
#print axioms Zjson.ParserProof.ModelFull.step_trans
#print axioms Zjson.ParserProof.ModelFull.pushWord_spec
#print axioms Zjson.ParserProof.ModelFull.pushWord_step_true
#print axioms Zjson.ParserProof.ModelFull.pushWord_state_false
#print axioms Zjson.ParserProof.ModelFull.pushWord_tape_true
#print axioms Zjson.ParserProof.ModelFull.pushWord_state_true
#print axioms Zjson.ParserProof.ModelFull.pushWord_step_true'
#print axioms Zjson.ParserProof.ModelFull.pushWord_acceptPushBody
#print axioms Zjson.ParserProof.ModelFull.pushWord_acceptPushBody'
#print axioms Zjson.ParserProof.ModelFull.Shape.mono
#print axioms Zjson.ParserProof.ModelFull.Shape.of_ok
#print axioms Zjson.ParserProof.ModelFull.Shape.of_invalid
#print axioms Zjson.ParserProof.ModelFull.Shape.of_limit
#print axioms Zjson.ParserProof.ModelFull.Shape.of_abort
#print axioms Zjson.ParserProof.ModelFull.Shape.step_of_ok
#print axioms Zjson.ParserProof.ModelFull.Shape.facts_of_invalid
#print axioms Zjson.ParserProof.ModelFull.Shape.facts_of_limit
#print axioms Zjson.ParserProof.ModelFull.Shape.facts_of_abort
#print axioms Zjson.ParserProof.ModelFull.pushWord_witness
#print axioms Zjson.ParserProof.ModelFull.numGrammar_accept_123
#print axioms Zjson.ParserProof.ModelFull.numGrammar_accept_decimal
#print axioms Zjson.ParserProof.ModelFull.numGrammar_reject_leading_zero
#print axioms Zjson.ParserProof.ModelFull.numGrammar_reject_bare_minus
#print axioms Zjson.ParserProof.ModelFull.neLit_accept_true
#print axioms Zjson.ParserProof.ModelFull.neLit_reject_truncated
