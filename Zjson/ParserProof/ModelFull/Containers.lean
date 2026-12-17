/-
# Full walk model: first-byte dispatch and the container loops

The six mutually recursive functions of the pinned walk's value dispatch and
container loops, and the shape/ok-case lemmas the dispatch contract consumes.

Definitions follow the pinned first-byte dispatch (`walk.zig:435-484`), the
object loop (`walk.zig:497-568`), and the array loop (`walk.zig:573-676`).
Entry reads in the dispatch and the container loops go through `epAt`: the
staged entry inside the array, and the sentinel `n` past it, which the `n ≤ p`
checks reject; the root's own final read treats the sentinel as end-of-input
and accepts. `scalarPreB` reads `ep.getD k 0` directly under its in-bounds
precondition (`k < ep.length`). Every position read is `doc.getD p 0`; every
tape write goes through `pushWord`.

**Nested arrays recurse instead of the pinned `sp` counter.** The pinned
`arrayLoop` counts nested arrays in `sp` and closes them back through that
counter with a `go_after` flag; this model recurses into `arrayLoopFull` at
`depth + 1` for a nested `[`. An opening record is written at the value's
position and a nested close returns to the parent's after-value at the entry
the nested loop left. The counter's loop-carried shape is not reproduced as
state.

**The post-comma dispatch goes directly to the value path.** After a comma the
loop does not re-enter the at-first check; a trailing `]` is dispatched as a
value and rejected at the `]` position, so `[1,]` is `unexpectedByte 3`,
matching the pinned post-comma break to the value path (`walk.zig:672-673` →
`615-617`).

The scalar branch delegates to `scalarFull`, which is `Agreement.scalarAtRun`
when the dispatch contract's precondition holds and the capacity guard passes.
Its `Bool` face `scalarPreB` mirrors `scalarAtContract.pre` field for field, so
the guard never changes a contract-satisfying run's result.
-/
import Zjson.ParserProof.ModelFull.Strings
import Zjson.ParserProof.Agreement.ContractScalar
import Zjson.JsonSurface.Writer.Contract

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Entry reads and the scalar guard -/

/-- The staged entry at `k`. Past the staged array the read is the sentinel `n`
(the pinned staging allocation fills its unused slots with `n`), so an entry
past the array is the defined `n ≤ p` rejection rather than a fabricated `0`
byte at position 0. A default `0` would let the cursor grow on a short staging,
so the same document's verdict would depend on how much staging was supplied. -/
def epAt (base : PhaseInput) (k : Nat) : Nat :=
  if k < base.ep.length then base.ep.getD k 0 else base.n

/-- In the staged array, `epAt` is the entry. -/
theorem epAt_of_lt {base : PhaseInput} {k : Nat} (h : k < base.ep.length) :
    epAt base k = base.ep.getD k 0 := by
  simp [epAt, h]

/-- Past the staged array, `epAt` is the sentinel `n`, which the `n ≤ p` check
turns into a rejection. -/
theorem epAt_of_ge {base : PhaseInput} {k : Nat} (h : base.ep.length ≤ k) :
    epAt base k = base.n := by
  simp [epAt, Nat.not_lt.mpr h]

/-- The pinned scalar first bytes: `-`, a digit, or a literal's first byte. -/
def scalarStart (c : Nat) : Bool :=
  decide (c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)

/-- The `Bool` mirror of `scalarAtContract.pre` on the dispatch's scalar input. -/
def scalarPreB (i : ValueInput) (s : PhaseState) : Bool :=
  (s.count == s.tape.length) &&
  decide (s.count < s.capacity) &&
  decide (i.base.n ≤ s.doc.length) &&
  decide (i.base.n ≤ s.win.length) &&
  (s.doc.take i.base.n == s.win.take i.base.n) &&
  decide (i.base.n + 8 ≤ i.base.ep.length) &&
  decide (i.base.nxp ≤ i.base.xp.length) &&
  decide (i.base.depthLimit ≤ maxDepthBound) &&
  decide (i.p < i.base.n) &&
  decide (i.k < i.base.ep.length) &&
  (i.ip == i.base.ep.getD i.k 0) &&
  decide (i.ip ≤ i.base.n)

theorem scalarPreB_iff (i : ValueInput) (s : PhaseState) :
    scalarPreB i s = true ↔
      scalarAtContract.pre { base := i.base, p := i.p, ip := i.ip, k := i.k } s := by
  unfold scalarPreB scalarAtContract
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10, h11, h12⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10, h11, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

/-- The scalar dispatch: the contract run when the guard holds, else the
pinned `.unexpectedByte` rejection at the value's position. -/
def scalarFull (i : ValueInput) (s : PhaseState) : FullOut :=
  if scalarPreB i s then
    match scalarAtRun { base := i.base, p := i.p, ip := i.ip, k := i.k } s with
    | some (s', r) => ⟨s', i.k, r⟩
    | none => invOut s i.k .unexpectedByte i.p
  else invOut s i.k .unexpectedByte i.p

theorem acceptPush_step {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPush s s' tag start stop) : Step s s' :=
  ⟨⟨[packedWord tag start stop], h.1.1, by rw [h.1.2]; simp⟩,
    h.2.2.2.2, h.2.1, h.2.2.1⟩

theorem rejectClean_invalid_step {s s' : PhaseState}
    {reason : LoadsReason} {off : Nat} (h : RejectClean s s' .invalid reason off) :
    ∃ (r : LoadsReason) (o : Nat),
      s'.error = some ⟨.invalid, r, o⟩ ∧ s'.refusal = s.refusal ∧
        TapeExtends s s' ∧ Frame s s' := by
  obtain ⟨hrej, _⟩ := h
  obtain ⟨he, hr, hx, hf⟩ := hrej
  exact ⟨reason, off, he, hr, hx, hf⟩

theorem scalarFull_shape (i : ValueInput) (s : PhaseState) :
    Shape i.base.n s (scalarFull i s) := by
  by_cases hb : scalarPreB i s
  · have hpre := (scalarPreB_iff i s).1 hb
    rcases scalarAt_strong { base := i.base, p := i.p, ip := i.ip, k := i.k } s hpre with
      ⟨s', c, hrun, hpip, hc, hpost⟩ | ⟨s', reason, off, hrun, hreason, hrej⟩
    · have hsf : scalarFull i s = ⟨s', i.k, .ok⟩ := by
        simp [scalarFull, if_pos hb, hrun]
      rw [hsf]
      rcases hpost with ⟨hcd, hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩
      · exact Shape.of_ok (acceptPush_step hacc)
      · exact Shape.of_ok (acceptPush_step hacc)
      · exact Shape.of_ok (acceptPush_step hacc)
      · exact Shape.of_ok (acceptPush_step hacc)
    · obtain ⟨r, o, he, hr, hx, hf⟩ := rejectClean_invalid_step hrej
      have hsf : scalarFull i s = ⟨s', i.k, .invalid⟩ := by
        simp [scalarFull, if_pos hb, hrun]
      rw [hsf]
      exact ⟨r, o, he, hx, hr, hf⟩
  · have hsf : scalarFull i s = invOut s i.k .unexpectedByte i.p := by
      simp [scalarFull, hb]
    rw [hsf]
    exact Shape.of_invalid (step_refl s)

/-! ## The mutually recursive machine -/

mutual
/-- The first-byte dispatch (`walk.zig:435-484`). -/
def valueAtFull : Nat → ValueInput → PhaseState → FullOut
  | 0, i, s => invOut s i.k .unexpectedByte 0
  | f + 1, i, s =>
      let c := s.doc.getD i.p 0
      if i.base.n ≤ i.p then invOut s i.k .unexpectedByte i.p
      else if c = 0x7B then
        if i.depth ≥ i.base.depthLimit then limOut s i.k i.p
        else if (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true then
          objectLoopFull f { base := i.base, depth := i.depth + 1 }
            (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k
        else abortOut s i.k (i.p + 1) i.p
      else if c = 0x5B then
        if i.depth ≥ i.base.depthLimit then limOut s i.k i.p
        else if (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true then
          arrayLoopFull f { base := i.base, depth := i.depth + 1 }
            (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k
        else abortOut s i.k (i.p + 1) i.p
      else if c = 0x22 then
        stringCoreFull i.base i.p (epAt i.base i.k) (i.k + 1) s
      else if scalarStart c = true then
        if s.count < s.capacity then scalarFull i s
        else abortOut s i.k (i.p + 1) i.p
      else invOut s i.k .unexpectedByte i.p

/-- The object loop (`walk.zig:497-568`). -/
def objectLoopFull : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let p := epAt i.base k
      if i.base.n ≤ p then invOut s k .unexpectedByte p
      else if s.doc.getD p 0 = 0x7D then
        if (pushWord s (packedWord TAG_CLOSE_OBJECT p (p + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_OBJECT p (p + 1))).1 (k + 1)
        else abortOut s (k + 1) (p + 1) p
      else if s.doc.getD p 0 ≠ 0x22 then invOut s k .unexpectedByte p
      else objectKeyFull f i s (k + 1) p

/-- One object member: key body, colon, value, then the after-value. -/
def objectKeyFull : Nat → ContainerInput → PhaseState → Nat → Nat → FullOut
  | 0, _, s, k, _ => invOut s k .unexpectedByte 0
  | f + 1, i, s, k, quote =>
      let rb := stringCoreFull i.base quote (epAt i.base k) k s
      let cp := epAt i.base (k + 1)
      if i.base.n ≤ epAt i.base k then invOut s k .unexpectedEnd quote
      else if rb.res = .ok then
        if i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A then
          invOut rb.state rb.k .expectedColon cp
        else if (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true then
          let s2 := (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1
          let vi : ValueInput := { base := i.base, p := epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := epAt i.base (k + 3) }
          let rv := valueAtFull f vi s2
          if rv.res = .ok then objectAfterFull f i rv.state rv.k else rv
        else abortOut rb.state rb.k (cp + 1) cp
      else rb

/-- The object frame's after-value: close, or comma then the next key. -/
def objectAfterFull : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let a := epAt i.base k
      if i.base.n ≤ a then invOut s k .expectedComma a
      else if s.doc.getD a 0 = 0x7D then
        if (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).1 (k + 1)
        else abortOut s (k + 1) (a + 1) a
      else if s.doc.getD a 0 ≠ 0x2C then invOut s k .expectedComma a
      else if (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true then
        let s2 := (pushWord s (packedWord TAG_COMMA a (a + 1))).1
        let pk := epAt i.base (k + 1)
        if i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22 then
          invOut s2 (k + 1) .unexpectedByte pk
        else objectKeyFull f i s2 (k + 2) pk
      else abortOut s (k + 1) (a + 1) a

/-- The array loop (`walk.zig:573-676`); nested arrays recurse. -/
def arrayLoopFull : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let p := epAt i.base k
      if i.base.n ≤ p then invOut s k .unexpectedByte p
      else if s.doc.getD p 0 = 0x5D then
        if (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).1 (k + 1)
        else abortOut s (k + 1) (p + 1) p
      else
        let vi : ValueInput := { base := i.base, p := p, depth := i.depth, k := k + 1, ip := epAt i.base (k + 1) }
        let rv := valueAtFull f vi s
        if rv.res = .ok then arrayAfterFull f i rv.state rv.k else rv

/-- The array frame's after-value: close, or comma then the next value. -/
def arrayAfterFull : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let a := epAt i.base k
      if i.base.n ≤ a then invOut s k .expectedComma a
      else if s.doc.getD a 0 = 0x5D then
        if (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).1 (k + 1)
        else abortOut s (k + 1) (a + 1) a
      else if s.doc.getD a 0 ≠ 0x2C then invOut s k .expectedComma a
      else if (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true then
        let s2 := (pushWord s (packedWord TAG_COMMA a (a + 1))).1
        let vi : ValueInput := { base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) }
        let rv := valueAtFull f vi s2
        if rv.res = .ok then arrayAfterFull f i rv.state rv.k else rv
      else abortOut s (k + 1) (a + 1) a
end

/-! ## Shape of every internal run -/

mutual
theorem valueAt_shape : ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
    Shape i.base.n s (valueAtFull f i s)
  | 0, i, s => by
      simp only [valueAtFull]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s => by
      simp only [valueAtFull]

      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3]
            exact Shape.of_limit (Nat.not_le.mp h1) (step_refl s)
          · rw [if_neg h3]
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · rw [if_pos h4]
              exact Shape.mono
                (objectLoop_shape f { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k)
                (pushWord_step_true' h4)
            · rw [if_neg h4]
              exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5]
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h6]
              exact Shape.of_limit (Nat.not_le.mp h1) (step_refl s)
            · rw [if_neg h6]
              by_cases h7 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · rw [if_pos h7]
                exact Shape.mono
                  (arrayLoop_shape f { base := i.base, depth := i.depth + 1 }
                    (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k)
                  (pushWord_step_true' h7)
              · rw [if_neg h7]
                exact Shape.of_abort (step_refl s)
          · rw [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8]
              exact stringCore_shape i.base i.p (epAt i.base i.k) (i.k + 1) s
            · rw [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9]
                by_cases h10 : s.count < s.capacity
                · rw [if_pos h10]
                  exact scalarFull_shape i s
                · rw [if_neg h10]
                  exact Shape.of_abort (step_refl s)
              · rw [if_neg h9]
                exact Shape.of_invalid (step_refl s)

theorem objectLoop_shape : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    Shape i.base.n s (objectLoopFull f i s k)
  | 0, i, s, k => by
      simp only [objectLoopFull]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [objectLoopFull]

      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
            (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4]
            exact Shape.of_invalid (step_refl s)
          · rw [if_neg h4]
            exact objectKey_shape f i s (k + 1) (epAt i.base k)

theorem objectKey_shape : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k quote : Nat), Shape i.base.n s (objectKeyFull f i s k quote)
  | 0, i, s, k, _ => by
      simp only [objectKeyFull]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k, quote => by
      simp only [objectKeyFull]

      generalize hrb : stringCoreFull i.base quote (epAt i.base k) k s = rb
      generalize hcp : epAt i.base (k + 1) = cp
      have hshape : Shape i.base.n s rb := by
        rw [← hrb]
        exact stringCore_shape i.base quote (epAt i.base k) k s
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : rb.res = .ok
        · rw [if_pos h2]
          have hstep : Step s rb.state := Shape.step_of_ok hshape h2
          by_cases h3 : i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A
          · rw [if_pos h3]
            exact Shape.mono (Shape.of_invalid (step_refl rb.state)) hstep
          · rw [if_neg h3]
            by_cases h4 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true
            · rw [if_pos h4]
              have hstep2 : Step rb.state (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 :=
                pushWord_step_true' h4
              generalize hs2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 = s2
              rw [hs2] at hstep2
              generalize hvi : ({ base := i.base, p := epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := epAt i.base (k + 3) } : ValueInput) = vi
              generalize hrv : valueAtFull f vi s2 = rv
              have hvshape : Shape i.base.n s2 rv := by
                rw [← hrv, ← hvi]
                exact valueAt_shape f { base := i.base, p := epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := epAt i.base (k + 3) } s2
              by_cases h5 : rv.res = .ok
              · rw [if_pos h5]
                have hstep3 : Step s2 rv.state := Shape.step_of_ok hvshape h5
                exact Shape.mono (objectAfter_shape f i rv.state rv.k)
                  (step_trans hstep (step_trans hstep2 hstep3))
              · rw [if_neg h5]
                exact Shape.mono hvshape (step_trans hstep hstep2)
            · rw [if_neg h4]
              exact Shape.mono (Shape.of_abort (step_refl rb.state)) hstep
        · rw [if_neg h2]
          exact hshape

theorem objectAfter_shape : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    Shape i.base.n s (objectAfterFull f i s k)
  | 0, i, s, k => by
      simp only [objectAfterFull]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [objectAfterFull]

      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD a 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4]
            exact Shape.of_invalid (step_refl s)
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · rw [if_pos h5]
              have hstep : Step s (pushWord s (packedWord TAG_COMMA a (a + 1))).1 :=
                pushWord_step_true' h5
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              rw [hs2] at hstep
              generalize hpk : epAt i.base (k + 1) = pk
              by_cases h6 : i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22
              · rw [if_pos h6]
                exact Shape.mono (Shape.of_invalid (step_refl s2)) hstep
              · rw [if_neg h6]
                exact Shape.mono (objectKey_shape f i s2 (k + 2) pk) hstep
            · rw [if_neg h5]
              exact Shape.of_abort (step_refl s)

theorem arrayLoop_shape : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    Shape i.base.n s (arrayLoopFull f i s k)
  | 0, i, s, k => by
      simp only [arrayLoopFull]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [arrayLoopFull]

      generalize hp : epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD p 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          generalize hvi : ({ base := i.base, p := p, depth := i.depth, k := k + 1, ip := epAt i.base (k + 1) } : ValueInput) = vi
          generalize hrv : valueAtFull f vi s = rv
          have hvshape : Shape i.base.n s rv := by
            rw [← hrv, ← hvi]
            exact valueAt_shape f { base := i.base, p := p, depth := i.depth, k := k + 1, ip := epAt i.base (k + 1) } s
          by_cases h4 : rv.res = .ok
          · rw [if_pos h4]
            exact Shape.mono (arrayAfter_shape f i rv.state rv.k) (Shape.step_of_ok hvshape h4)
          · rw [if_neg h4]
            exact hvshape

theorem arrayAfter_shape : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    Shape i.base.n s (arrayAfterFull f i s k)
  | 0, i, s, k => by
      simp only [arrayAfterFull]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [arrayAfterFull]

      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD a 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4]
            exact Shape.of_invalid (step_refl s)
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · rw [if_pos h5]
              have hstep : Step s (pushWord s (packedWord TAG_COMMA a (a + 1))).1 :=
                pushWord_step_true' h5
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              rw [hs2] at hstep
              generalize hvi : ({ base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) } : ValueInput) = vi
              generalize hrv : valueAtFull f vi s2 = rv
              have hvshape : Shape i.base.n s2 rv := by
                rw [← hrv, ← hvi]
                exact valueAt_shape f { base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) } s2
              by_cases h6 : rv.res = .ok
              · rw [if_pos h6]
                have hstep2 : Step s2 rv.state := Shape.step_of_ok hvshape h6
                exact Shape.mono (arrayAfter_shape f i rv.state rv.k) (step_trans hstep hstep2)
              · rw [if_neg h6]
                exact Shape.mono hvshape hstep
            · rw [if_neg h5]
              exact Shape.of_abort (step_refl s)
end

/-! ## Push projections used by the ok cases -/

theorem pushWord_state_true' {s : PhaseState} {w : Nat}
    (h : (pushWord s w).2 = true) :
    (pushWord s w).1 = { s with tape := s.tape ++ [w], count := s.count + 1 } := by
  cases hw : pushWord s w with
  | mk s' b =>
    have hb : b = true := by simpa [hw] using h
    rw [hb] at hw
    exact pushWord_state_true hw

theorem tapeExtends_push_left {s s₁ s' : PhaseState} {w : Nat}
    (hpush : s₁ = { s with tape := s.tape ++ [w], count := s.count + 1 })
    (h : TapeExtends s₁ s') :
    ∃ extra, s'.tape = s.tape ++ [w] ++ extra ∧ s'.count = s.count + 1 + extra.length := by
  obtain ⟨extra, ht, hc⟩ := h
  subst hpush
  refine ⟨extra, ?_, ?_⟩
  · rw [ht]
  · rw [hc]

/-! ## The dispatch contract's ok form -/

/-- The ok branch of `valueAtTokenContract.post`, transcribed in full: the
position bound and all seven accept disjuncts. -/
def ValueOkPost (i : ValueInput) (s s' : PhaseState) : Prop :=
  i.p < i.base.n ∧
  (((i.depth < i.base.depthLimit ∧ s.doc[i.p]? = some 0x7B) ∧
      ∃ extra : List Nat,
        s'.tape = s.tape ++ [packedWord TAG_OPEN_OBJECT i.p (i.p + 1)] ++ extra ∧
        s'.count = s.count + 1 + extra.length ∧
        s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s') ∨
    ((i.depth < i.base.depthLimit ∧ s.doc[i.p]? = some 0x5B) ∧
      ∃ extra : List Nat,
        s'.tape = s.tape ++ [packedWord TAG_OPEN_ARRAY i.p (i.p + 1)] ++ extra ∧
        s'.count = s.count + 1 + extra.length ∧
        s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s') ∨
    ((s.doc[i.p]? = some 0x22) ∧ i.p < i.ip ∧ i.ip < i.base.n ∧
      AcceptPushBody s s' TAG_STRING i.p (i.ip + 1)) ∨
    (i.p < i.ip ∧ (∃ c, s.doc[i.p]? = some c ∧
        (c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39))) ∧
      AcceptPush s s' TAG_NUMBER i.p (scalarEnd s i.p i.ip)) ∨
    (i.p < i.ip ∧ s.doc[i.p]? = some 0x74 ∧
      AcceptPush s s' TAG_TRUE i.p (i.p + 4)) ∨
    (i.p < i.ip ∧ s.doc[i.p]? = some 0x66 ∧
      AcceptPush s s' TAG_FALSE i.p (i.p + 5)) ∨
    (i.p < i.ip ∧ s.doc[i.p]? = some 0x6E ∧
      AcceptPush s s' TAG_NULL i.p (i.p + 4)))

theorem valueOkPost_iff (i : ValueInput) (s s' : PhaseState) :
    valueAtTokenContract.post i s s' .ok ↔ ValueOkPost i s s' := by
  simp [valueAtTokenContract, ValueOkPost]

theorem valueAt_ok_cases (f : Nat) (i : ValueInput) (s : PhaseState)
    (hpre : valueAtTokenContract.pre i s)
    (h : (valueAtFull f i s).res = .ok) :
    ValueOkPost i s (valueAtFull f i s).state := by
  obtain ⟨hphase, hdepth, hk, hip, hipn, horder⟩ := hpre
  cases f with
  | zero =>
      simp only [valueAtFull] at h
      exact absurd h (by simp [invOut])
  | succ f =>
      simp only [valueAtFull] at h ⊢

      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1] at h
        exact absurd h (by simp [invOut])
      · have hpip : i.p < i.ip := by
          rcases horder with ho | ho
          · exact ho
          · exact absurd ho h1
        have hpn' : i.p < i.base.n := Nat.lt_of_lt_of_le hpip hipn
        have hdoclen : i.p < s.doc.length := Nat.lt_of_lt_of_le hpn' hphase.docLen
        have hcget : s.doc[i.p]? = some (s.doc.getD i.p 0) :=
          getElem?_of_getD_lt rfl hdoclen
        rw [if_neg h1] at h ⊢
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2] at h ⊢
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3] at h
            exact absurd h (by simp [limOut])
          · have hdlt : i.depth < i.base.depthLimit := Nat.not_le.mp h3
            rw [if_neg h3] at h ⊢
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · rw [if_pos h4] at h ⊢
              have hst := pushWord_state_true' h4
              have hs : Step (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1
                  (objectLoopFull f { base := i.base, depth := i.depth + 1 }
                    (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k).state :=
                Shape.step_of_ok
                  (objectLoop_shape f { base := i.base, depth := i.depth + 1 }
                    (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k) h
              obtain ⟨extra, htape, hcount⟩ := tapeExtends_push_left hst hs.ext
              have hfe : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1.error =
                  s.error := by rw [hst]
              have hfr : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1.refusal =
                  s.refusal := by rw [hst]
              have hff : Frame s (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 := by
                rw [hst]
                exact ⟨rfl, rfl, rfl, rfl⟩
              refine ⟨hpn', Or.inl ⟨⟨hdlt, hcget.trans (congrArg some h2)⟩,
                extra, htape, hcount, hs.err.trans hfe, hs.ref.trans hfr,
                frame_trans hff hs.frame⟩⟩
            · rw [if_neg h4] at h
              exact absurd h (by simp [abortOut])
        · rw [if_neg h2] at h ⊢
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5] at h ⊢
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h6] at h
              exact absurd h (by simp [limOut])
            · have hdlt : i.depth < i.base.depthLimit := Nat.not_le.mp h6
              rw [if_neg h6] at h ⊢
              by_cases h7 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · rw [if_pos h7] at h ⊢
                have hst := pushWord_state_true' h7
                have hs : Step (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1
                    (arrayLoopFull f { base := i.base, depth := i.depth + 1 }
                      (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k).state :=
                  Shape.step_of_ok
                    (arrayLoop_shape f { base := i.base, depth := i.depth + 1 }
                      (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k) h
                obtain ⟨extra, htape, hcount⟩ := tapeExtends_push_left hst hs.ext
                have hfe : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1.error =
                    s.error := by rw [hst]
                have hfr : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1.refusal =
                    s.refusal := by rw [hst]
                have hff : Frame s (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 := by
                  rw [hst]
                  exact ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨hpn', Or.inr (Or.inl ⟨⟨hdlt, hcget.trans (congrArg some h5)⟩,
                  extra, htape, hcount, hs.err.trans hfe, hs.ref.trans hfr,
                  frame_trans hff hs.frame⟩)⟩
              · rw [if_neg h7] at h
                exact absurd h (by simp [abortOut])
          · rw [if_neg h5] at h ⊢
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8] at h ⊢
              have hsok := stringCore_ok i.base i.p (epAt i.base i.k) (i.k + 1) s h
              have hclose : epAt i.base i.k = i.ip := by
                rw [epAt_of_lt hk]
                exact hip.symm
              exact ⟨hpn', Or.inr (Or.inr (Or.inl ⟨hcget.trans (congrArg some h8),
                hpip, hclose ▸ hsok.1, hclose ▸ hsok.2⟩))⟩
            · rw [if_neg h8] at h ⊢
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9] at h ⊢
                by_cases h10 : s.count < s.capacity
                · rw [if_pos h10] at h ⊢
                  have hspr : scalarAtContract.pre
                      { base := i.base, p := i.p, ip := i.ip, k := i.k } s :=
                    ⟨hphase, hpn', hk, hip, hipn⟩
                  have hb : scalarPreB i s = true := (scalarPreB_iff i s).2 hspr
                  rcases scalarAt_strong { base := i.base, p := i.p, ip := i.ip, k := i.k } s
                    hspr with
                    ⟨s', c, hrun, hpip, hc, hpost⟩ |
                    ⟨s', reason, off, hrun, hreason, hrej⟩
                  · have hsf : scalarFull i s = ⟨s', i.k, .ok⟩ := by
                      simp [scalarFull, if_pos hb, hrun]
                    rw [hsf] at h ⊢
                    rcases hpost with ⟨hcd, hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩
                    · refine ⟨hpn', ?_⟩
                      exact Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨hpip, ⟨c, hc, hcd⟩, hacc⟩)))
                    · refine ⟨hpn', ?_⟩
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨hpip, hc.trans (congrArg some hc'), hacc⟩))))
                    · refine ⟨hpn', ?_⟩
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨hpip, hc.trans (congrArg some hc'), hacc⟩)))))
                    · refine ⟨hpn', ?_⟩
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨hpip, hc.trans (congrArg some hc'), hacc⟩)))))
                  · have hsf : scalarFull i s = ⟨s', i.k, .invalid⟩ := by
                      simp [scalarFull, if_pos hb, hrun]
                    rw [hsf] at h
                    exact absurd h (by simp)
                · rw [if_neg h10] at h
                  exact absurd h (by simp [abortOut])
              · rw [if_neg h9] at h
                exact absurd h (by simp [invOut])

/-! ## Witnesses -/

private def cState (doc : List Nat) (capacity : Nat) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0, capacity := capacity, anyHi := false, error := none, refusal := none }

private def objBase2 : PhaseInput :=
  { n := 2, ep := [0, 1, 2] ++ List.replicate 7 2, xp := [], nxp := 0, depthLimit := 520 }

private def arrBase5 : PhaseInput :=
  { n := 5, ep := [0, 1, 2, 3, 4, 5] ++ List.replicate 7 5, xp := [], nxp := 0, depthLimit := 520 }

private def objBase7 : PhaseInput :=
  { n := 7, ep := [0, 1, 3, 4, 5, 6, 7] ++ List.replicate 8 7, xp := [], nxp := 0, depthLimit := 520 }

private def arrBase8 : PhaseInput :=
  { n := 8, ep := [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ List.replicate 7 8, xp := [], nxp := 0, depthLimit := 520 }

/-- `{}` accepts, pushing the opening and closing object records. -/
theorem valueAt_witness_empty_object :
    (valueAtFull (machineFuel objBase2) { base := objBase2, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x7D] 4)).res = .ok ∧
    (valueAtFull (machineFuel objBase2) { base := objBase2, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x7D] 4)).state.tape =
      [packedWord TAG_OPEN_OBJECT 0 1, packedWord TAG_CLOSE_OBJECT 1 2] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `[]` accepts, pushing the opening and closing array records. -/
theorem valueAt_witness_empty_array :
    (valueAtFull (machineFuel objBase2) { base := objBase2, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x5D] 4)).res = .ok ∧
    (valueAtFull (machineFuel objBase2) { base := objBase2, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x5D] 4)).state.tape =
      [packedWord TAG_OPEN_ARRAY 0 1, packedWord TAG_CLOSE_ARRAY 1 2] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `[1,2]` accepts with the comma transition between the members. -/
theorem valueAt_witness_array :
    (valueAtFull (machineFuel arrBase5) { base := arrBase5, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x31, 0x2C, 0x32, 0x5D] 8)).res = .ok ∧
    (valueAtFull (machineFuel arrBase5) { base := arrBase5, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x31, 0x2C, 0x32, 0x5D] 8)).state.tape =
      [packedWord TAG_OPEN_ARRAY 0 1, packedWord TAG_NUMBER 1 2,
        packedWord TAG_COMMA 2 3, packedWord TAG_NUMBER 3 4,
        packedWord TAG_CLOSE_ARRAY 4 5] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `{"a":1}` accepts with the key body, colon, and member value. -/
theorem valueAt_witness_object :
    (valueAtFull (machineFuel objBase7) { base := objBase7, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D] 8)).res = .ok ∧
    (valueAtFull (machineFuel objBase7) { base := objBase7, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D] 8)).state.tape =
      [packedWord TAG_OPEN_OBJECT 0 1, packedWord TAG_STRING 1 4,
        packedWord TAG_COLON 4 5, packedWord TAG_NUMBER 5 6,
        packedWord TAG_CLOSE_OBJECT 6 7] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `[[1],{}]` accepts, recursing for the nested array and object. -/
theorem valueAt_witness_nested :
    (valueAtFull (machineFuel arrBase8) { base := arrBase8, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x5B, 0x31, 0x5D, 0x2C, 0x7B, 0x7D, 0x5D] 8)).res = .ok ∧
    (valueAtFull (machineFuel arrBase8) { base := arrBase8, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x5B, 0x31, 0x5D, 0x2C, 0x7B, 0x7D, 0x5D] 8)).state.tape =
      [packedWord TAG_OPEN_ARRAY 0 1, packedWord TAG_OPEN_ARRAY 1 2,
        packedWord TAG_NUMBER 2 3, packedWord TAG_CLOSE_ARRAY 3 4,
        packedWord TAG_COMMA 4 5, packedWord TAG_OPEN_OBJECT 5 6,
        packedWord TAG_CLOSE_OBJECT 6 7, packedWord TAG_CLOSE_ARRAY 7 8] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- A missing colon is named at the colon's entry position. -/
theorem valueAt_witness_missing_colon :
    (valueAtFull (machineFuel objBase7) { base := objBase7, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x22, 0x61, 0x22, 0x20, 0x31, 0x7D] 8)).res = .invalid ∧
    (valueAtFull (machineFuel objBase7) { base := objBase7, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x22, 0x61, 0x22, 0x20, 0x31, 0x7D] 8)).state.error =
      some ⟨.invalid, .expectedColon, 4⟩ ∧
    (valueAtFull (machineFuel objBase7) { base := objBase7, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x7B, 0x22, 0x61, 0x22, 0x20, 0x31, 0x7D] 8)).state.tape =
      [packedWord TAG_OPEN_OBJECT 0 1, packedWord TAG_STRING 1 4] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- A missing comma is named at the after-value position of the token-start
entry array: the space at `2`. -/
theorem valueAt_witness_missing_comma :
    (valueAtFull (machineFuel arrBase5) { base := arrBase5, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x31, 0x20, 0x32, 0x5D] 8)).res = .invalid ∧
    (valueAtFull (machineFuel arrBase5) { base := arrBase5, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x31, 0x20, 0x32, 0x5D] 8)).state.error =
      some ⟨.invalid, .expectedComma, 2⟩ ∧
    (valueAtFull (machineFuel arrBase5) { base := arrBase5, p := 0, depth := 0, k := 1, ip := 1 }
      (cState [0x5B, 0x31, 0x20, 0x32, 0x5D] 8)).state.tape =
      [packedWord TAG_OPEN_ARRAY 0 1, packedWord TAG_NUMBER 1 2] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.epAt_of_lt
#print axioms Zjson.ParserProof.ModelFull.epAt_of_ge
#print axioms Zjson.ParserProof.ModelFull.scalarPreB_iff
#print axioms Zjson.ParserProof.ModelFull.acceptPush_step
#print axioms Zjson.ParserProof.ModelFull.rejectClean_invalid_step
#print axioms Zjson.ParserProof.ModelFull.scalarFull_shape
#print axioms Zjson.ParserProof.ModelFull.valueAt_shape
#print axioms Zjson.ParserProof.ModelFull.objectLoop_shape
#print axioms Zjson.ParserProof.ModelFull.objectKey_shape
#print axioms Zjson.ParserProof.ModelFull.objectAfter_shape
#print axioms Zjson.ParserProof.ModelFull.arrayLoop_shape
#print axioms Zjson.ParserProof.ModelFull.arrayAfter_shape
#print axioms Zjson.ParserProof.Agreement.getElem?_of_getD_lt
#print axioms Zjson.ParserProof.ModelFull.pushWord_state_true'
#print axioms Zjson.ParserProof.ModelFull.tapeExtends_push_left
#print axioms Zjson.ParserProof.ModelFull.valueOkPost_iff
#print axioms Zjson.ParserProof.ModelFull.valueAt_ok_cases
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_empty_object
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_empty_array
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_array
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_object
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_nested
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_missing_colon
#print axioms Zjson.ParserProof.ModelFull.valueAt_witness_missing_comma
