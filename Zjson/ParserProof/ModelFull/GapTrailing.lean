/-
# Full walk model: staged dispatch, root walk, and trailing input

`parseValueAtFull` is the pinned `parseValueAt` (`walk.zig:413-422`): consume
`ep[k]`, check the caller's staging link (`k + 1` in range, `ep[k+1] ≤ n`, and
`ep[k] < ep[k+1]` or `n ≤ ep[k]`), and dispatch the value with the cursor
advanced by one and `ip = ep[k+1]`. A failed link is `unexpectedByte` at the
consumed position.

`walkFull` is the pinned root (`walk.zig:767-831`): parse one staged value at
depth `0` and cursor `0`, then, on success, read the entry at the cursor the
parse left (`ep[r.k]`, the pinned cursor, not a fixed `ep[1]`). A position below
`n` at that entry is `trailingData` there; otherwise the walk finalizes with
count `tape.length` and the public `ok/none/0`. A rejection propagates the
parse's error. `walkNopolFull` and `walkPolFull` are both `walkFull`, because
the model does not reproduce the pinned policy/`anyHi` abort (see the admitted
coverage in the module report).

**Admitted divergence on a rejected second token.** The model's scalar branch
delegates to the T2 `scalarAtRun`, which performs the same-gap second-token
check before its record push, whereas the pinned `scalarAt` writes the record
first (`walk.zig:749-753`). On a rejected second token the model's tape
therefore omits the scalar record; `scalarAtContract`'s invalid branch
constrains no tape, so K12 still holds, but the model is not tape-identical to
the pinned body there.

The final success deliberately does not use the internal `Shape` ok clause:
finalization rewrites the count and the public error, which `Step` forbids, so
its post lemmas are `AcceptFinal`/`Reject`.
-/
import Zjson.ParserProof.ModelFull.Containers

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The staged dispatch -/

def parseValueAtFull (i : ParseInput) (s : PhaseState) : FullOut :=
  if i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k) then
    valueAtFull (machineFuel i.base) { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1, ip := epAt i.base (i.k + 1) } s
  else invOut s i.k .unexpectedByte (epAt i.base i.k)

/-! ## The root -/

/-- The root's trailing check and finalization on the parse's result. -/
def rootCheck (i : EntryInput) (s : PhaseState) (r : FullOut) : FullOut :=
  if r.res = .ok then
    (if epAt i.base r.k < i.base.n then invOut r.state r.k .trailingData (epAt i.base r.k)
     else okOut { r.state with count := r.state.tape.length, error := some ⟨.ok, .none, 0⟩ } r.k)
  else r

def walkFull (i : EntryInput) (s : PhaseState) : FullOut :=
  rootCheck i s (parseValueAtFull { base := i.base, depth := 0, k := 0 } s)

def walkNopolFull (i : EntryInput) (s : PhaseState) : FullOut := walkFull i s

def walkPolFull (i : EntryInput) (s : PhaseState) : FullOut := walkFull i s

/-! ## Shape and root post lemmas -/

theorem parseValueAt_shape (i : ParseInput) (s : PhaseState) :
    Shape i.base.n s (parseValueAtFull i s) := by
  simp only [parseValueAtFull]
  by_cases h : i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k)
  · rw [if_pos h]
    exact valueAt_shape (machineFuel i.base) { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1, ip := epAt i.base (i.k + 1) } s
  · rw [if_neg h]
    exact Shape.of_invalid (step_refl s)

theorem walk_ok_final (i : EntryInput) (s : PhaseState)
    (hpre : walkContract.pre i s) (h : (walkFull i s).res = .ok) :
    ∃ records, AcceptFinal s (walkFull i s).state records := by
  obtain ⟨hphase, htape, hcount, herr, href⟩ := hpre
  simp only [walkFull, rootCheck] at h ⊢
  by_cases hr : (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at h ⊢
    have hshape := parseValueAt_shape { base := i.base, depth := 0, k := 0 } s
    have hstep : Step s (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).state :=
      Shape.step_of_ok hshape hr
    by_cases hn : epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k < i.base.n
    · rw [if_pos hn] at h
      exact absurd h (by simp [invOut])
    · rw [if_neg hn] at h ⊢
      refine ⟨(parseValueAtFull { base := i.base, depth := 0, k := 0 } s).state.tape, ?_⟩
      exact ⟨htape, hcount, rfl, rfl, rfl, hstep.ref, hstep.frame⟩
  · rw [if_neg hr] at h
    exact absurd h hr

theorem walk_invalid_reject (i : EntryInput) (s : PhaseState)
    (h : (walkFull i s).res = .invalid) :
    ∃ reason off, Reject s (walkFull i s).state .invalid reason off := by
  simp only [walkFull, rootCheck] at h ⊢
  by_cases hr : (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at h ⊢
    have hshape := parseValueAt_shape { base := i.base, depth := 0, k := 0 } s
    have hstep : Step s (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).state :=
      Shape.step_of_ok hshape hr
    by_cases hn : epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k < i.base.n
    · rw [if_pos hn] at h ⊢
      exact ⟨.trailingData, epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k,
        rfl, hstep.ref, hstep.ext, hstep.frame⟩
    · rw [if_neg hn] at h
      exact absurd h (by simp [okOut])
  · rw [if_neg hr] at h ⊢
    have hshape := parseValueAt_shape { base := i.base, depth := 0, k := 0 } s
    obtain ⟨reason, off, he, hx, href', hf⟩ := Shape.facts_of_invalid hshape h
    exact ⟨reason, off, he, href', hx, hf⟩

theorem walk_limit_reject (i : EntryInput) (s : PhaseState)
    (h : (walkFull i s).res = .limit) :
    ∃ off, off < i.base.n ∧ Reject s (walkFull i s).state .limit .depthExceeded off := by
  simp only [walkFull, rootCheck] at h ⊢
  by_cases hr : (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at h
    by_cases hn : epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k < i.base.n
    · rw [if_pos hn] at h
      exact absurd h (by simp [invOut])
    · rw [if_neg hn] at h
      exact absurd h (by simp [okOut])
  · rw [if_neg hr] at h ⊢
    have hshape := parseValueAt_shape { base := i.base, depth := 0, k := 0 } s
    obtain ⟨off, ho, he, hx, href', hf⟩ := Shape.facts_of_limit hshape h
    exact ⟨off, ho, he, href', hx, hf⟩

theorem walk_abort_reject (i : EntryInput) (s : PhaseState)
    (h : (walkFull i s).res = .aborted) :
    ∃ refuseOff errOff, Abort s (walkFull i s).state refuseOff errOff := by
  simp only [walkFull, rootCheck] at h ⊢
  by_cases hr : (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at h
    by_cases hn : epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k < i.base.n
    · rw [if_pos hn] at h
      exact absurd h (by simp [invOut])
    · rw [if_neg hn] at h
      exact absurd h (by simp [okOut])
  · rw [if_neg hr] at h ⊢
    have hshape := parseValueAt_shape { base := i.base, depth := 0, k := 0 } s
    exact Shape.facts_of_abort hshape h

/-! ## Witnesses -/

private def wState (doc : List Nat) (capacity : Nat) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0, capacity := capacity, anyHi := false, error := none, refusal := none }

private def wCfg : WalkConfig :=
  { validateOnly := false, empty := false, policy := false, paddedBase := false, fastNum := false }

private def bObj : PhaseInput :=
  { n := 2, ep := [0, 1, 2] ++ List.replicate 7 2, xp := [], nxp := 0, depthLimit := 520 }

private def bGap : PhaseInput :=
  { n := 2, ep := [0, 2] ++ List.replicate 8 2, xp := [0], nxp := 1, depthLimit := 520 }

private def bTrail : PhaseInput :=
  { n := 3, ep := [0, 1, 2, 3] ++ List.replicate 7 3, xp := [], nxp := 0, depthLimit := 520 }

private def bScalarTrail : PhaseInput :=
  { n := 3, ep := [0, 2, 3] ++ List.replicate 8 3, xp := [0], nxp := 1, depthLimit := 520 }

private def bSecond : PhaseInput :=
  { n := 4, ep := [0, 4] ++ List.replicate 10 4, xp := [0], nxp := 1, depthLimit := 520 }

private def bBadNum : PhaseInput :=
  { n := 2, ep := [0, 2] ++ List.replicate 8 2, xp := [0], nxp := 1, depthLimit := 520 }

private def bDecimal : PhaseInput :=
  { n := 6, ep := [0, 6] ++ List.replicate 12 6, xp := [0], nxp := 1, depthLimit := 520 }

private def bTrue : PhaseInput :=
  { n := 4, ep := [0, 4] ++ List.replicate 12 4, xp := [0], nxp := 1, depthLimit := 520 }

private def bFalse : PhaseInput :=
  { n := 5, ep := [0, 5] ++ List.replicate 11 5, xp := [0], nxp := 1, depthLimit := 520 }

private def bNull : PhaseInput :=
  { n := 4, ep := [0, 4] ++ List.replicate 12 4, xp := [0], nxp := 1, depthLimit := 520 }

private def bString : PhaseInput :=
  { n := 5, ep := [0, 4] ++ List.replicate 11 5, xp := [0], nxp := 1, depthLimit := 520 }

private def bStringBad : PhaseInput :=
  { n := 4, ep := [0, 4] ++ List.replicate 10 4, xp := [0], nxp := 1, depthLimit := 520 }

private def bCommaTrail : PhaseInput :=
  { n := 4, ep := [0, 1, 2, 3] ++ List.replicate 8 4, xp := [], nxp := 0, depthLimit := 520 }

/-- `{}` accepts and finalizes with the object records. -/
theorem walk_witness_object :
    (walkFull { cfg := wCfg, base := bObj } (wState [0x7B, 0x7D] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bObj } (wState [0x7B, 0x7D] 4)).state.tape =
      [packedWord TAG_OPEN_OBJECT 0 1, packedWord TAG_CLOSE_OBJECT 1 2] ∧
    (walkFull { cfg := wCfg, base := bObj } (wState [0x7B, 0x7D] 4)).state.error =
      some ⟨.ok, .none, 0⟩ := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `1 ` accepts with the number span `[0, 1)`. -/
theorem walk_witness_number_gap :
    (walkFull { cfg := wCfg, base := bGap } (wState [0x31, 0x20] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bGap } (wState [0x31, 0x20] 4)).state.tape =
      [packedWord TAG_NUMBER 0 1] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `{}1` rejects at the root's cursor with `trailingData 2`. -/
theorem walk_witness_trailing :
    (walkFull { cfg := wCfg, base := bTrail } (wState [0x7B, 0x7D, 0x31] 4)).res = .invalid ∧
    (walkFull { cfg := wCfg, base := bTrail } (wState [0x7B, 0x7D, 0x31] 4)).state.error =
      some ⟨.invalid, .trailingData, 2⟩ ∧
    (walkFull { cfg := wCfg, base := bTrail } (wState [0x7B, 0x7D, 0x31] 4)).state.tape =
      [packedWord TAG_OPEN_OBJECT 0 1, packedWord TAG_CLOSE_OBJECT 1 2] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `1 2` rejects at the root's cursor with `trailingData 2`. -/
theorem walk_witness_scalar_trailing :
    (walkFull { cfg := wCfg, base := bScalarTrail } (wState [0x31, 0x20, 0x32] 4)).res = .invalid ∧
    (walkFull { cfg := wCfg, base := bScalarTrail } (wState [0x31, 0x20, 0x32] 4)).state.error =
      some ⟨.invalid, .trailingData, 2⟩ ∧
    (walkFull { cfg := wCfg, base := bScalarTrail } (wState [0x31, 0x20, 0x32] 4)).state.tape =
      [packedWord TAG_NUMBER 0 1] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `1 2 ` rejects the second token at `unexpectedByte 2`. The scalar's
second-token check precedes its record push, so the rejected run emits no
`TAG_NUMBER` (modelled from `scalarAtM`; the pinned body pushes first, which is
not reproduced — see the admitted coverage). -/
theorem walk_witness_second_token :
    (walkFull { cfg := wCfg, base := bSecond } (wState [0x31, 0x20, 0x32, 0x20] 4)).res = .invalid ∧
    (walkFull { cfg := wCfg, base := bSecond } (wState [0x31, 0x20, 0x32, 0x20] 4)).state.error =
      some ⟨.invalid, .unexpectedByte, 2⟩ ∧
    (walkFull { cfg := wCfg, base := bSecond } (wState [0x31, 0x20, 0x32, 0x20] 4)).state.tape = [] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `01` rejects with `badNumber 1`. -/
theorem walk_witness_bad_number :
    (walkFull { cfg := wCfg, base := bBadNum } (wState [0x30, 0x31] 4)).res = .invalid ∧
    (walkFull { cfg := wCfg, base := bBadNum } (wState [0x30, 0x31] 4)).state.error =
      some ⟨.invalid, .badNumber, 1⟩ ∧
    (walkFull { cfg := wCfg, base := bBadNum } (wState [0x30, 0x31] 4)).state.tape = [] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `12.5e3` accepts with the number span `[0, 6)`. -/
theorem walk_witness_decimal :
    (walkFull { cfg := wCfg, base := bDecimal } (wState [0x31, 0x32, 0x2E, 0x35, 0x65, 0x33] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bDecimal } (wState [0x31, 0x32, 0x2E, 0x35, 0x65, 0x33] 4)).state.tape =
      [packedWord TAG_NUMBER 0 6] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `true` accepts with `TAG_TRUE`. -/
theorem walk_witness_true :
    (walkFull { cfg := wCfg, base := bTrue } (wState [0x74, 0x72, 0x75, 0x65] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bTrue } (wState [0x74, 0x72, 0x75, 0x65] 4)).state.tape =
      [packedWord TAG_TRUE 0 4] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `false` accepts with `TAG_FALSE`. -/
theorem walk_witness_false :
    (walkFull { cfg := wCfg, base := bFalse } (wState [0x66, 0x61, 0x6C, 0x73, 0x65] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bFalse } (wState [0x66, 0x61, 0x6C, 0x73, 0x65] 4)).state.tape =
      [packedWord TAG_FALSE 0 5] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `null` accepts with `TAG_NULL`. -/
theorem walk_witness_null :
    (walkFull { cfg := wCfg, base := bNull } (wState [0x6E, 0x75, 0x6C, 0x6C] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bNull } (wState [0x6E, 0x75, 0x6C, 0x6C] 4)).state.tape =
      [packedWord TAG_NULL 0 4] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `"abc"` accepts with the string span `[0, 5)`. -/
theorem walk_witness_string :
    (walkFull { cfg := wCfg, base := bString } (wState [0x22, 0x61, 0x62, 0x63, 0x22] 4)).res = .ok ∧
    (walkFull { cfg := wCfg, base := bString } (wState [0x22, 0x61, 0x62, 0x63, 0x22] 4)).state.tape =
      [packedWord TAG_STRING 0 5] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- An unterminated root string rejects with `unexpectedEnd 0`. -/
theorem walk_witness_string_unterminated :
    (walkFull { cfg := wCfg, base := bStringBad } (wState [0x22, 0x61, 0x62, 0x63] 4)).res = .invalid ∧
    (walkFull { cfg := wCfg, base := bStringBad } (wState [0x22, 0x61, 0x62, 0x63] 4)).state.error =
      some ⟨.invalid, .unexpectedEnd, 0⟩ ∧
    (walkFull { cfg := wCfg, base := bStringBad } (wState [0x22, 0x61, 0x62, 0x63] 4)).state.tape = [] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

/-- `[1,]` (trailing comma) rejects at the `]` position: the post-comma
dispatch goes directly to the value path, so `]` is `unexpectedByte 3`. -/
theorem walk_witness_array_trailing_comma :
    (walkFull { cfg := wCfg, base := bCommaTrail } (wState [0x5B, 0x31, 0x2C, 0x5D] 4)).res = .invalid ∧
    (walkFull { cfg := wCfg, base := bCommaTrail } (wState [0x5B, 0x31, 0x2C, 0x5D] 4)).state.error =
      some ⟨.invalid, .unexpectedByte, 3⟩ ∧
    (walkFull { cfg := wCfg, base := bCommaTrail } (wState [0x5B, 0x31, 0x2C, 0x5D] 4)).state.tape =
      [packedWord TAG_OPEN_ARRAY 0 1, packedWord TAG_NUMBER 1 2, packedWord TAG_COMMA 2 3] := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.parseValueAt_shape
#print axioms Zjson.ParserProof.ModelFull.walk_ok_final
#print axioms Zjson.ParserProof.ModelFull.walk_invalid_reject
#print axioms Zjson.ParserProof.ModelFull.walk_limit_reject
#print axioms Zjson.ParserProof.ModelFull.walk_abort_reject
#print axioms Zjson.ParserProof.ModelFull.walk_witness_object
#print axioms Zjson.ParserProof.ModelFull.walk_witness_number_gap
#print axioms Zjson.ParserProof.ModelFull.walk_witness_trailing
#print axioms Zjson.ParserProof.ModelFull.walk_witness_scalar_trailing
#print axioms Zjson.ParserProof.ModelFull.walk_witness_second_token
#print axioms Zjson.ParserProof.ModelFull.walk_witness_bad_number
#print axioms Zjson.ParserProof.ModelFull.walk_witness_decimal
#print axioms Zjson.ParserProof.ModelFull.walk_witness_true
#print axioms Zjson.ParserProof.ModelFull.walk_witness_false
#print axioms Zjson.ParserProof.ModelFull.walk_witness_null
#print axioms Zjson.ParserProof.ModelFull.walk_witness_string
#print axioms Zjson.ParserProof.ModelFull.walk_witness_string_unterminated
#print axioms Zjson.ParserProof.ModelFull.walk_witness_array_trailing_comma
