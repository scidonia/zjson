/-
# Non-vacuity witnesses for the body split

The existing fixtures inhabit the narrowed premise and both split branches:
`stAbc` (accepting ASCII, skip path), `stNoncharacterPol` (raw noncharacter,
scan path, refusal branch), `stNoncharacterNopol` (raw noncharacter, skip path,
prefilter soundness necessary), and the negative control showing that clean does
not imply safe.
-/
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Body.Fixtures

set_option autoImplicit false

namespace Zjson.ReleaseFast.Body

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Pin

/-- `stAbc` is body-clean. -/
theorem stAbc_clean : StagedBodyClean stAbc :=
  ⟨stAbc_span, stAbc_utf8⟩

/-- The skip-path guard on `stAbc`: the no-noncharacter fact from the prefilter
soundness and `anyHi = false`. -/
theorem stAbc_noNonchar_of_skip : StagedBodyNoNoncharacter stAbc :=
  stagedBodyNoNoncharacter_of_skip stAbc_prefilterSound rfl

/-- The old premise recovered on `stAbc`. -/
theorem stAbc_safe_of_clean : StagedBodySafe stAbc :=
  stagedBodySafe_of_stagedBodyClean stAbc_clean stAbc_noNonchar_of_skip

/-! ## `noncharData` entry geometry -/

private theorem nonchar_stage1_length :
    (stage1Positions (docU8 noncharData 5)).length = 2 := by
  with_unfolding_all decide

private theorem noncharPol_ep_length : stNoncharacterPol.ep.length = 13 := by
  simp [stNoncharacterPol, entryArray_length]

private theorem noncharPol_ep_zero : ModelFull.epAt (stagedBase stNoncharacterPol) 0 = 0 := by
  with_unfolding_all decide

private theorem noncharPol_ep_one : ModelFull.epAt (stagedBase stNoncharacterPol) 1 = 4 := by
  with_unfolding_all decide

private theorem noncharPol_ep_sentinel {k : Nat} (hk : 2 ≤ k) :
    ModelFull.epAt (stagedBase stNoncharacterPol) k = 5 := by
  rw [stagedBase]
  by_cases hlt : k < stNoncharacterPol.ep.length
  · rw [ModelFull.epAt_of_lt hlt]
    change (entryArray noncharData 5).getD k 0 = 5
    rw [entryArray_sentinel noncharData 5 k (by rw [nonchar_stage1_length]; exact hk)
      (by rw [noncharPol_ep_length] at hlt; omega)]
  · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hlt)]
    rfl

private theorem noncharPol_opening_eq_zero {k : Nat} (hk : k < stNoncharacterPol.ep.length)
    (hc : (alignCarry (docU8 stNoncharacterPol.doc stNoncharacterPol.n)
      (ModelFull.epAt (stagedBase stNoncharacterPol) k)).inside = false)
    (hq : stNoncharacterPol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterPol) k) 0 = 0x22) :
    k = 0 := by
  match k with
  | 0 => rfl
  | 1 => exact absurd hc (by with_unfolding_all decide)
  | k + 2 =>
      have hep := noncharPol_ep_sentinel (k := k + 2) (by omega)
      rw [hep] at hq
      exact absurd hq (by with_unfolding_all decide)

private theorem noncharPol_span : StagedBodySpan stNoncharacterPol := by
  refine ⟨?spanOk⟩
  intro k hk hc hq
  have hk0 := noncharPol_opening_eq_zero hk hc hq
  subst hk0
  rw [noncharPol_ep_zero, noncharPol_ep_one]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  have hj5 : j < 5 := by simpa [stNoncharacterPol] using hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => omega

private theorem noncharPol_utf8 : StagedBodyUtf8 stNoncharacterPol := by
  intro k hk hc hq
  have hk0 := noncharPol_opening_eq_zero hk hc hq
  subst hk0
  rw [noncharPol_ep_zero, noncharPol_ep_one]
  with_unfolding_all decide

/-- The raw-noncharacter pol fixture is body-clean: a terminated raw span with a
valid UTF-8 body. -/
theorem stNoncharacterPol_clean : StagedBodyClean stNoncharacterPol :=
  ⟨noncharPol_span, noncharPol_utf8⟩

/-- The raw-noncharacter pol fixture inhabits the refusal branch. -/
theorem stNoncharacterPol_refuses : StagedBodyStepRefuses stNoncharacterPol 0 := by
  have hq : StagedBodyQuote stNoncharacterPol 0 = 0 := by with_unfolding_all decide
  have hc : StagedBodyClose stNoncharacterPol 0 = 4 := by with_unfolding_all decide
  unfold StagedBodyStepRefuses
  rw [hq, hc]
  refine ⟨Zjson.ParserProof.StringBytes.model_accepts_raw_noncharacter.1,
    0, false, 18446744073709551615, ?_, ?_, ?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · obtain ⟨-, -, -, -, -, hsc⟩ := noncharacter_pol_witness
    exact ⟨.noncharacter 0, hsc⟩

/-- The prefilter soundness premise is vacuously satisfiable on the scanning
fixture. -/
theorem stNoncharacterPol_prefilterSound : StagedPrefilterSound stNoncharacterPol := by
  intro h
  exact absurd h (by simp [stNoncharacterPol])

/-! ## `noncharData` entry geometry, nopol view -/

private theorem noncharNopol_ep_length : stNoncharacterNopol.ep.length = 13 := by
  simp [stNoncharacterNopol, entryArray_length]

private theorem noncharNopol_ep_zero : ModelFull.epAt (stagedBase stNoncharacterNopol) 0 = 0 := by
  with_unfolding_all decide

private theorem noncharNopol_ep_one : ModelFull.epAt (stagedBase stNoncharacterNopol) 1 = 4 := by
  with_unfolding_all decide

private theorem noncharNopol_ep_sentinel {k : Nat} (hk : 2 ≤ k) :
    ModelFull.epAt (stagedBase stNoncharacterNopol) k = 5 := by
  rw [stagedBase]
  by_cases hlt : k < stNoncharacterNopol.ep.length
  · rw [ModelFull.epAt_of_lt hlt]
    change (entryArray noncharData 5).getD k 0 = 5
    rw [entryArray_sentinel noncharData 5 k (by rw [nonchar_stage1_length]; exact hk)
      (by rw [noncharNopol_ep_length] at hlt; omega)]
  · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hlt)]
    rfl

private theorem noncharNopol_opening_eq_zero {k : Nat} (hk : k < stNoncharacterNopol.ep.length)
    (hc : (alignCarry (docU8 stNoncharacterNopol.doc stNoncharacterNopol.n)
      (ModelFull.epAt (stagedBase stNoncharacterNopol) k)).inside = false)
    (hq : stNoncharacterNopol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterNopol) k) 0 = 0x22) :
    k = 0 := by
  match k with
  | 0 => rfl
  | 1 => exact absurd hc (by with_unfolding_all decide)
  | k + 2 =>
      have hep := noncharNopol_ep_sentinel (k := k + 2) (by omega)
      rw [hep] at hq
      exact absurd hq (by with_unfolding_all decide)

private theorem noncharNopol_span : StagedBodySpan stNoncharacterNopol := by
  refine ⟨?spanOk⟩
  intro k hk hc hq
  have hk0 := noncharNopol_opening_eq_zero hk hc hq
  subst hk0
  rw [noncharNopol_ep_zero, noncharNopol_ep_one]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  have hj5 : j < 5 := by simpa [stNoncharacterNopol] using hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => omega

private theorem noncharNopol_utf8 : StagedBodyUtf8 stNoncharacterNopol := by
  intro k hk hc hq
  have hk0 := noncharNopol_opening_eq_zero hk hc hq
  subst hk0
  rw [noncharNopol_ep_zero, noncharNopol_ep_one]
  with_unfolding_all decide

/-- The raw-noncharacter nopol fixture is body-clean. -/
theorem stNoncharacterNopol_clean : StagedBodyClean stNoncharacterNopol :=
  ⟨noncharNopol_span, noncharNopol_utf8⟩

/-- The nopol fixture carries a raw policy noncharacter. -/
theorem stNoncharacterNopol_not_noNonchar :
    ¬ StagedBodyNoNoncharacter stNoncharacterNopol := by
  intro hno
  have hk : (0 : Nat) < stNoncharacterNopol.ep.length := by
    simp [stNoncharacterNopol, entryArray_length]
  have hc : (alignCarry (docU8 stNoncharacterNopol.doc stNoncharacterNopol.n)
      (ModelFull.epAt (stagedBase stNoncharacterNopol) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stNoncharacterNopol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterNopol) 0) 0 = 0x22 := by
    with_unfolding_all decide
  exact absurd (hno 0 hk hc hq) (by with_unfolding_all decide)

/-- Clean does not imply safe: the removed noncharacter field is not a
consequence of span plus UTF-8. -/
theorem stNoncharacterNopol_clean_not_safe :
    StagedBodyClean stNoncharacterNopol ∧ ¬ StagedBodySafe stNoncharacterNopol :=
  ⟨stNoncharacterNopol_clean,
    fun hsafe => stNoncharacterNopol_not_noNonchar hsafe.noncharacter⟩

/-- The split applies at the pol fixture. -/
theorem stNoncharacterPol_split :
    StagedBodyStepAgrees stNoncharacterPol 0 ∨
      StagedBodyStepRefuses stNoncharacterPol 0 := by
  have hk : (0 : Nat) < stNoncharacterPol.ep.length := by
    simp [stNoncharacterPol, entryArray_length]
  have hc : (alignCarry (docU8 stNoncharacterPol.doc stNoncharacterPol.n)
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stNoncharacterPol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0) 0 = 0x22 := by
    with_unfolding_all decide
  exact stagedBody_step_split stNoncharacterPol_clean (k := 0) hk hc hq

end Zjson.ReleaseFast.Body
