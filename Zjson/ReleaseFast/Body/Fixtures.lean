/-
# Body fixtures

The non-vacuity witness is the ASCII string `"abc"`, staged with an entry array
that has one opening entry. The two regressions are the raw surrogate and the
raw noncharacter documents:

* the surrogate document is not valid UTF-8, so no staged run exists and the
  oracle never sees it;
* the raw noncharacter document is valid UTF-8 and stages. On the pol arm the
  policy scan and the reference refuse it while the model accepts it, so
  `BodyOracle` is false; on the nopol arm the same document stages with
  `any_hi = false`, which refutes the prefilter soundness the nopol derivation
  uses. The disagreement is pinned, not claimed aligned.
-/
import Zjson.ReleaseFast.Body.Branches
import Zjson.ReleaseFast.Body.Policy
import Zjson.ParserProof.BodyOracle.Producer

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
open Zjson.ParserProof.Agreement
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Staging

/-! ## Oracle transfer at fixed document data -/

/-- `BodyOracle` reads only the logical length, the entry array and the document
bytes; states and inputs with the same three carry the same oracle. -/
theorem bodyOracle_congr {i j : EntryInput} {s t : PhaseState}
    (hn : i.base.n = j.base.n) (hep : i.base.ep = j.base.ep)
    (hdoc : s.doc = t.doc) (hb : ReferenceFull.BodyOracle j t) :
    ReferenceFull.BodyOracle i s := by
  have hiff : ReferenceFull.BodyOracle i s ↔ ReferenceFull.BodyOracle j t := by
    simp [ReferenceFull.BodyOracle, ModelFull.epAt, hn, hep, hdoc]
  exact hiff.mpr hb

/-! ## The non-vacuity witness: `"abc"` -/

def abcData : List Nat := [0x22, 0x61, 0x62, 0x63, 0x22]

def aAbc : AdapterInput :=
  { data := abcData, maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth, maxTokens := Limits.default.maxTokens }

def stAbc : Staged :=
  { n := 5, doc := abcData, win := paddedWindow abcData 5,
    ep := entryArray abcData 5, xp := [], nxp := 0,
    asciiOk := true, noncharHi := false, anyHi := false,
    capacity := Limits.default.maxTokens, depthLimit := Limits.default.maxDepth }

theorem aAbc_pre : AdapterPre aAbc := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  intro j hj
  have hl : aAbc.data.length = 5 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | k + 5, hk => omega

theorem stAbc_run : StageRun aAbc (.staged stAbc) := by
  have h1 : adapterCheckPasses aAbc := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aAbc := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aAbc := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aAbc := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aAbc.data.take aAbc.n)) = false := by
    with_unfolding_all decide
  have h6 : allocPasses aAbc := by unfold allocPasses; decide
  have h7 : utf8Ok (aAbc.data.take aAbc.n) = true := by
    with_unfolding_all decide
  refine StageRun.staged stAbc h1 h2 h3 h4 h5 h6 h7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [aAbc, stAbc, abcData, AdapterInput.n]
  · simp [aAbc, stAbc, abcData, AdapterInput.n]
  · simp [aAbc, stAbc, abcData, AdapterInput.n]
  · exact Nat.le_refl _
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · rfl

theorem stAbc_ep_length : stAbc.ep.length = 13 := by
  simp [stAbc, entryArray_length]

private theorem stage1_length_abc :
    (stage1Positions (docU8 abcData 5)).length = 2 := by
  with_unfolding_all decide

theorem abc_ep_zero : ModelFull.epAt (stagedBase stAbc) 0 = 0 := by
  with_unfolding_all rfl

theorem abc_ep_one : ModelFull.epAt (stagedBase stAbc) 1 = 4 := by
  with_unfolding_all rfl

theorem abc_ep_sentinel {k : Nat} (hk : 2 ≤ k) :
    ModelFull.epAt (stagedBase stAbc) k = 5 := by
  rw [stagedBase]
  by_cases hlt : k < stAbc.ep.length
  · rw [ModelFull.epAt_of_lt hlt]
    change (entryArray abcData 5).getD k 0 = 5
    rw [entryArray_sentinel abcData 5 k (by rw [stage1_length_abc]; exact hk) (by
      rw [stAbc_ep_length] at hlt; omega)]
  · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hlt)]
    rfl

/-- The only opening entry of `stAbc` is the first one. -/
theorem abc_opening_eq_zero {k : Nat} (hk : k < stAbc.ep.length)
    (hc : (alignCarry (docU8 stAbc.doc stAbc.n)
      (ModelFull.epAt (stagedBase stAbc) k)).inside = false)
    (hq : stAbc.doc.getD (ModelFull.epAt (stagedBase stAbc) k) 0 = 0x22) :
    k = 0 := by
  match k with
  | 0 => rfl
  | 1 => exact absurd hc (by with_unfolding_all decide)
  | k + 2 =>
    have hep := abc_ep_sentinel (k := k + 2) (by omega)
    rw [hep] at hq
    exact absurd hq (by decide)

theorem stAbc_span : StagedBodySpan stAbc := by
  refine ⟨? _⟩
  intro k hk hc hq
  have hk0 := abc_opening_eq_zero hk hc hq
  subst hk0
  rw [abc_ep_zero, abc_ep_one]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  have hj5 : j < 5 := by simpa [stAbc] using hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => omega

theorem stAbc_utf8 : StagedBodyUtf8 stAbc := by
  intro k hk hc hq
  have hk0 := abc_opening_eq_zero hk hc hq
  subst hk0
  rw [abc_ep_zero, abc_ep_one]
  with_unfolding_all decide

theorem stAbc_noNonchar : StagedBodyNoNoncharacter stAbc := by
  intro k hk hc hq
  have hk0 := abc_opening_eq_zero hk hc hq
  subst hk0
  rw [abc_ep_zero, abc_ep_one]
  with_unfolding_all decide

theorem stAbc_bodySafe : StagedBodySafe stAbc :=
  ⟨stAbc_span, stAbc_utf8, stAbc_noNonchar⟩

theorem stAbc_prefilterSound : StagedPrefilterSound stAbc :=
  fun _ => stAbc_noNonchar

theorem stAbc_witness :
    AdapterPre aAbc ∧ StageRun aAbc (.staged stAbc) ∧
      StagedBodySpan stAbc ∧ StagedPrefilterSound stAbc ∧ StagedBodySafe stAbc ∧
      ReferenceFull.BodyOracle ⟨ReferenceFull.cfgCovered, stagedBase stAbc⟩
        (stagedState stAbc) :=
  ⟨aAbc_pre, stAbc_run, stAbc_span, stAbc_prefilterSound, stAbc_bodySafe,
    bodyOracle_of_stagedBodySafe stAbc_bodySafe⟩

/-! ## The raw surrogate is excluded by staging -/

/-- `[0x22, 0xED, 0xA0, 0x80, 0x22]` is invalid UTF-8, so it never reaches a
staged state; the oracle is never asked about it. -/
theorem surrogate_witness :
    utf8Ok Zjson.ParserProof.BodyOracle.surrogateDoc = false ∧
      (∀ (a : AdapterInput) (st : Staged),
        a.data.take a.n = Zjson.ParserProof.BodyOracle.surrogateDoc →
          ¬ StageRun a (.staged st)) := by
  refine ⟨by with_unfolding_all decide, ?_⟩
  intro a st hdoc hrun
  have hutf := (staged_fields hrun).utf8True
  rw [hdoc] at hutf
  exact absurd hutf (by with_unfolding_all decide)

/-- An adapter input with the surrogate document exists; the exclusion is not
vacuous on the input side. -/
theorem surrogate_input_exists :
    ∃ a : AdapterInput,
      a.data.take a.n = Zjson.ParserProof.BodyOracle.surrogateDoc :=
  ⟨{ data := Zjson.ParserProof.BodyOracle.surrogateDoc,
     maxInput := Limits.default.maxInput, maxDepth := Limits.default.maxDepth,
     maxTokens := Limits.default.maxTokens }, by decide⟩

/-! ## The control-byte witness for the refusing direction -/

def ctlData : List Nat := [0x22, 0x01, 0x22]

theorem ctl_span : RawSpanOk ctlData 3 0 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  have hj3 : j < 3 := by simpa using hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => omega

/-- The control-byte body exercises the refusing direction: the UTF-8 and
policy premises hold, the model rejects, and the reference scan refuses. -/
theorem ctl_witness :
    RawSpanOk ctlData 3 0 2 ∧
      utf8Ok (bodyList ctlData 0 2) = true ∧
      (twBodyScan (bodyList ctlData 0 2)).nonchar = false ∧
      ModelFull.bodyVerdict ctlData 0 2 = some (.controlCharacter, 1) ∧
      (∃ e : ScanError,
        scanCharsEnd (StringBody.docView ctlData 3) 1 0 = .error e) ∧
      ReferenceFull.BodyVerdictAt ctlData 3 0 2 := by
  refine ⟨ctl_span, by with_unfolding_all decide, by with_unfolding_all decide,
    by decide, ?_, ?_⟩
  · have hraw : rawVerdict ctlData 0 2 = some (.controlCharacter, 1) := by
      show rawVerdictFrom [0x01] 1 = some (.controlCharacter, 1)
      rw [rawVerdictFrom_control 0x01 [] 1 (by decide)]
    exact (rawVerdict_reject_iff_scanCharsEnd_error ctl_span).mp (by rw [hraw]; simp)
  · exact bodyVerdictAt_of_rawSpanOk_safe ctl_span
      (by with_unfolding_all decide) (by with_unfolding_all decide)

/-! ## The raw noncharacter on the pol and nopol arms -/

def noncharData : List Nat := [0x22, 0xEF, 0xBF, 0xBE, 0x22]

def aNoncharacter : AdapterInput :=
  { data := noncharData, maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth, maxTokens := Limits.default.maxTokens }

def stNoncharacterPol : Staged :=
  { n := 5, doc := noncharData, win := paddedWindow noncharData 5,
    ep := entryArray noncharData 5, xp := [], nxp := 0,
    asciiOk := false, noncharHi := true, anyHi := true,
    capacity := Limits.default.maxTokens, depthLimit := Limits.default.maxDepth }

def stNoncharacterNopol : Staged :=
  { n := 5, doc := noncharData, win := paddedWindow noncharData 5,
    ep := entryArray noncharData 5, xp := [0], nxp := 1,
    asciiOk := false, noncharHi := false, anyHi := false,
    capacity := Limits.default.maxTokens, depthLimit := Limits.default.maxDepth }

theorem aNoncharacter_pre : AdapterPre aNoncharacter := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  intro j hj
  have hl : aNoncharacter.data.length = 5 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | k + 5, hk => omega

theorem stNoncharacterPol_run : StageRun aNoncharacter (.staged stNoncharacterPol) := by
  have h1 : adapterCheckPasses aNoncharacter := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aNoncharacter := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aNoncharacter := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aNoncharacter := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aNoncharacter.data.take aNoncharacter.n)) = false := by
    with_unfolding_all decide
  have h6 : allocPasses aNoncharacter := by unfold allocPasses; decide
  have h7 : utf8Ok (aNoncharacter.data.take aNoncharacter.n) = true := by
    with_unfolding_all decide
  refine StageRun.staged stNoncharacterPol h1 h2 h3 h4 h5 h6 h7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [aNoncharacter, stNoncharacterPol, noncharData, AdapterInput.n]
  · simp [aNoncharacter, stNoncharacterPol, noncharData, AdapterInput.n]
  · simp [aNoncharacter, stNoncharacterPol, noncharData, AdapterInput.n]
  · exact Nat.le_refl _
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · rfl

theorem stNoncharacterNopol_run : StageRun aNoncharacter (.staged stNoncharacterNopol) := by
  have h1 : adapterCheckPasses aNoncharacter := ⟨by decide, by decide⟩
  have h2 : capGuardPasses aNoncharacter := by
    unfold capGuardPasses
    rw [sizeMax64_capBound]
    decide
  have h3 : fallbackPasses aNoncharacter := ⟨by decide, by decide⟩
  have h4 : stagingCheckPasses aNoncharacter := ⟨by decide, by decide⟩
  have h5 : HasBOMB (bytesOf (aNoncharacter.data.take aNoncharacter.n)) = false := by
    with_unfolding_all decide
  have h6 : allocPasses aNoncharacter := by unfold allocPasses; decide
  have h7 : utf8Ok (aNoncharacter.data.take aNoncharacter.n) = true := by
    with_unfolding_all decide
  refine StageRun.staged stNoncharacterNopol h1 h2 h3 h4 h5 h6 h7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [aNoncharacter, stNoncharacterNopol, noncharData, AdapterInput.n]
  · simp [aNoncharacter, stNoncharacterNopol, noncharData, AdapterInput.n]
  · simp [aNoncharacter, stNoncharacterNopol, noncharData, AdapterInput.n]
  · decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · rfl

theorem policy_flag_nonchar :
    (twBodyScan (bodyList noncharData 0 4)).nonchar = true := by
  with_unfolding_all decide

theorem noncharacter_not_safe_pol : ¬ StagedBodySafe stNoncharacterPol := by
  intro hsafe
  have hk : (0 : Nat) < stNoncharacterPol.ep.length := by
    simp [stNoncharacterPol, entryArray_length]
  have hc : (alignCarry (docU8 stNoncharacterPol.doc stNoncharacterPol.n)
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stNoncharacterPol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0) 0 = 0x22 := by
    with_unfolding_all decide
  have hfalse := hsafe.noncharacter 0 hk hc hq
  exact absurd hfalse (by with_unfolding_all decide)

theorem noncharacter_pol_witness :
    StageRun aNoncharacter (.staged stNoncharacterPol) ∧
      stNoncharacterPol.anyHi = true ∧
      ¬ StagedBodySafe stNoncharacterPol ∧
      ¬ ReferenceFull.BodyOracle
          ⟨ReferenceFull.cfgCovered, stagedBase stNoncharacterPol⟩
          (stagedState stNoncharacterPol) ∧
      (twBodyScan (bodyList stNoncharacterPol.doc 0 4)).nonchar = true ∧
      scanCharsEnd (StringBody.docView stNoncharacterPol.doc 5) 1 0 =
        .error (.noncharacter 0) := by
  refine ⟨stNoncharacterPol_run, rfl, noncharacter_not_safe_pol, ?_, ?_, ?_⟩
  · intro hb
    exact Zjson.ParserProof.BodyOracle.noncharacter_not_bodyOracle
      (bodyOracle_congr
        (i := Zjson.ParserProof.BodyOracle.noncharacterInput)
        (j := ⟨ReferenceFull.cfgCovered, stagedBase stNoncharacterPol⟩)
        (s := Zjson.ParserProof.BodyOracle.noncharacterState)
        (t := stagedState stNoncharacterPol) rfl rfl rfl hb)
  · simpa [stNoncharacterPol] using policy_flag_nonchar
  · simpa [StringBody.docView, ReferenceFull.docView, stNoncharacterPol, noncharData] using
      Zjson.ParserProof.StringBytes.model_accepts_raw_noncharacter.2

theorem noncharacter_not_prefix_sound :
    ¬ StagedPrefilterSound stNoncharacterNopol := by
  intro hpref
  have hno := hpref rfl
  have hk : (0 : Nat) < stNoncharacterNopol.ep.length := by
    simp [stNoncharacterNopol, entryArray_length]
  have hc : (alignCarry (docU8 stNoncharacterNopol.doc stNoncharacterNopol.n)
      (ModelFull.epAt (stagedBase stNoncharacterNopol) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stNoncharacterNopol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterNopol) 0) 0 = 0x22 := by
    with_unfolding_all decide
  have hfalse := hno 0 hk hc hq
  exact absurd hfalse (by with_unfolding_all decide)

theorem noncharacter_nopol_witness :
    StageRun aNoncharacter (.staged stNoncharacterNopol) ∧
      stNoncharacterNopol.anyHi = false ∧
      ¬ StagedPrefilterSound stNoncharacterNopol :=
  ⟨stNoncharacterNopol_run, rfl, noncharacter_not_prefix_sound⟩

end Zjson.ReleaseFast.Body
