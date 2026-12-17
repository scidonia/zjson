/-
# Agreement: acceptance, its tape projections, and the rejection class

The covered domain (`CoveredPre`) plus the named body hypothesis (`BodyOracle`)
connect the model walk to the pinned reference parser.  This module states the
three agreement targets, with no extra hypotheses:

* `accepts_iff` — whole-document acceptance agreement;
* `accept_tape` — on a model success, the reference tape and the five pinned
  state projections (tape prefix, count, public error, refusal, frame);
* `reject_class` — model invalidity and limit map onto the reference's error
  classes, and the model never aborts.

Five concrete `CoveredPre ∧ BodyOracle` states witness non-triviality: `true`,
`{}`, `[[1]]`, `"a\q"`, and 129 opening brackets.  Each carries its model and
reference outcomes, and the accepting states instantiate the two agreement
targets while the rejecting states instantiate the rejection classes.  The
support lemmas below build those states from a document and its producer entry
array; the body oracle is vacuous on documents with no quote byte.

No exact-diagnostics claim is made: the rejection clauses are class-level, and
the witness rows that happen to agree on a reason are witnesses only.
-/
import Zjson.ParserProof.ReferenceFull.RootBridge

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## The three agreement targets -/

theorem accepts_iff {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s) :
    (walkFull i s).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape := by
  constructor
  · intro hok
    obtain ⟨tape, href, _⟩ := root_ok_ref h hbody hok
    exact ⟨tape, href⟩
  · rintro ⟨tape, href⟩
    exact walk_ok_of_parseBytes_ok h hbody href

theorem accept_tape {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s)
    (hok : (walkFull i s).res = .ok) :
    ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape ∧
      (walkFull i s).state.tape = s.tape ++ packedTokens tape.tokens ∧
      (walkFull i s).state.count = tape.tokens.length ∧
      (walkFull i s).state.error = some ⟨.ok, .none, 0⟩ ∧
      (walkFull i s).state.refusal = s.refusal ∧
      Frame s (walkFull i s).state := by
  obtain ⟨records, htape0, _hcount0, hrecords, hcount, herr, href, hframe⟩ :=
    walk_ok_final i s h.1 hok
  obtain ⟨tape, hparse, htape⟩ := root_ok_ref h hbody hok
  refine ⟨tape, hparse, htape, ?_, herr, href, hframe⟩
  rw [hcount, ← hrecords, htape, htape0]
  simp [packedTokens]

theorem reject_class {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s) :
    ((walkFull i s).res = .invalid →
        ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e)) ∧
    ((walkFull i s).res = .limit →
        parseBytes Limits.default (docBytes s i.base.n) = .error .depthExceeded) ∧
    (walkFull i s).res ≠ .aborted := by
  refine ⟨?_, ?_, ?_⟩
  · intro hinv
    exact root_invalid_ref h hbody hinv
  · intro hlim
    exact root_limit_ref h hbody hlim
  · exact abort_free h

/-! ## Witness support -/

/-- `CoveredPre` for the canonical producer state: entry array from the document, the covered
configuration, the reference default depth, full capacity, doc = win, empty tape, count 0,
no error, no refusal. -/
theorem coveredPre_entryArray {doc : List Nat} {n : Nat} {s : PhaseState}
    (hn : n ≤ doc.length) (hbytes : ∀ j, j < doc.length → doc.getD j 0 < 256)
    (hnmax : n ≤ Limits.default.maxInput)
    (sd : s.doc = doc) (sw : s.win = doc) (st : s.tape = [])
    (sc : s.count = 0) (se : s.error = none) (sr : s.refusal = none)
    (scap : s.capacity = Limits.default.maxTokens) :
    CoveredPre ⟨cfgCovered,
      { n := n, ep := entryArray doc n, xp := [], nxp := 0, depthLimit := Limits.default.maxDepth }⟩ s := by
  have hpre : walkContract.pre ⟨cfgCovered,
      { n := n, ep := entryArray doc n, xp := [], nxp := 0, depthLimit := Limits.default.maxDepth }⟩ s := by
    refine ⟨?_, st, sc, se, sr⟩
    exact
      { tapeCount := by rw [sc, st]; rfl
        room := by rw [sc, scap]; with_unfolding_all decide
        docLen := by rw [sd]; exact hn
        winLen := by rw [sw]; exact hn
        surfaceAgree := by rw [sd, sw]
        epLen := by
          change n + 8 ≤ (entryArray doc n).length
          rw [entryArray_length]
          omega
        xpLen := Nat.zero_le _
        depthBound := by
          change Limits.default.maxDepth ≤ maxDepthBound
          decide }
  refine ⟨hpre, rfl, rfl, rfl, rfl, by rw [sd]; rfl, rfl, hnmax, ?_, ?_⟩
  · rw [scap]; exact Nat.le_refl _
  · intro j hj
    rw [sd]
    exact hbytes j (Nat.lt_of_lt_of_le hj hn)

/-- A byte-list with no `0x22` anywhere makes `BodyOracle` vacuous. -/
theorem bodyOracle_of_no_quote {i : EntryInput} {s : PhaseState}
    (h : ∀ j, s.doc.getD j 0 ≠ 0x22) : BodyOracle i s := by
  intro k _hk _hguard hbyte
  exact absurd hbyte (h _)

/-- `getD` of a list with no `0x22` element. -/
theorem getD_ne_quote_of_all {doc : List Nat}
    (h : doc.all (fun c => c != 0x22) = true) (j : Nat) : doc.getD j 0 ≠ 0x22 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < doc.length
  · have hne : doc[j] ≠ 0x22 := by
      have h' := (List.all_eq_true.mp h) doc[j] (List.getElem_mem hj)
      simpa using h'
    rw [List.getElem?_eq_getElem hj]
    simpa using hne
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
    decide

/-- Bytes of a list whose elements are all below 256. -/
theorem getD_lt_256_of_all {doc : List Nat} (h : doc.all (fun c => c < 256) = true)
    {j : Nat} (hj : j < doc.length) : doc.getD j 0 < 256 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact of_decide_eq_true ((List.all_eq_true.mp h) doc[j] (List.getElem_mem hj))

/-! ## Witness: `true` -/

def wTrueDoc : List Nat := [0x74, 0x72, 0x75, 0x65]

def wTrueState : PhaseState :=
  { doc := wTrueDoc, win := wTrueDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wTrueInput : EntryInput where
  cfg := cfgCovered
  base := { n := 4, ep := entryArray wTrueDoc 4, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

theorem wTrue_pre : CoveredPre wTrueInput wTrueState := by
  refine coveredPre_entryArray (doc := wTrueDoc) (n := 4) (s := wTrueState)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : wTrueDoc.length = 4 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | k + 4, hk => omega

theorem wTrue_body : BodyOracle wTrueInput wTrueState := by
  apply bodyOracle_of_no_quote
  intro j
  exact getD_ne_quote_of_all (doc := wTrueDoc) (by decide) j

theorem wTrue_model : (walkFull wTrueInput wTrueState).res = .ok := by
  with_unfolding_all rfl

theorem wTrue_ref :
    parseBytes Limits.default (docBytes wTrueState wTrueInput.base.n) =
      .ok ⟨docBytes wTrueState wTrueInput.base.n, [.bool true ⟨0, 4⟩]⟩ := by
  with_unfolding_all rfl

theorem wTrue_tape :
    (walkFull wTrueInput wTrueState).state.tape = [packedWord TAG_TRUE 0 4] := by
  with_unfolding_all rfl

theorem wTrue_accepts :
    (walkFull wTrueInput wTrueState).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes wTrueState wTrueInput.base.n) = .ok tape :=
  accepts_iff wTrue_pre wTrue_body

theorem wTrue_accept_tape :
    ∃ tape, parseBytes Limits.default (docBytes wTrueState wTrueInput.base.n) = .ok tape ∧
      (walkFull wTrueInput wTrueState).state.tape =
        wTrueState.tape ++ packedTokens tape.tokens ∧
      (walkFull wTrueInput wTrueState).state.count = tape.tokens.length ∧
      (walkFull wTrueInput wTrueState).state.error = some ⟨.ok, .none, 0⟩ ∧
      (walkFull wTrueInput wTrueState).state.refusal = wTrueState.refusal ∧
      Frame wTrueState (walkFull wTrueInput wTrueState).state :=
  accept_tape wTrue_pre wTrue_body wTrue_model

/-! ## Witness: `{}` -/

def wObjDoc : List Nat := [0x7B, 0x7D]

def wObjState : PhaseState :=
  { doc := wObjDoc, win := wObjDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wObjInput : EntryInput where
  cfg := cfgCovered
  base := { n := 2, ep := entryArray wObjDoc 2, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

theorem wObj_pre : CoveredPre wObjInput wObjState := by
  refine coveredPre_entryArray (doc := wObjDoc) (n := 2) (s := wObjState)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : wObjDoc.length = 2 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | k + 2, hk => omega

theorem wObj_body : BodyOracle wObjInput wObjState := by
  apply bodyOracle_of_no_quote
  intro j
  exact getD_ne_quote_of_all (doc := wObjDoc) (by decide) j

theorem wObj_model : (walkFull wObjInput wObjState).res = .ok := by
  with_unfolding_all rfl

theorem wObj_ref :
    parseBytes Limits.default (docBytes wObjState wObjInput.base.n) =
      .ok ⟨docBytes wObjState wObjInput.base.n,
        [.punct .openBrace ⟨0, 1⟩, .punct .closeBrace ⟨1, 2⟩]⟩ := by
  with_unfolding_all rfl

theorem wObj_tape :
    (walkFull wObjInput wObjState).state.tape =
      [packedWord TAG_OPEN_OBJECT 0 1, packedWord TAG_CLOSE_OBJECT 1 2] := by
  with_unfolding_all rfl

theorem wObj_accepts :
    (walkFull wObjInput wObjState).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes wObjState wObjInput.base.n) = .ok tape :=
  accepts_iff wObj_pre wObj_body

theorem wObj_accept_tape :
    ∃ tape, parseBytes Limits.default (docBytes wObjState wObjInput.base.n) = .ok tape ∧
      (walkFull wObjInput wObjState).state.tape =
        wObjState.tape ++ packedTokens tape.tokens ∧
      (walkFull wObjInput wObjState).state.count = tape.tokens.length ∧
      (walkFull wObjInput wObjState).state.error = some ⟨.ok, .none, 0⟩ ∧
      (walkFull wObjInput wObjState).state.refusal = wObjState.refusal ∧
      Frame wObjState (walkFull wObjInput wObjState).state :=
  accept_tape wObj_pre wObj_body wObj_model

/-! ## Witness: `[[1]]` -/

def wNestedDoc : List Nat := [0x5B, 0x5B, 0x31, 0x5D, 0x5D]

def wNestedState : PhaseState :=
  { doc := wNestedDoc, win := wNestedDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wNestedInput : EntryInput where
  cfg := cfgCovered
  base := { n := 5, ep := entryArray wNestedDoc 5, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

theorem wNested_pre : CoveredPre wNestedInput wNestedState := by
  refine coveredPre_entryArray (doc := wNestedDoc) (n := 5) (s := wNestedState)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : wNestedDoc.length = 5 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | k + 5, hk => omega

theorem wNested_body : BodyOracle wNestedInput wNestedState := by
  apply bodyOracle_of_no_quote
  intro j
  exact getD_ne_quote_of_all (doc := wNestedDoc) (by decide) j

theorem wNested_model : (walkFull wNestedInput wNestedState).res = .ok := by
  with_unfolding_all rfl

theorem wNested_ref :
    parseBytes Limits.default (docBytes wNestedState wNestedInput.base.n) =
      .ok ⟨docBytes wNestedState wNestedInput.base.n,
        [.punct .openBracket ⟨0, 1⟩, .punct .openBracket ⟨1, 2⟩,
          .number ⟨2, 3⟩, .punct .closeBracket ⟨3, 4⟩,
          .punct .closeBracket ⟨4, 5⟩]⟩ := by
  with_unfolding_all rfl

theorem wNested_tape :
    (walkFull wNestedInput wNestedState).state.tape =
      [packedWord TAG_OPEN_ARRAY 0 1, packedWord TAG_OPEN_ARRAY 1 2,
        packedWord TAG_NUMBER 2 3, packedWord TAG_CLOSE_ARRAY 3 4,
        packedWord TAG_CLOSE_ARRAY 4 5] := by
  with_unfolding_all rfl

theorem wNested_accepts :
    (walkFull wNestedInput wNestedState).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes wNestedState wNestedInput.base.n) = .ok tape :=
  accepts_iff wNested_pre wNested_body

theorem wNested_accept_tape :
    ∃ tape, parseBytes Limits.default (docBytes wNestedState wNestedInput.base.n) = .ok tape ∧
      (walkFull wNestedInput wNestedState).state.tape =
        wNestedState.tape ++ packedTokens tape.tokens ∧
      (walkFull wNestedInput wNestedState).state.count = tape.tokens.length ∧
      (walkFull wNestedInput wNestedState).state.error = some ⟨.ok, .none, 0⟩ ∧
      (walkFull wNestedInput wNestedState).state.refusal = wNestedState.refusal ∧
      Frame wNestedState (walkFull wNestedInput wNestedState).state :=
  accept_tape wNested_pre wNested_body wNested_model

/-! ## Witness: `"a\q"` -/

def wEscDoc : List Nat := [0x22, 0x61, 0x5C, 0x71, 0x22]

def wEscState : PhaseState :=
  { doc := wEscDoc, win := wEscDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wEscInput : EntryInput where
  cfg := cfgCovered
  base := { n := 5, ep := entryArray wEscDoc 5, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

theorem wEsc_pre : CoveredPre wEscInput wEscState := by
  refine coveredPre_entryArray (doc := wEscDoc) (n := 5) (s := wEscState)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : wEscDoc.length = 5 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | k + 5, hk => omega

theorem wEsc_body : BodyOracle wEscInput wEscState := by
  intro k hk hout hq
  have h0 : ModelFull.epAt wEscInput.base 0 = 0 := by with_unfolding_all rfl
  have h1 : ModelFull.epAt wEscInput.base 1 = 4 := by with_unfolding_all rfl
  match k with
  | 0 => rw [h0, h1]; exact bodyVerdictAt_bad_escape
  | 1 => exact absurd hout (by with_unfolding_all decide)
  | k + 2 =>
    have hpos : (stage1Positions (docU8 wEscDoc 5)).length = 2 := by
      with_unfolding_all decide
    have hep : ModelFull.epAt wEscInput.base (k + 2) = 5 := by
      by_cases hlt : k + 2 < wEscInput.base.ep.length
      · rw [ModelFull.epAt_of_lt hlt]
        change (entryArray wEscDoc 5).getD (k + 2) 0 = 5
        have hkn : k + 2 < 5 + 8 := by
          have h := hlt
          change k + 2 < (entryArray wEscDoc 5).length at h
          rw [entryArray_length] at h
          exact h
        exact entryArray_sentinel wEscDoc 5 (k + 2) (by omega) hkn
      · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hlt)]
        rfl
    exact absurd hq (by rw [hep]; with_unfolding_all decide)

theorem wEsc_model :
    (walkFull wEscInput wEscState).res = .invalid ∧
      (walkFull wEscInput wEscState).state.error = some ⟨.invalid, .badEscape, 2⟩ := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

theorem wEsc_ref :
    parseBytes Limits.default (docBytes wEscState wEscInput.base.n) =
      .error (.invalid (.badEscape 2)) := by
  with_unfolding_all rfl

theorem wEsc_reject :
    (walkFull wEscInput wEscState).res = .invalid →
      ∃ e, parseBytes Limits.default (docBytes wEscState wEscInput.base.n) =
        .error (.invalid e) :=
  (reject_class wEsc_pre wEsc_body).1

/-! ## Witness: 129 opening brackets -/

/-- The 129-open document.  Its value is `ModelFull.opensDoc 129`
(`List.replicate 129 0x5B`); that definition lives in a module outside this
module's import closure, so the repetition is written here. -/
def wLimitDoc : List Nat := List.replicate 129 0x5B

def wLimitState : PhaseState :=
  { doc := wLimitDoc, win := wLimitDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wLimitInput : EntryInput where
  cfg := cfgCovered
  base := { n := 129, ep := entryArray wLimitDoc 129, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

theorem wLimit_pre : CoveredPre wLimitInput wLimitState := by
  refine coveredPre_entryArray (doc := wLimitDoc) (n := 129) (s := wLimitState)
    (by with_unfolding_all decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  exact getD_lt_256_of_all (doc := wLimitDoc) (by with_unfolding_all decide) hj

theorem wLimit_body : BodyOracle wLimitInput wLimitState := by
  apply bodyOracle_of_no_quote
  intro j
  exact getD_ne_quote_of_all (doc := wLimitDoc) (by with_unfolding_all decide) j

theorem wLimit_model :
    (walkFull wLimitInput wLimitState).res = .limit ∧
      (walkFull wLimitInput wLimitState).state.error =
        some ⟨.limit, .depthExceeded, 128⟩ := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

theorem wLimit_ref :
    parseBytes Limits.default (docBytes wLimitState wLimitInput.base.n) =
      .error .depthExceeded := by
  with_unfolding_all rfl

theorem wLimit_reject :
    (walkFull wLimitInput wLimitState).res = .limit →
      parseBytes Limits.default (docBytes wLimitState wLimitInput.base.n) =
        .error .depthExceeded :=
  (reject_class wLimit_pre wLimit_body).2.1

end Zjson.ParserProof.ReferenceFull

/-! ## Axiom census -/

#print axioms Zjson.ParserProof.ReferenceFull.accepts_iff
#print axioms Zjson.ParserProof.ReferenceFull.accept_tape
#print axioms Zjson.ParserProof.ReferenceFull.reject_class
#print axioms Zjson.ParserProof.ReferenceFull.coveredPre_entryArray
#print axioms Zjson.ParserProof.ReferenceFull.bodyOracle_of_no_quote
#print axioms Zjson.ParserProof.ReferenceFull.getD_ne_quote_of_all
#print axioms Zjson.ParserProof.ReferenceFull.getD_lt_256_of_all
#print axioms Zjson.ParserProof.ReferenceFull.wTrueDoc
#print axioms Zjson.ParserProof.ReferenceFull.wTrueState
#print axioms Zjson.ParserProof.ReferenceFull.wTrueInput
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_pre
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_body
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_model
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_ref
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_tape
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_accepts
#print axioms Zjson.ParserProof.ReferenceFull.wTrue_accept_tape
#print axioms Zjson.ParserProof.ReferenceFull.wObjDoc
#print axioms Zjson.ParserProof.ReferenceFull.wObjState
#print axioms Zjson.ParserProof.ReferenceFull.wObjInput
#print axioms Zjson.ParserProof.ReferenceFull.wObj_pre
#print axioms Zjson.ParserProof.ReferenceFull.wObj_body
#print axioms Zjson.ParserProof.ReferenceFull.wObj_model
#print axioms Zjson.ParserProof.ReferenceFull.wObj_ref
#print axioms Zjson.ParserProof.ReferenceFull.wObj_tape
#print axioms Zjson.ParserProof.ReferenceFull.wObj_accepts
#print axioms Zjson.ParserProof.ReferenceFull.wObj_accept_tape
#print axioms Zjson.ParserProof.ReferenceFull.wNestedDoc
#print axioms Zjson.ParserProof.ReferenceFull.wNestedState
#print axioms Zjson.ParserProof.ReferenceFull.wNestedInput
#print axioms Zjson.ParserProof.ReferenceFull.wNested_pre
#print axioms Zjson.ParserProof.ReferenceFull.wNested_body
#print axioms Zjson.ParserProof.ReferenceFull.wNested_model
#print axioms Zjson.ParserProof.ReferenceFull.wNested_ref
#print axioms Zjson.ParserProof.ReferenceFull.wNested_tape
#print axioms Zjson.ParserProof.ReferenceFull.wNested_accepts
#print axioms Zjson.ParserProof.ReferenceFull.wNested_accept_tape
#print axioms Zjson.ParserProof.ReferenceFull.wEscDoc
#print axioms Zjson.ParserProof.ReferenceFull.wEscState
#print axioms Zjson.ParserProof.ReferenceFull.wEscInput
#print axioms Zjson.ParserProof.ReferenceFull.wEsc_pre
#print axioms Zjson.ParserProof.ReferenceFull.wEsc_body
#print axioms Zjson.ParserProof.ReferenceFull.wEsc_model
#print axioms Zjson.ParserProof.ReferenceFull.wEsc_ref
#print axioms Zjson.ParserProof.ReferenceFull.wEsc_reject
#print axioms Zjson.ParserProof.ReferenceFull.wLimitDoc
#print axioms Zjson.ParserProof.ReferenceFull.wLimitState
#print axioms Zjson.ParserProof.ReferenceFull.wLimitInput
#print axioms Zjson.ParserProof.ReferenceFull.wLimit_pre
#print axioms Zjson.ParserProof.ReferenceFull.wLimit_body
#print axioms Zjson.ParserProof.ReferenceFull.wLimit_model
#print axioms Zjson.ParserProof.ReferenceFull.wLimit_ref
#print axioms Zjson.ParserProof.ReferenceFull.wLimit_reject
