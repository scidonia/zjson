/-
# A concrete body-oracle application at the `object` corpus row

`bodyOracle_of_rawBodySpan` is applied to the tracked `corpus/object.json`
document `{"a":1}`. The string-opening entry at document position `1` carries
the admitted raw body span `(1, 3)` — the body is the single byte `0x61` (`a`) —
so the producer yields `ReferenceFull.BodyOracle objectInput objectState` for the
object row's staging allocation `Stage1.entryArray objectDoc 7`.

This is a corpus instance, not a per-run gate. `ModelFull.walkFull` takes no
`BodyOracle` hypothesis and computes its own source-scan `bodyVerdict`; the
model's verdict is separately checked to accept the same body. The producer and
its general hypothesis remain available for other rows, and this record does not
claim the corpus as a global instance.

Run the checker from the repository root:

    lake env lean --run Zjson/ParserProof/Consumer/BodyOracleCheck.lean

It prints `body-oracle object produced model-verdict=none` and exits zero only
when the model's body verdict accepts the object body.
-/
import Zjson.ParserProof.BodyOracle.Producer
import Zjson.ParserProof.Stage1.Witnesses

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.Consumer

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.StringBytes

/-- The tracked `corpus/object.json` document `{"a":1}`, byte for byte. -/
def objectDoc : List Nat := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]

/-- The concrete phase state carrying the object document. -/
def objectState : PhaseState :=
  { doc := objectDoc, win := objectDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

/-- The object row's parser input: the model's staging allocation
`Stage1.entryArray objectDoc 7` and the covered policy configuration. -/
def objectInput : EntryInput where
  cfg := ReferenceFull.cfgCovered
  base := { n := 7, ep := Stage1.entryArray objectDoc 7, xp := [], nxp := 0,
            depthLimit := 128 }

/-- The object row's staging allocation, as the stage-1 witness computes it. -/
theorem objectInput_ep :
    objectInput.base.ep = [0, 1, 3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7] := by
  simp [objectInput, objectDoc, Zjson.ParserProof.Stage1.witness_object]

/-- The object row's body span `(1, 3)` is an admitted raw span: the delimiter
scan finds the closing quote at `3`, the opening byte is the quote, and the raw
scan accepts the body `[0x61]`. -/
theorem rawBodySpan_object :
    Zjson.ParserProof.BodyOracle.RawBodySpan objectDoc 7 1 3 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | k + 7 => omega
  · show rawVerdictFrom [0x61] 2 = none
    rw [rawVerdictFrom_ascii 0x61 [] 2 (by decide) (by decide) (by decide)]
    simp

/-- **The concrete application.** The producer, applied at the object row,
yields `ReferenceFull.BodyOracle objectInput objectState`. -/
theorem bodyOracle_object :
    ReferenceFull.BodyOracle objectInput objectState := by
  apply Zjson.ParserProof.BodyOracle.bodyOracle_of_rawBodySpan
  intro k hk hcarry hquote
  have hArr : objectInput.base.ep =
      [0, 1, 3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7] := objectInput_ep
  match k with
  | 0 =>
      have h0 : ModelFull.epAt objectInput.base 0 = 0 := by
        rw [ModelFull.epAt_of_lt (by rw [hArr]; decide), hArr]
        rfl
      rw [h0] at hquote
      exact absurd hquote (by with_unfolding_all decide)
  | 1 =>
      have h1 : ModelFull.epAt objectInput.base 1 = 1 := by
        rw [ModelFull.epAt_of_lt (by rw [hArr]; decide), hArr]
        rfl
      have h2 : ModelFull.epAt objectInput.base 2 = 3 := by
        rw [ModelFull.epAt_of_lt (by rw [hArr]; decide), hArr]
        rfl
      rw [h1, h2]
      exact rawBodySpan_object
  | 2 =>
      exact absurd hcarry (by with_unfolding_all decide)
  | 3 =>
      have h3 : ModelFull.epAt objectInput.base 3 = 4 := by
        rw [ModelFull.epAt_of_lt (by rw [hArr]; decide), hArr]
        rfl
      rw [h3] at hquote
      exact absurd hquote (by with_unfolding_all decide)
  | 4 =>
      have h4 : ModelFull.epAt objectInput.base 4 = 5 := by
        rw [ModelFull.epAt_of_lt (by rw [hArr]; decide), hArr]
        rfl
      rw [h4] at hquote
      exact absurd hquote (by with_unfolding_all decide)
  | 5 =>
      have h5 : ModelFull.epAt objectInput.base 5 = 6 := by
        rw [ModelFull.epAt_of_lt (by rw [hArr]; decide), hArr]
        rfl
      rw [h5] at hquote
      exact absurd hquote (by with_unfolding_all decide)
  | k + 6 =>
      have hk15 : k + 6 < 15 := by
        have h := hk
        rw [hArr] at h
        simpa using h
      have hArrApp : objectInput.base.ep =
          [0, 1, 3, 4, 5, 6] ++ List.replicate 9 7 := by
        rw [hArr]
        rfl
      have hsent : ModelFull.epAt objectInput.base (k + 6) = 7 := by
        rw [ModelFull.epAt_of_lt hk, hArrApp]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        rw [List.getElem?_replicate]
        have hsub : k + 6 - [0, 1, 3, 4, 5, 6].length = k := by simp
        have hk9 : k < 9 := by omega
        simp [hsub, hk9]
      rw [hsent] at hquote
      exact absurd hquote (by with_unfolding_all decide)

/-- The model's own source-scan verdict accepts the same body the raw span
admits. -/
example : ModelFull.bodyVerdict objectDoc 1 3 = none := by decide

#guard (ModelFull.bodyVerdict objectDoc 1 3).isNone

/-- Print the admission line, failing loudly if the model body verdict does not
accept the object body. -/
def runCheck : IO Unit := do
  unless ModelFull.bodyVerdict objectDoc 1 3 = none do
    IO.eprintln "body-oracle check: the model body verdict refuses the object body"
    IO.Process.exit 1
  IO.println "body-oracle object produced model-verdict=none"

end Zjson.ParserProof.Consumer

def main : IO Unit := Zjson.ParserProof.Consumer.runCheck
