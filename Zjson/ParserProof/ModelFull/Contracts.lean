/-
# Full walk model: the fifteen phase contracts re-realized

The fifteen `PhaseContract` values of `Zjson.ParserProof.Core.Phases`, applied
to this model's runs. Six runs are the `Agreement` runs unchanged (the model's
whitespace, error, grammar, literal, and scalar phases are those runs); the
other nine are the model's own runs. The propositions are exactly the unchanged
contract values with the run identifier replaced; no hypothesis is added and no
post disjunct is dropped.

`objectLoopRun` and `arrayLoopRun` fix the entry cursor at `0`, because
`ContainerInput` carries no cursor; the in-machine callers pass their real
cursor.
-/
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Agreement.ContractBasic
import Zjson.ParserProof.Agreement.ContractScalar
import Zjson.JsonSurface.Writer.Contract

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.JsonSurface.Writer (packedWord)

namespace Contracts

/-! ## The fifteen runs -/

def isWsRun := Agreement.isWsRun

def walkInvalidRun := Agreement.walkInvalidRun

def walkLimitRun := Agreement.walkLimitRun

def numGrammarRun := Agreement.numGrammarRun

def neLitRun := Agreement.neLitRun

def scalarAtRun := Agreement.scalarAtRun

def walkBodyRun (i : BodyInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := walkBodyFull i s
  some (o.state, o.res)

def stringValueAtRun (i : StringInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := stringValueAtFull i s
  some (o.state, o.res)

def parseValueAtRun (i : ParseInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := parseValueAtFull i s
  some (o.state, o.res)

def valueAtTokenRun (i : ValueInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := valueAtFull (machineFuel i.base) i s
  some (o.state, o.res)

def objectLoopRun (i : ContainerInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := objectLoopFull (machineFuel i.base) i s 0
  some (o.state, o.res)

def arrayLoopRun (i : ContainerInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := arrayLoopFull (machineFuel i.base) i s 0
  some (o.state, o.res)

def walkRun (i : EntryInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  let o := walkFull i s
  some (o.state, o.res)

def walkNopolRun (i : EntryInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  walkRun i s

def walkPolRun (i : EntryInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  walkRun i s

/-! ## The six aliases -/

theorem Helpers.isWs_contract : isWsContract.Realized isWsRun := by
  simpa [isWsRun] using Agreement.Helpers.isWs_contract

theorem Error.walkInvalid_contract : walkInvalidContract.Realized walkInvalidRun := by
  simpa [walkInvalidRun] using Agreement.Error.walkInvalid_contract

theorem Error.walkLimit_contract : walkLimitContract.Realized walkLimitRun := by
  simpa [walkLimitRun] using Agreement.Error.walkLimit_contract

theorem Number.numGrammar_contract : numGrammarContract.Realized numGrammarRun := by
  simpa [numGrammarRun] using Agreement.Number.numGrammar_contract

theorem Literal.neLit_contract : neLitContract.Realized neLitRun := by
  simpa [neLitRun] using Agreement.Literal.neLit_contract

theorem Value.scalarAt_contract : scalarAtContract.Realized scalarAtRun := by
  simpa [scalarAtRun] using Agreement.Value.scalarAt_contract

/-! ## The nine model runs -/

theorem Body.walkBody_contract : walkBodyContract.Realized walkBodyRun := by
  intro i s hpre
  obtain ⟨hphase, hqc, hcn⟩ := hpre
  cases hb : bodyVerdict s.doc i.quote i.close with
  | some x =>
      obtain ⟨reason, off⟩ := x
      have he := stringCore_of_invalidBody (base := i.base) (p := i.quote) (close := i.close) (k := 0) hcn hb
      have hrun : walkBodyRun i s = some ((walkBodyFull i s).state, .invalid) := by
        simp [walkBodyRun, walkBodyFull, he, invOut]
      have hstate : (walkBodyFull i s).state = { s with error := some ⟨.invalid, reason, off⟩ } := by
        simp [walkBodyFull, he, invOut]
      refine ⟨(walkBodyFull i s).state, .invalid, hrun, ?_⟩
      rw [hstate]
      exact Or.inr (Or.inl ⟨rfl, reason, off, rfl, rfl, ⟨[], by simp, by simp⟩, by simp [Frame]⟩)
  | none =>
      cases hp : (pushWord s (packedWord TAG_STRING i.quote (i.close + 1))).2 with
      | true =>
          have he := stringCore_of_okBody (base := i.base) (p := i.quote) (close := i.close) (k := 0) hcn hb hp
          have hrun : walkBodyRun i s = some ((walkBodyFull i s).state, .ok) := by
            simp [walkBodyRun, walkBodyFull, he, okOut]
          have hstate : (walkBodyFull i s).state = (pushWord s (packedWord TAG_STRING i.quote (i.close + 1))).1 := by
            simp [walkBodyFull, he, okOut]
          refine ⟨(walkBodyFull i s).state, .ok, hrun, ?_⟩
          rw [hstate]
          exact Or.inl ⟨rfl, pushWord_acceptPushBody' hp⟩
      | false =>
          have he := stringCore_of_abortBody (base := i.base) (p := i.quote) (close := i.close) (k := 0) hcn hb hp
          have hrun : walkBodyRun i s = some ((walkBodyFull i s).state, .aborted) := by
            simp [walkBodyRun, walkBodyFull, he, abortOut]
          have hstate : (walkBodyFull i s).state = { s with error := some ⟨.aborted, .sinkAbort, i.quote + 1⟩, refusal := some ⟨TAPE_REJECT_NONCHARACTER, i.quote + 1⟩ } := by
            simp [walkBodyFull, he, abortOut]
          refine ⟨(walkBodyFull i s).state, .aborted, hrun, ?_⟩
          rw [hstate]
          exact Or.inr (Or.inr ⟨rfl, 0, rfl, rfl, ⟨[], by simp, by simp⟩, by simp [Frame]⟩)

theorem Value.stringValueAt_contract : stringValueAtContract.Realized stringValueAtRun := by
  intro i s hpre
  obtain ⟨hphase, hp, hpc⟩ := hpre
  by_cases hcn : i.close < i.base.n
  · cases hb : bodyVerdict s.doc i.p i.close with
    | some x =>
        obtain ⟨reason, off⟩ := x
        have he := stringCore_of_invalidBody (base := i.base) (p := i.p) (close := i.close) (k := 0) hcn hb
        have hrun : stringValueAtRun i s = some ((stringValueAtFull i s).state, .invalid) := by
          simp [stringValueAtRun, stringValueAtFull, he, invOut]
        have hstate : (stringValueAtFull i s).state = { s with error := some ⟨.invalid, reason, off⟩ } := by
          simp [stringValueAtFull, he, invOut]
        refine ⟨(stringValueAtFull i s).state, .invalid, hrun, ?_⟩
        rw [hstate]
        exact Or.inl ⟨hcn, Or.inr (Or.inl ⟨rfl, reason, off, rfl, rfl, ⟨[], by simp, by simp⟩, by simp [Frame]⟩)⟩
    | none =>
        cases hpush : (pushWord s (packedWord TAG_STRING i.p (i.close + 1))).2 with
        | true =>
            have he := stringCore_of_okBody (base := i.base) (p := i.p) (close := i.close) (k := 0) hcn hb hpush
            have hrun : stringValueAtRun i s = some ((stringValueAtFull i s).state, .ok) := by
              simp [stringValueAtRun, stringValueAtFull, he, okOut]
            have hstate : (stringValueAtFull i s).state = (pushWord s (packedWord TAG_STRING i.p (i.close + 1))).1 := by
              simp [stringValueAtFull, he, okOut]
            refine ⟨(stringValueAtFull i s).state, .ok, hrun, ?_⟩
            rw [hstate]
            exact Or.inl ⟨hcn, Or.inl ⟨rfl, pushWord_acceptPushBody' hpush⟩⟩
        | false =>
            have he := stringCore_of_abortBody (base := i.base) (p := i.p) (close := i.close) (k := 0) hcn hb hpush
            have hrun : stringValueAtRun i s = some ((stringValueAtFull i s).state, .aborted) := by
              simp [stringValueAtRun, stringValueAtFull, he, abortOut]
            have hstate : (stringValueAtFull i s).state = { s with error := some ⟨.aborted, .sinkAbort, i.p + 1⟩, refusal := some ⟨TAPE_REJECT_NONCHARACTER, i.p + 1⟩ } := by
              simp [stringValueAtFull, he, abortOut]
            refine ⟨(stringValueAtFull i s).state, .aborted, hrun, ?_⟩
            rw [hstate]
            exact Or.inl ⟨hcn, Or.inr (Or.inr ⟨rfl, 0, rfl, rfl, ⟨[], by simp, by simp⟩, by simp [Frame]⟩)⟩
  · have hle : i.base.n ≤ i.close := Nat.le_of_not_gt hcn
    have hrun : stringValueAtRun i s = some ((stringValueAtFull i s).state, .invalid) := by
      simp [stringValueAtRun, stringValueAtFull, stringCoreFull, hcn, invOut]
    have hstate : (stringValueAtFull i s).state = { s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ } := by
      simp [stringValueAtFull, stringCoreFull, hcn, invOut]
    refine ⟨(stringValueAtFull i s).state, .invalid, hrun, ?_⟩
    rw [hstate]
    exact Or.inr ⟨hle, rfl, ⟨⟨rfl, rfl, ⟨[], by simp, by simp⟩, by simp [Frame]⟩, rfl⟩⟩

theorem Entry.parseValueAt_contract : parseValueAtContract.Realized parseValueAtRun := by
  intro i s hpre
  refine ⟨(parseValueAtFull i s).state, (parseValueAtFull i s).res, rfl, ?_⟩
  have hshape := parseValueAt_shape i s
  cases hres : (parseValueAtFull i s).res with
  | ok =>
      have hstep := Shape.step_of_ok hshape hres
      exact Or.inl ⟨rfl, hstep.ext, hstep.err, hstep.ref, hstep.frame⟩
  | invalid =>
      obtain ⟨reason, off, he, hx, href, hf⟩ := Shape.facts_of_invalid hshape hres
      exact Or.inr (Or.inl ⟨rfl, ⟨reason, off, ⟨he, href, hx, hf⟩⟩⟩)
  | limit =>
      obtain ⟨off, ho, he, hx, href, hf⟩ := Shape.facts_of_limit hshape hres
      exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨off, ho, ⟨he, href, hx, hf⟩⟩⟩))
  | aborted =>
      obtain ⟨ro, eo, hab⟩ := Shape.facts_of_abort hshape hres
      exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨ro, eo, hab⟩⟩))

theorem Value.valueAtToken_contract : valueAtTokenContract.Realized valueAtTokenRun := by
  intro i s hpre
  refine ⟨(valueAtFull (machineFuel i.base) i s).state,
    (valueAtFull (machineFuel i.base) i s).res, rfl, ?_⟩
  have hshape := valueAt_shape (machineFuel i.base) i s
  cases hres : (valueAtFull (machineFuel i.base) i s).res with
  | ok =>
      exact Or.inl ⟨rfl, valueAt_ok_cases (machineFuel i.base) i s hpre hres⟩
  | invalid =>
      obtain ⟨reason, off, he, hx, href, hf⟩ := Shape.facts_of_invalid hshape hres
      exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨reason, off, ⟨he, href, hx, hf⟩⟩⟩)
  | limit =>
      obtain ⟨off, ho, he, hx, href, hf⟩ := Shape.facts_of_limit hshape hres
      exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨off, ho, ⟨he, href, hx, hf⟩⟩⟩))
  | aborted =>
      obtain ⟨ro, eo, hab⟩ := Shape.facts_of_abort hshape hres
      exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨ro, eo, hab⟩⟩))

theorem Container.objectLoop_contract : objectLoopContract.Realized objectLoopRun := by
  intro i s hpre
  refine ⟨(objectLoopFull (machineFuel i.base) i s 0).state,
    (objectLoopFull (machineFuel i.base) i s 0).res, rfl, ?_⟩
  have hshape := objectLoop_shape (machineFuel i.base) i s 0
  cases hres : (objectLoopFull (machineFuel i.base) i s 0).res with
  | ok =>
      have hstep := Shape.step_of_ok hshape hres
      exact Or.inl ⟨rfl, hstep.ext, hstep.err, hstep.ref, hstep.frame⟩
  | invalid =>
      obtain ⟨reason, off, he, hx, href, hf⟩ := Shape.facts_of_invalid hshape hres
      exact Or.inr (Or.inl ⟨rfl, ⟨reason, off, ⟨he, href, hx, hf⟩⟩⟩)
  | limit =>
      obtain ⟨off, ho, he, hx, href, hf⟩ := Shape.facts_of_limit hshape hres
      exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨off, ho, ⟨he, href, hx, hf⟩⟩⟩))
  | aborted =>
      obtain ⟨ro, eo, hab⟩ := Shape.facts_of_abort hshape hres
      exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨ro, eo, hab⟩⟩))

theorem Container.arrayLoop_contract : arrayLoopContract.Realized arrayLoopRun := by
  intro i s hpre
  refine ⟨(arrayLoopFull (machineFuel i.base) i s 0).state,
    (arrayLoopFull (machineFuel i.base) i s 0).res, rfl, ?_⟩
  have hshape := arrayLoop_shape (machineFuel i.base) i s 0
  cases hres : (arrayLoopFull (machineFuel i.base) i s 0).res with
  | ok =>
      have hstep := Shape.step_of_ok hshape hres
      exact Or.inl ⟨rfl, hstep.ext, hstep.err, hstep.ref, hstep.frame⟩
  | invalid =>
      obtain ⟨reason, off, he, hx, href, hf⟩ := Shape.facts_of_invalid hshape hres
      exact Or.inr (Or.inl ⟨rfl, ⟨reason, off, ⟨he, href, hx, hf⟩⟩⟩)
  | limit =>
      obtain ⟨off, ho, he, hx, href, hf⟩ := Shape.facts_of_limit hshape hres
      exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨off, ho, ⟨he, href, hx, hf⟩⟩⟩))
  | aborted =>
      obtain ⟨ro, eo, hab⟩ := Shape.facts_of_abort hshape hres
      exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨ro, eo, hab⟩⟩))

theorem Entry.walk_contract : walkContract.Realized walkRun := by
  intro i s hpre
  refine ⟨(walkFull i s).state, (walkFull i s).res, rfl, ?_⟩
  cases hres : (walkFull i s).res with
  | ok =>
      exact Or.inl ⟨rfl, walk_ok_final i s hpre hres⟩
  | invalid =>
      obtain ⟨reason, off, hrej⟩ := walk_invalid_reject i s hres
      exact Or.inr (Or.inl ⟨rfl, ⟨reason, off, hrej⟩⟩)
  | limit =>
      obtain ⟨off, ho, hrej⟩ := walk_limit_reject i s hres
      exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨off, ho, hrej⟩⟩))
  | aborted =>
      obtain ⟨ro, eo, hab⟩ := walk_abort_reject i s hres
      exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨ro, eo, hab⟩⟩))

theorem Entry.walkNopol_contract : walkNopolContract.Realized walkNopolRun := by
  intro i s hpre
  obtain ⟨hphase, htape, hcount, herr, href, _⟩ := hpre
  simpa [walkNopolRun, walkNopolContract, walkContract] using
    Entry.walk_contract i s ⟨hphase, htape, hcount, herr, href⟩

theorem Entry.walkPol_contract : walkPolContract.Realized walkPolRun := by
  intro i s hpre
  obtain ⟨hphase, htape, hcount, herr, href, _⟩ := hpre
  simpa [walkPolRun, walkPolContract, walkContract] using
    Entry.walk_contract i s ⟨hphase, htape, hcount, herr, href⟩

/-! ## Trivial-contract and loop-close witnesses -/

private def wsW : PhaseState :=
  { doc := [], win := [], scratch := [], tape := [], count := 0, capacity := 1, anyHi := false, error := none, refusal := none }

private def closeObjState : PhaseState :=
  { doc := [0x7D], win := [0x7D], scratch := [], tape := [], count := 0, capacity := 2, anyHi := false, error := none, refusal := none }

private def closeObjBase : PhaseInput :=
  { n := 1, ep := [0] ++ List.replicate 8 1, xp := [], nxp := 0, depthLimit := 520 }

private def closeArrState : PhaseState :=
  { doc := [0x5D], win := [0x5D], scratch := [], tape := [], count := 0, capacity := 2, anyHi := false, error := none, refusal := none }

private def closeArrBase : PhaseInput :=
  { n := 1, ep := [0] ++ List.replicate 8 1, xp := [], nxp := 0, depthLimit := 520 }

theorem isWs_witness :
    isWsRun 0x20 wsW = some (wsW, true) ∧ isWsRun 0x41 wsW = some (wsW, false) := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

theorem walkInvalid_witness :
    walkInvalidRun { reason := .unexpectedEnd, offset := 0 } wsW =
      some ({ wsW with error := some ⟨.invalid, .unexpectedEnd, 0⟩ }, .invalid) := by
  with_unfolding_all rfl

theorem walkLimit_witness :
    walkLimitRun { reason := .depthExceeded, offset := 1 } wsW =
      some ({ wsW with error := some ⟨.limit, .depthExceeded, 1⟩ }, .limit) := by
  with_unfolding_all rfl

theorem numGrammar_empty_witness :
    numGrammarRun { fastNum := false, p := [], n := 0 } wsW = some (wsW, (false, some 0)) := by
  with_unfolding_all rfl

theorem neLit_truncated_witness :
    neLitRun { paddedBase := false, q := [0x74, 0x72, 0x75], n := 3, lit := LIT_TRUE, ln := 4 } wsW =
      some (wsW, (false, some 3)) := by
  with_unfolding_all rfl

theorem objectLoop_witness_close :
    objectLoopRun { base := closeObjBase, depth := 0 } closeObjState =
      some ({ closeObjState with tape := [packedWord TAG_CLOSE_OBJECT 0 1], count := 1 }, .ok) := by
  with_unfolding_all rfl

theorem arrayLoop_witness_close :
    arrayLoopRun { base := closeArrBase, depth := 0 } closeArrState =
      some ({ closeArrState with tape := [packedWord TAG_CLOSE_ARRAY 0 1], count := 1 }, .ok) := by
  with_unfolding_all rfl

end Contracts

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.Contracts.Helpers.isWs_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Error.walkInvalid_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Error.walkLimit_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Number.numGrammar_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Literal.neLit_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Value.scalarAt_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Body.walkBody_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Value.stringValueAt_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Entry.parseValueAt_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Value.valueAtToken_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Container.objectLoop_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Container.arrayLoop_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Entry.walk_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Entry.walkNopol_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.Entry.walkPol_contract
#print axioms Zjson.ParserProof.ModelFull.Contracts.isWs_witness
#print axioms Zjson.ParserProof.ModelFull.Contracts.walkInvalid_witness
#print axioms Zjson.ParserProof.ModelFull.Contracts.walkLimit_witness
#print axioms Zjson.ParserProof.ModelFull.Contracts.numGrammar_empty_witness
#print axioms Zjson.ParserProof.ModelFull.Contracts.neLit_truncated_witness
#print axioms Zjson.ParserProof.ModelFull.Contracts.objectLoop_witness_close
#print axioms Zjson.ParserProof.ModelFull.Contracts.arrayLoop_witness_close
