/-
# Shipped parser source carrier

This module packages the closed source semantics of the shipped fused parser
entry into a reusable carrier theorem over the concrete singleton/allocator/
environment instance used by the source closures.

The shipped parser source is closed slice-by-slice in
`SourceWalls/ParserEntrySource.lean` and `SourceWalls/ParserEntryFusedAgreement.lean`:
`sourceFullInvOps` is the complete source `ParserInvOps` instance over
`sampleSingletons`, `m1Alloc`, and `dictEnv`, and `parserRunSourceInv` is the
composed source `Parser.run`.  The parser entry contract (`C15`) gives the
cursor, refusal and no-fuel-exhaustion facts; the fused-model agreement (`C17`)
relates the source run to `ModelFused.fusedParseWith` at the document fuel
bound.

This module fixes the canonical source carrier state for a byte document
(`witnessState bs 0 witnessRootSink`), derives its `ParserInv` and key-cache
content facts, and exposes:

* `shippedParserSourceRun`: the shipped source `Parser.run` over
  `sourceFullInvOps` on that canonical state;
* `shippedParserCarrier_sourcePins`: the exact `Inventory` SHA-256 pins of the
  five shipped parser source files;
* `shippedParserSourceRun_contract`: the C15 contract instantiated at the
  canonical carrier state;
* `shippedParserSourceRun_fusedModel_agreement`: the C17 agreement
  instantiated at the canonical carrier state;
* `shippedParserSourceRun_entryAgreement`: for every BOM-free strict-UTF8
  document, the source run's accepted and refused outcomes agree with the
  shipped pure entry `ModelFused.entry`, and the source run is never out of
  fuel (C15);
* `shippedParserSourceRun_acceptedAgreement`: on every BOM-free document
  (without a strict-UTF-8 premise), an accepted source run carries the exact
  pure entry value and DOM root-slot denotation;
* `shippedParserSourceRun_entryAgreement_total`: on every BOM-free document
  (without a strict-UTF-8 premise), accepted outcomes agree with the pure
  entry, refusals resolve to the structural mapping under strict UTF-8 or the
  whole-document `badUtf8` verdict otherwise, and the run never exhausts fuel;
* `shippedParserSourceRun_entryAgreement_witnesses`: concrete non-vacuity
  witnesses for accepted `[]`/`[1]` and refused `[]`/`[0x5D]`.

The C17 document/verdict statement covers accepted and refused outcomes; the
non-refused source-error coverage is added at the parser catch switch by
`SourceWalls/ParserFrameCoverage.lean` (`materializeInnerParserExit_nonRefused_error`),
which propagates every `NoMemory`/`PyError`/`BadTape`/other source error to its
exact `Fail` member with the deferred-deinit final memory.  The outer
`materializeInner` all-cell frame is proved there too
(`materializeInnerSourcePost_frame` for the full source parser operations and
any all-cell-framing tiny builder, with no BOM or strict-UTF-8 premise).  The
witness-qualified parser step over a fresh internal call-local outcome cell and
an arbitrary checker `u : Utf8CheckOp` satisfies
`MaterializeTransitionAdmissible` and `ParserAdmissible`
(`witnessMaterializeRun_materializeTransition`,
`witnessMaterializeRun_parserAdmissible`); this module re-exports that
witness-qualified surface as
`shippedParserCarrier_witnessMaterializeFrame` for M7.  It is **not** the
shipped ABI caller-supplied outcome-cell transition: writing a pre-existing
outcome cell necessarily changes that cell, so the generic frame theorem is
stated with the exact `id ≠ outDesc.alloc` exclusion and the witness run
allocates its outcome cell internally.  The C19 value denotation in
`SourceWalls/MaterializeInnerSource.lean` carries no `strictUtf8` premise:
accepted-path agreement is unconditional on strict UTF-8/BOM (it retains the
ordinary parser-state hypotheses; `parserRun_fusedModel_agreement_ok`), and
non-UTF-8 refusals resolve to `badUtf8` at the model level
(`parserRun_refused_nonUtf8`).  The tiny builder's accepted model grammar
(`TinyAcceptGrammar.lean`) and CPython value denotation (`TinyValueDenotes`,
typed through `ParserValueDenotes`) are exposed here together with the
proof that the shipped source run accepts every document in
`ModelFused.tinyAccept`'s accepted domain: all five shipped `Tiny` method
branches are discharged (`TinyValueFuelValueSpec_of_containerBranches`,
`tinyValueFuelValueSpec`), so the per-value source contract and the
unconditional agreement `shippedTiny_tinyAccept_agreement` are exposed here
together with the source entry agreement
`shippedParserSource_tinyAcceptValue` and concrete nonempty object accepting
witnesses.  No Z0 `Program` is claimed.

The remaining obligation for a full `ShippedSourceClosure` is the Z0 carrier
itself: no Z0 `Program` translation of the full parser exists (`Inventory.lean`
pins the source files without a Z0 translation, and `SourceParser.lean` states
that no `RefinesSource` claim is made for the shipped parser entry).  The
generic wall `w_refinesSource_wall` does not obstruct a carrier with restricted
entry arguments, so the minimal next theorem is a concrete `Program` whose
entry encodes the shipped parser path together with
`RefinesSource shippedParserProgram shippedParserOracle shippedParserModel`
and its `FuelAdequate` conjunct.  The source-level agreement proved here is the
document/verdict half of that future `RefinesSource` observation, not a
substitute for it; `RefinesSource` itself is not weakened or instantiated by
this module.
-/
import Zjson.ParserProof.FusedRefinement.Inventory
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntrySource
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18WitnessLemmas
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTrace
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserFrameCoverage
import Zjson.ParserProof.FusedRefinement.SourceWalls.TinyAcceptAgreement
import Zjson.ParserProof.ModelFused.Laws
import Zjson.ParserProof.ModelFused.Witnesses

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.ParserProof.ModelFused

/-! ## Canonical shipped parser source carrier -/

/-- The complete shipped source parser operation bundle over the sample
singletons, the total M1 allocator, and the dictionary environment. -/
noncomputable def shippedParserSourceOps : ParserInvOps sampleSingletons :=
  sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)

/-- The canonical parser source state for a byte document: full cursor range,
an empty inline fused sink, empty memory, and the initial key cache. -/
def shippedParserSourceInitialState (bs : Bytes) : ParserState :=
  witnessState bs 0 witnessRootSink

/-- The shipped source `Parser.run` on a byte document at the canonical carrier
state. -/
noncomputable def shippedParserSourceRun (bs : Bytes) : ScanOutcome ParserState :=
  parserRunSourceInv shippedParserSourceOps
    (shippedParserSourceInitialState bs)

theorem shippedParserSourceInitial_inv (bs : Bytes) :
    ParserInv sampleSingletons (shippedParserSourceInitialState bs) :=
  witnessState_parserInv bs 0 witnessRootSink witnessRootSink_domInv
    (Nat.zero_le _)

theorem shippedParserSourceInitial_keyCacheContent (bs : Bytes) :
    ParserKeyCacheContent (shippedParserSourceInitialState bs) :=
  parserKeyCacheContent_witnessState bs 0

theorem shippedParserSourceInitial_shape (bs : Bytes) :
    (shippedParserSourceInitialState bs).n = bs.size ∧
      (shippedParserSourceInitialState bs).i = 0 ∧
      (shippedParserSourceInitialState bs).doc = bs :=
  ⟨rfl, rfl, rfl⟩

/-- Exact source-pin manifest for the shipped parser files carried by this
module (`Inventory.sourceManifest_holds`), restating the five SHA-256 digests
explicitly for the carrier handoff. -/
theorem shippedParserCarrier_sourcePins :
    SourceManifest ∧
      fusedExtFile.sha256 =
        "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae" ∧
      sinkFile.sha256 =
        "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a" ∧
      domFile.sha256 =
        "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78" ∧
      tinyExtFile.sha256 =
        "4dd08e78fc2d7fa15baba63e8248674d65d9eb057b111c031d208a9eb4a45926" ∧
      jsonExtFile.sha256 =
        "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11" :=
  ⟨sourceManifest_holds, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Instantiated source contract and fused-model agreement -/

/-- The C15 full `Parser.run` source contract at the canonical shipped carrier
state: composed outcome, cursor/refusal postconditions, and no fuel
exhaustion. -/
theorem shippedParserSourceRun_contract (bs : Bytes) :
    ParserRunComposedOutcome sampleSingletons
        (shippedParserSourceInitialState bs) (shippedParserSourceRun bs) ∧
      (∀ t, shippedParserSourceRun bs = .ok t →
        t.cacheOn = parserCacheUsable (shippedParserSourceInitialState bs) ∧
          t.i = (shippedParserSourceInitialState bs).n ∧
          t.refusal = (shippedParserSourceInitialState bs).refusal) ∧
      (∀ t e, shippedParserSourceRun bs = .error t e →
        t.cacheOn = parserCacheUsable (shippedParserSourceInitialState bs) ∧
          (e ≠ .refused →
            t.refusal = (shippedParserSourceInitialState bs).refusal)) ∧
      ParserOutcomeNotOutOfFuel (shippedParserSourceRun bs) :=
  parserRun_source_contract_full (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
    (shippedParserSourceInitial_inv bs)

/-- Source-level fuel adequacy for the shipped parser carrier: the closed
`Parser.run` fuel bound never reaches the `outOfFuel` sentinel.  This is the
source-level fuel component of the future Z0 `FuelAdequate` instance. -/
theorem shippedParserSourceFuelAdequate (bs : Bytes) :
    ∃ r : ScanOutcome ParserState,
      shippedParserSourceRun bs = r ∧ ParserOutcomeNotOutOfFuel r :=
  ⟨shippedParserSourceRun bs, rfl, (shippedParserSourceRun_contract bs).2.2.2⟩

/-- Every shipped parser source run produces either an accepted or an error
outcome, never the out-of-fuel sentinel. -/
theorem shippedParserSourceRun_cases (bs : Bytes) :
    (∃ t : ParserState, shippedParserSourceRun bs = .ok t) ∨
      (∃ (t : ParserState) (e : ScanError),
        shippedParserSourceRun bs = .error t e) := by
  cases h : shippedParserSourceRun bs with
  | ok t => exact Or.inl ⟨t, rfl⟩
  | error t e => exact Or.inr ⟨t, e, rfl⟩
  | outOfFuel t =>
      have hno := (shippedParserSourceRun_contract bs).2.2.2
      rw [h] at hno
      change False at hno
      exact False.elim hno

/-- The C17 fused-model agreement at the canonical shipped carrier state. -/
theorem shippedParserSourceRun_fusedModel_agreement (bs : Bytes)
    (hnoBOM : ¬ HasBOMB bs)
    (hutf : ModelFused.strictUtf8 bs = true) :
    (∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : ModelFused.Parsed 0,
        ModelFused.fusedParseWith bs (ModelFused.docFuel bs) =
          .ok p.value ∧
        ∃ slot : Option ObjId,
          ParserRootSlot t.snk slot ∧
          (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
            ParserNullPlaceholder t.snk slot)) ∧
    (∀ t, shippedParserSourceRun bs = .error t .refused →
      ∃ out, ModelFused.fusedParseWith bs (ModelFused.docFuel bs) = out ∧
        ((t.refusal.depth = true ∧
            out = .depthExceeded t.refusal.offset) ∨
          (t.refusal.depth = false ∧
            ∃ rr, out = .invalid rr ∧
              rr.offset = t.refusal.offset ∧
              sinkReasonOfModel rr.reason = t.refusal.reason))) ∧
    (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hr : parserRunSourceInv
        (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
          (by decide : dictEnv.layout.sequence.Assumptions)
          (by decide : dictEnv.layout.unicode.Assumptions))
        (shippedParserSourceInitialState bs) = .ok t := by
      change shippedParserSourceRun bs = .ok t
      exact ht
    have h := parserRun_fusedModel_agreement (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
      (s0 := shippedParserSourceInitialState bs)
      (shippedParserSourceInitial_inv bs)
      (shippedParserSourceInitial_keyCacheContent bs)
      rfl rfl hnoBOM hutf (.ok t) hr
    simp only at h
    exact h
  · intro t ht
    have hr : parserRunSourceInv
        (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
          (by decide : dictEnv.layout.sequence.Assumptions)
          (by decide : dictEnv.layout.unicode.Assumptions))
        (shippedParserSourceInitialState bs) = .error t .refused := by
      change shippedParserSourceRun bs = .error t .refused
      exact ht
    have h := parserRun_fusedModel_agreement (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
      (s0 := shippedParserSourceInitialState bs)
      (shippedParserSourceInitial_inv bs)
      (shippedParserSourceInitial_keyCacheContent bs)
      rfl rfl hnoBOM hutf (.error t .refused) hr
    simp only at h
    exact h
  · intro t ht
    have hr : parserRunSourceInv
        (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
          (by decide : dictEnv.layout.sequence.Assumptions)
          (by decide : dictEnv.layout.unicode.Assumptions))
        (shippedParserSourceInitialState bs) = .outOfFuel t := by
      change shippedParserSourceRun bs = .outOfFuel t
      exact ht
    have h := parserRun_fusedModel_agreement (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
      (s0 := shippedParserSourceInitialState bs)
      (shippedParserSourceInitial_inv bs)
      (shippedParserSourceInitial_keyCacheContent bs)
      rfl rfl hnoBOM hutf (.outOfFuel t) hr
    simp only at h

/-- The shipped source `Parser.run` carrier agrees with the pure parser entry on
every BOM-free strict-UTF8 document: accepted and refused source outcomes carry
the exact model outcome (with root slot/value denotation on acceptance and
`rejectOf` reason/offset mapping on refusal); non-refused errors and the
out-of-fuel sentinel are excluded as in C17/C15. -/
theorem shippedParserSourceRun_entryAgreement (bs : Bytes)
    (hnoBOM : ¬ HasBOMB bs)
    (hutf : ModelFused.strictUtf8 bs = true) :
    (∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : ModelFused.Parsed 0,
        ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot)) ∧
      (∀ t, shippedParserSourceRun bs = .error t .refused →
        ∃ out, ModelFused.entry bs = out ∧
          ((t.refusal.depth = true ∧
              out = .depthExceeded t.refusal.offset) ∨
            (t.refusal.depth = false ∧
              ∃ rr, out = .invalid rr ∧
                rr.offset = t.refusal.offset ∧
                sinkReasonOfModel rr.reason = t.refusal.reason))) ∧
      (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t) := by
  have hben : HasBOMB bs = false := by
    cases h : HasBOMB bs with
    | false => rfl
    | true => exact absurd h hnoBOM
  have hentry : ModelFused.entry bs = ModelFused.fusedParse bs :=
    ModelFused.entry_eq_fused_holds bs hben
  have hentryFused : ModelFused.entry bs =
      ModelFused.fusedParseWith bs (ModelFused.docFuel bs) := by
    simpa [ModelFused.fusedParse] using hentry
  have hag := shippedParserSourceRun_fusedModel_agreement bs hnoBOM hutf
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hfused, slot, hroot, hval⟩ := hag.1 t ht
    exact ⟨p, hentryFused.trans hfused, slot, hroot, hval⟩
  · intro t ht
    obtain ⟨out, hfused, hmap⟩ := hag.2.1 t ht
    exact ⟨out, hentryFused.trans hfused, hmap⟩
  · exact hag.2.2

/-- Accepted-path entry agreement without a strict-UTF-8 premise: on every
BOM-free document, a successful shipped source `Parser.run` carries the exact
pure entry value and its DOM root-slot denotation.  The refused/depth mapping
is the only part that consults `ModelFused.strictUtf8`. -/
theorem shippedParserSourceRun_acceptedAgreement (bs : Bytes)
    (hnoBOM : ¬ HasBOMB bs) :
    ∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : ModelFused.Parsed 0,
        ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot) := by
  have hben : HasBOMB bs = false := by
    cases h : HasBOMB bs with
    | false => rfl
    | true => exact absurd h hnoBOM
  have hentry : ModelFused.entry bs = ModelFused.fusedParse bs :=
    ModelFused.entry_eq_fused_holds bs hben
  have hentryFused : ModelFused.entry bs =
      ModelFused.fusedParseWith bs (ModelFused.docFuel bs) := by
    simpa [ModelFused.fusedParse] using hentry
  intro t ht
  have hr : parserRunSourceInv shippedParserSourceOps
      (shippedParserSourceInitialState bs) = .ok t := ht
  obtain ⟨p, hf, slot, hroot, hval⟩ :=
    parserRun_fusedModel_agreement_ok (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
      (s0 := shippedParserSourceInitialState bs)
      (shippedParserSourceInitial_inv bs)
      (shippedParserSourceInitial_keyCacheContent bs)
      rfl rfl hnoBOM hr
  exact ⟨p, hentryFused.trans hf, slot, hroot, hval⟩

/-- Total shipped source entry agreement without a strict-UTF-8 premise: on
every BOM-free document, accepted runs carry the exact pure entry value;
refused runs map to the structural refusal/depth verdict under strict UTF-8 or
to the whole-document `badUtf8` verdict otherwise; and the run is never out of
fuel. -/
theorem shippedParserSourceRun_entryAgreement_total (bs : Bytes)
    (hnoBOM : ¬ HasBOMB bs) :
    (∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : ModelFused.Parsed 0,
        ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot)) ∧
    (∀ t, shippedParserSourceRun bs = .error t .refused →
      (ModelFused.strictUtf8 bs = true ∧
        ∃ out, ModelFused.entry bs = out ∧
          ((t.refusal.depth = true ∧
              out = .depthExceeded t.refusal.offset) ∨
            (t.refusal.depth = false ∧
              ∃ rr, out = .invalid rr ∧
                rr.offset = t.refusal.offset ∧
                sinkReasonOfModel rr.reason = t.refusal.reason))) ∨
      (ModelFused.strictUtf8 bs = false ∧
        ModelFused.entry bs = .invalid ⟨.badUtf8, bs.length⟩)) ∧
    (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t) := by
  have hben : HasBOMB bs = false := by
    cases h : HasBOMB bs with
    | false => rfl
    | true => exact absurd h hnoBOM
  have hentry : ModelFused.entry bs = ModelFused.fusedParse bs :=
    ModelFused.entry_eq_fused_holds bs hben
  have hentryFused : ModelFused.entry bs =
      ModelFused.fusedParseWith bs (ModelFused.docFuel bs) := by
    simpa [ModelFused.fusedParse] using hentry
  have htot := parserRun_fusedModel_agreement_total (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
    (s0 := shippedParserSourceInitialState bs)
    (shippedParserSourceInitial_inv bs)
    (shippedParserSourceInitial_keyCacheContent bs)
    rfl rfl hnoBOM (r := shippedParserSourceRun bs) rfl
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hf, slot, hroot, hval⟩ := htot.1 t ht
    exact ⟨p, hentryFused.trans hf, slot, hroot, hval⟩
  · intro t ht
    obtain ⟨out, hf, hm⟩ := htot.2.1 t ht
    rcases hm with ⟨hutf, hm⟩ | ⟨hnon, hout⟩
    · exact Or.inl ⟨hutf, out, hentryFused.trans hf, hm⟩
    · exact Or.inr ⟨hnon, hentryFused.trans (hf.trans hout)⟩
  · intro t ht
    exact htot.2.2 t ht

/-! ## Tiny-builder accepted grammar and value-denotation surface -/

/-- The model tiny builder's accepting domain is covered by an accepted-value
derivation from its starting cursor to the document end. -/
theorem shippedParserSource_tinyAcceptGrammar {bs : Bytes} {v : Value}
    (h : ModelFused.tinyAccept bs = some v) :
    ∃ i j : Nat, skipFrom bs 0 = i ∧
      ModelFused.TinyValueAt bs i v j ∧ skipFrom bs j = bs.length :=
  ModelFused.tinyAccept_accepted h

/-- The per-value source contract `TinyValueFuelValueSpec` is discharged at
every fuel: all five shipped `Tiny` method bodies (literal, string, number,
array and object) satisfy their branch obligations. -/
theorem shippedTiny_tinyValueFuelValueSpec :
    ∀ fuel : Nat, TinyValueFuelValueSpec fuel :=
  tinyValueFuelValueSpec

/-- Unconditional source entry agreement for the tiny builder: on every
document in `ModelFused.tinyAccept`'s accepting domain, the shipped source
`Tiny.run` entry constructs a CPython object denoting the model value. -/
theorem shippedParserSource_tinyAcceptValue
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  shippedTiny_tinyAccept_agreement bs v hacc

/-- Conditional reduction of universal tiny value agreement to the per-value
source contract `TinyValueFuelValueSpec`: under that contract the shipped
source tiny builder returns a CPython object denoting the `ModelFused.tinyAccept`
value on its whole accepting domain.  Since
`shippedTiny_tinyValueFuelValueSpec` discharges the contract, the unconditional
source entry agreement is `shippedParserSource_tinyAcceptValue`. -/
theorem shippedParserSource_tinyAcceptValue_of_valueFuel
    (hfuel : ∀ fuel : Nat, TinyValueFuelValueSpec fuel)
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  shippedTiny_tinyAccept_agreement_of_valueFuel hfuel bs v hacc

/-- The same tiny-value agreement reduced to the string and number method
branches: the shipped `Tiny.literal`, `Tiny.array` and `Tiny.object` branches
are discharged, while `Tiny.string` and `Tiny.number` remain explicit branch
obligations. -/
theorem shippedParserSource_tinyAcceptValue_of_remainingBranches
    (hstr : ∀ fuel : Nat, TinyStringBranch fuel)
    (hnum : ∀ fuel : Nat, TinyNumberBranch fuel)
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  shippedParserSource_tinyAcceptValue_of_valueFuel
    (TinyValueFuelValueSpec_of_remainingBranches hstr hnum) bs v hacc

/-- The container-branch reduction is unconditional: all five shipped `Tiny`
branches (literal, string, number, array and object) are discharged, so the
source entry agreement holds on the whole accepting domain. -/
theorem shippedParserSource_tinyAcceptValue_of_containerBranches
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  shippedParserSource_tinyAcceptValue bs v hacc

/-- Non-vacuity of the tiny accepted grammar and value denotation witnesses. -/
theorem shippedParserSource_tinyValue_witnesses :
    (∃ i j : Nat,
      ModelFused.TinyValueAt (ByteString.literal [0x5B, 0x5D]) i (.array []) j) ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.none .null ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.true (.bool true) ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.false (.bool false) :=
  shippedTinyValue_witnesses

/-- Concrete nonempty object accepting witnesses on the source carrier:
`{"a":true}` and `{"a":true,"b":false}` are accepted by `ModelFused.tinyAccept`
and the shipped source tiny entry returns objects denoting the model objects. -/
theorem shippedParserSource_tinyAcceptObject_witnesses :
    (let bytes : List UInt8 :=
       [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
     let b : Bytes := ByteString.literal bytes
     let a := tinyDocArena bytes
     let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
     let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
     ModelFused.tinyAccept b = some (.object [([0x61], .bool true)]) ∧
     ∃ o : ObjId, out.1 = .ok o ∧
       TinyValueDenotes tinySingletons out.2.st.inv o
         (.object [([0x61], .bool true)])) ∧
    (let bytes : List UInt8 :=
       [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x2C,
         0x22, 0x62, 0x22, 0x3A, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x7D]
     let b : Bytes := ByteString.literal bytes
     let a := tinyDocArena bytes
     let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
     let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
     ModelFused.tinyAccept b =
       some (.object [([0x61], .bool true), ([0x62], .bool false)]) ∧
     ∃ o : ObjId, out.1 = .ok o ∧
       TinyValueDenotes tinySingletons out.2.st.inv o
         (.object [([0x61], .bool true), ([0x62], .bool false)])) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨by decide +kernel, ?_⟩
    exact shippedParserSource_tinyAcceptValue
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
      (.object [([0x61], .bool true)]) (by decide +kernel)
  · dsimp only
    refine ⟨by decide +kernel, ?_⟩
    exact shippedParserSource_tinyAcceptValue
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x2C,
        0x22, 0x62, 0x22, 0x3A, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x7D]
      (.object [([0x61], .bool true), ([0x62], .bool false)]) (by decide +kernel)

/-! ## Non-vacuity witnesses -/

/-- Concrete source-carrier witnesses on accepted and refused documents: the
source run and the pure entry agree on `[]`, `[1]`, and refused `[]`/`[0x5D]`. -/
theorem shippedParserSourceRun_entryAgreement_witnesses :
    (let bs := ByteString.literal [0x5B, 0x5D]
     ¬ HasBOMB bs ∧ ModelFused.strictUtf8 bs = true ∧
       ModelFused.entry bs = .ok (.array []) ∧
       ∃ t : ParserState, shippedParserSourceRun bs = .ok t) ∧
    (let bs := ByteString.literal [0x5B, 0x31, 0x5D]
     ¬ HasBOMB bs ∧ ModelFused.strictUtf8 bs = true ∧
       ModelFused.entry bs =
         .ok (.array [.number (ByteString.literal [0x31])]) ∧
       ∃ t : ParserState, shippedParserSourceRun bs = .ok t) ∧
    (let bs := ByteString.literal []
     ¬ HasBOMB bs ∧ ModelFused.strictUtf8 bs = true ∧
       ModelFused.entry bs = .invalid ⟨.unexpectedByte, 0⟩ ∧
       ∃ t : ParserState, shippedParserSourceRun bs = .error t .refused) ∧
    (let bs := ByteString.literal [0x5D]
     ¬ HasBOMB bs ∧ ModelFused.strictUtf8 bs = true ∧
       ModelFused.entry bs = .invalid ⟨.unexpectedByte, 0⟩ ∧
       ∃ t : ParserState, shippedParserSourceRun bs = .error t .refused) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have h := witness_c18_run_accept_empty
      dsimp only at h
      obtain ⟨t, slot, hrun, -, -, -⟩ := h
      exact ⟨t, hrun⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have h := witness_c18_run_accept_one
      dsimp only at h
      obtain ⟨t, slot, hrun, -, -, -⟩ := h
      exact ⟨t, hrun⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have h := witness_c18_parserRun_refuse_empty
      dsimp only at h
      obtain ⟨t, hrun, -, -⟩ := h
      exact ⟨t, hrun⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have h := witness_c18_parserRun_refuse_bracket
      dsimp only at h
      obtain ⟨t, hrun, -, -⟩ := h
      exact ⟨t, hrun⟩

/-- Exported M7 witness-qualified materialize-frame surface: the shipped tiny
builder satisfies the all-cell frame, and the witness parser step parameterized
over any checker `u : Utf8CheckOp` and a fresh internal call-local outcome cell
satisfies `MaterializeTransitionAdmissible` and `ParserAdmissible`.  This is a
witness instantiation, not the ABI caller-supplied outcome-cell transition; the
generic `materializeInnerSourcePost_frame` theorem gives the exact
`id ≠ outDesc.alloc` frame for any explicit outcome cell. -/
theorem shippedParserCarrier_witnessMaterializeFrame (u : Utf8CheckOp) :
    TinyCallCellFrame shippedTinyOps ∧
      MaterializeTransitionAdmissible
        (fun m span res m' => witnessMaterializeRun u m span = (res, m')) ∧
      ParserAdmissible (witnessMaterializeRun u) :=
  ⟨shippedTinyOps_cellFrame,
   witnessMaterializeRun_materializeTransition u,
   witnessMaterializeRun_parserAdmissible u⟩

#print axioms shippedParserCarrier_sourcePins
#print axioms shippedParserSourceRun_contract
#print axioms shippedParserSourceFuelAdequate
#print axioms shippedParserSourceRun_cases
#print axioms shippedParserSourceRun_fusedModel_agreement
#print axioms shippedParserSourceRun_entryAgreement
#print axioms shippedParserSourceRun_entryAgreement_witnesses
#print axioms shippedParserCarrier_witnessMaterializeFrame
#print axioms shippedParserSource_tinyAcceptGrammar
#print axioms shippedTiny_tinyValueFuelValueSpec
#print axioms shippedParserSource_tinyAcceptValue
#print axioms shippedParserSource_tinyAcceptValue_of_valueFuel
#print axioms shippedParserSource_tinyAcceptValue_of_remainingBranches
#print axioms shippedParserSource_tinyAcceptValue_of_containerBranches
#print axioms shippedTiny_tinyAccept_agreement
#print axioms tinyValueFuelValueSpec
#print axioms tinyValueFuel_object_branch
#print axioms shippedParserSource_tinyValue_witnesses
#print axioms shippedParserSource_tinyAcceptObject_witnesses
#print axioms ModelFused.TinyValueAt.lt_length
#print axioms ModelFused.tinyAccept_accepted

end Zjson.ParserProof.FusedRefinement
