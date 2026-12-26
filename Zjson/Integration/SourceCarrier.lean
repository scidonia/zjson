/-
# Direct shipped source-semantics carriers

The user-authorized source-semantics boundary replaces the unimplemented Z0
`Program`/`RefinesSource` premise with direct source carriers proved over the
shipped parser/builder/memory source semantics:

* `ShippedSourceParserCarrier` carries the P5/P7 shipped parser source run, its
  C15 contract, fuel adequacy, the P7 total source/model entry agreement tuple
  and the P25 unconditional `shippedTiny_tinyAccept_agreement` / source entry
  agreement over `Zjson.ParserProof.ModelFused.tinyAccept`'s accepting domain.  No Z0 `Program`
  or `RefinesSource` instance is claimed.
* `ShippedMaterializeCarrier` carries the P6 `TinyCallCellFrame`, the shipped
  tiny-builder admissibility, the witness-qualified all-cell
  `MaterializeTransitionAdmissible` / `ParserAdmissible` frame and the exact
  generic `materializeInnerSourcePost_frame` statement.
* `ShippedMemoryBridgeCarrier` carries the M7 parser-frame certificate and
  `MemoryBridgeComponentCertificates` (the M7 memory/CPython bridge component
  bundle).
* `ShippedBuilderCarrier` carries the supplied KeyCache layouts and the tiny
  materialize ABI/call contract facts.

`shippedSourceCarriers_holds` instantiates the whole bundle unconditionally from
the landed P5/P6/P7/P25/M7 source theorems.  This is the source-semantics
boundary consumed by `Zjson.Integration.ShippedRefinement` and
`Zjson.Integration.EndToEnd`; it is not a proof of the full shipped memory
safety terminal theorem (Z5), and it does not close any manifest row.
-/
import Zjson.Integration.Memory
import Zjson.ParserProof.FusedRefinement.ShippedParserCarrier
import Zjson.MemoryBridge.KeyCacheLayout
import Zjson.MemoryBridge.KeyCacheSourceContracts
import Zjson.MemoryBridge.FusedExtSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.ParserProof.FusedRefinement
open Zjson.ParserProof.ModelFused
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## P5/P7/P25 shipped parser source carrier -/

/-- The direct shipped parser source carrier: the P5/P7 source run contract and
source entry agreement tuple, plus the P25 unconditional tiny-builder agreement
and source entry agreement over `Zjson.ParserProof.ModelFused.tinyAccept`'s accepting domain.
Every field is a theorem over the concrete shipped source operations
`shippedParserSourceOps` / `shippedParserSourceRun`, with no Z0 `Program` or
`RefinesSource` premise. -/
structure ShippedSourceParserCarrier : Prop where
  source_pins :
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
        "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11"
  run_contract : ∀ bs : Bytes,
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
      ParserOutcomeNotOutOfFuel (shippedParserSourceRun bs)
  fuel_adequate : ∀ bs : Bytes,
    ∃ r : ScanOutcome ParserState,
      shippedParserSourceRun bs = r ∧ ParserOutcomeNotOutOfFuel r
  entry_agreement_utf8 : ∀ bs : Bytes,
    ¬ HasBOMB bs → Zjson.ParserProof.ModelFused.strictUtf8 bs = true →
    (∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : Zjson.ParserProof.ModelFused.Parsed 0,
        Zjson.ParserProof.ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot)) ∧
      (∀ t, shippedParserSourceRun bs = .error t .refused →
        ∃ out, Zjson.ParserProof.ModelFused.entry bs = out ∧
          ((t.refusal.depth = true ∧
              out = .depthExceeded t.refusal.offset) ∨
            (t.refusal.depth = false ∧
              ∃ rr, out = .invalid rr ∧
                rr.offset = t.refusal.offset ∧
                sinkReasonOfModel rr.reason = t.refusal.reason))) ∧
      (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t)
  entry_agreement_total : ∀ bs : Bytes, ¬ HasBOMB bs →
    (∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : Zjson.ParserProof.ModelFused.Parsed 0,
        Zjson.ParserProof.ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot)) ∧
    (∀ t, shippedParserSourceRun bs = .error t .refused →
      (Zjson.ParserProof.ModelFused.strictUtf8 bs = true ∧
        ∃ out, Zjson.ParserProof.ModelFused.entry bs = out ∧
          ((t.refusal.depth = true ∧
              out = .depthExceeded t.refusal.offset) ∨
            (t.refusal.depth = false ∧
              ∃ rr, out = .invalid rr ∧
                rr.offset = t.refusal.offset ∧
                sinkReasonOfModel rr.reason = t.refusal.reason))) ∨
      (Zjson.ParserProof.ModelFused.strictUtf8 bs = false ∧
        Zjson.ParserProof.ModelFused.entry bs = .invalid ⟨.badUtf8, bs.length⟩)) ∧
    (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t)
  accepted_agreement : ∀ bs : Bytes, ¬ HasBOMB bs →
    ∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : Zjson.ParserProof.ModelFused.Parsed 0,
        Zjson.ParserProof.ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot)
  tiny_value_fuel : ∀ fuel : Nat, TinyValueFuelValueSpec fuel
  tiny_accept_agreement : ∀ (bs : List UInt8) (v : Value),
    Zjson.ParserProof.ModelFused.tinyAccept (ByteString.literal bs) = some v →
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v
  source_tiny_accept_agreement : ∀ (bs : List UInt8) (v : Value),
    Zjson.ParserProof.ModelFused.tinyAccept (ByteString.literal bs) = some v →
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v

theorem shippedSourceParserCarrier_holds : ShippedSourceParserCarrier where
  source_pins := shippedParserCarrier_sourcePins
  run_contract := shippedParserSourceRun_contract
  fuel_adequate := shippedParserSourceFuelAdequate
  entry_agreement_utf8 := shippedParserSourceRun_entryAgreement
  entry_agreement_total := shippedParserSourceRun_entryAgreement_total
  accepted_agreement := shippedParserSourceRun_acceptedAgreement
  tiny_value_fuel := shippedTiny_tinyValueFuelValueSpec
  tiny_accept_agreement := shippedTiny_tinyAccept_agreement
  source_tiny_accept_agreement := shippedParserSource_tinyAcceptValue

/-! ## P6 materialize and builder carrier -/

/-- The P6 all-cell materialize frame and tiny-builder carrier.  The generic
frame states the exact `id ≠ outDesc.alloc` form; the witness-qualified parser
step over a fresh internal call-local outcome cell realizes
`MaterializeTransitionAdmissible` and `ParserAdmissible` for every UTF-8
checker. -/
structure ShippedMaterializeCarrier : Prop where
  tiny_cell_frame : TinyCallCellFrame shippedTinyOps
  tiny_admissible : TinyMaterializeOps.Admissible shippedTinyOps
  witness_materialize_transition : ∀ u : Utf8CheckOp,
    MaterializeTransitionAdmissible
      (fun m span res m' => witnessMaterializeRun u m span = (res, m'))
  witness_parser_admissible : ∀ u : Utf8CheckOp,
    ParserAdmissible (witnessMaterializeRun u)
  witness_exists : ∃ u : Utf8CheckOp,
    MaterializeTransitionAdmissible
      (fun m span res m' => witnessMaterializeRun u m span = (res, m')) ∧
      ParserAdmissible (witnessMaterializeRun u)
  generic_all_cell_frame : ∀ (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : Zjson.Core.PtrDesc)
    (r : MaterializeInnerResult) (m' : Mem),
    materializeInnerSourcePost
      Zjson.CPython.sampleSingletons Zjson.MemoryBridge.m1Alloc
      Zjson.MemoryBridge.dictEnv
      (sourceFullInvOps
        Zjson.CPython.sampleSingletons Zjson.MemoryBridge.m1Alloc
        Zjson.MemoryBridge.dictEnv Zjson.MemoryBridge.m1Alloc_admissible
        (by decide : Zjson.MemoryBridge.dictEnv.layout.sequence.Assumptions)
        (by decide : Zjson.MemoryBridge.dictEnv.layout.unicode.Assumptions))
      shippedTinyOps u m doc n outDesc = (r, m') →
    m.WF →
    (∀ i, i < n → doc.Readable
      (materializeInnerWriteOutcome m outDesc 0 0 0) i) →
    m'.WF ∧
      ∀ (id : Zjson.Core.AllocId) (c : Cell), m.cells id = some c →
        id ≠ outDesc.alloc → m'.cells id = some c

/-- The shipped tiny builder is admissible: copy of the P6 construction over
`tinyMaterializeFullOps` at the shipped constructor portfolio. -/
theorem shippedTinyOps_admissible : TinyMaterializeOps.Admissible shippedTinyOps := by
  have hl : dictEnv.layout.Assumptions := by
    simpa [dictEnv] using witness_pinnedLayout
  rcases hl with ⟨_, _, hfloat, hlong, huni, hseq, hdict, _, _, _⟩
  have henv : tinyConstructorEnv dictEnv :=
    ⟨hseq, hdict, huni, hlong, hfloat⟩
  have hspec := shippedTinyConstructorOps_spec
    (S := sampleSingletons) (E := dictEnv) henv
  have hms : Invocation.MultiSafe sampleSingletons
      (materializeInnerInitialInvocation sampleSingletons) :=
    Invocation.Safe.toMultiSafe
      (by decide : Invocation.Safe sampleSingletons
        (materializeInnerInitialInvocation sampleSingletons))
  exact (tinyMaterializeFull_source_contract
    (S := sampleSingletons) (E := dictEnv)
    (ops := shippedTinyConstructorOps sampleSingletons dictEnv)
    hspec hms rfl).1

theorem shippedSourceMaterializeCarrier_holds : ShippedMaterializeCarrier where
  tiny_cell_frame := shippedTinyOps_cellFrame
  tiny_admissible := shippedTinyOps_admissible
  witness_materialize_transition := witnessMaterializeRun_materializeTransition
  witness_parser_admissible := witnessMaterializeRun_parserAdmissible
  witness_exists :=
    ⟨materializeInnerWitnessUtf8Accept,
      witnessMaterializeRun_materializeTransition _,
      witnessMaterializeRun_parserAdmissible _⟩
  generic_all_cell_frame := by
    intro u m doc n outDesc r m' h hwf hdoc
    exact shippedParserFrame_generic u m doc n outDesc r m' h hwf hdoc

/-! ## M7 memory/CPython bridge carrier -/

/-- The M7 memory/CPython bridge components: the shipped parser-frame
certificate, the component certificate bundle, and the memory carrier at the
descriptor-aware payload image with the shipped witness parser. -/
structure ShippedMemoryBridgeCarrier : Prop where
  parser_frame_certificate : ShippedParserFrameCertificate
  component_certificates : MemoryBridgeComponentCertificates
  shipped_memory_carrier : ∀
    (kindOf : Zjson.CPython.ObjId → InputKind)
    (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
    (u : Utf8CheckOp),
    MemoryCarrierComponents (imageOpsWith kindOf descOf)
      (witnessMaterializeRun u)

theorem shippedSourceMemoryBridgeCarrier_holds : ShippedMemoryBridgeCarrier where
  parser_frame_certificate := shippedParserFrame_certificate
  component_certificates := memoryBridgeComponentCertificates
  shipped_memory_carrier := fun kindOf descOf u =>
    memoryCarrierComponents_shippedWitness kindOf descOf u

/-! ## Builder/input carrier -/

/-- The shipped builder/input source carriers: both supplied KeyCache layouts,
the tiny materialize ABI and the closed builder/input manifest facts. -/
structure ShippedBuilderCarrier : Prop where
  key_cache_lp64 : KeyCacheLayout.Admissible keyCacheLayoutLP64
  key_cache_source : KeyCacheLayout.Admissible keyCacheSourceLayout
  tiny_abi : tinyMaterializeAbiMatch
  builder_input_walls_empty : builderInputWalls = [] ∧
    builderInputWalls.length = 0 ∧
    builderInputWallZ0Features = [] ∧
    closedBuilderTinyMaterializeWalls = ["zigolean_tiny_materialize"]

theorem shippedBuilderCarrier_holds : ShippedBuilderCarrier where
  key_cache_lp64 := keyCacheLayoutLP64_Admissible
  key_cache_source := keyCacheSourceLayout_admissible
  tiny_abi := tiny_materialize_abi_match
  builder_input_walls_empty :=
    ⟨builderInputWalls_eq_nil, builderInputWalls_count, by decide, by decide⟩

/-! ## Combined direct source carrier bundle -/

/-- The complete direct shipped source-semantics carrier bundle (parser,
materialize frame, memory/CPython bridge and builder/input).  It is a conjunction
of proved source carrier facts, with no Z0 `Program`/`RefinesSource` premise and
no open carrier premise. -/
structure ShippedSourceCarriers : Prop where
  parser : ShippedSourceParserCarrier
  materialize : ShippedMaterializeCarrier
  memory : ShippedMemoryBridgeCarrier
  builder : ShippedBuilderCarrier

theorem shippedSourceCarriers_holds : ShippedSourceCarriers where
  parser := shippedSourceParserCarrier_holds
  materialize := shippedSourceMaterializeCarrier_holds
  memory := shippedSourceMemoryBridgeCarrier_holds
  builder := shippedBuilderCarrier_holds

/-! ## Axiom census -/

#print axioms ShippedSourceParserCarrier
#print axioms shippedSourceParserCarrier_holds
#print axioms ShippedMaterializeCarrier
#print axioms shippedTinyOps_admissible
#print axioms shippedSourceMaterializeCarrier_holds
#print axioms ShippedMemoryBridgeCarrier
#print axioms shippedSourceMemoryBridgeCarrier_holds
#print axioms ShippedBuilderCarrier
#print axioms shippedBuilderCarrier_holds
#print axioms ShippedSourceCarriers
#print axioms shippedSourceCarriers_holds

end Zjson.Integration
