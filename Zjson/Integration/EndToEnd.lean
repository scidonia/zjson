/-
# C4/C5 end-to-end theorem assembly

This module is the integration layer for the north-star terminal claim.  It
assembles the proved codec (`E1-E4`), parser model (`L1-L2`), encoder model
(`D1-D2`, `N1`) and C5 `PyJson` relation into the strongest kernel-checked
theorems available at the current base, and it separates that proved core from
the explicitly tracked external and legacy compatibility boundaries.

Two levels are stated:

1. **Model and contract consequences (proved).**  The C5 construction relation
   plus `loads_dumps_value`/`loads_dumps_pyValue`; the compact dumps canonical
   and round-trip theorem `dumps_loads_of_entry`; the refusal, depth-limit and
   UTF-8/noncharacter classification; and the shipped model correctness
   assembly in `endToEnd_correctness` / `endToEnd_model_assembly`.

2. **Direct shipped source-semantics boundary (proved).**  The user-authorized
   source-semantics boundary replaces the unimplemented Z0 `Program`/
   `RefinesSource` premise with the direct shipped source carriers in
   `Zjson.Integration.SourceCarrier` (P5/P7/P25 parser source run agreement, P6
   materialize frame, M7 memory/CPython bridge components and builder/input
   carriers).  `endToEnd_source_boundary` exposes that boundary; the
   correctness theorems `endToEnd_loads_dumps_value`,
   `endToEnd_loads_dumps_roundtrip`, `endToEnd_dumps_loads_canonical` and
   `endToEnd_correctness` carry no remaining-wall, carrier or Z0-program
   premise.  No Z0 `Program` or `RefinesSource` instance is claimed.

The legacy `ShippedLoadsRefinement` structure remains only as the Z5-owned
conditional Z0-model memory-boundary interface consumed by
`ShippedMemorySafety`; it is not a premise of the Z4 shipped correctness
assembly and no new shipped Z0 instance is claimed here.  The C6 performance
gate lives in `Zjson.Integration.Performance` and is deliberately not imported
or referenced by this module (Z6 is closed on the recorded benchmark dispositions).

The external boundary X3-X5 is recorded separately in
`terminalExternalBoundary`, using the existing `MemoryBridge.externalAssumptions`
and `CPython.externalBoundary` lists.  The model and source-carrier agreement
statements below are independent of those external assumptions; the legacy Z5
memory-safety boundary remains explicit in `ShippedMemorySafety` and X3-X5.
-/
import Zjson.Integration.ModelEndToEnd
import Zjson.Integration.Memory
import Zjson.Integration.Walls
import Zjson.Integration.SourceCarrier
import Zjson.ParserProof.FusedRefinement.Consequences

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.ParserProof.FusedRefinement
open Zjson.ParserProof.ModelFused
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## External X3-X5 boundary -/

/-- The external trust record exposed by the memory bridge and CPython private
boundary.  It is a list of assumptions, not a proof of any external system. -/
structure TerminalExternalBoundaryRecord where
  systems : List Zjson.MemoryBridge.ExternalAssumption
  cpythonEntries : List Zjson.CPython.BoundaryEntry
deriving Repr

def terminalExternalBoundary : TerminalExternalBoundaryRecord :=
  { systems := Zjson.MemoryBridge.externalAssumptions
    cpythonEntries := Zjson.CPython.externalBoundary }

theorem terminalExternalBoundary_shape :
    terminalExternalBoundary.systems.length = 5 ∧
    terminalExternalBoundary.systems.all
        (fun a => decide (a.statement ≠ "")) = true ∧
    terminalExternalBoundary.cpythonEntries.any
        (fun e => decide (e.status = .open)) = true ∧
    terminalExternalBoundary.cpythonEntries.any
        (fun e => decide (e.id = "X4-hash" ∧ e.status = .refuted)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · exact Zjson.MemoryBridge.external_statements_nonempty
  · exact Zjson.CPython.boundary_has_open_external
  · exact Zjson.CPython.boundary_hash_refuted

theorem terminalExternalBoundary_covers_systems
    (x : Zjson.MemoryBridge.ExternalSystem) :
    terminalExternalBoundary.systems.any
      (fun a => decide (a.system = x)) = true :=
  Zjson.MemoryBridge.externalSystems_cover x

/-! ## Source/memory interfaces left by the walls -/

/-- Legacy Z5 conditional Z0-model memory-boundary interface.  It names the
unimplemented Z0 `RefinesSource` premise plus `InputOps.Admissible`/
`ParserAdmissible`; the shipped Z4 correctness theorems do not use it, and no
shipped Z0 `Program`/`RefinesSource` instance is claimed.  It remains for the
Z5-owned `ShippedMemorySafety` conditional certificate until Z5 replaces that
memory-safety reduction. -/
structure ShippedLoadsRefinement
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (ops : Zjson.MemoryBridge.InputOps)
    (run : Zjson.Theory.ZigSubset.MemoryModel.Mem →
      Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult ×
        Zjson.Theory.ZigSubset.MemoryModel.Mem) : Prop where
  parser_refines :
    Zjson.ParserProof.FusedRefinement.RefinesSource p oracle model
  input_boundary : Zjson.MemoryBridge.InputOps.Admissible ops
  parser_frame : Zjson.MemoryBridge.ParserAdmissible run

/-- The source refinement supplies the memory-boundary contract used by
`loadsBoundary_preserves`. -/
theorem ShippedLoadsRefinement.boundaryContract
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {ops : Zjson.MemoryBridge.InputOps}
    {run : Zjson.Theory.ZigSubset.MemoryModel.Mem →
      Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult ×
        Zjson.Theory.ZigSubset.MemoryModel.Mem}
    (h : ShippedLoadsRefinement p oracle model ops run) :
    LoadsBoundaryContract ops run :=
  ⟨h.input_boundary, h.parser_frame⟩

/-- A completing source observation under `RefinesSource` carries the run-level
memory-safety record. -/
theorem ShippedLoadsRefinement.source_memory_safety
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {ops : Zjson.MemoryBridge.InputOps}
    {run : Zjson.Theory.ZigSubset.MemoryModel.Mem →
      Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult ×
        Zjson.Theory.ZigSubset.MemoryModel.Mem}
    (h : ShippedLoadsRefinement p oracle model ops run)
    {d : Zjson.ParserProof.FusedRefinement.DocPtr}
    {m : Zjson.Theory.ZigSubset.MemoryModel.Mem}
    {bs : Bytes} {fuel : Nat}
    {args : List Zjson.Theory.ZigSubset.Val}
    {r : Zjson.Theory.ZigSubset.RunRes}
    {obs : Zjson.ParserProof.FusedRefinement.SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Zjson.ParserProof.FusedRefinement.Z0RunFrom
      p oracle m fuel args model d bs (obs := obs) = .done r obs) :
    Zjson.ParserProof.FusedRefinement.MemorySafety model.boundary d m
      obs.finalMem bs obs.events obs.verdict.kind obs.initialError
      obs.finalError :=
  Zjson.ParserProof.FusedRefinement.refines_memory_safety
    h.parser_refines hadm hdone

/-- A completing source observation's document verdict agrees with the pure
parser entry. -/
theorem ShippedLoadsRefinement.source_document_agreement
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {ops : Zjson.MemoryBridge.InputOps}
    {run : Zjson.Theory.ZigSubset.MemoryModel.Mem →
      Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult ×
        Zjson.Theory.ZigSubset.MemoryModel.Mem}
    (h : ShippedLoadsRefinement p oracle model ops run)
    {d : Zjson.ParserProof.FusedRefinement.DocPtr}
    {m : Zjson.Theory.ZigSubset.MemoryModel.Mem}
    {bs : Bytes} {fuel : Nat}
    {args : List Zjson.Theory.ZigSubset.Val}
    {r : Zjson.Theory.ZigSubset.RunRes}
    {obs : Zjson.ParserProof.FusedRefinement.SourceObservation}
    {out : Zjson.ParserProof.ModelFused.Outcome}
    (hadm : model.admits d m bs args)
    (hdone : Zjson.ParserProof.FusedRefinement.Z0RunFrom
      p oracle m fuel args model d bs (obs := obs) = .done r obs)
    (hout : obs.verdict.toDocument? = some out) :
    out = Zjson.ParserProof.ModelFused.entry bs :=
  Zjson.ParserProof.FusedRefinement.refines_entry_agreement
    h.parser_refines hadm hdone hout

/-- A value-carrier interface for a shipped parser implementation: it must
agree with the pure parser entry on every byte document.  No instance is
claimed here; this is the remaining parser-source refinement boundary. -/
structure LoadsModelImplementation
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome) : Prop where
  agrees_entry : ∀ bs : Bytes,
    loads bs = Zjson.ParserProof.ModelFused.entry bs

/-- A value-carrier interface for a shipped compact dumps implementation.  It
is parameterized by the C5 float-text interface and the materializer's
`Python.PyValue`; no instance is claimed here. -/
structure DumpsModelImplementation
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes) : Prop where
  compact_agrees :
    ∀ (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue),
      dumps ft pv =
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv

/-! ## Conditional shipped implementation theorems -/

/-- If a parser implementation agrees with the proved parser entry, the
shipped-policy load of a constructed C4 graph's value is that value when the
value fits the depth limit. -/
theorem implemented_loads_dumps_value
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    (hl : LoadsModelImplementation loads)
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {v : Value} (hc : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    loads (Zjson.Python.Dumps.encodeShipped v) = .ok v := by
  rw [hl.agrees_entry]
  exact loads_dumps_value hc hdepth

/-- If a parser implementation agrees with `entry` and a compact dumps
implementation agrees with the pure encoder, then dumps-then-loads returns the
lifted value and the emitted bytes are the shipped canonical bytes. -/
theorem implemented_loads_dumps_roundtrip
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    (hl : LoadsModelImplementation loads)
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    (hd : DumpsModelImplementation dumps)
    (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue)
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zjson.ParserProof.ModelFused.maxDepth) :
    loads bs = .ok (pyValueValue ft pv) ∧
      bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) := by
  have hmodel : Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
      Zjson.Python.Dumps.Options.compact pv = .ok bs := by
    rw [← hd.compact_agrees ft pv]
    exact hok
  have hdec : Zjson.JsonCodec.decode bs = some (pyValueValue ft pv) :=
    pyValue_dumps_roundtrip ft pv hr bs hmodel
  have hbs : bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
    pyValue_encodePyValue_eq_encodeShipped ft pv bs hmodel
  constructor
  · rw [hl.agrees_entry]
    exact (Zjson.ParserProof.ModelFused.entry_vs_reference_holds
        bs (pyValueValue ft pv)).mpr ⟨hdec, hdepth⟩
  · exact hbs

/-- The same conditional dumps-loads result in the `dumps_loads`
canonicalisation form over a decoded input document. -/
theorem implemented_dumps_loads_canonical
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    (hd : DumpsModelImplementation dumps)
    (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue)
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hload : Zjson.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zjson.Python.Dumps.canonicalShipped b := by
  have hmodel : Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
      Zjson.Python.Dumps.Options.compact pv = .ok bs := by
    rw [← hd.compact_agrees ft pv]
    exact hok
  exact (dumps_loads_roundtrip ft pv hr bs b hmodel hload).1

/-- Non-vacuity of the parser value-carrier interface for the proved pure
parser entry itself.  This witnesses logical inhabitation of
`LoadsModelImplementation`, not a shipped Zig parser implementation. -/
theorem loadsModelImplementation_entry :
    LoadsModelImplementation Zjson.ParserProof.ModelFused.entry :=
  ⟨fun _ => rfl⟩

/-- Non-vacuity of the compact-dumps value-carrier interface for the pure
compact encoder itself.  This witnesses logical inhabitation of
`DumpsModelImplementation`, not a shipped CPython/Zig dumps implementation. -/
theorem dumpsModelImplementation_compact :
    DumpsModelImplementation
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv) :=
  ⟨fun _ _ => rfl⟩

/-- The shipped model loads carrier: the pure parser entry outcome, which the
direct shipped source parser carrier proves agrees with the shipped source
`Parser.run` on every BOM-free document (`ShippedSourceParserCarrier`). -/
def shippedModelLoads : Bytes → Zjson.ParserProof.ModelFused.Outcome :=
  Zjson.ParserProof.ModelFused.entry

/-- The shipped model compact dumps carrier over a CPython float-text interface
and the pure compact encoder walk (definitionally the E5
`shippedCompactDumps` carrier). -/
def shippedModelDumps (ft : Zjson.CPython.FloatText)
    (pv : Zjson.Python.PyValue) :
    Except Zjson.Python.Dumps.DumpsError Bytes :=
  Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
    Zjson.Python.Dumps.Options.compact pv

theorem shippedModelLoads_implementation :
    LoadsModelImplementation shippedModelLoads :=
  loadsModelImplementation_entry

theorem shippedModelDumps_implementation :
    DumpsModelImplementation shippedModelDumps :=
  dumpsModelImplementation_compact

/-- The conditional model-level end-to-end assembly over arbitrary value
carrier interfaces: loads-after-dumps, dumps-then-loads, and dumps-after-loads
canonicalisation. -/
theorem endToEnd_model_assembly_of_carriers
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    (hl : LoadsModelImplementation loads)
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    (hd : DumpsModelImplementation dumps) :
    (∀ {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value},
        PyJsonConstruction ft x v →
        Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth →
        loads (Zjson.Python.Dumps.encodeShipped v) = .ok v) ∧
      (∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
          (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes),
        dumps ft pv = .ok bs →
        Value.depth (pyValueValue ft pv) ≤
          Zjson.ParserProof.ModelFused.maxDepth →
        loads bs = .ok (pyValueValue ft pv) ∧
          bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)) ∧
      (∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
          (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes),
        dumps ft pv = .ok bs →
        Zjson.JsonCodec.decode b = some (pyValueValue ft pv) →
        bs = Zjson.Python.Dumps.canonicalShipped b) :=
  ⟨implemented_loads_dumps_value hl,
   fun {ft} {pv} hr bs hok hdepth =>
     implemented_loads_dumps_roundtrip hl hd ft pv hr bs hok hdepth,
   fun {ft} {pv} hr bs b hok hload =>
     implemented_dumps_loads_canonical hd ft pv hr bs b hok hload⟩

/-- Unconditional `loads_dumps` correctness for the shipped model loads carrier,
with no remaining-wall, carrier, source-refinement or Z0-program premise. -/
theorem endToEnd_loads_dumps_value
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value}
    (hc : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    shippedModelLoads (Zjson.Python.Dumps.encodeShipped v) = .ok v :=
  implemented_loads_dumps_value shippedModelLoads_implementation hc hdepth

/-- Unconditional `loads_dumps` round-trip correctness for the shipped model
loads and compact dumps carriers, with no remaining-wall, carrier,
source-refinement or Z0-program premise. -/
theorem endToEnd_loads_dumps_roundtrip
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : shippedModelDumps ft pv = .ok bs)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zjson.ParserProof.ModelFused.maxDepth) :
    shippedModelLoads bs = .ok (pyValueValue ft pv) ∧
      bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
  implemented_loads_dumps_roundtrip shippedModelLoads_implementation
    shippedModelDumps_implementation ft pv hr bs hok hdepth

/-- Unconditional `dumps_loads` canonicalisation for the shipped model compact
dumps carrier, with no remaining-wall, carrier, source-refinement or Z0-program
premise. -/
theorem endToEnd_dumps_loads_canonical
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : shippedModelDumps ft pv = .ok bs)
    (hload : Zjson.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zjson.Python.Dumps.canonicalShipped b :=
  implemented_dumps_loads_canonical shippedModelDumps_implementation
    ft pv hr bs b hok hload

/-- The complete unconditional shipped model end-to-end correctness assembly:
loads-after-dumps, dumps-then-loads and dumps-after-loads canonicalisation with
no remaining-wall, carrier, source-refinement or Z0-program premise. -/
theorem endToEnd_correctness :
    (∀ {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value},
        PyJsonConstruction ft x v →
        Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth →
        shippedModelLoads (Zjson.Python.Dumps.encodeShipped v) = .ok v) ∧
      (∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
          (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes),
        shippedModelDumps ft pv = .ok bs →
        Value.depth (pyValueValue ft pv) ≤
          Zjson.ParserProof.ModelFused.maxDepth →
        shippedModelLoads bs = .ok (pyValueValue ft pv) ∧
          bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)) ∧
      (∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
          (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes),
        shippedModelDumps ft pv = .ok bs →
        Zjson.JsonCodec.decode b = some (pyValueValue ft pv) →
        bs = Zjson.Python.Dumps.canonicalShipped b) :=
  endToEnd_model_assembly_of_carriers shippedModelLoads_implementation
    shippedModelDumps_implementation

/-- The complete model-level end-to-end assembly, unconditional over the
shipped model loads and compact dumps carriers: loads-after-dumps,
dumps-then-loads, and dumps-after-loads canonicalisation. -/
theorem endToEnd_model_assembly :
    (∀ {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value},
        PyJsonConstruction ft x v →
        Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth →
        shippedModelLoads (Zjson.Python.Dumps.encodeShipped v) = .ok v) ∧
      (∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
          (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes),
        shippedModelDumps ft pv = .ok bs →
        Value.depth (pyValueValue ft pv) ≤
          Zjson.ParserProof.ModelFused.maxDepth →
        shippedModelLoads bs = .ok (pyValueValue ft pv) ∧
          bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)) ∧
      (∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
          (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes),
        shippedModelDumps ft pv = .ok bs →
        Zjson.JsonCodec.decode b = some (pyValueValue ft pv) →
        bs = Zjson.Python.Dumps.canonicalShipped b) :=
  endToEnd_correctness

/-! ## Direct shipped source-semantics boundary consequences -/

/-- The direct shipped source-semantics carrier bundle instantiated from the
P5/P7/P25 parser source run, P6 materialize frame, M7 memory/CPython bridge
components and builder/input carriers. -/
theorem endToEnd_source_boundary : ShippedSourceCarriers :=
  shippedSourceCarriers_holds

/-- The shipped source parser entry agreement on every BOM-free document: the
source run's accepted values and refused/depth outcomes agree with the pure
entry, and the source run never exhausts fuel. -/
theorem endToEnd_source_parser_entry_agreement (bs : Bytes)
    (hnoBOM : ¬ HasBOMB bs) :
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
    (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t) :=
  shippedSourceCarriers_holds.parser.entry_agreement_total bs hnoBOM

/-- The P25 unconditional tiny-builder source entry agreement over
`ModelFused.tinyAccept`'s accepting domain. -/
theorem endToEnd_source_tiny_accept_agreement
    (bs : List UInt8) (v : Value)
    (hacc : Zjson.ParserProof.ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  shippedSourceCarriers_holds.parser.tiny_accept_agreement bs v hacc

/-- The P6 witness-qualified materialize frame and shipped tiny-builder all-cell
frame: `MaterializeTransitionAdmissible` and `ParserAdmissible` for every UTF-8
checker over a fresh internal call-local outcome cell. -/
theorem endToEnd_source_materialize_frame
    (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp) :
    Zjson.ParserProof.FusedRefinement.TinyCallCellFrame
        Zjson.ParserProof.FusedRefinement.shippedTinyOps ∧
      MaterializeTransitionAdmissible
        (fun m span res m' =>
          Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u m span =
            (res, m')) ∧
      ParserAdmissible
        (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u) :=
  ⟨shippedSourceCarriers_holds.materialize.tiny_cell_frame,
    shippedSourceCarriers_holds.materialize.witness_materialize_transition u,
    shippedSourceCarriers_holds.materialize.witness_parser_admissible u⟩

/-! ## Wall status and the exact source-boundary result -/

/-- Every wall manifest is empty and the memory bridge register retains only
the named external X3-X5 / Z5 memory-safety boundary; the shipped-source
correctness assembly above uses direct source carriers and claims no Z0
`Program`/`RefinesSource` instance. -/
theorem endToEnd_walls_nonempty :
    wallCounts =
      ({ parserSource := 0, z0Source := 0, builderInput := 0,
         encoderSource := 0, rawPayload := 0, floatGaps := 0 } : WallCounts) ∧
    (Zjson.MemoryBridge.obligations.any
      (fun o => o.status != .proved)) = true :=
  ⟨wallCounts_exact, memoryBridge_has_unproved_obligation⟩

/-- The exact source-boundary counts recorded by `Zjson.Integration.Walls`:
direct shipped source carriers instantiated, zero Z0 `Program`/`RefinesSource`
instances claimed for the shipped boundary, and no open source-carrier
obligations in the Z4 refinement interface. -/
theorem endToEnd_source_boundary_counts :
    sourceBoundaryCounts =
      { z0ProgramClaims := 0, refinesSourceClaims := 0,
        sourceParserCarriers := 1, tinyAcceptAgreements := 1,
        materializeFrames := 1, memoryBridgeComponents := 1,
        encoderCarriers := 1, openSourceCarrierObligations := 0 } :=
  sourceBoundaryCounts_exact

/-- The C5 construction relation transports decoded/encoded values through the
codec round-trip laws; the direct shipped source carriers separately carry the
source parser/materialize/memory agreement in `endToEnd_source_boundary`. -/
theorem endToEnd_pyJson_codec_subcomponent
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v) :
    (Zjson.JsonCodec.decode (Zjson.JsonCodec.encode v) = some v) ∧
    (Zjson.JsonCodec.decode
        (Zjson.Python.Dumps.encodeShipped v) = some v) ∧
    (Zjson.ParserProof.ModelFused.entry
        (Zjson.Python.Dumps.encodeShipped v) = .ok v ↔
      Zjson.JsonCodec.decode
          (Zjson.Python.Dumps.encodeShipped v) = some v ∧
        Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) := by
  refine ⟨h.codecRoundTrip, h.decode_encodeShipped, ?_⟩
  exact Zjson.ParserProof.ModelFused.entry_vs_reference_holds
    (Zjson.Python.Dumps.encodeShipped v) v

end Zjson.Integration
