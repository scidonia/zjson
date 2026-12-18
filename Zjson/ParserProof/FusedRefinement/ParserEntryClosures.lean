/-
Pinned source-model closure for the fused `materialize` adapter slice.

`SourceClosure.MaterializeClosure` source-encodes the exact pinned slice
(`python/src/zigolean_fused_ext.zig:1577-1588`) with `materializeInner` as its
explicit extern boundary and proves the exhaustive outcome denotation with
concrete witnesses.  `SourceClosure.AbiExportClosure` pins and encodes the
adjacent `callconv(.c)` / `@export` block (`:1590-1598`), proves the exported
C-ABI declaration and program well-formedness, and witnesses value-level
export dispatch through `zigolean_fused_materialize`.  This module repackages
those facts as the parser-entry closure certificate.

The `validUtf8` slice is closed by `ValidUtf8SourceClosure`; the
`sink.ensureEntryTable` slice is closed by `SourceWalls/SinkEntry.lean` with its
source pins, sequential denotation, concurrent interleaving/race model and
witnesses.
-/
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure
import Zjson.Theory.ZigSubset.SourceClosure.AbiExportClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.SourceClosure

/-- The fused `materialize` adapter slice is source-encoded and exhaustively
denoted for every extern result, including the C calling convention, exported
ABI metadata, optional pointer return and catch handler, with concrete
success, error-code and export-dispatch witnesses. -/
theorem materialize_source_closure :
    materializeProgram.wf = true ∧
    materializeExportProgram.wf = true ∧
    materializeFunc.callconv = .c ∧
    (materializeFunc.params.all (fun x => x.ty.cAbiOK) = true ∧
      materializeFunc.ret.cAbiOK = true) ∧
    materializeExportProgram.export? "zigolean_fused_materialize" =
      some materializeExportDecl ∧
    ExportDecl.wf materializeExportProgram materializeExportDecl = true ∧
    (∀ (o : ExternOracle) (docVal nVal outVal payload : Val) (st : State)
        (h' : Zjson.Semantics.Model.Heap),
      payload.hasTy materializeRetTy = true →
      o.call 1000 [docVal, nVal, outVal] st.heap =
        some (.ok (.ok materializeInnerRetTy payload, h')) →
      Zjson.Theory.ZigSubset.call materializeProgram o 100 0
        [docVal, nVal, outVal] st =
        .ok payload { st with heap := h' }) ∧
    (∀ (o : ExternOracle) (docVal nVal outVal : Val) (code : Nat) (st : State)
        (h' : Zjson.Semantics.Model.Heap) (outDesc : Zjson.Core.PtrDesc)
        (a : Zjson.Semantics.Model.Alloc),
      (code = 0 ∨ code = 1 ∨ code = 2) →
      outVal = .singlePtr outDesc sinkOutcomeTy →
      outDesc.isConst = false →
      h'.lookup outDesc.alloc = some a →
      outDesc.offset + 24 ≤ a.extent →
      o.call 1000 [docVal, nVal, outVal] st.heap =
        some (.ok (.err materializeInnerRetTy code, h')) →
      Zjson.Theory.ZigSubset.call materializeProgram o 100 0
        [docVal, nVal, outVal] st =
        .ok (.opt (.ptr false sinkPyObjectTy) none)
          { st with heap :=
              materializeOutcomeHeap h' outDesc (materializeFailStatus code) 0 0 }) ∧
    (∀ (o : ExternOracle) (docVal nVal outVal : Val) (st : State),
      o.call 1000 [docVal, nVal, outVal] st.heap = none →
      Zjson.Theory.ZigSubset.call materializeProgram o 100 0
        [docVal, nVal, outVal] st =
        .fault (.unmodeledExtern 1000)) :=
  ⟨materialize_program_wf, materializeExport_program_wf,
    materializeFunc_callconv_c, materializeExport_abiOK,
    materializeExport_target, materializeExport_exportDecl_wf,
    materialize_program_success, materialize_program_error,
    materialize_program_unmodeled⟩

/-- Non-vacuity witnesses for the closed `materialize` adapter: direct success
and all three error-code outcomes, plus exported-symbol dispatch through the
C-ABI export declaration. -/
theorem materialize_source_witnesses :
    Zjson.Theory.ZigSubset.call materializeProgram materializeSuccessOracle 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok materializeSuccessPayload materializeStartState ∧
    Zjson.Theory.ZigSubset.call materializeProgram (materializeErrorOracle 0) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 102 0 0 } ∧
    Zjson.Theory.ZigSubset.call materializeProgram (materializeErrorOracle 1) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 100 0 0 } ∧
    Zjson.Theory.ZigSubset.call materializeProgram (materializeErrorOracle 2) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 101 0 0 } ∧
    Zjson.Theory.ZigSubset.runExportFrom materializeExportProgram
        materializeSuccessOracle 100 "zigolean_fused_materialize"
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok materializeSuccessPayload materializeStartState ∧
    Zjson.Theory.ZigSubset.runExportFrom materializeExportProgram
        (materializeErrorOracle 0) 100 "zigolean_fused_materialize"
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 102 0 0 } :=
  ⟨materialize_success_witness, materialize_error_witness_code_zero,
    materialize_error_witness_code_one, materialize_error_witness_code_two,
    materializeExport_success_witness,
    materializeExport_error_witness_code_zero⟩

#print axioms materialize_source_closure
#print axioms materialize_source_witnesses

end Zjson.ParserProof.FusedRefinement
