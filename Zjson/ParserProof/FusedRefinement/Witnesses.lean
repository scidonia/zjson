/-
# Concrete witnesses

Closed instances of the inventory, assumption, memory-safety, and `shortUtf8`
results, plus the negative controls for the erased safety predicates.
-/
import Zjson.ParserProof.FusedRefinement.Inventory
import Zjson.ParserProof.FusedRefinement.Assumptions
import Zjson.ParserProof.FusedRefinement.MemorySafety
import Zjson.ParserProof.FusedRefinement.ShortUtf8
import Zjson.ParserProof.FusedRefinement.Refinement
import Zjson.ParserProof.FusedRefinement.Consequences
import Zjson.ParserProof.ModelFused.Witnesses

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

theorem witness_source_manifest : SourceManifest := sourceManifest_holds

theorem witness_shortUtf8_anchor :
    shortUtf8Anchor.startLine = 1411 ∧ shortUtf8Anchor.endLine = 1461 ∧
      shortUtf8Anchor.endLine ≤ fusedExtFile.lines :=
  w_shortUtf8_anchor

theorem witness_assumptions_manifest : AssumptionsManifest :=
  assumptionsManifest_holds

theorem witness_gap_coverage : Z0GapCoverage := z0GapCoverage_holds

theorem witness_reduction_coverage : ReductionCoverage := reductionCoverage_holds

theorem witness_pinned_abi :
    pinnedCPythonABI.pyASCIIObjectBytes = 40 ∧
    pinnedCPythonABI.pyCompactUnicodeObjectBytes = 56 ∧
    pinnedCPythonABI.pyBufferBytes = 80 ∧
    pinnedCPythonABI.littleEndian = true :=
  w_pinned_abi

theorem witness_absent_boundaries :
    FFIBoundary.Admissible absentFFIBoundary ∧
      AllocatorBoundary.Admissible absentAllocator :=
  w_absent_boundaries

theorem witness_docPtr_input :
    (docOfBytes [0x61]).InputBuffer (memOfBytes [0x61]) :=
  w_docPtr_input

theorem witness_inputBufferSafety :
    InputBufferSafety (docOfBytes [0x61]) (memOfBytes [0x61]) :=
  w_inputBufferSafety

theorem witness_memorySafety_empty :
    MemorySafety emptyBoundaryAssumptions (docOfBytes []) (memOfBytes [])
      (memOfBytes []) (ByteString.literal []) [] .accepted false false :=
  w_memorySafety_empty

theorem witness_noZigLeaks_fails : ¬ NoZigLeaks memOfZigCell :=
  w_noZigLeaks_fails

theorem witness_traceNoDoubleFree_fails :
    ¬ TraceNoDoubleFree [.freeScratch samplePtr, .freeScratch samplePtr] :=
  w_traceNoDoubleFree_fails

theorem witness_cpythonErrorDiscipline_fails :
    ¬ CPythonErrorDiscipline false false .pythonError [] :=
  w_cpythonErrorDiscipline_fails

theorem witness_shortUtf8_empty :
    shortUtf8 (docOfBytes []) (memOfBytes []) = some true :=
  w_shortUtf8_empty

theorem witness_shortUtf8_ok :
    shortUtf8 (docOfBytes [0xC3, 0xA9]) (memOfBytes [0xC3, 0xA9]) = some true :=
  w_shortUtf8_ok

theorem witness_shortUtf8_bad :
    shortUtf8 (docOfBytes [0xFF]) (memOfBytes [0xFF]) = some false :=
  w_shortUtf8_bad

theorem witness_shortUtf8_truncated :
    shortUtf8 (docOfBytes [0xC3]) (memOfBytes [0xC3]) = some false :=
  w_shortUtf8_truncated

theorem witness_shortUtf8_max :
    shortUtf8 (docOfBytes [0xF4, 0x8F, 0xBF, 0xBF])
      (memOfBytes [0xF4, 0x8F, 0xBF, 0xBF]) = some true :=
  w_shortUtf8_max

theorem witness_shortUtf8_overmax :
    shortUtf8 (docOfBytes [0xF4, 0x90, 0xBF, 0xBF])
      (memOfBytes [0xF4, 0x90, 0xBF, 0xBF]) = some false :=
  w_shortUtf8_overmax

theorem witness_shortUtf8_ok_strict :
    shortUtf8 (docOfBytes [0xC3, 0xA9]) (memOfBytes [0xC3, 0xA9]) = some true :=
  w_shortUtf8_ok_strict

theorem witness_documentAgreement_null :
    DocumentAgreement (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
      (SourceVerdict.accepted .null) := by
  change ModelFused.Outcome.ok .null =
    ModelFused.entry (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
  decide +kernel

/-- The all-fuel relation is false at fuel zero.  This is the wall theorem
against `RefinesSourceAllFuel`; `RefinesSource` is the completion-indexed
relation. -/
theorem w_refines_simple_fuel_wall
    (p : Program) (o : ExternOracle) (model : FusedSourceModel)
    (h : ∃ (d : DocPtr) (m : Mem) (bs : Bytes) (args : List Val),
      model.admits d m bs args) :
    ¬ RefinesSourceAllFuel p o model := by
  rintro href
  obtain ⟨d, m, bs, args, hadm⟩ := h
  obtain ⟨r, obs, hdone⟩ := href.2 d m bs 0 args hadm
  have hnot : Z0RunFrom p o m 0 args model d bs (obs := obs) = .notDone := by
    unfold Z0RunFrom
    dsimp only
    have hex : call p o 0 p.entry args (Z0InitialState m) = .exhausted := by
      unfold call runTask
      rfl
    rw [hex]
    simp [RunCompletes]
  rw [hnot] at hdone
  cases hdone

/-- Assembles `RefinesSource` from its two components.  This is definition
introduction, not evidence that a completing source run exists. -/
theorem refinesSource_of
    (p : Program) (o : ExternOracle) (model : FusedSourceModel)
    (hAdequate : FuelAdequate p o model)
    (hRefines : ∀ (d : DocPtr) (m : Mem) (bs : Bytes) (fuel : Nat)
        (args : List Val) (r : RunRes) (obs : SourceObservation),
      model.admits d m bs args →
      Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs →
      model.observes d m bs r obs ∧ RunCompletes r ∧
      model.verdictMatches r obs.verdict ∧ DocumentAgreement bs obs.verdict ∧
      HeapImage r obs.finalMem ∧ obs.initialError = false ∧
      MemorySafety model.boundary d m obs.finalMem bs obs.events
        obs.verdict.kind obs.initialError obs.finalError) :
    RefinesSource p o model := ⟨hRefines, hAdequate⟩

end Zjson.ParserProof.FusedRefinement
