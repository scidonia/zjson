/-
# Interface consequences of the refinement relation

The L2 document verdict laws, the refusal and depth offset sites, and the
memory-safety record, derived from `RefinesSource` without restating or
weakening any L2 theorem.
-/
import Zjson.ParserProof.FusedRefinement.Refinement
import Zjson.ParserProof.ModelFused.Laws

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.ParserProof.ModelFused
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

theorem refines_run_completes
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs) :
    RunCompletes r :=
  (href.1 d m bs fuel args r obs hadm hdone).2.1

theorem refines_entry_agreement
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    {out : ModelFused.Outcome}
    (hout : obs.verdict.toDocument? = some out) :
    out = ModelFused.entry bs := by
  have hdoc := (href.1 d m bs fuel args r obs hadm hdone).2.2.2.1
  unfold DocumentAgreement at hdoc
  rw [hout] at hdoc
  exact hdoc

theorem refines_heap_image
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs) :
    HeapImage r obs.finalMem :=
  (href.1 d m bs fuel args r obs hadm hdone).2.2.2.2.1

theorem refines_memory_safety
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs) :
    MemorySafety model.boundary d m obs.finalMem bs obs.events
      obs.verdict.kind obs.initialError obs.finalError :=
  (href.1 d m bs fuel args r obs hadm hdone).2.2.2.2.2.2

theorem refines_accept_sound
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {v : Value}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hv : obs.verdict = .accepted v) :
    ValidDocument bs v ∧ Value.depth v ≤ ModelFused.maxDepth := by
  have hout : obs.verdict.toDocument? = some (.ok v) := by
    rw [hv]; rfl
  have hdoc := refines_entry_agreement href hadm hdone hout
  have hentry : ModelFused.entry bs = .ok v := hdoc.symm
  obtain ⟨hdec, hdepth⟩ :=
    (ModelFused.entry_vs_reference_holds bs v).mp hentry
  exact ⟨(ModelFused.decode_iff_validDocument_holds bs v).mp hdec, hdepth⟩

theorem refines_accept_complete_modulo_internal
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {v : Value}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hvalid : ValidDocument bs v)
    (hdepth : Value.depth v ≤ ModelFused.maxDepth) :
    obs.verdict = .accepted v ∨ ∃ f, obs.verdict = .internal f := by
  have hdec : Zjson.JsonCodec.decode bs = some v :=
    (ModelFused.decode_iff_validDocument_holds bs v).mpr hvalid
  have hentry : ModelFused.entry bs = .ok v :=
    (ModelFused.entry_vs_reference_holds bs v).mpr ⟨hdec, hdepth⟩
  cases hv : obs.verdict with
  | accepted u =>
      left
      have hout : obs.verdict.toDocument? = some (.ok u) := by rw [hv]; rfl
      have hdoc := refines_entry_agreement href hadm hdone hout
      rw [hentry] at hdoc
      injection hdoc with hEq
      rw [hEq]
  | refused ref =>
      exfalso
      have hout : obs.verdict.toDocument? = some (.invalid ref) := by
        rw [hv]; rfl
      have hdoc := refines_entry_agreement href hadm hdone hout
      rw [hentry] at hdoc
      cases hdoc
  | depthExceeded off =>
      exfalso
      have hout : obs.verdict.toDocument? = some (.depthExceeded off) := by
        rw [hv]; rfl
      have hdoc := refines_entry_agreement href hadm hdone hout
      rw [hentry] at hdoc
      cases hdoc
  | internal f => exact Or.inr ⟨f, rfl⟩

theorem refines_refusal_no_valid
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {ref : ModelFused.Refusal}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hv : obs.verdict = .refused ref) :
    ∀ v : Value, ¬ (ValidDocument bs v ∧ Value.depth v ≤ ModelFused.maxDepth) := by
  intro v hvalid
  have hout : obs.verdict.toDocument? = some (.invalid ref) := by
    rw [hv]; rfl
  have hdoc := refines_entry_agreement href hadm hdone hout
  have hdec : Zjson.JsonCodec.decode bs = some v :=
    (ModelFused.decode_iff_validDocument_holds bs v).mpr hvalid.1
  have hentry : ModelFused.entry bs = .ok v :=
    (ModelFused.entry_vs_reference_holds bs v).mpr ⟨hdec, hvalid.2⟩
  rw [hentry] at hdoc
  cases hdoc

theorem refines_refusal_no_strictText
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {ref : ModelFused.Refusal}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hv : obs.verdict = .refused ref)
    (hreason : ref.reason ≠ .byteOrderMark) :
    ¬ ∃ v : Value, StrictText bs v := by
  have hout : obs.verdict.toDocument? = some (.invalid ref) := by
    rw [hv]; rfl
  have hdoc := refines_entry_agreement href hadm hdone hout
  have hbom : HasBOMB bs = false := by
    cases hb : HasBOMB bs with
    | false => rfl
    | true =>
        exfalso
        have hentry := ModelFused.entry_bom_holds bs hb
        have hEq : (.invalid ref : ModelFused.Outcome) =
            .invalid ⟨.byteOrderMark, 0⟩ := by
          rw [hdoc, hentry]
        injection hEq with hEq'
        exact hreason (congrArg ModelFused.Refusal.reason hEq')
  have hfused : fusedParse bs = .invalid ref := by
    have h1 := ModelFused.entry_eq_fused_holds bs hbom
    have h2 : ModelFused.entry bs = .invalid ref := hdoc.symm
    rw [h1] at h2
    exact h2
  exact ModelFused.parse_invalid_no_text_holds bs ref hfused

theorem refines_depth_sound
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {off : Nat}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hv : obs.verdict = .depthExceeded off) :
    ∀ v : Value, ValidDocument bs v → ModelFused.maxDepth < Value.depth v := by
  intro v hvalid
  have hout : obs.verdict.toDocument? = some (.depthExceeded off) := by
    rw [hv]; rfl
  have hdoc := refines_entry_agreement href hadm hdone hout
  have hnot : ∀ w : Value, ModelFused.entry bs ≠ .ok w := by
    intro w hw
    rw [← hdoc] at hw
    cases hw
  have hdec : Zjson.JsonCodec.decode bs = some v :=
    (ModelFused.decode_iff_validDocument_holds bs v).mpr hvalid
  rcases (ModelFused.entry_not_ok_iff_holds bs).mp hnot with hnone |
    ⟨u, hdu, hdepthu⟩
  · rw [hnone] at hdec
    cases hdec
  · rw [hdec] at hdu
    injection hdu with huv
    rw [huv]
    exact hdepthu

theorem refines_refusal_offset_bound
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {ref : ModelFused.Refusal}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hv : obs.verdict = .refused ref) :
    ref.offset ≤ bs.length := by
  have hout : obs.verdict.toDocument? = some (.invalid ref) := by
    rw [hv]; rfl
  have hdoc := refines_entry_agreement href hadm hdone hout
  by_cases hb : HasBOMB bs = true
  · have hentry := ModelFused.entry_bom_holds bs hb
    have hEq : (.invalid ref : ModelFused.Outcome) =
        .invalid ⟨.byteOrderMark, 0⟩ := by rw [hdoc, hentry]
    injection hEq with hEq'
    have hoff : ref.offset = 0 := by rw [hEq']
    rw [hoff]
    omega
  · have hbf : HasBOMB bs = false := by
      cases h : HasBOMB bs <;> simp_all
    have hfused : fusedParse bs = .invalid ref := by
      have h1 := ModelFused.entry_eq_fused_holds bs hbf
      have h2 : ModelFused.entry bs = .invalid ref := hdoc.symm
      rw [h1] at h2
      exact h2
    exact ModelFused.parse_refusal_offset_bound_holds bs ref hfused

theorem refines_depth_offset_site
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {off : Nat}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hv : obs.verdict = .depthExceeded off) :
    off < bs.length ∧ (bs[off]? = some 0x5B ∨ bs[off]? = some 0x7B) := by
  have hout : obs.verdict.toDocument? = some (.depthExceeded off) := by
    rw [hv]; rfl
  have hdoc := refines_entry_agreement href hadm hdone hout
  have hbom : HasBOMB bs = false := by
    cases hb : HasBOMB bs with
    | false => rfl
    | true =>
        exfalso
        have hentry := ModelFused.entry_bom_holds bs hb
        have hEq : (.depthExceeded off : ModelFused.Outcome) =
            .invalid ⟨.byteOrderMark, 0⟩ := by rw [hdoc, hentry]
        cases hEq
  have hfused : fusedParse bs = .depthExceeded off := by
    have h1 := ModelFused.entry_eq_fused_holds bs hbom
    have h2 : ModelFused.entry bs = .depthExceeded off := hdoc.symm
    rw [h1] at h2
    exact h2
  exact ModelFused.parse_depth_offset_site_holds bs off hfused

theorem refines_document_range
    {p : Program} {o : ExternOracle} {model : FusedSourceModel}
    (href : RefinesSource p o model)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {out : ModelFused.Outcome}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)
    (hout : obs.verdict.toDocument? = some out) :
    (∀ v : Value, out ≠ .buildFailed v) ∧
    out ≠ .noMemory ∧ out ≠ .badTape := by
  have hdoc := refines_entry_agreement href hadm hdone hout
  rw [hdoc]
  have hrange := ModelFused.entry_range_holds
  exact ⟨hrange.1 bs, hrange.2.1 bs, hrange.2.2 bs⟩

end Zjson.ParserProof.FusedRefinement
