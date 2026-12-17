/-
# The input-too-long branch's returned object against the source image

The returned object on the input-too-long branch is the source adapter's
two-word write image, derived from `AdapterModel`'s adapter relation under one
per-call ABI realization premise that names the model's returned object and
never the source image.  The branch is conditional on the call returning.
-/
import Zjson.ReleaseFast.Public.AdapterModel
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Public.ImageRealization

set_option autoImplicit false

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ReleaseFast.Staging

namespace Zjson.ReleaseFast.Public

/-! ## The per-call ABI realization -/

/-- The ABI realization at one call: the compiled call returned the object the
model's execution returned at this input.  It names the model object, not the
source image. -/
def NativeObjectModeledAt (bs : ByteArray) : Prop :=
  ∃ o : AdapterObject, AdapterRun (adapterOf bs) (.returned o) ∧ nativeObject bs = o.out

/-! ## The branch's staging, status and records -/

theorem producedExecution_staging_adapterInputTooLong {bs : ByteArray}
    (hguard : ¬ adapterCheckPasses (adapterOf bs)) :
    (producedExecution bs).staging = .adapterInputTooLong (adapterOf bs).n := by
  rw [producedExecution_staging]
  exact stageOutcomeOf_adapterInputTooLong hguard

theorem sourceRecords_adapterInputTooLong {bs : ByteArray} {off : Nat}
    (hstg : (producedExecution bs).staging = .adapterInputTooLong off) :
    sourceRecords bs = [] := by
  simp [sourceRecords, hstg]

theorem sourceCount_adapterInputTooLong {bs : ByteArray} {off : Nat}
    (hstg : (producedExecution bs).staging = .adapterInputTooLong off) :
    sourceCount bs = 0 := by
  simp [sourceCount, hstg]

/-! ## The source image at this branch -/

theorem sourceImage_adapterInputTooLong {bs : ByteArray} {off : Nat}
    (hstg : (producedExecution bs).staging = .adapterInputTooLong off) :
    sourceImage bs 0 off = refusalImage off := by
  have hstat : sourceStatus bs = 2 := sourceStatus_adapterInputTooLong hstg
  have hrec : sourceRecords bs = [] := sourceRecords_adapterInputTooLong hstg
  simp [sourceImage, objectImage, hstat, hrec, refusalImage]

/-! ## Witnesses -/

theorem largeInput_guard : ¬ adapterCheckPasses (adapterOf largeInput) := by
  intro hc
  have h1 : largeInput.size ≤ Limits.default.maxInput := by
    simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using hc.1
  rw [largeInput_size] at h1
  omega

theorem nativeObjectModeledAt_refusalImage {bs : ByteArray}
    (hguard : ¬ adapterCheckPasses (adapterOf bs)) :
    ∃ o : AdapterObject, AdapterRun (adapterOf bs) (.returned o) ∧
      refusalImage (adapterOf bs).n = o.out := by
  exact ⟨⟨refusalImage (adapterOf bs).n, 16, true⟩, AdapterRun.inputTooLong hguard, rfl⟩

/-! ## The compiled object against the source image -/

theorem nativeObject_eq_sourceImage_tooLong {bs : ByteArray}
    (hm : NativeObjectModeledAt bs) (hguard : ¬ adapterCheckPasses (adapterOf bs)) :
    nativeObject bs = sourceImage bs 0 (adapterOf bs).n := by
  obtain ⟨o, hrun, hout⟩ := hm
  have ho : o = ⟨refusalImage (adapterOf bs).n, 16, true⟩ :=
    adapterRun_inputTooLong hguard hrun
  have himg : sourceImage bs 0 (adapterOf bs).n = refusalImage (adapterOf bs).n :=
    sourceImage_adapterInputTooLong (off := (adapterOf bs).n)
      (producedExecution_staging_adapterInputTooLong hguard)
  rw [hout, ho]
  simpa using himg.symm

theorem nativeObjectResidual_tooLong {bs : ByteArray}
    (hm : NativeObjectModeledAt bs) (hguard : ¬ adapterCheckPasses (adapterOf bs)) :
    NativeObjectResidual bs := by
  exact ⟨0, (adapterOf bs).n, nativeObject_eq_sourceImage_tooLong hm hguard⟩

/-! ## Checks -/

#check NativeObjectModeledAt
#print axioms NativeObjectModeledAt

#check producedExecution_staging_adapterInputTooLong
#print axioms producedExecution_staging_adapterInputTooLong

#check sourceRecords_adapterInputTooLong
#print axioms sourceRecords_adapterInputTooLong

#check sourceCount_adapterInputTooLong
#print axioms sourceCount_adapterInputTooLong

#check sourceImage_adapterInputTooLong
#print axioms sourceImage_adapterInputTooLong

#check largeInput_guard
#print axioms largeInput_guard

#check nativeObjectModeledAt_refusalImage
#print axioms nativeObjectModeledAt_refusalImage

#check nativeObject_eq_sourceImage_tooLong
#print axioms nativeObject_eq_sourceImage_tooLong

#check nativeObjectResidual_tooLong
#print axioms nativeObjectResidual_tooLong

end Zjson.ReleaseFast.Public
