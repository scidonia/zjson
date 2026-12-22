/-
Corrected shipped source contract for the float renderer boundary, with the
shipped D1-policy refutations and concrete source realization.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortModel
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuDecimal
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-- The short-form search agrees between a lowered primitive record and the
Lean primitive record whenever the candidate observations agree on `1..9`. -/
private theorem zigShortSearchFromOps_eq_lean_of_cand
    {ops : FloatPrimitiveOps} {f : Float}
    (hcand : ∀ k : Nat, 1 ≤ k → k ≤ 9 →
      zigCandidateObsFromOps ops f k =
        zigCandidateObsFromOps leanFloatOps f k)
    (hsign : ops.signbit f = leanFloatOps.signbit f) :
    ∀ fuel : Nat, ∀ k : Nat, 1 ≤ k →
      zigShortSearchFromOps ops f k fuel =
        zigShortSearchFromOps leanFloatOps f k fuel := by
  intro fuel
  induction fuel with
  | zero => intro k _; rfl
  | succ fuel ih =>
      intro k hk1
      unfold zigShortSearchFromOps
      dsimp only
      by_cases hk9 : k ≤ 9
      · simp only [if_pos hk9]
        simp only [hcand k hk1 hk9]
        by_cases hin :
            (zigCandidateObsFromOps leanFloatOps f k).inRange = true
        · simp only [if_pos hin]
          by_cases hrt :
              (zigCandidateObsFromOps leanFloatOps f k).roundTrips = true
          · simp only [if_pos hrt]
            exact congrArg (fun s => some (shortFormBytesList s
              (zigCandidateObsFromOps leanFloatOps f k).m k)) hsign
          · simp only [if_neg hrt]
            exact ih (k + 1) (by omega)
        · simp only [if_neg hin]
          exact ih (k + 1) (by omega)
      · simp only [if_neg hk9]

/-- At a zero-branch input, the lowered source bundle and the Lean primitive
bundle produce the same short-form output. -/
private theorem zigShortFormBytes_eq_lean_of_zero
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    {f : Float} (hfin : Float.isFinite f = true)
    (hbeq : ops.beq (ops.abs f) (0.0 : Float) = true) :
    zigShortFormBytes ops f = zigShortFormBytes leanFloatOps f := by
  have hbeqLean :
      leanFloatOps.beq (leanFloatOps.abs f) (0.0 : Float) = true := by
    simpa [leanFloatOps, hx3.beq_eq, hx3.abs_eq] using hbeq
  have hsign : ops.signbit f = leanFloatOps.signbit f := by
    simp only [leanFloatOps]
    exact hx3.signbit_eq f hfin
  have hwrite : zigWriteShortFloatFromOps ops f =
      zigWriteShortFloatFromOps leanFloatOps f := by
    unfold zigWriteShortFloatFromOps
    dsimp only
    rw [if_pos hbeq, if_pos hbeqLean]
    rw [hsign]
  unfold zigShortFormBytes
  exact congrArg (fun (o : Option (List UInt8)) =>
    match o with
    | some bytes => some (literal bytes)
    | none => none) hwrite

/-- If the lowered source bundle refuses a below-minimum or at-least-maximum
finite input, the Lean primitive bundle refuses the same input. -/
private theorem zigShortFormBytes_none_eq_of_ops_none
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    {f : Float} (hnone : zigShortFormBytes ops f = none)
    (hcond : Float.lt (Float.abs f) (1e-9 : Float) = true ∨
      Float.le (1e15 : Float) (Float.abs f) = true) :
    zigShortFormBytes leanFloatOps f = none := by
  have hwriteOps : zigWriteShortFloatFromOps ops f = none := by
    unfold zigShortFormBytes at hnone
    cases h : zigWriteShortFloatFromOps ops f with
    | none => rfl
    | some bytes =>
        rw [h] at hnone
        cases hnone
  have hzeroFalse : ops.beq (ops.abs f) (0.0 : Float) = false := by
    by_cases hz : ops.beq (ops.abs f) (0.0 : Float) = true
    · unfold zigWriteShortFloatFromOps at hwriteOps
      dsimp only at hwriteOps
      rw [if_pos hz] at hwriteOps
      cases hwriteOps
    · cases hb : ops.beq (ops.abs f) (0.0 : Float) with
      | false => rfl
      | true => exact absurd hb hz
  have hzeroLean :
      leanFloatOps.beq (leanFloatOps.abs f) (0.0 : Float) = false := by
    simpa [leanFloatOps, hx3.beq_eq, hx3.abs_eq] using hzeroFalse
  have hcondLean :
      leanFloatOps.lt (leanFloatOps.abs f) (1e-9 : Float) = true ∨
        leanFloatOps.le (1e15 : Float) (leanFloatOps.abs f) = true := by
    rcases hcond with hlt | hle
    · left
      simpa [leanFloatOps] using hlt
    · right
      simpa [leanFloatOps] using hle
  have hwriteLean : zigWriteShortFloatFromOps leanFloatOps f = none := by
    unfold zigWriteShortFloatFromOps
    dsimp only
    rw [if_neg (by rw [hzeroLean]; decide), if_pos hcondLean]
  unfold zigShortFormBytes
  exact (congrArg (fun (o : Option (List UInt8)) =>
    match o with
    | some bytes => some (literal bytes)
    | none => none) hwriteLean).trans rfl

/-- On the short-form range `1e-9 ≤ |f| < 1e15`, the lowered source bundle and
the Lean primitive bundle emit the same short-form bytes. -/
private theorem zigShortFormBytes_eq_lean_of_range
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    {f : Float} (hfin : Float.isFinite f = true)
    (hle9 : Float.le (1e-9 : Float) (Float.abs f) = true)
    (hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true) :
    zigShortFormBytes ops f = zigShortFormBytes leanFloatOps f := by
  have hw : FloatPrimitiveWall ops := floatPrimitiveWall_of_operationLowering hx3
  have hr := zigShortObsFromOps_range_fields hw hfin hle9 hlt15
  have hzOps : ops.beq (ops.abs f) (0.0 : Float) = false := by
    simpa [zigShortObsFromOps] using hr.1
  have hltOps : ops.lt (ops.abs f) (1e-9 : Float) = false := by
    simpa [zigShortObsFromOps] using hr.2.1
  have hleOps : ops.le (1e15 : Float) (ops.abs f) = false := by
    simpa [zigShortObsFromOps] using hr.2.2.1
  have hzLean :
      leanFloatOps.beq (leanFloatOps.abs f) (0.0 : Float) = false := by
    simpa [leanFloatOps, hx3.beq_eq, hx3.abs_eq] using hzOps
  have hltLean :
      leanFloatOps.lt (leanFloatOps.abs f) (1e-9 : Float) = false := by
    simpa [leanFloatOps, hx3.lt_eq, hx3.abs_eq] using hltOps
  have hleLean :
      leanFloatOps.le (1e15 : Float) (leanFloatOps.abs f) = false := by
    simpa [leanFloatOps, hx3.le_eq, hx3.abs_eq] using hleOps
  have hzOpsNot :
      ¬ (ops.beq (ops.abs f) (0.0 : Float) = true) := by
    rw [hzOps]; decide
  have hzLeanNot :
      ¬ (leanFloatOps.beq (leanFloatOps.abs f) (0.0 : Float) = true) := by
    rw [hzLean]; decide
  have hcondOpsNot :
      ¬ (ops.lt (ops.abs f) (1e-9 : Float) = true ∨
          ops.le (1e15 : Float) (ops.abs f) = true) := by
    intro h
    rcases h with hlt | hle
    · rw [hltOps] at hlt
      cases hlt
    · rw [hleOps] at hle
      cases hle
  have hcondLeanNot :
      ¬ (leanFloatOps.lt (leanFloatOps.abs f) (1e-9 : Float) = true ∨
          leanFloatOps.le (1e15 : Float) (leanFloatOps.abs f) = true) := by
    intro h
    rcases h with hlt | hle
    · rw [hltLean] at hlt
      cases hlt
    · rw [hleLean] at hle
      cases hle
  have habsfin : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using
      Zjson.Python.FloatGlue.abs_isFinite f hfin
  have hround : zigRoundToIntegerFromOps ops (ops.abs f) =
      zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f) := by
    have hbase : zigRoundToIntegerFromOps ops (Float.abs f) =
        zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f) :=
      zigRoundToIntegerFromOps_eq_lean_of_operationLowering
        hx3 (Float.abs f) habsfin
    exact (congrArg (fun x => zigRoundToIntegerFromOps ops x)
      (hx3.abs_eq f)).trans hbase
  have hIntEq :
      ops.beq (zigRoundToIntegerFromOps ops (ops.abs f)) (ops.abs f) =
        leanFloatOps.beq
          (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
          (leanFloatOps.abs f) := by
    calc ops.beq (zigRoundToIntegerFromOps ops (ops.abs f)) (ops.abs f)
        = Float.beq (zigRoundToIntegerFromOps ops (ops.abs f))
            (ops.abs f) := hx3.beq_eq _ _
      _ = Float.beq
            (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
            (ops.abs f) :=
            congrArg (fun x => Float.beq x (ops.abs f)) hround
      _ = Float.beq
            (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
            (Float.abs f) :=
            congrArg (fun y => Float.beq
              (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f)) y)
              (hx3.abs_eq f)
      _ = leanFloatOps.beq
            (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
            (leanFloatOps.abs f) := rfl
  have hsign : ops.signbit f = leanFloatOps.signbit f := by
    simp only [leanFloatOps]
    exact hx3.signbit_eq f hfin
  have hto : (ops.toUInt64 (ops.abs f)).toNat =
      (leanFloatOps.toUInt64 (leanFloatOps.abs f)).toNat := by
    calc (ops.toUInt64 (ops.abs f)).toNat
        = (Float.toUInt64 (ops.abs f)).toNat :=
            congrArg (fun u : UInt64 => u.toNat)
              (hx3.toUInt64_eq (ops.abs f))
      _ = (Float.toUInt64 (Float.abs f)).toNat :=
            congrArg (fun x : Float => (Float.toUInt64 x).toNat)
              (hx3.abs_eq f)
      _ = (leanFloatOps.toUInt64 (leanFloatOps.abs f)).toNat := rfl
  have hscaled : ∀ k : Nat, 1 ≤ k → k ≤ 9 →
      Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true := by
    intro k _hk1 hk9
    exact floatShortScaledFinite_proved f k hfin hle9 hlt15 hk9
  have hobs := zigShortObsFromOps_eq_lean_of_operationLowering
    hx3 hfin hle9 hlt15 hscaled
  have hcand : ∀ k : Nat, 1 ≤ k → k ≤ 9 →
      zigCandidateObsFromOps ops f k =
        zigCandidateObsFromOps leanFloatOps f k := by
    intro k hk1 hk9
    have h := hobs.2.2.2.2.2.2 k hk1 hk9
    simpa only [zigShortObsFromOps] using h
  have hsearch :=
    zigShortSearchFromOps_eq_lean_of_cand hcand hsign 9 1 (by decide)
  have hwrite : zigWriteShortFloatFromOps ops f =
      zigWriteShortFloatFromOps leanFloatOps f := by
    unfold zigWriteShortFloatFromOps
    dsimp only
    rw [if_neg hzOpsNot, if_neg hzLeanNot,
      if_neg hcondOpsNot, if_neg hcondLeanNot]
    by_cases hint : leanFloatOps.beq
        (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
        (leanFloatOps.abs f) = true
    · have hintOps : ops.beq
          (zigRoundToIntegerFromOps ops (ops.abs f)) (ops.abs f) = true := by
        rw [hIntEq]
        exact hint
      rw [if_pos hintOps, if_pos hint]
      have hOut :
          some (shortFormBytesList (ops.signbit f)
              (ops.toUInt64 (ops.abs f)).toNat 0) =
            some (shortFormBytesList (leanFloatOps.signbit f)
              (leanFloatOps.toUInt64 (leanFloatOps.abs f)).toNat 0) := by
        have h1 := congrArg (fun s =>
          some (shortFormBytesList s
            (ops.toUInt64 (ops.abs f)).toNat 0)) hsign
        have h2 := congrArg (fun n =>
          some (shortFormBytesList (leanFloatOps.signbit f) n 0)) hto
        exact h1.trans h2
      exact hOut
    · have hintOpsFalse : ops.beq
          (zigRoundToIntegerFromOps ops (ops.abs f)) (ops.abs f) = false := by
        have hl : leanFloatOps.beq
            (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
            (leanFloatOps.abs f) = false := by
          cases hb : leanFloatOps.beq
              (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs f))
              (leanFloatOps.abs f) with
          | false => rfl
          | true => exact absurd hb hint
        exact hIntEq.trans hl
      have hintOpsNot : ¬ (ops.beq
          (zigRoundToIntegerFromOps ops (ops.abs f)) (ops.abs f) = true) := by
        rw [hintOpsFalse]; decide
      rw [if_neg hint, if_neg hintOpsNot]
      exact hsearch
  unfold zigShortFormBytes
  exact congrArg (fun (o : Option (List UInt8)) =>
    match o with
    | some bytes => some (literal bytes)
    | none => none) hwrite

/-- The D1 short-form policy transports from a lowered primitive record to the
Lean primitive record on finite inputs. -/
private theorem shortFormPolicy_lean_of_ops
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops) :
    ShortFormPolicy (zigShortFormBytes ops) →
      ShortFormPolicy (zigShortFormBytes leanFloatOps) := by
  intro hpol
  rcases hpol with ⟨h0, hneg, hbelow, hmax, hint, hsearch, hnone⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbeq0 : ops.beq (ops.abs (0 : Float)) (0.0 : Float) = true := by
      rw [hx3.beq_eq, hx3.abs_eq]; decide
    exact (zigShortFormBytes_eq_lean_of_zero hx3 (f := (0 : Float))
      (by decide) hbeq0).symm.trans h0
  · have hbeqNeg :
        ops.beq (ops.abs (-0.0 : Float)) (0.0 : Float) = true := by
      rw [hx3.beq_eq, hx3.abs_eq]; decide
    exact (zigShortFormBytes_eq_lean_of_zero hx3 (f := (-0.0 : Float))
      (by decide) hbeqNeg).symm.trans hneg
  · intro f hfin habs hlt
    exact zigShortFormBytes_none_eq_of_ops_none hx3
      (hbelow f hfin habs hlt) (Or.inl hlt)
  · intro f hfin hle
    exact zigShortFormBytes_none_eq_of_ops_none hx3
      (hmax f hfin hle) (Or.inr hle)
  · intro f m hfin hle9 hlt15 hsel
    exact (zigShortFormBytes_eq_lean_of_range hx3 hfin hle9 hlt15).symm.trans
      (hint f m hfin hle9 hlt15 hsel)
  · intro f k m hfin hle9 hlt15 hnof hk1 hk9 hsel hprev
    exact (zigShortFormBytes_eq_lean_of_range hx3 hfin hle9 hlt15).symm.trans
      (hsearch f k m hfin hle9 hlt15 hnof hk1 hk9 hsel hprev)
  · intro f hfin hle9 hlt15 hnof hnosr
    exact (zigShortFormBytes_eq_lean_of_range hx3 hfin hle9 hlt15).symm.trans
      (hnone f hfin hle9 hlt15 hnof hnosr)

structure FloatRendererSourceContract
    (t : ZigRyu64Backend) (ops : FloatPrimitiveOps)
    (r : FloatRenderers) : Prop where
  x3 : FloatX3CompilerBoundary ops
  scientific_spec : ∀ f : Float, Float.isFinite f = true →
    ScientificRenderSpec (zigRenderScientific t f) f
  shortForm_observation :
    ShortFormObservationRealization (zigShortFormBytes ops)
  valueText_composition : ∀ f : Float, Float.isFinite f = true →
    r.valueText f = zigValueText t ops f
  keyText_composition : ∀ f : Float, Float.isFinite f = true →
    r.keyText f = zigKeyFloatText t f
  scientific_eq : ∀ f : Float, Float.isFinite f = true →
    r.scientific f = zigRenderScientific t f
  shortForm_eq : ∀ f : Float, Float.isFinite f = true →
    r.shortForm f = zigShortFormBytes ops f
  shortBound : ShortFormBound r
  valuePolicy : ValueTextPolicy r
  keyPolicy : KeyTextPolicy r

theorem not_floatRendererWall_shipped :
    ¬ ∃ r : FloatRenderers,
      FloatRendererWall
        (zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps) r := by
  rintro ⟨r, hw⟩
  apply not_shortFormPolicy_leanFloatOps
  have heq : ∀ f : Float, Float.isFinite f = true →
      r.shortForm f = zigShortFormBytes leanFloatOps f := by
    intro f hf
    simpa [zigFloatSourceFunctions] using hw.shortForm_eq f hf
  rcases hw.shortPolicy with ⟨h0, hneg, hbelow, hmax, hint, hsearch, hnone⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← heq 0 (by decide)]
    exact h0
  · rw [← heq (-0.0) (by decide)]
    exact hneg
  · intro f hfin habs hlt
    rw [← heq f hfin]
    exact hbelow f hfin habs hlt
  · intro f hfin hle
    rw [← heq f hfin]
    exact hmax f hfin hle
  · intro f m hfin hle9 hlt15 hsel
    rw [← heq f hfin]
    exact hint f m hfin hle9 hlt15 hsel
  · intro f k m hfin hle9 hlt15 hnof hk1 hk9 hsel hprev
    rw [← heq f hfin]
    exact hsearch f k m hfin hle9 hlt15 hnof hk1 hk9 hsel hprev
  · intro f hfin hle9 hlt15 hnof hnosr
    rw [← heq f hfin]
    exact hnone f hfin hle9 hlt15 hnof hnosr

theorem not_shortFormPolicy_of_operationLowering
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops) :
    ¬ ShortFormPolicy (zigShortFormBytes ops) := by
  intro hpol
  exact not_shortFormPolicy_leanFloatOps
    (shortFormPolicy_lean_of_ops hx3 hpol)

theorem zigFloatRendererSourceContract_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    {ops : FloatPrimitiveOps} (hx3 : FloatX3CompilerBoundary ops) :
    FloatRendererSourceContract t ops
      (floatRenderersOf (zigRenderScientific t) (zigShortFormBytes ops)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hx3
  · intro f hfin
    exact zigRenderScientific_scientificSpec_proved t ht f hfin
  · exact zigShortFormBytes_shortFormObservationRealization hx3
  · intro f hfin
    rfl
  · intro f hfin
    rfl
  · intro f hfin
    rfl
  · intro f hfin
    rfl
  · intro f t' ht'
    exact zigShortFormBytes_bound ops f t' ht'
  · exact valueTextPolicy_floatRenderersOf (zigRenderScientific t)
      (zigShortFormBytes ops)
  · exact keyTextPolicy_floatRenderersOf (zigRenderScientific t)
      (zigShortFormBytes ops)

#print axioms not_floatRendererWall_shipped
#print axioms not_shortFormPolicy_of_operationLowering
#print axioms zigFloatRendererSourceContract_proved

end Zjson.Theory.ZigSubset.Encoder
