/-
Short-form observation proofs for the shipped `writeShortFloat` search
(`python/src/zigolean_dumps.zig:485-535`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`).

This module supplies three closed pieces of the `zig-f64-int-conversion-short-obs`
and `f64-short-form` targets:

* finite-input `FloatPrimitiveWall` proofs for the zero, negative-zero,
  below-`1e-9` and at-least-`1e15` source observations, each matching its D1
  `ShortFormPolicy` clause; these follow from the finite-input lowering
  contract without a non-finite signbit assumption (the total machine-wall
  versions of the zero and below-min clauses remain in `EncoderFloatRealization`);
* the nonnegative finite comparison facts used to separate the short-form
  observation branches;
* the exact reduction of the D1 `f64-short-form` policy:
  `zigShortFormBytes_policy_of_obs` shows that if every finite float's
  concrete primitive observation satisfies `ShortObsMatches`, then
  `ShortFormPolicy (zigShortFormBytes ops)` holds; the zero/negative-zero,
  below-min, at-least-max, range and integer observation facts are proved
  here (`zigShortObsFromOps_zero_matches_of_wall`,
  `zigShortObsFromOps_belowMin_matches_of_wall`,
  `zigShortObsFromOps_atLeastMax_matches`, `zigShortObsFromOps_range_fields`
  and `zigShortObsFromOps_integer_matches_of_wall`).  The D1
  `ShortFormPolicy` itself is refuted at `leanFloatOps` by
  `not_shortFormPolicy_leanFloatOps`.  The corrected shipped observation
  contract is `ShortFormObservationRealization`, proved for
  `zigShortFormBytes ops` under the X3 boundary in `EncoderFloatShortModel`
  (`zigShortFormBytes_shortFormObservationRealization`); the associated
  short-form obligations `FloatShortScaledFinite`,
  `FloatShortCandidateSelection`, `FloatShortIntegerMatchCompleteness`,
  `FloatShortSourceHitConverse` and `FloatShortCandidateIntegrality` are all
  proved (`floatShortScaledFinite_proved`,
  `floatShortCandidateSelection_proved`,
  `floatShortIntegerMatchCompleteness_proved`,
  `floatShortSourceHitConverse_proved` and
  `floatShortCandidateIntegrality_proved`).  The corrected shipped source
  contract is `FloatRendererSourceContract` in `EncoderFloatSourceContract`,
  whose X3 lowering uses the `round_large_integral` field instead of the old
  library round identity.

The module does not edit any shared wall manifest or count.
`EncoderFloatLowering.floatLoweringBlockers` is empty (0 rows).
-/
import Init.Data.Order.Ord
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

/-! ## Nonnegative finite float comparisons -/

/-- A finite nonnegative unpacked binary64 value: positive zero or a positive
finite value. -/
private def NonnegFinite (u : UnpackedFloat) : Prop :=
  u = .zero .positive ∨
    ∃ (m : Nat) (e : Int) (hm : 0 < m), u = .finite .positive m e hm

/-- Local lexicographic order on `(exponent, mantissa)` pairs; Lean does not
provide a global `Ord (α × β)` instance. -/
private instance prodOrdIntNat : Ord (Int × Nat) := lexOrd

/-- Order key for a nonnegative finite unpacked value: zero is least, then the
canonical `(exponent, mantissa)` pair. -/
private def nonnegKey : UnpackedFloat → Option (Int × Nat)
  | .zero _ => none
  | .finite .positive m e _ => some (e, m)
  | _ => none

private theorem compare_prod_int_nat (a b : Int) (m n : Nat) :
    compare (a, m) (b, n) = (compare a b).then (compare m n) := by
  change lexOrd.compare (a, m) (b, n) = (compare a b).then (compare m n)
  unfold lexOrd compareLex compareOn
  rfl

private theorem compare_nonnegKey {u v : UnpackedFloat}
    (hu : NonnegFinite u) (hv : NonnegFinite v) :
    Float.Model.UnpackedFloat.compare u v =
      some (compare (nonnegKey u) (nonnegKey v)) := by
  rcases hu with rfl | ⟨m1, e1, hm1, rfl⟩
  · rcases hv with rfl | ⟨m2, e2, hm2, rfl⟩
    · rfl
    · rfl
  · rcases hv with rfl | ⟨m2, e2, hm2, rfl⟩
    · rfl
    · simp only [Float.Model.UnpackedFloat.compare, nonnegKey]
      change some ((compare e1 e2).then (compare m1 m2)) =
        some (compare (e1, m1) (e2, m2))
      rw [compare_prod_int_nat]

private theorem float_le_eq_compare {x y : Float}
    (hx : NonnegFinite x.toModel.unpack)
    (hy : NonnegFinite y.toModel.unpack) :
    Float.le x y =
      (compare (nonnegKey x.toModel.unpack)
        (nonnegKey y.toModel.unpack)).isLE := by
  unfold Float.le
  change (Float.Model.le x.toModel y.toModel) = _
  unfold Float.Model.le Float.Model.UnpackedFloat.le
  rw [compare_nonnegKey hx hy]
  rfl

private theorem float_lt_eq_compare {x y : Float}
    (hx : NonnegFinite x.toModel.unpack)
    (hy : NonnegFinite y.toModel.unpack) :
    Float.lt x y =
      (compare (nonnegKey x.toModel.unpack)
        (nonnegKey y.toModel.unpack) == .lt) := by
  unfold Float.lt
  change (Float.Model.lt x.toModel y.toModel) = _
  unfold Float.Model.lt Float.Model.UnpackedFloat.lt
  rw [compare_nonnegKey hx hy]
  rfl

private theorem unpack_abs_nonnegFinite {f : Float}
    (hfin : Float.isFinite f = true) :
    NonnegFinite (Float.abs f).toModel.unpack := by
  rw [show (Float.abs f).toModel.unpack = (f.toModel.unpack).abs from by
    change (Float.Model.abs f.toModel).unpack = f.toModel.unpack.abs
    exact Zjson.Python.FloatGlue.model_abs_unpack f.toModel]
  have hf' : f.toModel.unpack.isFinite = true := hfin
  cases h : f.toModel.unpack with
  | notANumber =>
      rw [h] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | infinity s =>
      rw [h] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | zero s =>
      cases s <;> simp [UnpackedFloat.abs, NonnegFinite]
  | finite s m e hm =>
      cases s <;> exact Or.inr ⟨m, e, hm, by simp [UnpackedFloat.abs]⟩

private theorem nonnegFinite_1e15 :
    NonnegFinite (1e15 : Float).toModel.unpack := by
  have hfin : Float.isFinite (1e15 : Float) = true := by decide
  have habs : Float.abs (1e15 : Float) = (1e15 : Float) := by decide
  have h := unpack_abs_nonnegFinite (f := (1e15 : Float)) hfin
  simpa [habs] using h

private theorem nonnegFinite_1e9 :
    NonnegFinite (1e-9 : Float).toModel.unpack := by
  have hfin : Float.isFinite (1e-9 : Float) = true := by decide
  have habs : Float.abs (1e-9 : Float) = (1e-9 : Float) := by decide
  have h := unpack_abs_nonnegFinite (f := (1e-9 : Float)) hfin
  simpa [habs] using h

private theorem nonneg_finite_lt_of_le_of_lt {x y z : Float}
    (hx : NonnegFinite x.toModel.unpack)
    (hy : NonnegFinite y.toModel.unpack)
    (hz : NonnegFinite z.toModel.unpack)
    (hle : Float.le x y = true) (hlt : Float.lt y z = true) :
    Float.lt x z = true := by
  rw [float_lt_eq_compare hx hz]
  rw [float_le_eq_compare hx hy] at hle
  rw [float_lt_eq_compare hy hz] at hlt
  have hlt' :
      compare (nonnegKey y.toModel.unpack)
        (nonnegKey z.toModel.unpack) = .lt := by
    simpa using hlt
  have hres := Std.TransCmp.lt_of_isLE_of_lt (cmp := compare) hle hlt'
  simp [hres]

private theorem nonneg_finite_not_le_lt {a b : Float}
    (ha : NonnegFinite a.toModel.unpack)
    (hb : NonnegFinite b.toModel.unpack)
    (hle : Float.le a b = true) (hlt : Float.lt b a = true) : False := by
  have hltfalse : Float.lt a a = false := by
    rw [float_lt_eq_compare ha ha]
    have hself := Std.ReflOrd.compare_self (a := nonnegKey a.toModel.unpack)
    rw [hself]
    rfl
  have htr := nonneg_finite_lt_of_le_of_lt ha hb ha hle hlt
  rw [hltfalse] at htr
  cases htr

private theorem not_max_le_and_lt_min {f : Float}
    (hfin : Float.isFinite f = true)
    (hle : Float.le (1e15 : Float) (Float.abs f) = true)
    (hlt : Float.lt (Float.abs f) (1e-9 : Float) = true) : False := by
  have h := nonneg_finite_lt_of_le_of_lt nonnegFinite_1e15
    (unpack_abs_nonnegFinite hfin) nonnegFinite_1e9 hle hlt
  have hfalse : Float.lt (1e15 : Float) (1e-9 : Float) = false := by decide
  rw [hfalse] at h
  cases h

private theorem not_min_le_and_lt_min {f : Float}
    (hfin : Float.isFinite f = true)
    (hle : Float.le (1e-9 : Float) (Float.abs f) = true)
    (hlt : Float.lt (Float.abs f) (1e-9 : Float) = true) : False :=
  nonneg_finite_not_le_lt nonnegFinite_1e9
    (unpack_abs_nonnegFinite hfin) hle hlt

private theorem not_max_le_and_lt_max {f : Float}
    (hfin : Float.isFinite f = true)
    (hle : Float.le (1e15 : Float) (Float.abs f) = true)
    (hlt : Float.lt (Float.abs f) (1e15 : Float) = true) : False :=
  nonneg_finite_not_le_lt nonnegFinite_1e15
    (unpack_abs_nonnegFinite hfin) hle hlt

private theorem float_ne_zero_of_le_min {f : Float}
    (hle : Float.le (1e-9 : Float) (Float.abs f) = true) : f ≠ 0 := by
  intro hf
  subst hf
  have hfalse : Float.le (1e-9 : Float) (Float.abs (0 : Float)) = false := by
    decide
  rw [hfalse] at hle
  cases hle

private theorem float_ne_neg_zero_of_le_min {f : Float}
    (hle : Float.le (1e-9 : Float) (Float.abs f) = true) : f ≠ (-0.0) := by
  intro hf
  subst hf
  have hfalse : Float.le (1e-9 : Float) (Float.abs (-0.0 : Float)) = false := by
    decide
  rw [hfalse] at hle
  cases hle

private theorem float_ne_zero_of_le_max {f : Float}
    (hle : Float.le (1e15 : Float) (Float.abs f) = true) : f ≠ 0 := by
  intro hf
  subst hf
  have hfalse : Float.le (1e15 : Float) (Float.abs (0 : Float)) = false := by
    decide
  rw [hfalse] at hle
  cases hle

private theorem float_ne_neg_zero_of_le_max {f : Float}
    (hle : Float.le (1e15 : Float) (Float.abs f) = true) : f ≠ (-0.0) := by
  intro hf
  subst hf
  have hfalse : Float.le (1e15 : Float) (Float.abs (-0.0 : Float)) = false := by
    decide
  rw [hfalse] at hle
  cases hle

/-! ## Zero comparison bridge -/

private theorem float_zero_point_eq : (0.0 : Float) = 0 := by decide

private theorem shortObs_beq_zero_eq_true_iff {f : Float}
    (hfin : Float.isFinite f = true) :
    Float.beq f (0.0 : Float) = true ↔ f = 0 ∨ f = (-0.0 : Float) := by
  show f.toModel.unpack.beq (0.0 : Float).toModel.unpack = true ↔
    f = 0 ∨ f = (-0.0 : Float)
  rw [float_zero_point_eq, Zjson.Python.FloatGlue.unpack_zero_model]
  constructor
  · intro hb
    have hf' : f.toModel.unpack.isFinite = true := hfin
    have hcmp :
        f.toModel.unpack.compare
            (Float.Model.UnpackedFloat.zero .positive) = some .eq := by
      unfold Float.Model.UnpackedFloat.beq at hb
      simpa using hb
    cases hu : f.toModel.unpack with
    | notANumber =>
        rw [hu] at hf'
        simp [Float.Model.UnpackedFloat.isFinite] at hf'
    | infinity s =>
        rw [hu] at hf'
        simp [Float.Model.UnpackedFloat.isFinite] at hf'
    | zero s =>
        rw [hu] at hcmp
        cases s
        · right
          have hm : f.toModel = (-0.0 : Float).toModel := by
            rw [← Zjson.Python.FloatGlue.model_pack_unpack f.toModel, hu,
              Zjson.Python.FloatGlue.pack_negZero_model]
          exact congrArg Float.ofModel hm
        · left
          have hm : f.toModel = (0 : Float).toModel := by
            rw [← Zjson.Python.FloatGlue.model_pack_unpack f.toModel, hu,
              Zjson.Python.FloatGlue.pack_zero_model]
          exact congrArg Float.ofModel hm
    | finite s m e hm =>
        rw [hu] at hcmp
        cases s <;>
          simp [Float.Model.UnpackedFloat.compare] at hcmp
  · rintro (rfl | rfl)
    · decide
    · decide

private theorem float_abs_ne_neg_zero {f : Float}
    (hfin : Float.isFinite f = true) :
    Float.abs f ≠ (-0.0 : Float) := by
  intro h
  have hnf : NonnegFinite (Float.abs f).toModel.unpack :=
    unpack_abs_nonnegFinite hfin
  have hu : (Float.abs f).toModel.unpack = (-0.0 : Float).toModel.unpack := by
    simpa using congrArg (fun x : Float => x.toModel.unpack) h
  rw [hu] at hnf
  have hneg : (-0.0 : Float).toModel.unpack =
      Float.Model.UnpackedFloat.zero .negative := by
    have hpack : (-0.0 : Float).toModel =
        Float.Model.pack (Float.Model.UnpackedFloat.zero .negative) :=
      Zjson.Python.FloatGlue.pack_negZero_model.symm
    rw [hpack, Zjson.Python.FloatGlue.model_unpack_pack_apply]
    exact Zjson.Python.FloatGlue.unpack_pack_of_canonical
      (by simp [Zjson.Python.FloatGlue.CanonicalBinary64])
  rw [hneg] at hnf
  simp [NonnegFinite] at hnf

/-- The zero and negative-zero source observations match the D1 short-form
clauses under the finite-input primitive wall. -/
theorem zigShortObsFromOps_zero_matches_of_wall {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveWall ops) :
    ShortObsMatches 0 (zigShortObsFromOps ops 0) ∧
      ShortObsMatches (-0.0) (zigShortObsFromOps ops (-0.0)) := by
  constructor
  · left
    refine ⟨rfl, ?_, ?_⟩
    · change ops.beq (ops.abs (0 : Float)) (0.0 : Float) = true
      have hfin0 : Float.isFinite (0 : Float) = true := by decide
      have hfinAbs0 : Float.isFinite (Float.abs (0 : Float)) = true := by
        decide
      have hfinOpsAbs : Float.isFinite (ops.abs (0 : Float)) = true := by
        rw [hw.abs_eq (0 : Float) hfin0]
        exact hfinAbs0
      have hfinZero : Float.isFinite (0.0 : Float) = true := by decide
      rw [hw.beq_eq (ops.abs (0 : Float)) (0.0 : Float) hfinOpsAbs hfinZero,
        hw.abs_eq (0 : Float) hfin0]
      decide
    · change ops.signbit (0 : Float) = false
      have hfin0 : Float.isFinite (0 : Float) = true := by decide
      rw [hw.signbit_eq (0 : Float) hfin0]
      decide
  · right; left
    refine ⟨rfl, ?_, ?_⟩
    · change ops.beq (ops.abs (-0.0 : Float)) (0.0 : Float) = true
      have hfinNeg : Float.isFinite (-0.0 : Float) = true := by decide
      have hfinAbsNeg : Float.isFinite (Float.abs (-0.0 : Float)) = true := by
        decide
      have hfinOpsAbs : Float.isFinite (ops.abs (-0.0 : Float)) = true := by
        rw [hw.abs_eq (-0.0 : Float) hfinNeg]
        exact hfinAbsNeg
      have hfinZero : Float.isFinite (0.0 : Float) = true := by decide
      rw [hw.beq_eq (ops.abs (-0.0 : Float)) (0.0 : Float) hfinOpsAbs hfinZero,
        hw.abs_eq (-0.0 : Float) hfinNeg]
      decide
    · change ops.signbit (-0.0 : Float) = true
      have hfinNeg : Float.isFinite (-0.0 : Float) = true := by decide
      rw [hw.signbit_eq (-0.0 : Float) hfinNeg]
      decide

/-- Every finite nonzero source observation below `1e-9` matches the
below-minimum D1 clause under the finite-input primitive wall. -/
theorem zigShortObsFromOps_belowMin_matches_of_wall {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveWall ops) {f : Float}
    (hfin : Float.isFinite f = true)
    (habsne : Float.abs f ≠ 0)
    (hlt : Float.lt (Float.abs f) (1e-9 : Float) = true) :
    ShortObsMatches f (zigShortObsFromOps ops f) := by
  refine Or.inr (Or.inr (Or.inl ⟨hfin, habsne, hlt, ?_, ?_⟩))
  · change ops.beq (ops.abs f) (0.0 : Float) = false
    have hfinAbs : Float.isFinite (Float.abs f) = true := by
      simpa [Float.isFinite] using
        (Zjson.Python.FloatGlue.abs_isFinite f hfin)
    have hfinOpsAbs : Float.isFinite (ops.abs f) = true := by
      rw [hw.abs_eq f hfin]
      exact hfinAbs
    have hfinZero : Float.isFinite (0.0 : Float) = true := by decide
    rw [hw.beq_eq (ops.abs f) (0.0 : Float) hfinOpsAbs hfinZero,
      hw.abs_eq f hfin]
    cases hb : Float.beq (Float.abs f) (0.0 : Float) with
    | false => rfl
    | true =>
        have hz := (shortObs_beq_zero_eq_true_iff hfinAbs).mp hb
        rcases hz with h0 | hneg
        · exact absurd h0 habsne
        · exact absurd hneg (float_abs_ne_neg_zero hfin)
  · change ops.lt (ops.abs f) (1e-9 : Float) = true
    have hfinAbs : Float.isFinite (Float.abs f) = true := by
      simpa [Float.isFinite] using
        (Zjson.Python.FloatGlue.abs_isFinite f hfin)
    have hfinOpsAbs : Float.isFinite (ops.abs f) = true := by
      rw [hw.abs_eq f hfin]
      exact hfinAbs
    have hfin9 : Float.isFinite (1e-9 : Float) = true := by decide
    rw [hw.lt_eq (ops.abs f) (1e-9 : Float) hfinOpsAbs hfin9,
      hw.abs_eq f hfin]
    exact hlt

/-- The at-least-`1e15` finite source observation matches its D1 short-form
policy clause under the finite-input primitive wall. -/
theorem zigShortObsFromOps_atLeastMax_matches {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveWall ops) {f : Float}
    (hfin : Float.isFinite f = true)
    (hle : Float.le (1e15 : Float) (Float.abs f) = true) :
    ShortObsMatches f (zigShortObsFromOps ops f) := by
  have hfinAbs : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using
      (Zjson.Python.FloatGlue.abs_isFinite f hfin)
  have hfinOpsAbs : Float.isFinite (ops.abs f) = true := by
    rw [hw.abs_eq f hfin]
    exact hfinAbs
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hfin, hle, ?_, ?_, ?_⟩)))
  · change ops.beq (ops.abs f) (0.0 : Float) = false
    have hfinZero : Float.isFinite (0.0 : Float) = true := by decide
    rw [hw.beq_eq (ops.abs f) (0.0 : Float) hfinOpsAbs hfinZero,
      hw.abs_eq f hfin]
    cases hb : Float.beq (Float.abs f) (0.0 : Float) with
    | false => rfl
    | true =>
        have hz := (shortObs_beq_zero_eq_true_iff hfinAbs).mp hb
        rcases hz with h0 | hneg
        · rw [h0] at hle
          have hfalse : Float.le (1e15 : Float) (0 : Float) = false := by
            decide
          rw [hfalse] at hle
          cases hle
        · rw [hneg] at hle
          have hfalse : Float.le (1e15 : Float) (-0.0 : Float) = false := by
            decide
          rw [hfalse] at hle
          cases hle
  · change ops.lt (ops.abs f) (1e-9 : Float) = false
    have hfin9 : Float.isFinite (1e-9 : Float) = true := by decide
    rw [hw.lt_eq (ops.abs f) (1e-9 : Float) hfinOpsAbs hfin9,
      hw.abs_eq f hfin]
    cases hlt : Float.lt (Float.abs f) (1e-9 : Float) with
    | false => rfl
    | true =>
        have hcontra : Float.lt (1e15 : Float) (1e-9 : Float) = true :=
          nonneg_finite_lt_of_le_of_lt nonnegFinite_1e15
            (unpack_abs_nonnegFinite hfin) nonnegFinite_1e9 hle hlt
        have hfalse : Float.lt (1e15 : Float) (1e-9 : Float) = false := by
          decide
        rw [hfalse] at hcontra
        cases hcontra
  · change ops.le (1e15 : Float) (ops.abs f) = true
    have hfin15 : Float.isFinite (1e15 : Float) = true := by decide
    rw [hw.le_eq (1e15 : Float) (ops.abs f) hfin15 hfinOpsAbs,
      hw.abs_eq f hfin]
    exact hle

/-- Under the finite-input primitive wall, the signbit observation of a finite
non-`-0.0` float is the Lean `Float.lt f 0` predicate. -/
theorem zigShortObsFromOps_negative_of_ne_neg_zero {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveWall ops) {f : Float}
    (hfin : Float.isFinite f = true) (hne : f ≠ (-0.0 : Float)) :
    (zigShortObsFromOps ops f).negative =
      decide (Float.lt f 0 = true) := by
  unfold zigShortObsFromOps
  rw [hw.signbit_eq f hfin]
  simp [hne]

/-- A finite float in the short-form domain `1e-9 ≤ |f| < 1e15` produces
false `absZero`, `belowMin` and `atLeastMax` observations and the Lean sign
decision under the finite-input primitive wall. -/
theorem zigShortObsFromOps_range_fields {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveWall ops) {f : Float}
    (hfin : Float.isFinite f = true)
    (hle9 : Float.le (1e-9 : Float) (Float.abs f) = true)
    (hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true) :
    (zigShortObsFromOps ops f).absZero = false ∧
      (zigShortObsFromOps ops f).belowMin = false ∧
      (zigShortObsFromOps ops f).atLeastMax = false ∧
      (zigShortObsFromOps ops f).negative =
        decide (Float.lt f 0 = true) := by
  have hfinAbs : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using
      (Zjson.Python.FloatGlue.abs_isFinite f hfin)
  have hfinOpsAbs : Float.isFinite (ops.abs f) = true := by
    rw [hw.abs_eq f hfin]
    exact hfinAbs
  refine ⟨?_, ?_, ?_,
    zigShortObsFromOps_negative_of_ne_neg_zero hw hfin
      (float_ne_neg_zero_of_le_min hle9)⟩
  · change ops.beq (ops.abs f) (0.0 : Float) = false
    have hfinZero : Float.isFinite (0.0 : Float) = true := by decide
    rw [hw.beq_eq (ops.abs f) (0.0 : Float) hfinOpsAbs hfinZero,
      hw.abs_eq f hfin]
    cases hb : Float.beq (Float.abs f) (0.0 : Float) with
    | false => rfl
    | true =>
        have hz := (shortObs_beq_zero_eq_true_iff hfinAbs).mp hb
        rcases hz with h0 | hneg
        · rw [h0] at hle9
          have hfalse : Float.le (1e-9 : Float) (0 : Float) = false := by
            decide
          rw [hfalse] at hle9
          cases hle9
        · rw [hneg] at hle9
          have hfalse :
              Float.le (1e-9 : Float) (-0.0 : Float) = false := by decide
          rw [hfalse] at hle9
          cases hle9
  · change ops.lt (ops.abs f) (1e-9 : Float) = false
    have hfin9 : Float.isFinite (1e-9 : Float) = true := by decide
    rw [hw.lt_eq (ops.abs f) (1e-9 : Float) hfinOpsAbs hfin9,
      hw.abs_eq f hfin]
    cases hlt : Float.lt (Float.abs f) (1e-9 : Float) with
    | false => rfl
    | true =>
        exact (not_min_le_and_lt_min hfin hle9 hlt).elim
  · change ops.le (1e15 : Float) (ops.abs f) = false
    have hfin15 : Float.isFinite (1e15 : Float) = true := by decide
    rw [hw.le_eq (1e15 : Float) (ops.abs f) hfin15 hfinOpsAbs,
      hw.abs_eq f hfin]
    cases hle : Float.le (1e15 : Float) (Float.abs f) with
    | false => rfl
    | true =>
        exact (not_max_le_and_lt_max hfin hle hlt15).elim

/-- The integral short-form observation clause: under the finite primitive
wall, a finite value in the short-form range whose D1-selected integer
magnitude is below `2^52` matches the integer `ShortObsMatches` disjunct. -/
theorem zigShortObsFromOps_integer_matches_of_wall
    {ops : FloatPrimitiveOps} (hw : FloatPrimitiveWall ops)
    {f : Float} (hfin : Float.isFinite f = true)
    (hle9 : Float.le (1e-9 : Float) (Float.abs f) = true)
    (hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true)
    {m : Nat} (hsel : ShortIntegerSelected f m) (hm : m < 2^52) :
    ShortObsMatches f (zigShortObsFromOps ops f) := by
  have hr := zigShortObsFromOps_range_fields hw hfin hle9 hlt15
  have hi := zigShortObsFromOps_integer_fields_of_wall hw hfin hsel hm
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  exact ⟨m, hfin, hle9, hlt15, hsel, hr.1, hr.2.1, hr.2.2.1,
    hi.1, hi.2, hr.2.2.2⟩

/-- Under the named `FloatRoundLargeIntegralIdentity`, a finite scaled candidate
rounds identically in the concrete primitive model and in the D1
`shortCandidateRounded` source for every search index `k ≤ 9`. -/
theorem zigCandidateRounded_eq_shortCandidateRounded
    (hround : FloatRoundLargeIntegralIdentity) (f : Float) (k : Nat)
    (hk : k ≤ 9)
    (hfin : Float.isFinite
      (Float.mul (Float.abs f) (zigPow10F64 k)) = true) :
    zigRoundToIntegerFromOps leanFloatOps
        (Float.mul (Float.abs f) (zigPow10F64 k)) =
      shortCandidateRounded f k := by
  unfold shortCandidateRounded
  rw [zigPow10F64_eq_shortPow10F64_of_le9 k hk]
  rw [zigPow10F64_eq_shortPow10F64_of_le9 k hk] at hfin
  exact zigRoundToIntegerFromOps_lean_eq_short_of_round hround _ hfin

private theorem zigCandidateObsFromOps_lean_eq_explicit (f : Float) (k : Nat) :
    zigCandidateObsFromOps leanFloatOps f k =
      let rounded := zigRoundToIntegerFromOps leanFloatOps
        (Float.mul (Float.abs f) (zigPow10F64 k))
      { inRange := Float.le (1.0 : Float) rounded &&
            Float.le rounded 9007199254740992.0,
        m := (Float.toUInt64 rounded).toNat,
        roundTrips := Float.beq
          (Float.div (UInt64.toFloat (Float.toUInt64 rounded))
            (zigPow10F64 k)) (Float.abs f) } := by
  unfold zigCandidateObsFromOps
  dsimp only
  simp only [leanFloatOps]

/-- Under the same identity, the in-range flag and integer magnitude of the
concrete candidate observation coincide with the D1 rounded candidate. -/
theorem zigCandidateObsFromOps_lean_fields_of_round
    (hround : FloatRoundLargeIntegralIdentity) (f : Float) (k : Nat)
    (hk : k ≤ 9)
    (hfin : Float.isFinite
      (Float.mul (Float.abs f) (zigPow10F64 k)) = true) :
    (zigCandidateObsFromOps leanFloatOps f k).inRange =
        (Float.le (1.0 : Float) (shortCandidateRounded f k) &&
          Float.le (shortCandidateRounded f k) 9007199254740992.0) ∧
      (zigCandidateObsFromOps leanFloatOps f k).m = shortCandidateM f k := by
  have hr := zigCandidateRounded_eq_shortCandidateRounded hround f k hk hfin
  rw [zigCandidateObsFromOps_lean_eq_explicit f k]
  dsimp only
  constructor
  · rw [hr]
  · rw [hr]
    rfl

private theorem leanFloatOps_primitiveWall_of_lowering :
    FloatPrimitiveWall leanFloatOps :=
  floatPrimitiveWall_of_operationLowering zigF64OperationLowering_lean

/-- Non-vacuous witness of the at-least-`1e15` short-form observation at the
boundary literal `1e15` over the Lean primitive record, derived from the
lowering contract. -/
theorem witness_zigShortObsFromOps_atLeastMax :
    ShortObsMatches (1e15 : Float)
      (zigShortObsFromOps leanFloatOps (1e15 : Float)) :=
  zigShortObsFromOps_atLeastMax_matches leanFloatOps_primitiveWall_of_lowering
    (by decide) (by decide)

/-- Non-vacuous witness of the range observation fields at `f = 1.0`,
derived from the lowering contract. -/
theorem witness_zigShortObsFromOps_range_fields :
    (zigShortObsFromOps leanFloatOps (1.0 : Float)).absZero = false ∧
      (zigShortObsFromOps leanFloatOps (1.0 : Float)).belowMin = false ∧
      (zigShortObsFromOps leanFloatOps (1.0 : Float)).atLeastMax = false ∧
      (zigShortObsFromOps leanFloatOps (1.0 : Float)).negative =
        decide (Float.lt (1.0 : Float) 0 = true) :=
  zigShortObsFromOps_range_fields leanFloatOps_primitiveWall_of_lowering
    (by decide) (by decide) (by decide)

/-- Non-vacuous witness of the zero and negative-zero observation clauses
under the lowering contract. -/
theorem witness_zigShortObsFromOps_zero :
    ShortObsMatches 0 (zigShortObsFromOps leanFloatOps 0) ∧
      ShortObsMatches (-0.0)
        (zigShortObsFromOps leanFloatOps (-0.0)) :=
  zigShortObsFromOps_zero_matches_of_wall leanFloatOps_primitiveWall_of_lowering

/-- Non-vacuous witness of the below-`1e-9` observation clause at `1e-10`. -/
theorem witness_zigShortObsFromOps_belowMin :
    ShortObsMatches (1e-10 : Float)
      (zigShortObsFromOps leanFloatOps (1e-10 : Float)) :=
  zigShortObsFromOps_belowMin_matches_of_wall leanFloatOps_primitiveWall_of_lowering
    (by decide) (by decide) (by decide)

/-! ## Observation-branch selection helpers -/

private theorem shortObsMatches_zero_obs {o : ShortObs}
    (h : ShortObsMatches 0 o) :
    o.absZero = true ∧ o.negative = false := by
  have hne : (0 : Float) ≠ (-0.0 : Float) := by decide
  have habs : Float.abs (0 : Float) = 0 := by decide
  have hle9 : Float.le (1e-9 : Float) (Float.abs (0 : Float)) = false := by
    decide
  have hle15 : Float.le (1e15 : Float) (Float.abs (0 : Float)) = false := by
    decide
  rcases h with ⟨_, hoz, hon⟩ | ⟨hf, _, _⟩ | ⟨_, habsne, _, _, _⟩ |
    ⟨_, hle, _, _, _⟩ | ⟨_, _, hle, _, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, hle, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, hle, _, _, _, _, _, _, _, _⟩
  · exact ⟨hoz, hon⟩
  · exact absurd hf hne
  · exact absurd habs habsne
  · rw [hle15] at hle; cases hle
  · rw [hle9] at hle; cases hle
  · rw [hle9] at hle; cases hle
  · rw [hle9] at hle; cases hle

private theorem shortObsMatches_neg_zero_obs {o : ShortObs}
    (h : ShortObsMatches (-0.0) o) :
    o.absZero = true ∧ o.negative = true := by
  have hne : (-0.0 : Float) ≠ 0 := by decide
  have habs : Float.abs (-0.0 : Float) = 0 := by decide
  have hle9 :
      Float.le (1e-9 : Float) (Float.abs (-0.0 : Float)) = false := by
    decide
  have hle15 :
      Float.le (1e15 : Float) (Float.abs (-0.0 : Float)) = false := by
    decide
  rcases h with ⟨hf, _, _⟩ | ⟨_, hoz, hon⟩ | ⟨_, habsne, _, _, _⟩ |
    ⟨_, hle, _, _, _⟩ | ⟨_, _, hle, _, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, hle, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, hle, _, _, _, _, _, _, _, _⟩
  · exact absurd hf hne
  · exact ⟨hoz, hon⟩
  · exact absurd habs habsne
  · rw [hle15] at hle; cases hle
  · rw [hle9] at hle; cases hle
  · rw [hle9] at hle; cases hle
  · rw [hle9] at hle; cases hle

private theorem shortObsMatches_belowMin_obs {f : Float} {o : ShortObs}
    (h : ShortObsMatches f o)
    (hfin : Float.isFinite f = true)
    (habsne : Float.abs f ≠ 0)
    (hlt : Float.lt (Float.abs f) (1e-9 : Float) = true) :
    o.absZero = false ∧ o.belowMin = true := by
  rcases h with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ | ⟨_, _, hlt', hoz, hbm⟩ |
    ⟨_, hle, _, _, _⟩ | ⟨_, _, hle, _, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, hle, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, hle, _, _, _, _, _, _, _, _⟩
  · subst hf
    have hz : Float.abs (0 : Float) = 0 := by decide
    exact absurd hz habsne
  · subst hf
    have hz : Float.abs (-0.0 : Float) = 0 := by decide
    exact absurd hz habsne
  · exact ⟨hoz, hbm⟩
  · exact (not_max_le_and_lt_min hfin hle hlt).elim
  · exact (not_min_le_and_lt_min hfin hle hlt).elim
  · exact (not_min_le_and_lt_min hfin hle hlt).elim
  · exact (not_min_le_and_lt_min hfin hle hlt).elim

private theorem shortObsMatches_atLeastMax_obs {f : Float} {o : ShortObs}
    (h : ShortObsMatches f o)
    (hfin : Float.isFinite f = true)
    (hle : Float.le (1e15 : Float) (Float.abs f) = true) :
    o.absZero = false ∧ o.belowMin = false ∧ o.atLeastMax = true := by
  rcases h with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ | ⟨_, _, hlt, _, _⟩ |
    ⟨_, _, hoz, hbm, ham⟩ | ⟨_, _, _, hlt, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, _, hlt, _, _, _, _, _, _, _⟩
  · exact absurd hf (float_ne_zero_of_le_max hle)
  · exact absurd hf (float_ne_neg_zero_of_le_max hle)
  · exact (not_max_le_and_lt_min hfin hle hlt).elim
  · exact ⟨hoz, hbm, ham⟩
  · exact (not_max_le_and_lt_max hfin hle hlt).elim
  · exact (not_max_le_and_lt_max hfin hle hlt).elim
  · exact (not_max_le_and_lt_max hfin hle hlt).elim

private theorem shortSelected_same_k_unique {f : Float} {k m m' : Nat}
    (h : ShortSelected f k m) (h' : ShortSelected f k m') : m = m' := by
  rcases h with ⟨_, _, hSR, hsel⟩
  rcases h' with ⟨_, _, hSR', hsel'⟩
  rcases hsel with ⟨hok, hmeq⟩ | ⟨hnot, hmin⟩
  · rcases hsel' with ⟨hok', hmeq'⟩ | ⟨hnot', _⟩
    · rw [hmeq, hmeq']
    · exact absurd hok hnot'
  · rcases hsel' with ⟨hok', _⟩ | ⟨_, hmin'⟩
    · exact absurd hok' hnot
    · exact Nat.le_antisymm (hmin m' hSR') (hmin' m hSR)

private theorem shortIntegerSelected_unique {f : Float} {m m' : Nat}
    (h : ShortIntegerSelected f m) (h' : ShortIntegerSelected f m') : m = m' := by
  rcases h with ⟨h1, hmin⟩
  rcases h' with ⟨h2, hmin'⟩
  exact Nat.le_antisymm (hmin m' h2) (hmin' m h1)

private theorem shortFormBytes_literal_eq (neg : Bool) (m k : Nat) :
    literal (shortFormBytesList neg m k) = shortFormBytes neg m k := by
  apply ByteString.eq_of_data_toList_eq
  rw [ByteString.data_toList_literal]
  exact shortFormBytesList_eq neg m k

private theorem zigWriteShortFloatFromOps_eq_some_of_source
    (ops : FloatPrimitiveOps) (f : Float) (bytes : List UInt8)
    (hsrc : writeShortFloatSource (zigShortObsFromOps ops f) = .text bytes) :
    zigWriteShortFloatFromOps ops f = some bytes := by
  have heq := zigWriteShortFloatFromOps_eq_source ops f
  have h2 :
      zigOutcomeOfOption (zigWriteShortFloatFromOps ops f) = .text bytes := by
    rw [← heq]
    exact hsrc
  cases h : zigWriteShortFloatFromOps ops f with
  | none =>
      simp [zigOutcomeOfOption, h] at h2
  | some b =>
      simp [zigOutcomeOfOption, h] at h2
      subst h2
      rfl

private theorem zigWriteShortFloatFromOps_eq_none_of_source
    (ops : FloatPrimitiveOps) (f : Float)
    (hsrc : writeShortFloatSource (zigShortObsFromOps ops f) = .none) :
    zigWriteShortFloatFromOps ops f = none := by
  have heq := zigWriteShortFloatFromOps_eq_source ops f
  have h2 :
      zigOutcomeOfOption (zigWriteShortFloatFromOps ops f) = .none := by
    rw [← heq]
    exact hsrc
  cases h : zigWriteShortFloatFromOps ops f with
  | none => rfl
  | some b =>
      simp [zigOutcomeOfOption, h] at h2

/-! ## `f64-short-form` reduction to observation matches -/

/-- The concrete short-form source satisfies the D1 `ShortFormPolicy` whenever
every finite float's primitive observation matches `ShortObsMatches`.  This
closes the branch/byte composition and reduces the `f64-short-form` gap to the
remaining observation clauses. -/
theorem zigShortFormBytes_policy_of_obs {ops : FloatPrimitiveOps}
    (hobs : ∀ f : Float, Float.isFinite f = true →
      ShortObsMatches f (zigShortObsFromOps ops f)) :
    ShortFormPolicy (zigShortFormBytes ops) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- positive zero
    have hz := shortObsMatches_zero_obs
      (hobs 0 (by decide) : ShortObsMatches 0 (zigShortObsFromOps ops 0))
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops 0) =
          .text (shortFormBytesList false 0 0) :=
      writeShortFloatSource_zero _ hz.1 hz.2
    have hw := zigWriteShortFloatFromOps_eq_some_of_source ops 0
      (shortFormBytesList false 0 0) hsrc
    unfold zigShortFormBytes
    rw [hw]
    show some (literal (shortFormBytesList false 0 0)) =
      some (shortFormBytes false 0 0)
    rw [shortFormBytes_literal_eq]
  · -- negative zero
    have hz := shortObsMatches_neg_zero_obs
      (hobs (-0.0) (by decide) :
        ShortObsMatches (-0.0) (zigShortObsFromOps ops (-0.0)))
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops (-0.0)) =
          .text (shortFormBytesList true 0 0) :=
      writeShortFloatSource_neg_zero _ hz.1 hz.2
    have hw := zigWriteShortFloatFromOps_eq_some_of_source ops (-0.0)
      (shortFormBytesList true 0 0) hsrc
    unfold zigShortFormBytes
    rw [hw]
    show some (literal (shortFormBytesList true 0 0)) =
      some (shortFormBytes true 0 0)
    rw [shortFormBytes_literal_eq]
  · -- below 1e-9
    intro f hfin habs hlt
    have hobs0 := hobs f hfin
    have hz := shortObsMatches_belowMin_obs hobs0 hfin habs hlt
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops f) = .none :=
      writeShortFloatSource_below_min _ hz.1 hz.2
    have hw := zigWriteShortFloatFromOps_eq_none_of_source ops f hsrc
    unfold zigShortFormBytes
    rw [hw]
  · -- at least 1e15
    intro f hfin hle
    have hobs0 := hobs f hfin
    have hz := shortObsMatches_atLeastMax_obs hobs0 hfin hle
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops f) = .none :=
      writeShortFloatSource_at_least_max _ hz.1 hz.2.1 hz.2.2
    have hw := zigWriteShortFloatFromOps_eq_none_of_source ops f hsrc
    unfold zigShortFormBytes
    rw [hw]
  · -- integral selected form
    intro f m hfin hle9 hlt15 hsel
    have hobs0 := hobs f hfin
    have hobs_int :
        ∃ m', Float.isFinite f = true ∧
          Float.le (1e-9 : Float) (Float.abs f) = true ∧
          Float.lt (Float.abs f) (1e15 : Float) = true ∧
          ShortIntegerSelected f m' ∧
          (zigShortObsFromOps ops f).absZero = false ∧
          (zigShortObsFromOps ops f).belowMin = false ∧
          (zigShortObsFromOps ops f).atLeastMax = false ∧
          (zigShortObsFromOps ops f).integerMatch = true ∧
          (zigShortObsFromOps ops f).integerMagnitude = m' ∧
          (zigShortObsFromOps ops f).negative =
            decide (Float.lt f 0 = true) := by
      rcases hobs0 with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact absurd h1.1 (float_ne_zero_of_le_min hle9)
      · exact absurd h2.1 (float_ne_neg_zero_of_le_min hle9)
      · rcases h3 with ⟨_, _, hlt, _, _⟩
        exact (not_min_le_and_lt_min hfin hle9 hlt).elim
      · rcases h4 with ⟨_, hle, _, _, _⟩
        exact (not_max_le_and_lt_max hfin hle hlt15).elim
      · exact h5
      · rcases h6 with ⟨_, _, _, _, _, hnof', _, _, _, _, _, _, _, _, _, _, _, _, _⟩
        exact absurd hsel.1 (hnof' m)
      · rcases h7 with ⟨_, _, _, hnof', _, _, _, _, _, _⟩
        exact absurd hsel.1 (hnof' m)
    rcases hobs_int with ⟨m', _, _, _, hsel', hoz, hbm, ham, him, himag, hneg⟩
    have hm : m' = m := shortIntegerSelected_unique hsel' hsel
    rw [hm] at himag
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops f) =
          .text (shortFormBytesList
            (decide (Float.lt f 0 = true)) m 0) := by
      rw [writeShortFloatSource_integer _ hoz hbm ham him]
      rw [hneg, himag]
    have hw := zigWriteShortFloatFromOps_eq_some_of_source ops f
      (shortFormBytesList (decide (Float.lt f 0 = true)) m 0) hsrc
    unfold zigShortFormBytes
    rw [hw]
    show some (literal (shortFormBytesList
        (decide (Float.lt f 0 = true)) m 0)) =
      some (shortFormBytes (Float.lt f 0 = true) m 0)
    rw [shortFormBytes_literal_eq]
  · -- first k in 1..9 selected
    intro f k m hfin hle9 hlt15 hnof hk1 hk9 hsel hprev
    have hobs0 := hobs f hfin
    have hobs_hit :
        ∃ k' m', Float.isFinite f = true ∧
          Float.le (1e-9 : Float) (Float.abs f) = true ∧
          Float.lt (Float.abs f) (1e15 : Float) = true ∧
          (∀ m', Float.abs f ≠ Float.ofNat m') ∧
          1 ≤ k' ∧ k' ≤ 9 ∧ ShortSelected f k' m' ∧
          (∀ j m', 1 ≤ j → j < k' → ¬ ShortRoundTrips f j m') ∧
          (zigShortObsFromOps ops f).absZero = false ∧
          (zigShortObsFromOps ops f).belowMin = false ∧
          (zigShortObsFromOps ops f).atLeastMax = false ∧
          (zigShortObsFromOps ops f).integerMatch = false ∧
          (zigShortObsFromOps ops f).negative =
            decide (Float.lt f 0 = true) ∧
          ((zigShortObsFromOps ops f).candidate k').inRange = true ∧
          ((zigShortObsFromOps ops f).candidate k').roundTrips = true ∧
          ((zigShortObsFromOps ops f).candidate k').m = m' ∧
          (∀ j, 1 ≤ j → j < k' → ¬ ShortHit (zigShortObsFromOps ops f) j) := by
      rcases hobs0 with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact absurd h1.1 (float_ne_zero_of_le_min hle9)
      · exact absurd h2.1 (float_ne_neg_zero_of_le_min hle9)
      · rcases h3 with ⟨_, _, hlt, _, _⟩
        exact (not_min_le_and_lt_min hfin hle9 hlt).elim
      · rcases h4 with ⟨_, hle, _, _, _⟩
        exact (not_max_le_and_lt_max hfin hle hlt15).elim
      · rcases h5 with ⟨m', _, _, _, hsel', _, _, _, _, _, _⟩
        exact absurd hsel'.1 (hnof m')
      · exact h6
      · rcases h7 with ⟨_, _, _, _, hnosr, _, _, _, _, _⟩
        rcases hsel with ⟨_, _, hSR, _⟩
        exact absurd hSR (hnosr k m hk1 hk9)
    rcases hobs_hit with
      ⟨k', m', _, _, _, _, hk1', hk9', hsel', hprev', hoz, hbm, ham, him,
        hneg, hin, hrt, hcm, hprevc⟩
    have hk'eq : k' = k := by
      by_cases hlt : k' < k
      · have hSR' : ShortRoundTrips f k' m' := by
          rcases hsel' with ⟨_, _, h, _⟩; exact h
        exact absurd hSR' (hprev k' m' hk1' hlt)
      · by_cases hgt : k < k'
        · have hSR : ShortRoundTrips f k m := by
            rcases hsel with ⟨_, _, h, _⟩; exact h
          exact absurd hSR (hprev' k m hk1 hgt)
        · omega
    have hm'eq : m' = m := by
      rw [hk'eq] at hsel'
      exact shortSelected_same_k_unique hsel' hsel
    rw [hk'eq] at hin hrt hcm hprevc
    rw [hm'eq] at hcm
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops f) =
          .text (shortFormBytesList (decide (Float.lt f 0 = true)) m k) := by
      rw [writeShortFloatSource_search_hit _ k hoz hbm ham him hk1 hk9
        hprevc ⟨hin, hrt⟩]
      rw [hneg, hcm]
    have hw := zigWriteShortFloatFromOps_eq_some_of_source ops f
      (shortFormBytesList (decide (Float.lt f 0 = true)) m k) hsrc
    unfold zigShortFormBytes
    rw [hw]
    show some (literal (shortFormBytesList
        (decide (Float.lt f 0 = true)) m k)) =
      some (shortFormBytes (Float.lt f 0 = true) m k)
    rw [shortFormBytes_literal_eq]
  · -- no form
    intro f hfin hle9 hlt15 hnof hnosr
    have hobs0 := hobs f hfin
    have hobs_none :
        Float.isFinite f = true ∧
          Float.le (1e-9 : Float) (Float.abs f) = true ∧
          Float.lt (Float.abs f) (1e15 : Float) = true ∧
          (∀ m', Float.abs f ≠ Float.ofNat m') ∧
          (∀ k m, 1 ≤ k → k ≤ 9 → ¬ ShortRoundTrips f k m) ∧
          (zigShortObsFromOps ops f).absZero = false ∧
          (zigShortObsFromOps ops f).belowMin = false ∧
          (zigShortObsFromOps ops f).atLeastMax = false ∧
          (zigShortObsFromOps ops f).integerMatch = false ∧
          (∀ j, 1 ≤ j → j ≤ 9 →
            ¬ ShortHit (zigShortObsFromOps ops f) j) := by
      rcases hobs0 with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact absurd h1.1 (float_ne_zero_of_le_min hle9)
      · exact absurd h2.1 (float_ne_neg_zero_of_le_min hle9)
      · rcases h3 with ⟨_, _, hlt, _, _⟩
        exact (not_min_le_and_lt_min hfin hle9 hlt).elim
      · rcases h4 with ⟨_, hle, _, _, _⟩
        exact (not_max_le_and_lt_max hfin hle hlt15).elim
      · rcases h5 with ⟨m', _, _, _, hsel', _, _, _, _, _, _⟩
        exact absurd hsel'.1 (hnof m')
      · rcases h6 with
          ⟨k', m', _, _, _, _, hk1', hk9', hsel', _, _, _, _, _, _, _, _, _, _⟩
        rcases hsel' with ⟨_, _, hSR, _⟩
        exact absurd hSR (hnosr k' m' hk1' hk9')
      · exact h7
    rcases hobs_none with
      ⟨_, _, _, _, _, hoz, hbm, ham, him, hnoc⟩
    have hsrc :
        writeShortFloatSource (zigShortObsFromOps ops f) = .none :=
      writeShortFloatSource_no_hit _ hoz hbm ham him hnoc
    have hw := zigWriteShortFloatFromOps_eq_none_of_source ops f hsrc
    unfold zigShortFormBytes
    rw [hw]

#print axioms zigCandidateRounded_eq_shortCandidateRounded
#print axioms zigCandidateObsFromOps_lean_fields_of_round
#print axioms zigShortObsFromOps_zero_matches_of_wall
#print axioms zigShortObsFromOps_belowMin_matches_of_wall
#print axioms zigShortObsFromOps_atLeastMax_matches
#print axioms zigShortObsFromOps_negative_of_ne_neg_zero
#print axioms zigShortObsFromOps_range_fields
#print axioms witness_zigShortObsFromOps_atLeastMax
#print axioms witness_zigShortObsFromOps_range_fields
#print axioms witness_zigShortObsFromOps_zero
#print axioms witness_zigShortObsFromOps_belowMin
#print axioms zigShortObsFromOps_integer_matches_of_wall
#print axioms zigShortFormBytes_policy_of_obs

end Zjson.Theory.ZigSubset.Encoder
