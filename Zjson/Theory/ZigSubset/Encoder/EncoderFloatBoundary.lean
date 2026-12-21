/-
Float-renderer statement wall for the shipped encoder.

This module states, without assuming or proving them, the missing float
realization facts behind the shipped encoder's float text.  No theorem here or
imported from here assumes these facts, and no existing policy is weakened.

(a) Concrete Zig 0.17.1 `std.fmt.float.render` scientific Ryu path in
`lib/zig/std/fmt/float.zig`, sha256
`f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c`:
`render` lines 55-80, `formatScientific` lines 195-259, `binaryToDecimal`
lines 361-496 (with `copySpecialStr` line 91, `writeDecimal` line 104, `round`
line 137 and `decimalLength` line 498).  The `formatScientific` slice is now
pinned exactly and its scientific grammar, zero forms, special bytes,
default-precision spelling, buffer fit, Step-4 shortest-loop/tie/trailing-zero
control, the zero/negative-zero/below-`1e-9` short-form observation matches and
the 32-byte short-form bound are proved in EncoderFloatRealization; the pinned Ryu table data, both backend shapes and lower-bound positivity of trailing-flagged Step-3 `vm` endpoints are proved in EncoderFloatRyuTables and EncoderFloatRyuShape, while Ryu interval containment/round-trip correctness and shortest decimal digits remain missing.

(b) Concrete Zig f64 primitives behind `roundToInteger`
(`python/src/zigolean_dumps.zig:470-478`) and `writeShortFloat` (`:485-535`):
`std.math.isFinite`/`signbit`, `@abs`, comparisons, `+`, `-`, `*`, `/`,
`@round`, `@intFromFloat`, `@floatFromInt` and `pow10_f64` indexing.  Lean
4.35.0 `Init/Data/Float/Float.lean` (sha256
`f2f8ac59421cbe52453ef4962101d81db27cb6fa805a782d9a83032d20ae4983`) has
`Float.round` opaque at line 525, and `Float.Model` has no operation lemmas;
`Zjson.Python.FloatGlue` supplies the Float/Model bridges used by the encoder.
`EncoderFloatRealization` proves the concrete `roundToInteger` source over the
Lean f64 primitive record (`zigRoundToIntegerFromOps_lean_realization`), and
the X3 compiler lowering is discharged to the named external assumption via
`EncoderFloatExternalBoundary`; the remaining boundary is the opaque
`Float.round` model equation (`lean-float-round-opaque`) and the short-form
D1-policy counterexample.  Z0 models f64 only as a 64-bit payload.

The unproved statement wall is `FloatRendererWall` over `ZigFloatSourceFunctions`
and `FloatPrimitiveWall` over `FloatPrimitiveOps`; the three remaining missing
facts are listed in `floatRealizationGaps`.  The source control flow and
byte output remain pinned and denoted in `EncoderFloatKeySource`,
`EncoderFloatSearchSource` and `EncoderFloatSource`.
-/
import Zjson.Python.Dumps
import Zjson.Python.FloatGlue
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatKeySource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSearchSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-! ## Pinned float source identity -/

/-- The Zig release supplying the scientific float renderer. -/
def zigFloatSourceVersion : String := "0.17.1"

/-- The Zig standard library path of the scientific float renderer. -/
def zigFloatSourcePath : String := "lib/zig/std/fmt/float.zig"

/-- The SHA-256 digest of the Zig float renderer source identified above. -/
def zigFloatSourceSha256 : String :=
  "f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c"

/-- One source slice of the pinned Zig float renderer: its symbol, inclusive
line range, and the exact first-line anchor. -/
structure ZigFloatSlice where
  symbol : String
  startLine : Nat
  endLine : Nat
  lineAnchor : String
deriving Repr, DecidableEq

/-- The three pinned `std.fmt.float` source slices. -/
def zigFloatSourceSlices : List ZigFloatSlice :=
  [ { symbol := "std.fmt.float.render"
      startLine := 55
      endLine := 80
      lineAnchor := "pub fn render(buf: []u8, value: anytype, options: Options) Error![]const u8 {" },
    { symbol := "std.fmt.float.formatScientific"
      startLine := 195
      endLine := 259
      lineAnchor := "pub fn formatScientific(comptime T: type, buf: []u8, f_: FloatDecimal(T), precision: ?usize) Error![]const u8 {" },
    { symbol := "std.fmt.float.binaryToDecimal"
      startLine := 361
      endLine := 496
      lineAnchor := "pub fn binaryToDecimal(comptime T: type, bits: T, mantissa_bits: std.math.Log2Int(T), exponent_bits: u5, explicit_leading_bit: bool, comptime tables: anytype) FloatDecimal(T) {" } ]

/-- The pinned source identity has a 64-character digest and three nonempty,
ordered slices. -/
theorem zigFloat_pin_shape :
    zigFloatSourceSha256.length = 64 ∧
      zigFloatSourceSlices.length = 3 ∧
      zigFloatSourceSlices.all (fun s =>
        decide (0 < s.startLine) && decide (s.startLine ≤ s.endLine) &&
          !s.lineAnchor.isEmpty) = true := by
  decide

/-! ## Scientific spelling and render specification -/

/-- A scientific spelling in the shipped Zig renderer's grammar: optional
leading minus, mantissa digits with a point after the leading digit when there
is more than one digit, lowercase `e`, and the exponent with a minus only when
negative and never a leading plus. -/
def ZigScientificSpelling (neg : Bool) (m : Nat) (exp : Int)
    (sci : List UInt8) : Prop :=
  sci = keyMantissaBytes neg m ++ 0x65 ::
    ((if exp < 0 then [0x2D] else []) ++ decimalDigitList exp.natAbs)

/-- Every Zig scientific spelling is one of the accepted `ScientificSpelling`
forms (the no-plus disjunct). -/
theorem ZigScientificSpelling.toScientificSpelling {neg : Bool} {m : Nat}
    {exp : Int} {sci : List UInt8} (h : ZigScientificSpelling neg m exp sci) :
    ScientificSpelling neg m exp sci := by
  rw [ZigScientificSpelling] at h
  rw [ScientificSpelling]
  left
  rw [h, keyExponentBytes]

/-- Witness scientific spellings: `0e0`, `-0e0`, and `1.5e-1`. -/
theorem witness_zigScientificSpelling :
    ZigScientificSpelling false 0 0 [0x30, 0x65, 0x30] ∧
      ZigScientificSpelling true 0 0 [0x2D, 0x30, 0x65, 0x30] ∧
      ZigScientificSpelling false 15 (-1)
        [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x31] := by
  unfold ZigScientificSpelling
  decide

/-- The scientific render specification: the renderer emits a Zig scientific
spelling of `f` with the shortest mantissa digit count among all such spellings
that denote `f`.  Exact Ryu source byte equality, including its tie rule, is
named in the gap rows rather than claimed here. -/
def ScientificRenderSpec (sci : Bytes) (f : Float) : Prop :=
  ∃ neg m exp,
    ZigScientificSpelling neg m exp sci.data.toList ∧
      DecimalModel sci f ∧
      (∀ neg' m' exp' sci',
        ZigScientificSpelling neg' m' exp' sci' →
          DecimalModel (literal sci') f → digitCount m ≤ digitCount m')

/-! ## Short-form observation and integer rounding realizations -/

/-- The pinned `pow10_f64` entry used by `writeShortFloat`. -/
def zigPow10F64 (k : Nat) : Float := pow10F64Source.getD k 0

/-- The exact source observation of a finite float: each branch condition and
candidate field is determined by the lowered `writeShortFloat` operations and
`shortRoundToInteger`. -/
def ShortObsSourceMatches (f : Float) (o : ShortObs) : Prop :=
  o.absZero = decide (Float.beq (Float.abs f) (0.0 : Float) = true) ∧
  o.belowMin = decide (Float.lt (Float.abs f) (1e-9 : Float) = true) ∧
  o.atLeastMax = decide (Float.le (1e15 : Float) (Float.abs f) = true) ∧
  o.negative = decide (Float.lt f 0 = true ∨ f = (-0.0 : Float)) ∧
  o.integerMatch = decide
    (Float.beq (shortRoundToInteger (Float.abs f)) (Float.abs f) = true) ∧
  o.integerMagnitude = (Float.toUInt64 (Float.abs f)).toNat ∧
  (∀ k : Nat, 1 ≤ k → k ≤ 9 →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) (1e15 : Float) = true →
    Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true →
      o.candidate k =
        let scaled := Float.mul (Float.abs f) (zigPow10F64 k)
        let rounded := shortRoundToInteger scaled
        { inRange := Float.le (1.0 : Float) rounded &&
            Float.le rounded (9007199254740992.0 : Float)
          m := (Float.toUInt64 rounded).toNat
          roundTrips := Float.beq
            (Float.div (UInt64.toFloat (Float.toUInt64 rounded))
              (zigPow10F64 k))
            (Float.abs f) })

/-- The short-form renderer produces exactly the bytes or refusal of the pinned
`writeShortFloat` branch model for the source observation of each finite
float. -/
def ShortFormObservationRealization (short : Float → Option Bytes) : Prop :=
  ∀ f : Float, Float.isFinite f = true →
    ∃ o : ShortObs, ShortObsSourceMatches f o ∧
      (match short f with
       | some bytes => writeShortFloatSource o = .text bytes.data.toList
       | none => writeShortFloatSource o = .none)

/-- The concrete f64 observations behind `roundToInteger`: the below-`2^52`
comparison, the shifted and shifted-back value, the exact `0.5` tie test, the
nudge, and the opaque `@round` fallback. -/
def roundToIntegerObs (value : Float) : RoundObs :=
  let shift : Float := 4503599627370496.0
  let rounded : Float := Float.sub (Float.add value shift) shift
  { belowShift := Float.lt value shift
    shiftRounded := rounded
    tie := Float.beq (Float.sub value rounded) (0.5 : Float)
    nudged := Float.add rounded (1.0 : Float)
    libRound := Float.round value }

/-- The concrete rounding primitive fixes every finite value at or above
`2^52` (all such binary64 values are integral). -/
def RoundToIntegerRealization (round : Float → Float) : Prop :=
  ∀ value : Float, Float.isFinite value = true →
    Float.lt value 4503599627370496.0 = false → round value = value

/-! ## Float primitive wall -/

/-- The f64 primitives used by `roundToInteger` and `writeShortFloat`. -/
structure FloatPrimitiveOps where
  isFinite : Float → Bool
  signbit : Float → Bool
  abs : Float → Float
  lt : Float → Float → Bool
  le : Float → Float → Bool
  beq : Float → Float → Bool
  add : Float → Float → Float
  sub : Float → Float → Float
  mul : Float → Float → Float
  div : Float → Float → Float
  round : Float → Float
  ofNat : Nat → Float
  ofUInt64 : UInt64 → Float
  toUInt64 : Float → UInt64

/-- The unproved primitive wall: the operations coincide with Lean's `Float`
and `UInt64.toFloat` operations, with `signbit` reading the sign of a finite
value as negative or `-0.0`. -/
structure FloatPrimitiveWall (ops : FloatPrimitiveOps) : Prop where
  isFinite_eq : ∀ f : Float, ops.isFinite f = Float.isFinite f
  signbit_eq : ∀ f : Float, Float.isFinite f = true →
    ops.signbit f = decide (Float.lt f 0 = true ∨ f = (-0.0 : Float))
  abs_eq : ∀ f : Float, Float.isFinite f = true → ops.abs f = Float.abs f
  lt_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.lt f g = Float.lt f g
  le_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.le f g = Float.le f g
  beq_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.beq f g = Float.beq f g
  add_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.add f g = Float.add f g
  sub_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.sub f g = Float.sub f g
  mul_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.mul f g = Float.mul f g
  div_eq : ∀ f g : Float, Float.isFinite f = true → Float.isFinite g = true →
    ops.div f g = Float.div f g
  round_large_integral :
    ∀ f : Float, Float.isFinite f = true →
      Float.lt f 4503599627370496.0 = false → ops.round f = f
  ofNat_eq : ∀ m : Nat, m ≤ 9007199254740992 → ops.ofNat m = Float.ofNat m
  ofUInt64_eq : ∀ n : UInt64, n.toNat ≤ 9007199254740992 →
    ops.ofUInt64 n = UInt64.toFloat n
  toUInt64_eq : ∀ f : Float, Float.isFinite f = true →
    Float.le 0 f = true → Float.le f 9007199254740992.0 = true →
    ops.toUInt64 f = Float.toUInt64 f

/-- The Lean `Float`/`UInt64.toFloat` primitive instantiation. -/
def leanFloatOps : FloatPrimitiveOps :=
  { isFinite := Float.isFinite
    signbit := fun f => decide (Float.lt f 0 = true ∨ f = (-0.0 : Float))
    abs := Float.abs
    lt := Float.lt
    le := Float.le
    beq := Float.beq
    add := Float.add
    sub := Float.sub
    mul := Float.mul
    div := Float.div
    round := fun f =>
      if Float.lt f 4503599627370496.0 then Float.round f else f
    ofNat := Float.ofNat
    ofUInt64 := UInt64.toFloat
    toUInt64 := Float.toUInt64 }

/-- Lean's own primitives satisfy the primitive wall by definition. -/
theorem leanFloatOps_wall : FloatPrimitiveWall leanFloatOps := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  intro f _hfin hlt
  simp [leanFloatOps, hlt]

/-! ## Renderer statement wall -/

/-- The shipped float source functions over a primitive realization. -/
structure ZigFloatSourceFunctions where
  ops : FloatPrimitiveOps
  renderScientific : Float → Bytes
  writeShortFloat : Float → Option Bytes
  floatValueText : Float → Bytes
  keyFloatText : Float → Bytes

/-- The unproved float-renderer statement wall: every field is a statement the
shipped source would have to satisfy; no field is assumed or proved by this
module. -/
structure FloatRendererWall (src : ZigFloatSourceFunctions)
    (r : FloatRenderers) : Prop where
  primitive : FloatPrimitiveWall src.ops
  roundToInteger : RoundToIntegerRealization src.ops.round
  scientific_spec : ∀ f : Float, Float.isFinite f = true →
    ScientificRenderSpec (src.renderScientific f) f
  shortForm_observation : ShortFormObservationRealization src.writeShortFloat
  valueText_composition : ∀ f : Float, Float.isFinite f = true →
    src.floatValueText f =
      match src.writeShortFloat f with
      | some t => t
      | none => src.renderScientific f
  keyText_composition : ∀ f : Float, Float.isFinite f = true →
    src.keyFloatText f = keyTextFromScientific (src.renderScientific f)
  scientific_eq : ∀ f : Float, Float.isFinite f = true →
    r.scientific f = src.renderScientific f
  shortForm_eq : ∀ f : Float, Float.isFinite f = true →
    r.shortForm f = src.writeShortFloat f
  valueText_eq : ∀ f : Float, Float.isFinite f = true →
    r.valueText f = src.floatValueText f
  keyText_eq : ∀ f : Float, Float.isFinite f = true →
    r.keyText f = src.keyFloatText f
  shortPolicy : ShortFormPolicy r.shortForm
  shortBound : ShortFormBound r
  valuePolicy : ValueTextPolicy r
  keyPolicy : KeyTextPolicy r

/-! ## Realization gap rows -/

/-- One named missing float-realization fact: its gap identifier, source path,
source SHA-256, inclusive line range, line anchor, and what is missing. -/
structure FloatRealizationGapRow where
  gap : String
  source : String
  sourceSha256 : String
  lineStart : Nat
  lineEnd : Nat
  lineAnchor : String
  missing : String
deriving Repr, DecidableEq

/-- The three remaining missing float-realization facts. -/
def floatRealizationGaps : List FloatRealizationGapRow :=
  [ { gap := "std-scientific-render"
      source := zigFloatSourcePath
      sourceSha256 := zigFloatSourceSha256
      lineStart := 55
      lineEnd := 80
      lineAnchor := "pub fn render(buf: []u8, value: anytype, options: Options) Error![]const u8 {"
      missing := "exact byte conformance for finite f64 remains reduced to the five Ryu residuals in EncoderFloatRyuResidual (FloatModelOfScientificInterval, ZigRyuExactIntervalContainment, ZigRyuTieFlagSpec, ZigRyuDecimalModel, ZigRyuShortestDecimal): no kernel proof exists that Float.Model.ofScientific implements exact nearest-even for arbitrary exponent nor of the Ryu Step-3/Step-4 interval containment, tie and shortest-decimal arithmetic; default-precision spelling, 0e0/-0e0, no exponent plus/padding, 64-byte buffer fit, Step-4 tie/trailing-zero control, the mantissa bound, and the pinned table data/backend shapes are proved in EncoderFloatRealization, EncoderFloatRyuTables, EncoderFloatRyuShape and EncoderFloatRyuInterval" },
    { gap := "std-shortest-decimal"
      source := zigFloatSourcePath
      sourceSha256 := zigFloatSourceSha256
      lineStart := 361
      lineEnd := 496
      lineAnchor := "pub fn binaryToDecimal(comptime T: type, bits: T, mantissa_bits: std.math.Log2Int(T), exponent_bits: u5, explicit_leading_bit: bool, comptime tables: anytype) FloatDecimal(T) {"
      missing := "the three unresolved Ryu facts are named by EncoderFloatRyuResidual.FloatModelOfScientificInterval (a), ZigRyuExactIntervalContainment/ZigRyuTieFlagSpec (b), and ZigRyuDecimalModel plus ZigRyuShortestDecimal (c), with the minimum-normal mm_true = 1 versus mmShift = 0 mismatch exhibited by witness_zigRyu_minNormal_mismatch; no kernel proof exists of exact nearest-even Float.Model.ofScientific or of the Ryu Step-3/Step-4 interval, tie and shortest-decimal arithmetic; the parser reductions parseDecimal_zigScientificSpelling/parseDecimal_zigFormatScientificPlain and decimalModel_zigFormatScientificPlain_iff/decimalModel_zigScientificSpelling_iff, the selected mantissa bound below 100000000000000000 in EncoderFloatRyuInterval (zigRyu64FullBackend_mantissa_lt, zigRyu64SmallBackend_mantissa_lt), the exact table data and lower bounds giving positive trailing-flagged Step-3 vm endpoints in EncoderFloatRyuTables and EncoderFloatRyuShape, the Step-4 shortest-loop and tie control, the Step-4 shortest loop preserving positive trailing-flagged vm and thereby the trailing-zero loop control, and the Step-3/Step-4 decimal-exponent range in EncoderFloatRealization are proved" },
    { gap := "f64-short-form"
      source := "python/src/zigolean_dumps.zig"
      sourceSha256 := "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"
      lineStart := 485
      lineEnd := 535
      lineAnchor := "fn writeShortFloat(p: [*]u8, value: f64) ?usize {"
      missing := "concrete short-form observations are reduced to EncoderFloatShortObs.zigShortFormBytes_policy_of_obs and EncoderFloatShortResidual.zigShortFormBytes_policy_of_residual; zero, negative-zero, below-1e-9 and at-least-1e15 are proved under FloatPrimitiveWall, scaled-finiteness (FloatShortScaledFinite) and candidate selection (FloatShortCandidateSelection) are proved in EncoderFloatShortResidual, the lowering/ops bridges are proved there, and the D1 counterexamples are kernel-checked (not_floatShortCandidateCompleteness, not_shortFormPolicy_leanFloatOps at y = Float.ofBits 0x42c131e28535466c, k = 2, m = 3781190290087684), with not_zigFloatRealizationWall_leanFloatOps refuting the Lean realization wall; the candidate integrality (FloatShortCandidateIntegrality), shortRoundToInteger integrality, integer-match completeness (FloatShortIntegerMatchCompleteness) and source-hit converse (FloatShortSourceHitConverse) residuals remain open, together with the opaque FloatRoundLargeIntegralIdentity, the Ryu residuals, and the refuted D1 policy" } ]

set_option maxHeartbeats 1000000 in
/-- Every gap row has nonempty fields, a 64-character digest, and an ordered
line range. -/
theorem floatRealizationGaps_fields :
    floatRealizationGaps.all (fun r =>
      !r.gap.isEmpty && !r.source.isEmpty && !r.sourceSha256.isEmpty &&
        decide (r.sourceSha256.length = 64) && !r.lineAnchor.isEmpty &&
        !r.missing.isEmpty && decide (0 < r.lineStart) &&
        decide (r.lineStart ≤ r.lineEnd)) = true := by
  decide

/-- The gap manifest carries exactly three rows. -/
theorem floatRealizationGaps_length : floatRealizationGaps.length = 3 := by
  decide

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  let rows := floatRealizationGaps.filter
    (fun (r : FloatRealizationGapRow) =>
      r.source == "python/src/zigolean_dumps.zig")
  let missing := rows.filter
    (fun (r : FloatRealizationGapRow) => (dumps.splitOn r.lineAnchor).length <= 1)
  if missing.isEmpty then
    IO.println s!"float realization gaps: {rows.length} python anchors present"
  else
    throw (IO.userError
      s!"float realization gap anchors missing: {missing.length} rows")

/-! ## FloatGlue bridge facts -/

/-- The zero short-form observation of the pinned `writeShortFloat` branch
model. -/
def zeroShortObs (negative : Bool) : ShortObs :=
  { negative := negative
    absZero := true
    belowMin := false
    atLeastMax := false
    integerMatch := false
    integerMagnitude := 0
    candidate := fun _ => { inRange := false, m := 0, roundTrips := false } }

/-- `FloatGlue.abs_eq_zero` forces the source zero form: a finite zero
magnitude is `0e0` or `-0e0` under the pinned branch model. -/
theorem shortFormSource_zero_of_floatGlue {f : Float}
    (hfin : Float.isFinite f = true) (habs : Float.abs f = 0) :
    ∃ o : ShortObs, ShortObsMatches f o ∧
      writeShortFloatSource o =
        .text (shortFormBytesList (decide (f = (-0.0 : Float))) 0 0) := by
  rcases Zjson.Python.FloatGlue.abs_eq_zero f hfin habs with h0 | hneg
  · subst h0
    refine ⟨zeroShortObs false, ?_, ?_⟩
    · simp [ShortObsMatches, zeroShortObs]
    · have hdec : decide ((0 : Float) = (-0.0)) = false := by decide
      simp [writeShortFloatSource, zeroShortObs, hdec]
  · subst hneg
    refine ⟨zeroShortObs true, ?_, ?_⟩
    · simp [ShortObsMatches, zeroShortObs]
    · simp [writeShortFloatSource, zeroShortObs]

/-- Witness of the zero short-form bridge at both zeros. -/
theorem witness_shortFormSource_zero_of_floatGlue :
    (∃ o : ShortObs, ShortObsMatches 0 o ∧
      writeShortFloatSource o =
        .text (shortFormBytesList
          (decide ((0 : Float) = (-0.0 : Float))) 0 0)) ∧
      (∃ o : ShortObs, ShortObsMatches (-0.0) o ∧
        writeShortFloatSource o =
          .text (shortFormBytesList
            (decide ((-0.0 : Float) = (-0.0 : Float))) 0 0)) := by
  constructor
  · simpa using shortFormSource_zero_of_floatGlue
      (f := (0 : Float)) (by decide) (by decide)
  · simpa using shortFormSource_zero_of_floatGlue
      (f := (-0.0 : Float)) (by decide) (by decide)

/-- `FloatGlue.ofNat_eq_ofScientific` recovers the integer short-form model
equality. -/
theorem integerShortForm_model_of_floatGlue (m : Nat) :
    (Float.ofModel (Float.Model.ofScientific m 0)).toModel =
      (Float.ofNat m).toModel := by
  simpa using (Zjson.Python.FloatGlue.ofNat_eq_ofScientific m).symm

/-- Witness of the integer short-form model equality at `m = 42`. -/
theorem witness_integerShortForm_model_of_floatGlue :
    (Float.ofModel (Float.Model.ofScientific 42 0)).toModel =
      (Float.ofNat 42).toModel :=
  integerShortForm_model_of_floatGlue 42

/-- The constant-`none` short form cannot satisfy `ShortFormPolicy`: the policy
requires `some` at zero. -/
theorem shortFormPolicy_constant_none_false :
    ¬ ShortFormPolicy (fun _ : Float => none) := by
  intro h
  have h0 := h.1
  simp at h0

/-! ## Supplied renderers from scientific and short-form functions -/

/-- The renderers whose value text is the short form when present and the
scientific text otherwise, and whose key text reformats the scientific text. -/
def floatRenderersOf (sci : Float → Bytes) (short : Float → Option Bytes) :
    FloatRenderers :=
  { scientific := sci
    shortForm := short
    valueText := fun f =>
      match short f with
      | some t => t
      | none => sci f
    keyText := fun f => keyTextFromScientific (sci f) }

/-- The constructed renderers satisfy `ValueTextPolicy` by definition. -/
theorem valueTextPolicy_floatRenderersOf (sci : Float → Bytes)
    (short : Float → Option Bytes) :
    ValueTextPolicy (floatRenderersOf sci short) := by
  intro f _
  rfl

/-- The constructed renderers satisfy `KeyTextPolicy` by definition. -/
theorem keyTextPolicy_floatRenderersOf (sci : Float → Bytes)
    (short : Float → Option Bytes) :
    KeyTextPolicy (floatRenderersOf sci short) := by
  intro f _
  rfl

/-- Witness that the constructed renderers satisfy both text policies. -/
theorem witness_floatRenderersOf_policies :
    ValueTextPolicy (floatRenderersOf (fun _ : Float => literal [0x31])
      (fun _ : Float => none)) ∧
    KeyTextPolicy (floatRenderersOf (fun _ : Float => literal [0x31])
      (fun _ : Float => none)) :=
  ⟨valueTextPolicy_floatRenderersOf _ _, keyTextPolicy_floatRenderersOf _ _⟩

#print axioms zigFloat_pin_shape
#print axioms ZigScientificSpelling.toScientificSpelling
#print axioms witness_zigScientificSpelling
#print axioms leanFloatOps_wall
#print axioms floatRealizationGaps_fields
#print axioms floatRealizationGaps_length
#print axioms shortFormSource_zero_of_floatGlue
#print axioms witness_shortFormSource_zero_of_floatGlue
#print axioms integerShortForm_model_of_floatGlue
#print axioms witness_integerShortForm_model_of_floatGlue
#print axioms shortFormPolicy_constant_none_false
#print axioms valueTextPolicy_floatRenderersOf
#print axioms keyTextPolicy_floatRenderersOf
#print axioms witness_floatRenderersOf_policies

end Zjson.Theory.ZigSubset.Encoder
