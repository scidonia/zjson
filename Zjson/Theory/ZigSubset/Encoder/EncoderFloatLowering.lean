/-
Concrete f64 literal and operation lowering slice for the float short-form
helpers `roundToInteger` and `writeShortFloat`
(`python/src/zigolean_dumps.zig:461-535`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`).

This module separates the parts of `zig-f64-literal-operation-lowering` and
`lean-float-round-opaque` that are provable from the repository's pinned source
semantics and Lean's `Float`/`Float.Model` definitions from the facts that stay
external:

* Lean's `Float` denotation of each exact decimal source literal in
  `roundToInteger` and `writeShortFloat` equals the pinned IEEE-754 binary64
  bit pattern, and every `pow10_f64` entry has its pinned table bit pattern.
  These are closed kernel proofs about the Lean-side denotation; the X3
  lowering of the Zig literal tokens and operations to that denotation remains
  external.
* The source operations lower to a `FloatPrimitiveOps` record.  The predicate
  `ZigF64OperationLowering` names the exact X3 compiler/builtin lowering
  obligation: every operator, comparison, conversion and `@round` equals its
  Lean `Float`/`UInt64.toFloat`/`Float.toUInt64` counterpart, and `signbit`
  agrees with Lean's finite-value sign predicate on finite inputs (Lean's
  canonical NaN has no sign bit; the shipped `floatValue`/cursor paths reject
  non-finite values before `writeShortFloat` observes signbit, while direct
  `Buffer.appendShortFloat` callers are outside this slice).
  `ZigF64Lowering` bundles that obligation with the proved literal
  denotations.  The lemmas `floatPrimitiveWall_of_operationLowering` and
  `zigF64Lowering_roundToIntegerRealization` show this is sufficient for the
  finite-input primitive wall and the concrete `roundToInteger` realization.
* `Float.round` is an `opaque` extern in `Init/Data/Float/Float.lean:525`
  (sha256 `f2f8ac59421cbe52453ef4962101d81db27cb6fa805a782d9a83032d20ae4983`)
  and `Float.Model` has no `round` operation.  The exact missing equation for
  the source-to-model comparison is isolated as
  `FloatRoundLargeIntegralIdentity`: on finite values at or above `2^52` the
  opaque `@round` returns the value unchanged.  Under that equation the
  concrete source `roundToInteger` coincides with the D1
  `shortRoundToInteger`; below `2^52` the coincidence is unconditional.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-- Whole-file SHA-256 of the pinned shipped encoder source containing
`pow10_f64`, `roundToInteger` and `writeShortFloat`. -/
def zigF64LoweringDumpsSha256 : String :=
  "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"

/-- The pinned source digests used by this module. -/
theorem zigF64Lowering_source_pins :
    zigF64LoweringDumpsSha256 =
        "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c" ∧
      roundToIntegerSha256 =
        "d72aa6b9eed5738e033095f8f2141693b511f6d1670674f17684a298f1b3a657" ∧
      writeShortFloatSha256 =
        "d4c1300c3b13c7ea5e993d9ba3e810f24b5db856d823368a3c39b4a971769a85" :=
  ⟨rfl, rfl, rfl⟩

/-- Runtime check of the pinned transcribed source anchors carrying the f64
literals and the `@round` fallback. -/
def zigF64LoweringAnchorsPresent : Bool :=
  (roundToIntegerSourceText.splitOn "4503599627370496.0").length > 1 &&
    (roundToIntegerSourceText.splitOn "return @round(value);").length > 1 &&
    (writeShortFloatSourceText.splitOn "1e-9").length > 1 &&
    (writeShortFloatSourceText.splitOn "1e15").length > 1 &&
    (writeShortFloatSourceText.splitOn "9007199254740992.0").length > 1

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  let anchors :=
    [ "const shift = 4503599627370496.0; // 2^52",
      "return @round(value);",
      "if (abs < 1e-9 or abs >= 1e15) return null;",
      "9007199254740992.0",
      "const pow10_f64 = [16]f64{" ]
  let missing := anchors.filter (fun a => (dumps.splitOn a).length ≤ 1)
  if zigF64LoweringAnchorsPresent && missing.isEmpty then
    IO.println s!"float lowering source anchors: {anchors.length} file pins present"
  else
    throw (IO.userError
      s!"float lowering source anchors missing: {missing.length}")

/-! ## Exact f64 literal denotations -/

/-- The exact IEEE-754 binary64 bit pattern of the source shift literal
`4503599627370496.0` (`2^52`). -/
def zigF64ShiftBits : UInt64 := 0x4330000000000000

/-- The exact IEEE-754 binary64 bit pattern of the source upper-bound literal
`9007199254740992.0` (`2^53`). -/
def zigF64MaxMantissaBits : UInt64 := 0x4340000000000000

/-- The exact IEEE-754 binary64 bit pattern of the source tie literal `0.5`. -/
def zigF64HalfBits : UInt64 := 0x3FE0000000000000

/-- The exact IEEE-754 binary64 bit pattern of the source minimum literal
`1e-9`. -/
def zigF64MinAbsBits : UInt64 := 0x3E112E0BE826D695

/-- The exact IEEE-754 binary64 bit pattern of the source maximum literal
`1e15`. -/
def zigF64MaxAbsBits : UInt64 := 0x430C6BF526340000

/-- The exact binary64 bit pattern of the unit literal `1.0`. -/
def zigF64OneBits : UInt64 := 0x3FF0000000000000

/-- The exact binary64 bit pattern of positive zero. -/
def zigF64ZeroBits : UInt64 := 0x0000000000000000

/-- The bit pattern of the `pow10_f64` entry at index `k`, defaulting to
zero outside the sixteen-entry table. -/
def zigF64Pow10Bits (k : Nat) : UInt64 := pow10F64Bits.getD k 0

/-- The exact literal denotations behind `roundToInteger` and
`writeShortFloat` in Lean's `Float` model: Lean's denotation of each source
literal is the pinned binary64 pattern and each `pow10_f64` entry is its
pinned table bit pattern.  The Zig-syntax-to-`Float` lowering remains part of
the external X3 row. -/
structure ZigF64LiteralDenotation : Prop where
  zero : (0.0 : Float) = Float.ofBits zigF64ZeroBits
  one : (1.0 : Float) = Float.ofBits zigF64OneBits
  half : (0.5 : Float) = Float.ofBits zigF64HalfBits
  shift : (4503599627370496.0 : Float) = Float.ofBits zigF64ShiftBits
  maxMantissa : (9007199254740992.0 : Float) =
    Float.ofBits zigF64MaxMantissaBits
  minAbs : (1e-9 : Float) = Float.ofBits zigF64MinAbsBits
  maxAbs : (1e15 : Float) = Float.ofBits zigF64MaxAbsBits
  pow10 : ∀ k : Nat, k ≤ 15 →
    zigPow10F64 k = Float.ofBits (zigF64Pow10Bits k)

private theorem zigF64Pow10_bits_le (k : Nat) (hk : k ≤ 15) :
    zigPow10F64 k = Float.ofBits (zigF64Pow10Bits k) := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
      k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Lean's `Float` denotation of every source literal and `pow10_f64` entry
equals its pinned binary64 pattern. -/
theorem zigF64LiteralDenotation_proved : ZigF64LiteralDenotation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, zigF64Pow10_bits_le⟩ <;> decide

private theorem pow10_F64_close_literal (k : Nat) (hk : k ≤ 9) :
    zigPow10F64 k = shortPow10F64 k := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

/-- The `pow10_f64` entry at each short-form search index `0..9` agrees with
the D1 table used by `shortCandidateRounded`. -/
theorem zigPow10F64_eq_shortPow10F64_of_le9 (k : Nat) (hk : k ≤ 9) :
    zigPow10F64 k = shortPow10F64 k := pow10_F64_close_literal k hk

/-! ## X3 operation lowering -/

/-- The exact X3 compiler/builtin lowering obligation for the Zig `f64`
primitive forms used by `roundToInteger` and `writeShortFloat`: each operation
has the same all-input result as its Lean `Float` / `UInt64.toFloat` /
`Float.toUInt64` counterpart, and `signbit` agrees with Lean's sign predicate
on finite inputs (the only inputs the shipped post-`isFinite` observer sends
to `writeShortFloat`; Lean's canonical NaN has no sign bit).  This is the
external compiler boundary; no field is assumed or proved by this module. -/
structure ZigF64OperationLowering (ops : FloatPrimitiveOps) : Prop where
  isFinite_eq : ∀ f : Float, ops.isFinite f = Float.isFinite f
  signbit_eq : ∀ f : Float, Float.isFinite f = true → ops.signbit f =
    decide (Float.lt f 0 = true ∨ f = (-0.0 : Float))
  abs_eq : ∀ f : Float, ops.abs f = Float.abs f
  lt_eq : ∀ f g : Float, ops.lt f g = Float.lt f g
  le_eq : ∀ f g : Float, ops.le f g = Float.le f g
  beq_eq : ∀ f g : Float, ops.beq f g = Float.beq f g
  add_eq : ∀ f g : Float, ops.add f g = Float.add f g
  sub_eq : ∀ f g : Float, ops.sub f g = Float.sub f g
  mul_eq : ∀ f g : Float, ops.mul f g = Float.mul f g
  div_eq : ∀ f g : Float, ops.div f g = Float.div f g
  round_eq : ∀ f : Float, ops.round f = Float.round f
  ofNat_eq : ∀ n : Nat, ops.ofNat n = Float.ofNat n
  ofUInt64_eq : ∀ n : UInt64, ops.ofUInt64 n = UInt64.toFloat n
  toUInt64_eq : ∀ f : Float, ops.toUInt64 f = Float.toUInt64 f

/-- The lowering contract implies the finite-input primitive wall. -/
theorem floatPrimitiveWall_of_operationLowering {ops : FloatPrimitiveOps}
    (h : ZigF64OperationLowering ops) : FloatPrimitiveWall ops where
  isFinite_eq := h.isFinite_eq
  signbit_eq := h.signbit_eq
  abs_eq := fun f _ => h.abs_eq f
  lt_eq := fun f g _ _ => h.lt_eq f g
  le_eq := fun f g _ _ => h.le_eq f g
  beq_eq := fun f g _ _ => h.beq_eq f g
  add_eq := fun f g _ _ => h.add_eq f g
  sub_eq := fun f g _ _ => h.sub_eq f g
  mul_eq := fun f g _ _ => h.mul_eq f g
  div_eq := fun f g _ _ => h.div_eq f g
  round_eq := fun f _ => h.round_eq f
  ofNat_eq := fun m _ => h.ofNat_eq m
  ofUInt64_eq := fun n _ => h.ofUInt64_eq n
  toUInt64_eq := fun f _ _ _ => h.toUInt64_eq f

/-- Lean's own f64 primitive record satisfies the operation lowering
contract by definition. -/
theorem zigF64OperationLowering_lean :
    ZigF64OperationLowering leanFloatOps := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> rfl

/-- The literal denotation plus the operation lowering contract for a
primitive record. -/
structure ZigF64Lowering (ops : FloatPrimitiveOps) : Prop where
  literals : ZigF64LiteralDenotation
  operations : ZigF64OperationLowering ops

/-- The Lean primitive record realizes the full lowering contract; the
literal half is the proved `zigF64LiteralDenotation_proved` and the operation
half is definitional. -/
theorem zigF64Lowering_lean : ZigF64Lowering leanFloatOps :=
  ⟨zigF64LiteralDenotation_proved, zigF64OperationLowering_lean⟩

/-- Full lowering implies the finite-input primitive wall. -/
theorem zigF64Lowering_primitiveWall {ops : FloatPrimitiveOps}
    (h : ZigF64Lowering ops) : FloatPrimitiveWall ops :=
  floatPrimitiveWall_of_operationLowering h.operations

/-- Full lowering realizes the concrete `roundToInteger` branch model on all
finite inputs. -/
theorem zigF64Lowering_roundToIntegerRealization {ops : FloatPrimitiveOps}
    (h : ZigF64Lowering ops) :
    RoundToIntegerRealization (zigRoundToIntegerFromOps ops) := by
  intro value _hfin
  unfold zigRoundToIntegerFromOps roundToIntegerSource roundToIntegerObs
  simp only [h.operations.lt_eq, h.operations.add_eq, h.operations.sub_eq,
    h.operations.beq_eq, h.operations.round_eq]

/-! ## `Float.round` opacity boundary -/

/-- The exact missing model equation for the source `@round` fallback: on
finite inputs that do not take the below-`2^52` branch, the opaque `Float.round`
returns the input unchanged (every finite binary64 value at or above `2^52` is
an integer).  This is the residual `lean-float-round-opaque` obligation. -/
def FloatRoundLargeIntegralIdentity : Prop :=
  ∀ value : Float, Float.isFinite value = true →
    Float.lt value 4503599627370496.0 = false → Float.round value = value

/-- Below `2^52`, the concrete source `roundToInteger` over the Lean primitive
record agrees with the D1 `shortRoundToInteger` without any round hypothesis. -/
theorem zigRoundToIntegerFromOps_lean_eq_short_below (value : Float)
    (hlt : Float.lt value 4503599627370496.0 = true) :
    zigRoundToIntegerFromOps leanFloatOps value = shortRoundToInteger value := by
  unfold zigRoundToIntegerFromOps shortRoundToInteger leanFloatOps
  simp [hlt]

/-- Under the exact missing `Float.round` identity on finite values at or above
`2^52`, the concrete source `roundToInteger` over the Lean primitive record
agrees with the D1 `shortRoundToInteger` on every finite input. -/
theorem zigRoundToIntegerFromOps_lean_eq_short_of_round
    (hround : FloatRoundLargeIntegralIdentity) (value : Float)
    (hfin : Float.isFinite value = true) :
    zigRoundToIntegerFromOps leanFloatOps value = shortRoundToInteger value := by
  unfold zigRoundToIntegerFromOps shortRoundToInteger leanFloatOps
  by_cases hlt : Float.lt value 4503599627370496.0 = true
  · simp [hlt]
  · have hltf : Float.lt value 4503599627370496.0 = false := by
      cases h : Float.lt value 4503599627370496.0 <;> simp_all
    simp [hltf, hround value hfin hltf]

/-- The exact equality hypothesis that links the opaque fallback to the D1
model at every finite short-form candidate input (all values in the short-form
range and their `10^k` scalings are finite). -/
theorem shortRoundToInteger_eq_ops_of_round
    (hround : FloatRoundLargeIntegralIdentity) (value : Float)
    (hfin : Float.isFinite value = true) :
    shortRoundToInteger value = zigRoundToIntegerFromOps leanFloatOps value :=
  (zigRoundToIntegerFromOps_lean_eq_short_of_round hround value hfin).symm

/-! ## Blocker classification -/

/-- How a residual float-lowering obligation is classified. -/
inductive FloatLoweringBlockerKind
  | externalCompilerLowering
  | opaqueLibraryConstant
  | internalModelLemma
  | mixedModelAndOpaqueRound
deriving Repr, DecidableEq

/-- One residual float-lowering blocker: the gap identifier, its exact class,
source coordinate, and the missing statement.  No row is a theorem
assumption; `#eval`/shape theorems check the metadata only. -/
structure FloatLoweringBlocker where
  gap : String
  kind : FloatLoweringBlockerKind
  source : String
  sourceSha256 : String
  lineStart : Nat
  lineEnd : Nat
  lineAnchor : String
  missing : String
deriving Repr, DecidableEq

/-- The four residual blockers for the lowering/short-form slice, classified
by their exact cause.  The Lean-side literal denotations and the below-`2^52`
`roundToInteger` branch are already proved; the Zig literal/operation lowering
and the opaque `Float.round` equation are external, and the remaining
short-form observations combine internal `Float.Model` arithmetic lemmas with
the opaque-round equation where a scaled candidate reaches `2^52`. -/
def floatLoweringBlockers : List FloatLoweringBlocker :=
  [ { gap := "zig-f64-literal-operation-lowering"
      kind := .externalCompilerLowering
      source := "python/src/zigolean_dumps.zig"
      sourceSha256 := "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"
      lineStart := 461
      lineEnd := 535
      lineAnchor := "inline fn roundToInteger(value: f64) f64 {"
      missing := "X3 lowering of every Zig f64 operator, comparison, @abs, literal syntax, pow10_f64 entry and @round to IEEE-754 binary64 matching Lean Float/Float.Model; this module proves Lean's Float-side literal bit patterns and denotations (zigF64LiteralDenotation_proved) and states the operation contract (ZigF64OperationLowering/ZigF64Lowering), while the Zig-syntax-to-Lean lowering itself remains external X3; the Lean-side instantiation witness is zigF64Lowering_boundary_witness" },
    { gap := "lean-float-round-opaque"
      kind := .opaqueLibraryConstant
      source := "Init/Data/Float/Float.lean"
      sourceSha256 := "f2f8ac59421cbe52453ef4962101d81db27cb6fa805a782d9a83032d20ae4983"
      lineStart := 525
      lineEnd := 525
      lineAnchor := "opaque Float.round : Float → Float"
      missing := "Float.round is an opaque extern and Float.Model has no round operation; the exact missing equation is FloatRoundLargeIntegralIdentity (finite values at or above 2^52 are fixed), under which zigRoundToIntegerFromOps_lean_eq_short_of_round identifies the concrete source with shortRoundToInteger, and the below-2^52 identity is unconditional (zigRoundToIntegerFromOps_lean_eq_short_below)" },
    { gap := "zig-f64-int-conversion-short-obs"
      kind := .mixedModelAndOpaqueRound
      source := "python/src/zigolean_dumps.zig"
      sourceSha256 := "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"
      lineStart := 485
      lineEnd := 535
      lineAnchor := "fn writeShortFloat(p: [*]u8, value: f64) ?usize {"
      missing := "under finite-input FloatPrimitiveWall, the zero, negative-zero, below-1e-9 and at-least-1e15 ShortObsMatches clauses are proved (EncoderFloatShortObs.zigShortObsFromOps_{zero,belowMin}_matches_of_wall and zigShortObsFromOps_atLeastMax_matches; EncoderFloatRealization has the corresponding machine-wall zero/below-min variants); the remaining integer/candidate/no-form arithmetic is named by FloatShortScaledFinite, FloatShortCandidateSelection, FloatShortCandidateCompleteness, FloatShortSourceHitConverse, FloatShortIntegerMatchCompleteness, FloatShortOpsIntegerMatchBridge ops, FloatShortOpsCandidateBridge ops and FloatRoundLargeIntegralIdentity (FloatShortCandidateIntegrality is the ingredient for the source-hit converse), with the integer range clause proved unconditionally under FloatPrimitiveWall by EncoderFloatShortResidual.zigShortObsFromOps_integer_matches_of_wall_range and the branch/byte reduction conditional theorem zigShortFormBytes_policy_of_residual" },
    { gap := "f64-short-form"
      kind := .mixedModelAndOpaqueRound
      source := "python/src/zigolean_dumps.zig"
      sourceSha256 := "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"
      lineStart := 485
      lineEnd := 535
      lineAnchor := "fn writeShortFloat(p: [*]u8, value: f64) ?usize {"
      missing := "the branch/byte policy is reduced to the observation bridge by EncoderFloatShortObs.zigShortFormBytes_policy_of_obs (ShortFormPolicy (zigShortFormBytes ops) follows from ShortObsMatches for all finite f); closing the residual requires the remaining integer, search-hit and no-form ShortObsMatches clauses listed under zig-f64-int-conversion-short-obs, including the opaque FloatRoundLargeIntegralIdentity for scaled candidates (mixed model + opaque-round blocker); the integer range clause is closed unconditionally under FloatPrimitiveWall by zigShortObsFromOps_integer_matches_of_wall_range, and the remaining residuals are FloatShortScaledFinite, FloatShortCandidateSelection, FloatShortCandidateCompleteness, FloatShortSourceHitConverse, FloatShortIntegerMatchCompleteness, FloatShortOpsIntegerMatchBridge ops, FloatShortOpsCandidateBridge ops and FloatRoundLargeIntegralIdentity in EncoderFloatShortResidual" } ]

set_option maxHeartbeats 1000000 in
/-- Every blocker row has nonempty fields, a 64-character source digest, and
an ordered line range. -/
theorem floatLoweringBlockers_shape :
    floatLoweringBlockers.length = 4 ∧
      floatLoweringBlockers.all (fun r =>
        !r.gap.isEmpty && !r.source.isEmpty &&
          decide (r.sourceSha256.length = 64) &&
          !r.lineAnchor.isEmpty && !r.missing.isEmpty &&
          decide (0 < r.lineStart) &&
          decide (r.lineStart ≤ r.lineEnd)) = true := by
  decide

/-- The X3 operation lowering is not proved for an arbitrary primitive record;
it is exactly the `ZigF64OperationLowering` hypothesis, and it implies the
finite-input primitive wall. -/
theorem zigF64OperationLowering_classification :
    (∀ ops : FloatPrimitiveOps, ZigF64OperationLowering ops →
        FloatPrimitiveWall ops) ∧
      ZigF64OperationLowering leanFloatOps :=
  ⟨fun _ h => floatPrimitiveWall_of_operationLowering h,
    zigF64OperationLowering_lean⟩

#print axioms zigF64Lowering_source_pins
#print axioms zigF64LiteralDenotation_proved
#print axioms zigPow10F64_eq_shortPow10F64_of_le9
#print axioms floatPrimitiveWall_of_operationLowering
#print axioms zigF64OperationLowering_lean
#print axioms zigF64Lowering_lean
#print axioms zigF64Lowering_primitiveWall
#print axioms zigF64Lowering_roundToIntegerRealization
#print axioms zigRoundToIntegerFromOps_lean_eq_short_below
#print axioms zigRoundToIntegerFromOps_lean_eq_short_of_round
#print axioms shortRoundToInteger_eq_ops_of_round
#print axioms floatLoweringBlockers_shape
#print axioms zigF64OperationLowering_classification

/-- The exact X3 boundary is the named `ZigF64OperationLowering` residual, with
the proved Lean-side literal half and the Lean primitive witness. -/
theorem zigF64Lowering_boundary_witness : (∀ ops : FloatPrimitiveOps, ZigF64OperationLowering ops → FloatPrimitiveWall ops) ∧ ZigF64LiteralDenotation ∧ ZigF64Lowering leanFloatOps := by
  exact ⟨fun _ h => floatPrimitiveWall_of_operationLowering h,
    zigF64LiteralDenotation_proved, zigF64Lowering_lean⟩

#print axioms zigF64Lowering_boundary_witness

end Zjson.Theory.ZigSubset.Encoder
