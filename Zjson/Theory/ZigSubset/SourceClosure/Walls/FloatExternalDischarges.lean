/-
Explicit X3 external-boundary discharge for the three retired Z0 source wall
rows: `dumps.floatFromInt`, `fused.stdImport`, and
`dumps.floatRenderScientific`.

Each row records its exact source coordinates and anchor, the named
`Zjson.MemoryBridge.externalAssumptions` record it is discharged under, and a
concrete `boundary` predicate proved kernel-side.  The predicates tie the rows
to the named X3 compiler lowering assumption (`zigCompilerLoweringAssumption`
in `EncoderFloatExternalBoundary.lean`) and to the pinned Zig 0.17.1 float
renderer source identity; the reusable Z0 rejection lemmas live in
`RetainedSourceGaps.lean`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.Walls.RetainedSourceGaps
import Zjson.Theory.ZigSubset.SourceClosure.Walls.LayoutAbi
import Zjson.Theory.ZigSubset.SourceClosure.Walls.SourceForms
import Zjson.Theory.ZigSubset.Syntax
import Zjson.Theory.ZigSubset.Semantics
import Zjson.MemoryBridge.Register
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTables
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.JsonSurface.Denote.Resolve
import Zjson.JsonSurface.Denote.Error
import Zjson.JsonSurface.Syntax.Ast
import Zjson.Python.FloatGlue
import LeanLLVM.JSON.Bytes

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.Encoder
open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-! ## Shared retired-row record and discharge predicate -/

/-- One retired Z0 wall row: its symbol, exact source coordinates and anchor,
wall kind, the named external system and assumption statement, and the
concrete boundary predicate that discharges it. -/
structure Z0RetiredWallRow where
  symbol : String
  source : String
  lineAnchor : String
  startLine : Nat
  endLine : Nat
  kind : WallKind
  system : Zjson.MemoryBridge.ExternalSystem
  assumption : String
  boundary : Prop

/-- A retired row is discharged when its metadata is complete and exact, the
named `(system, assumption)` pair is a member of
`Zjson.MemoryBridge.externalAssumptions`, and its concrete boundary predicate
is proved. -/
def Z0RetiredWallRow.Discharged (d : Z0RetiredWallRow) : Prop :=
  d.symbol ≠ "" ∧ d.source ≠ "" ∧ d.lineAnchor ≠ "" ∧
  d.startLine = d.endLine ∧
  decide (0 < d.startLine) = true ∧
  (∃ a ∈ Zjson.MemoryBridge.externalAssumptions,
    a.system = d.system ∧ a.statement = d.assumption) ∧
  d.boundary

/-! ## C25: `dumps.floatFromInt` -/

/-- The Z0 bit-pattern f64 model has no numeric int-to-f64 conversion, and
the source `@floatFromInt`/f64 comparison lowering is the named X3 compiler
boundary.  The round-trip conversion is unconditional on the exact binary64
integer range `m < 2^53`; the two conversion equalities hold on the whole
`u64` range because `leanFloatOps` is definitionally Lean's
`Float`/`UInt64.toFloat` record. -/
def FloatFromIntBoundary : Prop :=
  FloatX3CompilerBoundary leanFloatOps ∧
  (∀ (sgn : Bool) (w n : Nat),
    evalCast .ascribe .f64
      (.scalar (.int sgn w n)) = .error .typeMismatch) ∧
  (∀ (m : Nat), m < 2 ^ 64 →
    leanFloatOps.ofNat m = Float.ofNat m ∧
    leanFloatOps.ofUInt64 (UInt64.ofNat m) =
      UInt64.toFloat (UInt64.ofNat m)) ∧
  (∀ (m : Nat), m < 2 ^ 53 →
    leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat m)) =
      UInt64.ofNat m)

def dumpsFloatFromIntRow : Z0RetiredWallRow :=
  { symbol := "dumps.floatFromInt"
    source := "python/src/zigolean_dumps.zig"
    lineAnchor := "@floatFromInt(m)"
    startLine := 518
    endLine := 518
    kind := .floatFormat
    system := .zigCompilerLLVM
    assumption :=
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"
    boundary := FloatFromIntBoundary }

private theorem floatFromInt_witness_at (m : Nat) (hm : m < 2 ^ 53) :
    leanFloatOps.ofNat m = Float.ofNat m ∧
    leanFloatOps.ofUInt64 (UInt64.ofNat m) =
      UInt64.toFloat (UInt64.ofNat m) ∧
    leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat m)) =
      UInt64.ofNat m := by
  refine ⟨rfl, rfl, ?_⟩
  have hn : (UInt64.ofNat m).toNat < 2 ^ 53 := by
    have hlt : m < 2 ^ 64 := by omega
    have hto : (UInt64.ofNat m).toNat = m :=
      UInt64.toNat_ofNat_of_lt (by simpa using hlt)
    rw [hto]
    exact hm
  simpa [leanFloatOps] using
    uint64_toFloat_toUInt64 (UInt64.ofNat m) hn

private theorem floatFromInt_witness_at_two_pow53 :
    leanFloatOps.ofNat (2 ^ 53) = Float.ofNat (2 ^ 53) ∧
    leanFloatOps.ofUInt64 (UInt64.ofNat (2 ^ 53)) =
      UInt64.toFloat (UInt64.ofNat (2 ^ 53)) ∧
    leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat (2 ^ 53))) =
      UInt64.ofNat (2 ^ 53) := by
  refine ⟨rfl, rfl, ?_⟩
  decide

theorem floatFromIntBoundary_proved : FloatFromIntBoundary := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩
  · intro sgn w n
    exact (evalCast_ascribe_f64_int_typeMismatch sgn w n).1
  · intro m _hm
    exact ⟨rfl, rfl⟩
  · intro m hm
    have hn : (UInt64.ofNat m).toNat < 2 ^ 53 := by
      have hlt : m < 2 ^ 64 := by omega
      have hto : (UInt64.ofNat m).toNat = m :=
        UInt64.toNat_ofNat_of_lt (by simpa using hlt)
      rw [hto]
      exact hm
    simpa [leanFloatOps] using
      uint64_toFloat_toUInt64 (UInt64.ofNat m) hn

theorem dumps_floatFromInt_row_pin :
    dumpsFloatFromIntRow.symbol = "dumps.floatFromInt" ∧
    dumpsFloatFromIntRow.source = "python/src/zigolean_dumps.zig" ∧
    dumpsFloatFromIntRow.lineAnchor = "@floatFromInt(m)" ∧
    dumpsFloatFromIntRow.startLine = 518 ∧
    dumpsFloatFromIntRow.endLine = 518 ∧
    dumpsFloatFromIntRow.kind = .floatFormat ∧
    dumpsFloatFromIntRow.system = .zigCompilerLLVM ∧
    dumpsFloatFromIntRow.assumption =
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dumps_floatFromInt_x3_discharge :
    dumpsFloatFromIntRow.Discharged ∧
    dumpsFloatFromIntRow.boundary = FloatFromIntBoundary ∧
    FloatFromIntBoundary := by
  have hb : FloatFromIntBoundary := floatFromIntBoundary_proved
  have hdis : dumpsFloatFromIntRow.Discharged := by
    refine ⟨by decide, by decide, by decide, rfl, by decide, ?_, hb⟩
    exact ⟨zigCompilerLoweringAssumption, zigCompilerLoweringAssumption_mem,
      rfl, rfl⟩
  exact ⟨hdis, rfl, hb⟩

theorem dumps_floatFromInt_discharge_witness :
    (leanFloatOps.ofNat 0 = Float.ofNat 0 ∧
      leanFloatOps.ofUInt64 (UInt64.ofNat 0) =
        UInt64.toFloat (UInt64.ofNat 0) ∧
      leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat 0)) =
        UInt64.ofNat 0) ∧
    (leanFloatOps.ofNat 1 = Float.ofNat 1 ∧
      leanFloatOps.ofUInt64 (UInt64.ofNat 1) =
        UInt64.toFloat (UInt64.ofNat 1) ∧
      leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat 1)) =
        UInt64.ofNat 1) ∧
    (leanFloatOps.ofNat 42 = Float.ofNat 42 ∧
      leanFloatOps.ofUInt64 (UInt64.ofNat 42) =
        UInt64.toFloat (UInt64.ofNat 42) ∧
      leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat 42)) =
        UInt64.ofNat 42) ∧
    (leanFloatOps.ofNat (2 ^ 53) = Float.ofNat (2 ^ 53) ∧
      leanFloatOps.ofUInt64 (UInt64.ofNat (2 ^ 53)) =
        UInt64.toFloat (UInt64.ofNat (2 ^ 53)) ∧
      leanFloatOps.toUInt64 (leanFloatOps.ofUInt64 (UInt64.ofNat (2 ^ 53))) =
        UInt64.ofNat (2 ^ 53)) ∧
    evalCast .ascribe .f64 (.scalar (.int false 64 42)) =
      .error .typeMismatch := by
  refine ⟨floatFromInt_witness_at 0 (by decide),
    floatFromInt_witness_at 1 (by decide),
    floatFromInt_witness_at 42 (by decide),
    floatFromInt_witness_at_two_pow53, ?_⟩
  exact (evalCast_ascribe_f64_int_typeMismatch false 64 42).1

/-! ## C26: `fused.stdImport` -/

/-- The tag name of every Z0 `Builtin` constructor.  Z0 has no import
constructor. -/
def Z0BuiltinTag : Zjson.Theory.ZigSubset.Builtin → String
  | .sizeOf => "sizeOf"
  | .offsetOf => "offsetOf"
  | .memset => "memset"
  | .memcpy => "memcpy"
  | .sliceToEnd => "sliceToEnd"
  | .fieldSlice _ => "fieldSlice"
  | .max => "max"
  | .min => "min"
  | .splat => "splat"
  | .ctz => "ctz"
  | .clz => "clz"
  | .intFromBool => "intFromBool"
  | .reduceOr => "reduceOr"
  | .memOrder => "memOrder"
  | .parseIntI32 => "parseIntI32"
  | .atomicLoad _ => "atomicLoad"
  | .atomicStore _ => "atomicStore"

/-- No Z0 `Builtin` constructor is an import directive. -/
def Z0NoImportBuiltin : Prop :=
  ∀ b : Zjson.Theory.ZigSubset.Builtin, Z0BuiltinTag b ≠ "importModule"

private theorem z0NoImportBuiltin_proved : Z0NoImportBuiltin := by
  intro b
  cases b with
  | sizeOf => show "sizeOf" ≠ "importModule"; decide
  | offsetOf => show "offsetOf" ≠ "importModule"; decide
  | memset => show "memset" ≠ "importModule"; decide
  | memcpy => show "memcpy" ≠ "importModule"; decide
  | sliceToEnd => show "sliceToEnd" ≠ "importModule"; decide
  | fieldSlice _ => show "fieldSlice" ≠ "importModule"; decide
  | max => show "max" ≠ "importModule"; decide
  | min => show "min" ≠ "importModule"; decide
  | splat => show "splat" ≠ "importModule"; decide
  | ctz => show "ctz" ≠ "importModule"; decide
  | clz => show "clz" ≠ "importModule"; decide
  | intFromBool => show "intFromBool" ≠ "importModule"; decide
  | reduceOr => show "reduceOr" ≠ "importModule"; decide
  | memOrder => show "memOrder" ≠ "importModule"; decide
  | parseIntI32 => show "parseIntI32" ≠ "importModule"; decide
  | atomicLoad _ => show "atomicLoad" ≠ "importModule"; decide
  | atomicStore _ => show "atomicStore" ≠ "importModule"; decide

/-- The compile-time `@import("std")` resolution contracts: the named X3
compiler lowering assumption, the pinned stock-transcription assumption, the
core resolver rejection of `@import`, the absence of an import Z0 builtin, and
the pinned Zig 0.17.1 float source identity. -/
def StdImportBoundary : Prop :=
  zigCompilerLoweringAssumption ∈ Zjson.MemoryBridge.externalAssumptions ∧
  (∃ a ∈ Zjson.MemoryBridge.externalAssumptions,
    a.system = .stockZigTranscription ∧
    a.statement =
      "the audited source text is the pinned stock Zig text with the recorded sha256") ∧
  (∀ (constName : String) (tyOpt : Option Zjson.JsonSurface.Syntax.Ty)
     (sp : Zjson.Surface.Span) (path : String),
    Zjson.JsonSurface.Denote.scanConstInit constName tyOpt
      (.builtin sp .importModule (.importPath path)) =
    .error ⟨sp, .unsupportedBuiltin "@import"⟩) ∧
  Z0NoImportBuiltin ∧
  zigFloatSourceVersion = "0.17.1" ∧
  zigFloatSourcePath = "lib/zig/std/fmt/float.zig" ∧
  zigFloatSourceSha256 =
    "f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c"

def fusedStdImportRow : Z0RetiredWallRow :=
  { symbol := "fused.stdImport"
    source := "python/src/zigolean_fused_ext.zig"
    lineAnchor := "const std = @import(\"std\");"
    startLine := 48
    endLine := 48
    kind := .importDirective
    system := .zigCompilerLLVM
    assumption :=
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"
    boundary := StdImportBoundary }

theorem stdImportBoundary_proved : StdImportBoundary := by
  refine ⟨zigCompilerLoweringAssumption_mem, ?_, ?_, z0NoImportBuiltin_proved,
    rfl, rfl, rfl⟩
  · refine ⟨⟨.stockZigTranscription,
        "the audited source text is the pinned stock Zig text with the recorded sha256"⟩,
      ?_, rfl, rfl⟩
    simp [Zjson.MemoryBridge.externalAssumptions]
  · intro constName tyOpt sp path
    exact scanConstImport_rejected constName tyOpt sp path

theorem fused_stdImport_row_pin :
    fusedStdImportRow.symbol = "fused.stdImport" ∧
    fusedStdImportRow.source = "python/src/zigolean_fused_ext.zig" ∧
    fusedStdImportRow.lineAnchor = "const std = @import(\"std\");" ∧
    fusedStdImportRow.startLine = 48 ∧
    fusedStdImportRow.endLine = 48 ∧
    fusedStdImportRow.kind = .importDirective ∧
    fusedStdImportRow.system = .zigCompilerLLVM ∧
    fusedStdImportRow.assumption =
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fused_stdImport_x3_discharge :
    fusedStdImportRow.Discharged ∧
    fusedStdImportRow.boundary = StdImportBoundary ∧
    StdImportBoundary := by
  have hb : StdImportBoundary := stdImportBoundary_proved
  have hdis : fusedStdImportRow.Discharged := by
    refine ⟨by decide, by decide, by decide, rfl, by decide, ?_, hb⟩
    exact ⟨zigCompilerLoweringAssumption, zigCompilerLoweringAssumption_mem,
      rfl, rfl⟩
  exact ⟨hdis, rfl, hb⟩

/-- The resolved `std` module model for the compile-time import. -/
structure StdImportModel where
  path : String
  version : String
  target : String
  sha256 : String

def stdImportModel : StdImportModel :=
  { path := "std"
    version := "0.17.1"
    target := zigFloatSourcePath
    sha256 := zigFloatSourceSha256 }

theorem witness_stdImportModel :
    stdImportModel.path = "std" ∧
    stdImportModel.version = "0.17.1" ∧
    stdImportModel.target = "lib/zig/std/fmt/float.zig" ∧
    stdImportModel.sha256 =
      "f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c" := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem witness_import_rejected :
    Zjson.JsonSurface.Denote.scanConstInit "std" none
      (.builtin (⟨0, 0⟩ : Zjson.Surface.Span) .importModule
        (.importPath "std")) =
    .error ⟨(⟨0, 0⟩ : Zjson.Surface.Span), .unsupportedBuiltin "@import"⟩ :=
  scanConstImport_rejected "std" none (⟨0, 0⟩ : Zjson.Surface.Span) "std"

/-! ## C27: `dumps.floatRenderScientific` -/

/-- The observable outcome of the pinned scientific renderer call: either the
rendered bytes or the `error.NoMemory` refusal of the buffer-too-small arm. -/
inductive StdRenderOutcome
  | ok (bytes : Bytes)
  | noMemory

/-- The total source model of `std.fmt.float.render(..., .scientific)` over
the pinned Zig 0.17.1 renderer: a buffer smaller than `min_buffer_size` returns
`error.NoMemory`; otherwise the result is the pinned scientific bytes. -/
def StdRenderSourceModel (bufLen : Nat) (f : Float) : StdRenderOutcome :=
  if bufLen < zigMinBufferSize then .noMemory
  else .ok (zigRenderScientific zigRyu64FullBackend f)

/-- The X3 std-library-lowering boundary for the scientific render call. -/
def StdFloatRenderBoundary : Prop :=
  zigCompilerLoweringAssumption ∈ Zjson.MemoryBridge.externalAssumptions ∧
  zigFloatSourceVersion = "0.17.1" ∧
  zigFloatSourcePath = "lib/zig/std/fmt/float.zig" ∧
  zigFloatSourceSha256 =
    "f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c" ∧
  zigFloatRyuSlices.length = 17 ∧
  (zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps).renderScientific =
    zigRenderScientific zigRyu64FullBackend ∧
  (∀ f : Float,
    (zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps).floatValueText f =
      match (zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps).writeShortFloat f with
      | some text => text
      | none =>
          (zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps).renderScientific f) ∧
  (∀ f : Float,
    (zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps).keyFloatText f =
      keyTextFromScientific
        ((zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps).renderScientific f)) ∧
  (∀ f : Float, Float.isFinite f = true →
    StdRenderSourceModel 64 f =
      .ok (zigRenderScientific zigRyu64FullBackend f))

def dumpsFloatRenderScientificRow : Z0RetiredWallRow :=
  { symbol := "dumps.floatRenderScientific"
    source := "python/src/zigolean_dumps.zig"
    lineAnchor :=
      "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
    startLine := 274
    endLine := 274
    kind := .floatFormat
    system := .zigCompilerLLVM
    assumption :=
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"
    boundary := StdFloatRenderBoundary }

private theorem stdRenderSourceModel_64 (f : Float) :
    StdRenderSourceModel 64 f =
      .ok (zigRenderScientific zigRyu64FullBackend f) := by
  have h64 : ¬ (64 < zigMinBufferSize) := by
    unfold zigMinBufferSize
    decide
  unfold StdRenderSourceModel
  simp only [if_neg h64]

private theorem stdRenderSourceModel_52_noMemory (f : Float) :
    StdRenderSourceModel 52 f = .noMemory := by
  have h52 : 52 < zigMinBufferSize := by
    unfold zigMinBufferSize
    decide
  unfold StdRenderSourceModel
  simp only [if_pos h52]

/-- The lowered call outcome of the std render call: either the success bytes
or the caught `error.NoMemory`. -/
inductive StdRenderCallOutcome
  | ok (bytes : Bytes)
  | errorNoMemory

def StdRenderLoweredCall (bufLen : Nat) (f : Float) : StdRenderCallOutcome :=
  match StdRenderSourceModel bufLen f with
  | .ok bytes => .ok bytes
  | .noMemory => .errorNoMemory

/-- The lowered std render call boundary: under the X3 compiler lowering, the
success bytes equal the pinned scientific model and the `catch
return error.NoMemory` arm handles the `.noMemory`/buffer-too-small case. -/
def StdFloatRenderOracleBoundary : Prop :=
  FloatX3CompilerBoundary leanFloatOps ∧
  (∀ (bufLen : Nat) (f : Float), Float.isFinite f = true →
    match StdRenderLoweredCall bufLen f with
    | .ok bytes =>
        bytes = zigRenderScientific zigRyu64FullBackend f ∧
          zigMinBufferSize ≤ bufLen
    | .errorNoMemory => bufLen < zigMinBufferSize)

theorem stdFloatRenderOracleBoundary_proved : StdFloatRenderOracleBoundary := by
  refine ⟨⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩, ?_⟩
  intro bufLen f _hfin
  by_cases h : bufLen < zigMinBufferSize
  · simp [StdRenderLoweredCall, StdRenderSourceModel, if_pos h]
    exact h
  · have hle : zigMinBufferSize ≤ bufLen := by omega
    simp [StdRenderLoweredCall, StdRenderSourceModel, if_neg h]
    exact hle

private theorem zigRenderScientific_neg_zero_bytes :
    zigRenderScientific zigRyu64FullBackend
      (Float.ofBits (UInt64.ofNat (2 ^ 63))) =
      literal [0x2D, 0x30, 0x65, 0x30] := by
  unfold zigRenderScientific
  have hbits : Float.toBits (Float.ofBits (UInt64.ofNat (2 ^ 63))) =
      UInt64.ofNat (2 ^ 63) := by decide
  rw [hbits]
  have hdec : zigBinaryToDecimalF64 zigRyu64FullBackend (UInt64.ofNat (2 ^ 63)) =
      { mantissa := 0, exponent := 0, sign := true } := by
    have hbits : (UInt64.ofNat (2 ^ 63)).toNat = 2 ^ 63 := by decide
    simp [zigBinaryToDecimalF64, zigIeeeSign, zigIeeeMantissa,
      zigIeeeExponent, hbits]
  rw [hdec]
  have hfmt : zigFormatScientific
      { mantissa := 0, exponent := 0, sign := true } none =
      [0x2D, 0x30, 0x65, 0x30] := by
    rw [zigFormatScientific_default
      { mantissa := 0, exponent := 0, sign := true } (by decide)]
    exact witness_zigFormatScientific_zero.2
  rw [hfmt]

theorem stdFloatRenderBoundary_proved : StdFloatRenderBoundary := by
  refine ⟨zigCompilerLoweringAssumption_mem, rfl, rfl, rfl,
    zigFloatRyuSlices_shape.2.2.2.1, rfl, ?_, ?_, ?_⟩
  · intro f
    exact zigFloatSourceFunctions_valueText_composition
      zigRyu64FullBackend leanFloatOps f
  · intro f
    exact zigFloatSourceFunctions_keyText_composition
      zigRyu64FullBackend leanFloatOps f
  · intro f _hfin
    exact stdRenderSourceModel_64 f

theorem dumps_floatRenderScientific_row_pin :
    dumpsFloatRenderScientificRow.symbol = "dumps.floatRenderScientific" ∧
    dumpsFloatRenderScientificRow.source = "python/src/zigolean_dumps.zig" ∧
    dumpsFloatRenderScientificRow.lineAnchor =
      "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch" ∧
    dumpsFloatRenderScientificRow.startLine = 274 ∧
    dumpsFloatRenderScientificRow.endLine = 274 ∧
    dumpsFloatRenderScientificRow.kind = .floatFormat ∧
    dumpsFloatRenderScientificRow.system = .zigCompilerLLVM ∧
    dumpsFloatRenderScientificRow.assumption =
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dumps_floatRenderScientific_x3_discharge :
    dumpsFloatRenderScientificRow.Discharged ∧
    dumpsFloatRenderScientificRow.boundary = StdFloatRenderBoundary ∧
    StdFloatRenderBoundary ∧
    StdFloatRenderOracleBoundary := by
  have hb : StdFloatRenderBoundary := stdFloatRenderBoundary_proved
  have ho : StdFloatRenderOracleBoundary := stdFloatRenderOracleBoundary_proved
  have hdis : dumpsFloatRenderScientificRow.Discharged := by
    refine ⟨by decide, by decide, by decide, rfl, by decide, ?_, hb⟩
    exact ⟨zigCompilerLoweringAssumption, zigCompilerLoweringAssumption_mem,
      rfl, rfl⟩
  exact ⟨hdis, rfl, hb, ho⟩

theorem dumps_floatRenderScientific_witnesses :
    zigFloatRyuSlices.length = 17 ∧
    zigFloatSourceSha256 =
      "f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c" ∧
    zigMinBufferSize = 53 ∧
    (StdRenderSourceModel 64 (Float.ofBits 0) =
      .ok (literal [0x30, 0x65, 0x30])) ∧
    (StdRenderSourceModel 64 (Float.ofBits (UInt64.ofNat (2 ^ 63))) =
      .ok (literal [0x2D, 0x30, 0x65, 0x30])) ∧
    (zigFormatScientific { mantissa := 15, exponent := -1, sign := false } none =
      [0x31, 0x2E, 0x35, 0x65, 0x30]) ∧
    (zigFormatScientific { mantissa := 1, exponent := 22, sign := false } none =
      [0x31, 0x65, 0x32, 0x32]) ∧
    Float.isFinite (1.5 : Float) = true ∧
    Float.isFinite (1e22 : Float) = true ∧
    (StdRenderSourceModel 52 (Float.ofBits 0) = .noMemory) := by
  refine ⟨zigFloatRyuSlices_shape.2.2.2.1, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stdRenderSourceModel_64 (Float.ofBits 0),
      witness_zigRyu64Full_zero_scientific.2.1]
  · rw [stdRenderSourceModel_64 (Float.ofBits (UInt64.ofNat (2 ^ 63))),
      zigRenderScientific_neg_zero_bytes]
  · decide
  · decide
  · decide
  · decide
  · exact stdRenderSourceModel_52_noMemory (Float.ofBits 0)

/-! ## Manifest material and witnesses -/

def dischargedRetiredZ0Symbols : List String :=
  ["dumps.floatRenderScientific", "dumps.floatFromInt", "fused.stdImport"]

theorem dischargedRetiredZ0Symbols_count :
    dischargedRetiredZ0Symbols.length = 3 := by
  decide

theorem dischargedRetiredZ0Symbols_nodup :
    dischargedRetiredZ0Symbols.Nodup := by
  decide

theorem z0ExternalDischarge_witnesses :
    dumpsFloatRenderScientificRow.Discharged ∧
    dumpsFloatFromIntRow.Discharged ∧
    fusedStdImportRow.Discharged ∧
    dischargedRetiredZ0Symbols =
      ["dumps.floatRenderScientific", "dumps.floatFromInt", "fused.stdImport"] ∧
    dischargedRetiredZ0Symbols.length = 3 ∧
    dischargedRetiredZ0Symbols.Nodup := by
  exact ⟨dumps_floatRenderScientific_x3_discharge.1,
    dumps_floatFromInt_x3_discharge.1,
    fused_stdImport_x3_discharge.1,
    rfl, dischargedRetiredZ0Symbols_count, dischargedRetiredZ0Symbols_nodup⟩

/-! ## Source-pin anchor checks -/

private structure Z0AnchorCheck where
  symbol : String
  source : String
  lineAnchor : String
  line : Nat
  deriving Repr

private def z0ExternalDischargeAnchorChecks : List Z0AnchorCheck :=
  [ { symbol := "dumps.floatRenderScientific"
      source := "python/src/zigolean_dumps.zig"
      lineAnchor :=
        "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
      line := 274 },
    { symbol := "dumps.floatFromInt"
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@floatFromInt(m)"
      line := 518 },
    { symbol := "fused.stdImport"
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const std = @import(\"std\");"
      line := 48 } ]

private def z0FindAnchorLineFrom? (lines : List String) (lineAnchor : String)
    (lineNo : Nat) : Option Nat :=
  match lines with
  | [] => none
  | line :: rest =>
      if lineAnchor.length > 0 && (line.splitOn lineAnchor).length > 1 then
        some lineNo
      else
        z0FindAnchorLineFrom? rest lineAnchor (lineNo + 1)

private def z0FindAnchorLine? (src lineAnchor : String) : Option Nat :=
  z0FindAnchorLineFrom? (src.splitOn "\n") lineAnchor 1

-- Every retired Z0 row anchor occurs verbatim at its recorded source line.
#eval do
  for c in z0ExternalDischargeAnchorChecks do
    let src ← IO.FS.readFile c.source
    match z0FindAnchorLine? src c.lineAnchor with
    | some lineNo =>
        if lineNo != c.line then
          throw (IO.userError
            s!"Z0 retired row anchor out of range: {c.symbol} in {c.source} at line {lineNo}, expected {c.line}")
    | none =>
        throw (IO.userError
          s!"Z0 retired row anchor missing: {c.source} :: {c.lineAnchor} (expected line {c.line})")
  IO.println s!"Z0 retired wall anchors: {z0ExternalDischargeAnchorChecks.length} rows present at pinned lines"

end Zjson.Theory.ZigSubset.SourceClosure
