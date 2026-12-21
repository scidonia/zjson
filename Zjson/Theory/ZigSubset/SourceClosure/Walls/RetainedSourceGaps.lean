/-
Missing-premise evidence for the retained Z0 source wall rows:
`dumps.floatRenderScientific`, `dumps.floatFromInt`, and `fused.stdImport`.

The Z0 model carries `f64` only as a bit pattern: `evalBin` has no float
arithmetic or comparison and `evalCast` has no numeric int-to-f64 conversion
beyond bit reinterpretation. The JsonSurface core resolver rejects `@import`
in a constant initializer with `unsupportedBuiltin "@import"`, and Z0 has no
import or std module form. The exact source rows remain pinned in
`wallRowsSourceForms` and `wallRowsLayoutAbi`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.SourceForms
import Zjson.Theory.ZigSubset.SourceClosure.Walls.LayoutAbi
import Zjson.Theory.ZigSubset.Syntax
import Zjson.Theory.ZigSubset.Semantics
import Zjson.JsonSurface.Denote.Resolve
import Zjson.JsonSurface.Denote.Error
import Zjson.JsonSurface.Syntax.Ast
import Zjson.ParserProof.FusedRefinement.Assumptions

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-- `evalBin` has no floating-point arithmetic or comparison: every binary
arithmetic or ordering operator on two `f64` scalars faults with
`typeMismatch` rather than computing a float result. -/
theorem evalBin_f64_arith_cmp_typeMismatch (op : BinOp) (f g : UInt64) :
    (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .mulWrap ∨
      op = .addWrap ∨ op = .subWrap ∨ op = .lt ∨ op = .le ∨
      op = .gt ∨ op = .ge) →
    evalBin op (.scalar (.f64 f)) (.scalar (.f64 g)) = .error .typeMismatch := by
  intro h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalBin, Val.asNat?, Val.ty?]

/-- The closed vocabulary of `CastKind` constructors. -/
theorem castKind_mem (k : CastKind) :
    k = .ascribe ∨ k = .intCast ∨ k = .truncate ∨ k = .bitCast ∨
    k = .ptrCast ∨ k = .intFromPtr ∨ k = .alignCast ∨ k = .constCast := by
  cases k <;> simp

/-- `evalCast` has no numeric int-to-f64 conversion: ascribing an integer
scalar to `f64` faults with `typeMismatch`, while the only int-to-f64 path is
a 64-bit bit reinterpretation. -/
theorem evalCast_ascribe_f64_int_typeMismatch (sgn : Bool) (w n : Nat) :
    evalCast .ascribe .f64 (.scalar (.int sgn w n)) = .error .typeMismatch ∧
    evalCast .bitCast .f64 (.scalar (.int false 64 n)) =
      .ok (.scalar (.f64 (UInt64.ofNat n))) := by
  constructor
  · have hbeq : (Ty.int sgn w == Ty.f64) = false := by
      change Ty.eq (Ty.int sgn w) Ty.f64 = false
      simp [Ty.eq, tyEqD]
    simp [evalCast, Val.hasTy, Val.ty?, hbeq]
  · simp [evalCast]

/-- The core resolver rejects `@import` in a constant initializer with
`unsupportedBuiltin "@import"`. -/
theorem scanConstImport_rejected
    (constName : String) (tyOpt : Option Zjson.JsonSurface.Syntax.Ty)
    (sp : Zjson.Surface.Span) (path : String) :
    Zjson.JsonSurface.Denote.scanConstInit constName tyOpt
      (.builtin sp .importModule (.importPath path)) =
    .error ⟨sp, .unsupportedBuiltin "@import"⟩ := by
  simp [Zjson.JsonSurface.Denote.scanConstInit,
    Zjson.JsonSurface.Denote.scanInitExpr.eq_def]

/-- The `dumps.floatRenderScientific` row stays pinned while Z0 lacks float
arithmetic, comparison and scientific formatting semantics. -/
theorem floatRenderScientific_missing_premise :
    (wallRowsSourceForms.any (fun r => decide (
      r.source = "python/src/zigolean_dumps.zig" ∧
      r.lineAnchor = "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch" ∧
      r.status = "wall")) = true) ∧
    (∀ (op : BinOp) (f g : UInt64),
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .mulWrap ∨
        op = .addWrap ∨ op = .subWrap ∨ op = .lt ∨ op = .le ∨
        op = .gt ∨ op = .ge) →
      evalBin op (.scalar (.f64 f)) (.scalar (.f64 g)) = .error .typeMismatch) ∧
    Zjson.ParserProof.FusedRefinement.gapFloatFormatting.gap = .floatFormatting := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro op f g h
    exact evalBin_f64_arith_cmp_typeMismatch op f g h
  · rfl

/-- The `dumps.floatFromInt` row stays pinned while Z0 lacks numeric
int-to-f64 conversion and float arithmetic or comparison semantics. -/
theorem floatFromInt_missing_premise :
    (wallRowsSourceForms.any (fun r => decide (
      r.source = "python/src/zigolean_dumps.zig" ∧
      r.lineAnchor = "@floatFromInt(m)" ∧ r.status = "wall")) = true) ∧
    (∀ (sgn : Bool) (w n : Nat),
      evalCast .ascribe .f64 (.scalar (.int sgn w n)) = .error .typeMismatch) ∧
    (∀ (op : BinOp) (f g : UInt64),
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .mulWrap ∨
        op = .addWrap ∨ op = .subWrap ∨ op = .lt ∨ op = .le ∨
        op = .gt ∨ op = .ge) →
      evalBin op (.scalar (.f64 f)) (.scalar (.f64 g)) = .error .typeMismatch) ∧
    Zjson.ParserProof.FusedRefinement.gapFloatArithmetic.gap = .floatArithmetic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro sgn w n
    exact (evalCast_ascribe_f64_int_typeMismatch sgn w n).1
  · intro op f g h
    exact evalBin_f64_arith_cmp_typeMismatch op f g h
  · rfl

/-- The `fused.stdImport` row stays pinned while the core resolver rejects
`@import` and Z0 has no std module semantics. -/
theorem stdImport_missing_premise :
    (wallRowsLayoutAbi.any (fun r => decide (
      r.source = "python/src/zigolean_fused_ext.zig" ∧
      r.lineAnchor = "const std = @import(\"std\");" ∧ r.status = "wall")) = true) ∧
    (∀ (constName : String) (tyOpt : Option Zjson.JsonSurface.Syntax.Ty)
      (sp : Zjson.Surface.Span) (path : String),
      Zjson.JsonSurface.Denote.scanConstInit constName tyOpt
        (.builtin sp .importModule (.importPath path)) =
      .error ⟨sp, .unsupportedBuiltin "@import"⟩) ∧
    Zjson.ParserProof.FusedRefinement.gapImportDirective.gap = .importDirective ∧
    Zjson.ParserProof.FusedRefinement.gapStdModule.gap = .stdModule := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro constName tyOpt sp path
    exact scanConstImport_rejected constName tyOpt sp path
  · rfl
  · rfl

end Zjson.Theory.ZigSubset.SourceClosure
