/-
Exact wall manifest for the shipped encoder/parser slices. Each row names one
source form outside the Z0/JsonSurface denotation with its working-file anchor
and reason. `SourceClosure.Checks` checks every anchor in the working tree and
fails elaboration if one is absent. No wall row is a theorem assumption. The
`specialMask`, `sink.hasNoncharByte`, `sink.numGrammar` and fused `shortUtf8`
slices are now source-encoded and denoted (`SpecialMask.lean`,
`HasNonchar.lean`, `NumGrammar.lean`, `ShortUtf8.lean`); the shipped
error-set declarations `dom.Fail`, fused `ScanError`, and dumps `EncodeError`
are source-pinned and elaborated (`ErrorSets.lean`); `@reduce(.Or, …)` on
unsigned vectors and array `@splat` are modeled (`ReduceOr.lean`,
`Features.lean`), and scalar pointer-field reads with compound field
assignment are modeled and witnessed (`Features.lean`). Array `@splat` is
closed through the comptime table-initializer model (`ComptimeTables.lean`);
the two pinned compound-assignment statements are closed by
`CompoundAssignClosure`; the containing shipped slices still use other unmodeled forms; no `.simdVector` row remains,
and vector `@ctz`/`@clz` remain unmodeled. The `callconv(.c)` and `@export`
ABI metadata forms are closed by `AbiExportClosure`. The four X3-X5
external-boundary rows (`fused.leanllvm_json_utf8`, `dumps.malloc`,
`fused.zigolean_tiny_materialize`, `dom.PyUnicode_New`) are discharged by
kernel-checked theorems in `ExternalBoundaryDischarge.lean` and removed from
the manifest; the three former rows (`dumps.floatRenderScientific`,
`dumps.floatFromInt`, `fused.stdImport`) are retired and discharged at the
named X3 boundary in `FloatExternalDischarges.lean` and removed from the
manifest. Reusable Z0 rejection lemmas remain in `RetainedSourceGaps.lean`.
-/
import Zjson.Theory.ZigSubset.Semantics
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.Walls.SourceForms
import Zjson.Theory.ZigSubset.SourceClosure.Walls.StdPointer
import Zjson.Theory.ZigSubset.SourceClosure.Walls.JsonSurface
import Zjson.Theory.ZigSubset.SourceClosure.Walls.ExternBuiltins
import Zjson.Theory.ZigSubset.SourceClosure.Walls.LayoutAbi
import Zjson.Theory.ZigSubset.SourceClosure.Walls.ExternalBoundaryDischarge
import Zjson.Theory.ZigSubset.SourceClosure.Walls.RetainedSourceGaps

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

/-- The exact wall/extension-disposition manifest for the remaining source
forms outside the Z0 source encoding and denotation.

G1 (unsigned bitwise in `Options.fromBits`) and G2 (scalar `u64` globals) are
no longer wall rows: `Encoded.lean` parses the pinned source slices, encodes
them into Z0 `Program`s, and proves their denotation. Z0 also admits `f64`
scalar globals (witnessed in `Encoded.lean`) and the fused `pow10` f64 table
initializer (source-encoded in `SourceFormsClosures.lean`), while f64 arithmetic
and formatting remain unsupported. The `token_end`, `hex_nibble` and `escape_table` `blk:` table
initializers are source-encoded and executed by the comptime initializer
model (`ComptimeTables.lean`), so the G3 comptime-block rows, the array
`@splat` row and the labelled-block row are no longer walls. The shipped
`Hex4`/`hex4At` slice is now source-encoded and denoted (`Hex4.lean`), so its
`@as(*align(1) const u32, @ptrCast(p)).*` load is no longer a wall row; the scalar `@clz` builtin and `decimalDigitCount`
slice are encoded and denoted (`DecimalDigitCount.lean`); `StdPointerClosure` closes `@intFromPtr` and `@alignCast` with `Cursor.room` and `longDigits`, `StdMemOrderClosure` closes `std.mem.order` with `decimalWithin53` and `decimalWithin64`, `StdAlignStoreClosure` closes the aligned pointer store `storeWord`, `StdMathClosure` closes `std.math.maxInt`, and the sink `anytype`/`Ctx` rows are closed by `SinkEntryClosures`; `CompoundAssignClosure` closes the two pinned compound-assignment statements; `SliceForClosure` closes the shipped slice-for loop; `ValidUtf8CleanupClosure` closes the merged validUtf8 defer and optional-capture rows, `SinkStatusStoreClosure` closes the materializeInner status store row, `JsonSurfaceErrorFlowClosure` closes the errdefer and optional `catch null` rows; `SinkKeyCatchPointerClosure` closes the sink key catch-return row, `ValidUtf8FailSigClosure` closes the `Fail!bool` signature row, `InlineForClosure` closes the inline-for range loop, and `OwnerGrowClosure` closes the function-pointer `owner.grow` call; aggregator order across `Walls/` is exact. The four X3-X5 external-boundary rows (`fused.leanllvm_json_utf8`, `dumps.malloc`, `fused.zigolean_tiny_materialize`, `dom.PyUnicode_New`) are discharged in `ExternalBoundaryDischarge.lean` and removed; the three former float/import rows (`dumps.floatRenderScientific`, `dumps.floatFromInt`, `fused.stdImport`) are retired and discharged at the named X3 boundary in `FloatExternalDischarges.lean`, and the reusable rejection lemmas remain in `RetainedSourceGaps.lean`. The wall manifest is therefore empty. -/
def wallRows : List WallRow :=
  wallRowsSourceForms ++
    wallRowsStdPointer ++
    wallRowsJsonSurface ++
    wallRowsExternBuiltins ++
    wallRowsLayoutAbi

/-- Unsupported forms still recorded outside the wall anchors: f64 arithmetic,
comparison and formatting; signed bitwise and division/remainder; SIMD forms
beyond the admitted lane-wise vector subset (including indexed vector-pointer
loads and vector stores), std.*, externs, pointer/nested/runtime aggregate
layouts beyond the modeled extern-struct leaf fields, volatile access and
atomics beyond @atomicLoad/@atomicStore, and computed table initializers. -/
def remainingUnsupported : List String :=
  [ "f64 arithmetic, comparison, formatting and non-table f64 literal initializers (f64 scalar globals and the fused pow10 table are admitted as bit patterns)",
    "signed bitwise operators, division/remainder, and arithmetic forms outside the admitted unsigned arithmetic and scalar-pointer addition subset",
    "SIMD forms beyond the admitted lane-wise vector subset (indexed vector-pointer loads, vector memory stores, vector reductions other than @reduce(.Or, …) on unsigned vectors, vector arithmetic, and bitCast other than boolean-vector to same-width unsigned integer), vector @ctz/@clz",
    "std.* library semantics, @import, variadic externs and C calling conventions beyond the modeled callconv(.c) export metadata",
    "method dispatch beyond supplied-signature receiver-first lowering and function-pointer field calls to non-admitted signatures; pointer fields whose pointee is a non-empty struct or opaque type, nested-aggregate layouts, general labelled blocks and runtime aggregate layout",
    "volatile access, atomics beyond @atomicLoad/@atomicStore, anytype/comptime type generics, and computed table initializers outside the admitted table-initializer subset" ]

/-- The wall manifest is empty. -/
theorem wallRows_empty : wallRows = [] := by
  rfl

/-- The Z0 wall manifest is empty (0 rows): the three former rows
(`dumps.floatRenderScientific`, `dumps.floatFromInt`, `fused.stdImport`) are
retired and discharged at the named X3 boundary in
`FloatExternalDischarges.lean` (`dumps_floatRenderScientific_x3_discharge`,
`dumps_floatFromInt_x3_discharge`, `fused_stdImport_x3_discharge`, and
`z0ExternalDischarge_witnesses`), not removed by assertion.  Every earlier G1/
G2, comptime-table, error-set, extern-declaration, pointer/alignment,
atomic, ABI, extern-builtin, buffer, validUtf8 and sink closure remains
recorded in its module. -/
theorem wallRows_length : wallRows.length = 0 := by
  decide

theorem remainingUnsupported_nonempty : remainingUnsupported.length > 0 := by
  decide

/-- Source spans for the Z0 wall rows, aligned 1:1 with `wallRows` by
`(source, lineAnchor)` and in manifest order.  The manifest is empty, so this
span list is empty; the three retired row anchors are checked by the
discharge module `FloatExternalDischarges.lean`. -/
def z0WallRowSpans : List WallRowSpan :=
  wallRowSpansSourceForms ++ wallRowSpansExternBuiltins ++ wallRowSpansLayoutAbi

theorem z0WallRowSpans_empty : z0WallRowSpans = [] := by
  rfl

/-- The per-row residual feature census for the Z0 wall manifest, in span
order. -/
def wallRowZ0Features : List (String × List String) :=
  wallRowFeaturesSourceForms ++ wallRowFeaturesExternBuiltins ++ wallRowFeaturesLayoutAbi

theorem z0WallRowSpans_cover :
    z0WallRowSpans.map (fun s => (s.source, s.lineAnchor)) =
      wallRows.map (fun r => (r.source, r.lineAnchor)) := by
  rfl

theorem z0WallRowSpans_count : z0WallRowSpans.length = 0 := by
  decide

theorem z0WallRowSpans_fields :
    z0WallRowSpans.all (fun s => !s.symbol.isEmpty && !s.source.isEmpty &&
      !s.lineAnchor.isEmpty && decide (0 < s.startLine) &&
      decide (s.startLine ≤ s.endLine)) = true := by
  decide

theorem z0WallRowSpans_coordinates :
    z0WallRowSpans.map (fun s => (s.symbol, s.source, s.startLine, s.endLine)) =
      [] := by
  rfl

theorem wallRowZ0Features_empty : wallRowZ0Features = [] := by
  rfl

theorem wallRowZ0Features_cover :
    (wallRowZ0Features.map Prod.fst) = z0WallRowSpans.map (fun s => s.symbol) := by
  rfl

theorem wallRowZ0Features_count : wallRowZ0Features.length = 0 := by
  decide

private def findAnchorLineFrom? (lines : List String) (lineAnchor : String)
    (lineNo : Nat) : Option Nat :=
  match lines with
  | [] => none
  | line :: rest =>
      if lineAnchor.length > 0 && (line.splitOn lineAnchor).length > 1 then
        some lineNo
      else
        findAnchorLineFrom? rest lineAnchor (lineNo + 1)

private def findAnchorLine? (src lineAnchor : String) : Option Nat :=
  findAnchorLineFrom? (src.splitOn "\n") lineAnchor 1

-- Every Z0 span anchor occurs verbatim at a line within its recorded range.
#eval do
  for s in z0WallRowSpans do
    let src ← IO.FS.readFile s.source
    if s.symbol.isEmpty || s.source.isEmpty || s.lineAnchor.isEmpty ||
        s.startLine == 0 || s.endLine < s.startLine then
      throw (IO.userError
        s!"Z0 wall span field/range mismatch: {s.symbol} in {s.source}")
    match findAnchorLine? src s.lineAnchor with
    | none =>
        throw (IO.userError
          s!"Z0 wall span anchor missing: {s.source} :: {s.lineAnchor} (expected lines {s.startLine}-{s.endLine})")
    | some lineNo =>
        if lineNo < s.startLine || lineNo > s.endLine then
          throw (IO.userError
            s!"Z0 wall span anchor out of range: {s.symbol} in {s.source} at line {lineNo}, expected {s.startLine}-{s.endLine}")
  IO.println s!"Z0 wall span range check: {z0WallRowSpans.length} rows, all fields valid and anchors within recorded ranges"

end Zjson.Theory.ZigSubset.SourceClosure
