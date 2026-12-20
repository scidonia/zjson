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
ABI metadata forms are closed by `AbiExportClosure`.
-/
import Zjson.Theory.ZigSubset.Semantics
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.Walls.SourceForms
import Zjson.Theory.ZigSubset.SourceClosure.Walls.StdPointer
import Zjson.Theory.ZigSubset.SourceClosure.Walls.JsonSurface
import Zjson.Theory.ZigSubset.SourceClosure.Walls.ExternBuiltins
import Zjson.Theory.ZigSubset.SourceClosure.Walls.LayoutAbi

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
slice are encoded and denoted (`DecimalDigitCount.lean`); `StdPointerClosure` closes `@intFromPtr` and `@alignCast` with `Cursor.room` and `longDigits`, `StdMemOrderClosure` closes `std.mem.order` with `decimalWithin53` and `decimalWithin64`, `StdAlignStoreClosure` closes the aligned pointer store `storeWord`, `StdMathClosure` closes `std.math.maxInt`, and the sink `anytype`/`Ctx` rows are closed by `SinkEntryClosures`; `CompoundAssignClosure` closes the two pinned compound-assignment statements; `SliceForClosure` closes the shipped slice-for loop; `ValidUtf8CleanupClosure` closes the merged validUtf8 defer and optional-capture rows, `SinkStatusStoreClosure` closes the materializeInner status store row, `JsonSurfaceErrorFlowClosure` closes the errdefer and optional `catch null` rows; `SinkKeyCatchPointerClosure` closes the sink key catch-return row, `ValidUtf8FailSigClosure` closes the `Fail!bool` signature row, `InlineForClosure` closes the inline-for range loop, and `OwnerGrowClosure` closes the function-pointer `owner.grow` call; aggregator order across `Walls/` is exact. -/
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

/-- The wall manifest is non-empty. -/
theorem wallRows_nonempty : wallRows.length > 0 := by
  decide

/-- The wall manifest has 7 rows after the G1/G2 closures, the encoded
`hex4At`, `shortUtf8`, `specialMask`, `sink.hasNoncharByte`,
`sink.numGrammar`, `decimalDigitCount`, and `digitCount` source slices, the
comptime table initializers `token_end`, `hex_nibble`, `escape_table`, and
the fused `pow10` f64 table; the source-elaborated error-set declarations
`dom.Fail`, fused `ScanError`, and dumps `EncodeError`, and the source-derived
extern-struct layouts with comptime assertions `PyObject`, `S1Carry`, `S1Masks`,
`LoadsLimits`, and `LoadsError`; the fused extern declarations are source-encoded
as `ExternDecl`s in `ExternDecls` while their boundary semantics remain the
explicit `ExternOracle` wall; `SinkEntryClosures` closes the sink `anytype`/`Ctx`
rows, `StdPointerClosure` closes pointer/alignment rows, `StdAlignStoreClosure`/`StdMathClosure` close the aligned-store and `maxInt` rows; array `@splat` and
scalar pointer-field reads with compound field assignment are modeled and
witnessed; `CompoundAssignClosure` closes the two pinned wall-row compound-assignment statements, while containing shipped slices remain walled by other unmodeled forms.
`SliceForClosure` closes the shipped slice-for loop, so `wallRowsStdPointer` is empty; `AtomicClosure` closes the pinned `@atomicLoad`/`@atomicStore` forms; `AbiExportClosure` closes the `callconv(.c)` and `@export` ABI metadata rows; `ExternBuiltinsClosure` closes the pinned wall-row `@memset`/`@memcpy` call sites; `BufferBaseClosure` source-encodes and denotes `Buffer.base`; `BufferAppendClosure` closes the `Buffer.appendByte` room and ensure paths; `CompoundAssignClosure` closes the pointer-field compound-assignment rows; `BufferShortFloatClosure` closes `Buffer.appendShortFloat` and `MaterializeClosure` closes the fused `materialize` adapter; `ValidUtf8CleanupClosure` closes validUtf8 defer and optional-capture rows; `SinkStatusStoreClosure` closes the materializeInner status store row; `JsonSurfaceErrorFlowClosure` closes the errdefer and built catch-null rows; `StdAlignStoreClosure`/`StdMathClosure` close the aligned-store and `maxInt` rows; `StdFmtParseIntClosure` closes the keyFloatText base-10 `std.fmt.parseInt` row; the remaining float, import, CPython extern, and extern/CPython boundary rows remain exact. -/
theorem wallRows_length : wallRows.length = 7 := by
  decide

theorem remainingUnsupported_nonempty : remainingUnsupported.length > 0 := by
  decide

/-- Exact source spans for the seven Z0 wall rows, aligned 1:1 with `wallRows`
by `(source, lineAnchor)` and in manifest order. -/
def z0WallRowSpans : List WallRowSpan :=
  wallRowSpansSourceForms ++ wallRowSpansExternBuiltins ++ wallRowSpansLayoutAbi

/-- The per-row residual feature census for the Z0 wall manifest, in span
order. -/
def wallRowZ0Features : List (String × List String) :=
  wallRowFeaturesSourceForms ++ wallRowFeaturesExternBuiltins ++ wallRowFeaturesLayoutAbi

theorem z0WallRowSpans_cover :
    z0WallRowSpans.map (fun s => (s.source, s.lineAnchor)) =
      wallRows.map (fun r => (r.source, r.lineAnchor)) := by
  decide

theorem z0WallRowSpans_count : z0WallRowSpans.length = 7 := by
  decide

theorem z0WallRowSpans_fields :
    z0WallRowSpans.all (fun s => !s.symbol.isEmpty && !s.source.isEmpty &&
      !s.lineAnchor.isEmpty && decide (0 < s.startLine) &&
      decide (s.startLine ≤ s.endLine)) = true := by
  decide

theorem z0WallRowSpans_coordinates :
    z0WallRowSpans.map (fun s => (s.symbol, s.source, s.startLine, s.endLine)) =
      [("dumps.floatRenderScientific", "python/src/zigolean_dumps.zig", 274, 274),
       ("dumps.floatFromInt", "python/src/zigolean_dumps.zig", 518, 518),
       ("fused.leanllvm_json_utf8", "python/src/zigolean_fused_ext.zig", 56, 56),
       ("dumps.malloc", "python/src/zigolean_dumps.zig", 17, 17),
       ("fused.zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig", 64, 64),
       ("fused.stdImport", "python/src/zigolean_fused_ext.zig", 48, 48),
       ("dom.PyUnicode_New", "python/src/zigolean_dom.zig", 62, 62)] := by
  decide

theorem wallRowZ0Features_cover :
    (wallRowZ0Features.map Prod.fst) = z0WallRowSpans.map (fun s => s.symbol) := by
  decide

theorem wallRowZ0Features_count : wallRowZ0Features.length = 7 := by
  decide

theorem wallRowZ0Features_nonempty :
    wallRowZ0Features.all (fun p => decide (0 < p.2.length)) = true := by
  decide

theorem z0WallRow_witness_dumps_floatRenderScientific :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "dumps.floatRenderScientific"
        "python/src/zigolean_dumps.zig"
        "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
        274 274) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "dumps.floatRenderScientific"
        ["std-library-semantics", "std-fmt-float-render", "scientific-formatting",
         "std-scientific-render-gap", "std-shortest-decimal-gap",
         "f64-formatting-unmodeled", "f64-bit-pattern-only"]) = true := by
  decide

theorem z0WallRow_witness_dumps_floatFromInt :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "dumps.floatFromInt"
        "python/src/zigolean_dumps.zig" "@floatFromInt(m)" 518 518) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "dumps.floatFromInt"
        ["floatFromInt-builtin", "intFromFloat-builtin", "zig-primitive-lowering",
         "f64-arithmetic-comparison", "round-trip-scaling-check",
         "pow10-f64-table-index", "f64-short-form-gap",
         "f64-bit-pattern-only"]) = true := by
  decide

theorem z0WallRow_witness_fused_leanllvm_json_utf8 :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "fused.leanllvm_json_utf8"
        "python/src/zigolean_fused_ext.zig"
        "extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;"
        56 56) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "fused.leanllvm_json_utf8"
        ["extern-declaration-source-encoded", "extern-call-semantics",
         "externOracle-boundary", "llvm-utf8-helper", "x3-compiler-llvm"]) = true := by
  decide

theorem z0WallRow_witness_dumps_malloc :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "dumps.malloc"
        "python/src/zigolean_dumps.zig" "extern fn malloc(n: usize) ?*anyopaque;"
        17 17) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "dumps.malloc"
        ["extern-declaration-not-source-encoded", "malloc-call-semantics",
         "free-call-semantics", "allocator-semantics",
         "buffer-growth-allocation-boundary", "x5-libc-allocator"]) = true := by
  decide

theorem z0WallRow_witness_fused_zigolean_tiny_materialize :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "fused.zigolean_tiny_materialize"
        "python/src/zigolean_fused_ext.zig"
        "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;"
        64 64) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "fused.zigolean_tiny_materialize"
        ["extern-declaration-source-encoded", "extern-call-semantics",
         "externOracle-boundary", "cpython-object-builder-boundary",
         "x4-cpython-interpreter-abi"]) = true := by
  decide

theorem z0WallRow_witness_fused_stdImport :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "fused.stdImport"
        "python/src/zigolean_fused_ext.zig" "const std = @import(\"std\");" 48 48) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "fused.stdImport"
        ["import-directive", "cross-file-module-resolution",
         "compile-time-import-form", "std-library-semantics"]) = true := by
  decide

theorem z0WallRow_witness_dom_PyUnicode_New :
    z0WallRowSpans.any (fun s => wallRowSpanMatches s "dom.PyUnicode_New"
        "python/src/zigolean_dom.zig"
        "extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;"
        62 62) = true ∧
      wallRowZ0Features.any (fun p => z0FeatureRowMatches p "dom.PyUnicode_New"
        ["extern-declaration-not-source-encoded", "cpython-dom-extern-boundary",
         "PyUnicode_New-call-semantics", "compact-string-layout-external",
         "x4-cpython-interpreter-abi"]) = true := by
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
