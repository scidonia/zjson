/-
R8 remaining-wall manifest, supplementing `SourceClosure.wallRows`.

The source-refinement theorems landed for the shipped integer, string, escape,
cursor, buffer, guard and option-bit slices, the decimal text range checks and
receiver methods `open`/`intMagnitude`/`intDecimal`/`stringValue` in
`DecimalTextSource` and `EncoderMethodsSource`, the remaining non-float
receiver methods (`deinit`, `top`, `close`, the bracket writers, `nullValue`,
`boolValue`) and the cursor newline/bracket writers in `EncoderTailSource`, the
pinned `optionFromObject` branch trace, the pinned snapshot
capture/release source loop denotations and refinement, in
`Zjson.CPython.AdapterRefinement`, the pinned `unicodeSpan` /
`longTag` / `longDigits` byte-memory and alignment denotations in
`Zjson.CPython.LayoutSource`, the `pow10_f64` table and `Encoder` declaration
denotations plus `appendShortFloat`/`floatValue`/`putFloat` control and
renderer-policy refinements in `EncoderFloatSource`, the pinned key-text
reformatting denotation and refinement in `EncoderFloatKeySource`, the pinned
short-form search and integer-rounding branch denotations in
`EncoderFloatSearchSource`, the source-level `copyBytes` block loop denotation
in `Encoder.CopySource`, the source-level `encodeInt`/`encodeScalar` layout
dispatch, `encodeIntSlow` and `unicodeSpanUncached` wrapper, `raiseEncodeError`
table and `encodeDocument` retry-control denotation in
`Zjson.CPython.AdapterSource`, the CPython entry `pyDumps` and `typeName`
pins plus the six call-boundary closure theorems in
`Zjson.CPython.AdapterEntryClosure`, the layout-probe and adapter-type-fetch
models in `Zjson.CPython.ProbeSource`, the direct bytes-sink probe and
ownership transitions in `Zjson.CPython.SinkSource`, the split/combined/slow
`DictWalker` gate and traversal in `Zjson.CPython.DictWalkSource`, and the adapter-kind object-key dispatch in
`Zjson.CPython.KeyBodySource`, the adapter traversal branch denotations
over abstract CPython observations in
`Zjson.CPython.AdapterTraversalSource`, the capability classification,
container snapshot/release and retry linkage in
`Zjson.CPython.ContainerCapabilitySource`, and the capstone in
`Zjson.CPython.ShippedEncoderClosure`, do not
cover the forms below.  Each row pins a source form that is still outside the
Z0 source denotation or outside the repository's CPython model, with its
working-file anchor and the reason.  `#eval` checks every anchor against the
working files.  No row is a theorem assumption.  The modules named above each
state the CPython, allocator and compiler boundary their abstract observations
leave external; the rows below are the forms still left unrefined.

`python/src/zigolean_dumps.zig`: the float-renderer row is a statement wall,
not a proved theorem. `Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary`
states the unproved `FloatRendererWall` over `ZigFloatSourceFunctions` and
`FloatPrimitiveWall` over `FloatPrimitiveOps`, and its `floatRealizationGaps`
names the missing facts and sources: the Zig 0.17.1
`lib/zig/std/fmt/float.zig` (sha256
`f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c`) `render`
lines 55-80, `formatScientific` lines 195-259 and `binaryToDecimal` lines
361-496, and the concrete IEEE-754 f64 primitives behind `roundToInteger` and
`writeShortFloat` (Lean `Float.round` is opaque, `Float.Model` has no
operation lemmas, and `FloatGlue` supplies only its five facts).
`Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization` adds the exact
`float.zig` slice pins (including the Ryu helpers, tables and both 64-bit
backends), models `render`/`formatScientific`/`binaryToDecimal`, proves the
default-precision spelling and `0e0`/`-0e0`/special formatting,
`min_buffer_size`/64-byte fit, the Step-4 shortest/trailing-zero/tie control,
and the `roundToInteger`/`writeShortFloat` source-composition equality over a
total primitive wall; the Step-4 control is proved for terminating
positive-`vm` runs. Its residual `ZigFloatRealizationWall` and
`floatRealizationResidualGaps` name exactly what remains: pinned Ryu table
data and interval/round-trip correctness, the trailing-loop positive-`vm`
invariant, X3 f64 literal/operation lowering to IEEE binary64 matching
`Float.Model`, Lean `Float.round` opacity, finite bit-field decode, and the
concrete integer-conversion short-form observation bridge. Source control flow and byte output remain pinned and denoted in
`EncoderFloatKeySource`, `EncoderFloatSearchSource` and `EncoderFloatSource`.
The adapter traversal branch tree and container-copy capability branch are
pinned and denoted over abstract CPython observations in
`Zjson.CPython.AdapterTraversalSource` and
`Zjson.CPython.ContainerCapabilitySource`; the CPython 3.12 x86-64 ABI,
interpreter call semantics and Zig compiler lowering remain the external
X3/X4 boundary stated in those modules, not a source-form row.  The new
encoder helpers and branches outside those abstract observations are explicit
rows in `r8Walls`: volatile `writeSpaces`, unaligned/`@ctz` `sliceLessThan`,
schema revalidation, slot resolver/`encodeSlotsDataclassAt`, fast refcount
helpers, `DictPairSnapshot` and pair/sorted emitters, the indent-only dict
fast path, the hot-type cursor path, and the indented/compact entry helpers.
`putNewlineIndentM`/`putNewlineIndent_spec` follow the shipped one-refill
writer; no row is a theorem assumption.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Theory.ZigSubset.SourceClosure

/-- The R8 remaining-wall manifest. -/
def r8Walls : List WallRow :=
  [ -- Concrete scientific renderer and f64 primitive realization boundary.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "try self.appendBytes(text);"
      status := "wall"
      reason := "statement wall (not proved): EncoderFloatBoundary.FloatRendererWall/FloatPrimitiveWall and floatRealizationGaps, refined by EncoderFloatRealization.ZigFloatRealizationWall and floatRealizationResidualGaps. Proved in EncoderFloatRealization: pinned float.zig slices, default-precision scientific spelling and 0e0/-0e0/special bytes, buffer fit, positive-vm Step-4 shortest/trailing-zero/tie control, and roundToInteger/writeShortFloat source composition over the total primitive wall. Remaining named gaps: pinned Ryu 64-bit table data lines 765-1176, interval containment/DecimalModel/shortest roundtrip, trailing-loop vm-positive invariant at lines 476-486, X3 f64 literal/operation lowering to IEEE binary64 matching Float.Model, Lean Float.round opacity at Float.lean line 525, finite bit-field decode, and the concrete integer-conversion short-form observation bridge. Source control flow and bytes remain pinned and denoted in EncoderFloatKeySource, EncoderFloatSearchSource and EncoderFloatSource"
    },
    { kind := .simdVector
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub inline fn writeSpaces(p: [*]u8, count: usize) void {"
      status := "wall"
      reason := "wall: writeSpaces writes 16-byte volatile SIMD blocks; short branches write at most 48 bytes total and longer runs round up to a 16-byte multiple, writing at most 15 bytes beyond count; putNewlineIndent_spec models only the exact newline-plus-width byte prefix under the width+64 slack, not the padded overrun/store lowering." },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub inline fn sliceLessThan(a: []const u8, b: []const u8) bool {"
      status := "wall"
      reason := "wall: sliceLessThan uses overlapping unaligned u64/u32/u16 loads and @ctz to emulate std.mem.order; byte-wise lexicographic equivalence for the unaligned/ctz lowering is not modeled in Z0." },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn typeCacheSchemaValid(cache: *TypeCache, ty: *PyTypeObject) bool {"
      status := "wall"
      reason := "wall: conditional schema revalidation over CPython type/field/MRO dict versions and PyType_IsSubtype is outside the abstract AdapterTraversal/ContainerCapability observations; the source branch is pinned but not modeled." },
    { kind := .pointerFieldWrite
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn resolveSlotOffset(ty: *PyTypeObject, name: *PyObject) ?usize {"
      status := "wall"
      reason := "wall: T_OBJECT_EX member descriptor layout resolution (exact PyMemberDescr_Type, d_type compatibility, member offset/flags at raw CPython 3.12 offsets) is outside the abstract slot/traversal model." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn typeMroHasAttr(ty: *PyTypeObject, name: [*:0]const u8) bool {"
      status := "wall"
      reason := "wall: MRO/type-dict attribute probe used by dataclass classification is outside the abstract adapter observations." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeSlotsDataclassAt("
      status := "wall"
      reason := "wall: slots-dataclass capture/canonical-order encoder (direct slot reads, Py_IncRef/Py_DecRef pair ownership, indent/sort variants) is not represented in DataclassAtObs, which denotes the __dict__/temporary-dict fallback." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "return encodeSlotsDataclassAt(mode, ctx, c, obj);"
      status := "wall"
      reason := "wall: the leading ctx.type_cache.dataclass_slots branch in encodeDataclassAt is pinned in sourceText but outside DataclassAtObs and encodeDataclassAtSource." },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn incRefFast(op: *PyObject) void {"
      status := "wall"
      reason := "wall: incRefFast mirrors CPython 3.12 x86-64 low-32-bit saturating Py_INCREF; the abstract Heap.incRef model does not distinguish immortal/saturated count encodings." },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn decRefFast(op: *PyObject) void {"
      status := "wall"
      reason := "wall: decRefFast mirrors CPython 3.12 x86-64 immortal check and final-release delegation to Py_DecRef; the abstract Heap.decRef model does not encode the raw refcount word layout." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "const DictPairSnapshot = struct {"
      status := "wall"
      reason := "wall: DictPairSnapshot stack/heap pair capture, key-name ownership and finalizer-capable decrement behavior is outside the DictAtObs snapshot abstraction (which models PyDict_Copy)." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeSortedItems("
      status := "wall"
      reason := "wall: sorted-item emission loop over collected key/value pairs is outside the abstract DictAt/body observations." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn encodeDictPairs("
      status := "wall"
      reason := "wall: pair-snapshot dict emitter is outside the abstract DictAt body-selection model." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeDictPairsWithOptions("
      status := "wall"
      reason := "wall: pair-snapshot options/sort/indent dict emitter is outside the abstract DictAt body-selection model." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "var pair_snap: DictPairSnapshot = undefined;"
      status := "wall"
      reason := "wall: the DictPairSnapshot branch in encodeDictAt (lazy pair capture, collection fallback and decrement) is pinned in encodeDictAtSourceText but not represented in encodeDictAtSource's PyDict_Copy abstraction." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "if (ctx.enc.opts.indent_2 and !ctx.enc.opts.sort_keys and !ctx.enc.opts.non_str_keys) {"
      status := "wall"
      reason := "wall: the indent-only fast path in encodeDictAt is outside the abstract dictAtBody options/plain selection." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "if (t_addr == ctx.hot_ty_addr and t != null) {"
      status := "wall"
      reason := "wall: the hot-type/schema-validation path in writeItemCursor is pinned in writeItemCursorSourceText but omitted from WriteItemObs and writeItemCursorSource." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeSortedUnicodeOrdered("
      status := "wall"
      reason := "wall: ordered-unicode sorted-dict pre-scan/emission fast path is outside the abstract DictAt options/plain body model." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeSortedDict(ctx: *EncodeCtx, obj: *PyObject, c: *json_encode.Cursor) EncodeFailure!void {"
      status := "wall"
      reason := "wall: sorted-dict collection, comparator and emission dispatch is outside the abstract DictAt body model." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn writeIndentedList("
      status := "wall"
      reason := "wall: pretty/indented array body loop and writeSpaces composition is outside the abstract ArrayAt body selection (alloc/indent/close outcomes are modeled at the observation boundary)." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn encodeEntryTextCompact("
      status := "wall"
      reason := "wall: compact entry writer key/value dispatch and cursor writes are outside the abstract DictAt body model." },
    { kind := .methodReceiver
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn encodeEntryTextIndented("
      status := "wall"
      reason := "wall: indented entry writer key/value dispatch and cursor writes are outside the abstract DictAt body model." }
  ]

/-- Every row has a nonempty source, anchor, status and reason. -/
theorem r8Walls_fields :
    r8Walls.all (fun r => !r.source.isEmpty && !r.lineAnchor.isEmpty &&
      !r.status.isEmpty && !r.reason.isEmpty) = true := by decide +kernel

/-- The manifest carries the float-renderer wall and the exact new encoder/branch walls. -/
theorem r8Walls_length : r8Walls.length = 22 := by decide

def r8WallSources : List String :=
  ["python/src/zigolean_dumps.zig", "python/src/zigolean_json_ext.zig"]

def r8AnchorsPresent (dumps ext : String) : Bool :=
  r8Walls.all (fun r =>
    r.lineAnchor.length > 0 &&
      (if r.source == "python/src/zigolean_dumps.zig" then
        (dumps.splitOn r.lineAnchor).length > 1
       else if r.source == "python/src/zigolean_json_ext.zig" then
        (ext.splitOn r.lineAnchor).length > 1
       else false))

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  let ext ← IO.FS.readFile "python/src/zigolean_json_ext.zig"
  if r8AnchorsPresent dumps ext then
    IO.println s!"R8 remaining walls: {r8Walls.length} rows, all anchors present"
  else
    let missing := r8Walls.filter (fun (r : WallRow) =>
      r.lineAnchor.length == 0 ||
        (if r.source == "python/src/zigolean_dumps.zig" then
          (dumps.splitOn r.lineAnchor).length <= 1
         else if r.source == "python/src/zigolean_json_ext.zig" then
          (ext.splitOn r.lineAnchor).length <= 1
         else true))
    throw (IO.userError s!"R8 wall anchors missing: {missing.length} rows")

#print axioms r8Walls_fields
#print axioms r8Walls_length
#print axioms r8AnchorsPresent

end Zjson.Theory.ZigSubset.Encoder
