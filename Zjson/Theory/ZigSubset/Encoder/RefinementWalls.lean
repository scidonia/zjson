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
operation lemmas; `EncoderFloatRealization` proves concrete `roundToInteger`).
`Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization` adds the exact
`float.zig` slice pins (including the Ryu helpers, tables and both 64-bit
backends), models `render`/`formatScientific`/`binaryToDecimal`, proves the
default-precision spelling, `0e0`/`-0e0`/special formatting, buffer fit,
`min_buffer_size`/64-byte fit, the Step-4 shortest-loop and tie control,
the positive-vm trailing-zero control, the finite binary64 decimal-exponent
bounds and special-exponent absence from the u64 endpoint range and the
binary64 exponent-field range, the normalized-exponent bound, the source
32-byte short-form bound, and the zero/negative-zero/below-`1e-9` short-form
observation matches. `EncoderFloatRyuTables` pins the exact Zig 0.17.1 binary64
tables and both `Backend64` computations, and `EncoderFloatRyuShape` proves
both concrete backend shapes including the Step-3 trailing-endpoint lower bounds
(with shortest-loop `vm` preservation yielding trailing-loop control). Its residual
`ZigFloatRealizationWall` and `floatRealizationResidualGaps` (four rows) name
what remains: interval/round-trip/shortest-decimal correctness, X3 lowering to IEEE binary64 matching `Float.Model`, Lean `Float.round` opacity, and the remaining integral/candidate-search short-form observations; the at-least-`1e15` short-form observation is proved under `FloatPrimitiveWall` by `zigShortObsFromOps_atLeastMax_matches` in `EncoderFloatShortObs`. Source control flow and byte output remain pinned and denoted in `EncoderFloatKeySource`, `EncoderFloatSearchSource` and `EncoderFloatSource`.
The adapter traversal branch tree and container-copy capability branch are
pinned and denoted over abstract CPython observations in
`Zjson.CPython.AdapterTraversalSource` and
`Zjson.CPython.ContainerCapabilitySource`; the CPython 3.12 x86-64 ABI,
interpreter call semantics and Zig compiler lowering remain the external
X3/X4 boundary stated in those modules, not a source-form row.  The
member-descriptor resolver `resolveSlotOffset`, the sorted-item emitter
`encodeSortedItems`, the pair-snapshot options/sort/indent emitter
`encodeDictPairsWithOptions` and the sorted-dict collection/emission dispatch
`encodeSortedDict` are now pinned and proved in `EncoderSlotResolverSource`,
`EncoderSortedItemsSource`, `EncoderSortedPairsSource` and
`EncoderSortedDictSource`; the `std.mem.sort` call is modeled by the proved
stable insertion sort `sortItemsSpec` over the pinned comparator, with
permutation, sortedness, and stability theorems.  Schema revalidation, the MRO
attribute probe, the slots-dataclass encoder and its leading dispatch,
`DictPairSnapshot` with the full `encodeDictAt` pair-snapshot and indent-only
branches, the `writeItemCursor` hot-type branch and the ordered-unicode fast
path are pinned and proved in `EncoderSchemaSource`, `EncoderSlotsSource`,
`EncoderDictSnapshotSource`, `EncoderWriteItemHotSource` and
`EncoderSortedUnicodeSource` respectively.  Legacy comments in
`Zjson.CPython.AdapterTraversalSource` and
`Zjson.CPython.ContainerCapabilitySource` still describe some removed branches
as R8 walls; this manifest and the new proof modules supersede those comments.
The volatile
`writeSpaces` slice, the `incRefFast`/`decRefFast` word steps, the
compact/indented entry writers, the indented array-item loop, the pair-snapshot
dictionary loop and the unaligned/`@ctz` `sliceLessThan` helper are now pinned
and proved in `EncoderSpacesSource`, `CPython.EncoderRefcountSource`,
`EncoderEntrySource` and `SliceLessThanSource` respectively.
`putNewlineIndentM`/`putNewlineIndent_spec` follow the shipped one-refill
writer; no row is a theorem assumption.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderEntrySource
import Zjson.Theory.ZigSubset.Encoder.SliceLessThanSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSlotResolverSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedItemsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedPairsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedDictSource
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
      reason := "statement wall (not proved): EncoderFloatBoundary.FloatRendererWall/FloatPrimitiveWall and floatRealizationGaps, refined by EncoderFloatRealization.ZigFloatRealizationWall and floatRealizationResidualGaps. Proved in EncoderFloatRealization: pinned float.zig slices, exact formatScientific grammar and 0e0/-0e0/special/zero forms, default-precision scientific spelling, buffer fit, unconditional Step-4 shortest-loop and tie control, positive-vm trailing-zero control from Step-3 endpoint positivity and shortest-loop vm preservation, finite binary64 decimal-exponent bounds and special-exponent absence from the u64 endpoint range and the binary64 exponent-field range, normalized-exponent bound from the mantissa bound, the concrete roundToInteger realization over the Lean primitive record, the Float/Model IEEE exponent-field absence of 2047, the source short-form 32-byte bound, and the zero/negative-zero/below-1e-9 short-form observation matches. Proved in EncoderFloatRyuTables and EncoderFloatRyuShape: exact Zig 0.17.1 binary64 tables, both Backend64 computePow5/computeInvPow5/mulShift64 models with floor-scaling identity, and both concrete backend shapes including the table lower bounds giving positive Step-3 trailing-flagged vm endpoints. Proved in EncoderFloatRyuInterval and EncoderFloatShortObs: the selected mantissa bound below 100000000000000000 for both concrete backends and, under FloatPrimitiveWall, the at-least-1e15 short-form observation match. Remaining named residuals: C1 Ryu interval/round-trip/shortest-decimal predicates in EncoderFloatRyuResidual with the minimum-normal mmShift mismatch witness; X3 lowering as ZigF64OperationLowering with Lean witness zigF64Lowering_lean and zigF64Lowering_boundary_witness; Lean Float.round opacity as FloatRoundLargeIntegralIdentity; short-form candidate/no-form arithmetic as FloatShortScaledFinite, FloatShortCandidateSelection, FloatShortCandidateCompleteness, FloatShortSourceHitConverse, FloatShortIntegerMatchCompleteness, FloatShortOpsIntegerMatchBridge ops and FloatShortOpsCandidateBridge ops (FloatShortCandidateIntegrality as the source-hit converse ingredient), while the integer short-form range clause is proved unconditionally under FloatPrimitiveWall by EncoderFloatShortResidual.zigShortObsFromOps_integer_matches_of_wall_range. Source control flow and bytes remain pinned and denoted in EncoderFloatKeySource, EncoderFloatSearchSource and EncoderFloatSource"
    }
  ]

/-- Every row has a nonempty source, anchor, status and reason. -/
theorem r8Walls_fields :
    r8Walls.all (fun r => !r.source.isEmpty && !r.lineAnchor.isEmpty &&
      !r.status.isEmpty && !r.reason.isEmpty) = true := by decide +kernel

/-- The manifest carries only the exact remaining float-renderer wall. -/
theorem r8Walls_length : r8Walls.length = 1 := by decide

def r8WallSources : List String :=
  ["python/src/zigolean_dumps.zig"]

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
