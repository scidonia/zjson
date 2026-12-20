/-
Exact source-representation walls for the shipped builder, input and parser
entry points.

Each row names one shipped source feature outside the admitted source model,
with the repository-relative file, exact line anchor and line range.  The
`#eval` check below reads every file at elaboration time and fails elaboration
if an anchor is absent or lies outside the recorded range.

The `utf8SeqLen`, `utf8SeqCp` and `unicodeWidth` slices are no longer wall
rows: `SourceClosure.BuilderScalars` source-encodes and denotes them from the
pinned `python/src/zigolean_dom.zig` slices.  Seven builder constructor and
helper rows with exact pins and denotations in `BuilderSourceContracts`
(`newUnsigned`/`newSigned`/`newFloat`, `newEmptyList`/`newEmptyDict`,
`utf8Step` and `DocView.deinit`) are closed and removed from this manifest.
The refcount-lane rows (`retainCached`, `newNone`, `newTrue`, `newFalse`) are
also closed: `RefcountLane` relates the pinned low-32-bit lane add, alias cast,
conditional store and immortal saturation to `Invocation.retainCachedModel`
and carries `Invocation.MultiSafe` through the singleton wrappers.
The builder source contracts close six more rows and remove them from this
manifest: `utf8StepStrict` and `scanUtf8Body` (strict UTF-8 step and body-scan
denotations and span-read safety in `Utf8Strict`), `newListFromRefs`
(`ListOwnership`), `newDictFromRefs` (`DictOwnership`), and
`Fused.releaseRange`/`Fused.finishValue` (`FusedSourceContracts`, over
`ReleaseInline`), each pinned in `BuilderSourceContracts`.
`newAsciiString`, `newUnicodeKnown`, `newUnicodeFromCodes` and the Fused
control rows `init`, `cacheUsable`, `begin`, `beginArray`, `buildList` and
`buildDict` are now closed by exact pins and source-level contracts in
`UnicodeSourceContracts` and `FusedControlContracts`. The Fused key-cache
rows `findKey`, `rememberKey` and `keyCache` are closed by exact pins and
source-level contracts over `KeyCacheState` and the local allocator in
`FusedCacheContracts`. The six `zigolean_json_ext.zig` rows (`Py_buffer`,
`raiseFusedFailure`, `isSubtype`, `docView`, `fusedLoads`,
`zigolean_fused_materialize`) are closed by exact source pins, derived layout,
branch denotations and memory/reference/ownership contracts in
`JsonExtSourceContracts` (conditional on the explicit `InputOps.Admissible` and
`FusedLoadsOps` source-operation boundaries). `FusedExtSourceContracts` records
the conditional ABI and guarded call contract for `zigolean_tiny_materialize`
over `TinyMaterializeOps.Admissible`; that extern row remains in
`BuilderSourceWalls/FusedExt.lean` because the shipped `zigolean_tiny_ext.zig`
builder body has no residual source row in the parser wall manifest. The
shipped `materializeInner` body remains in the parser wall manifest, and these
contracts do not supply an unconditional M1 source-semantics theorem for it.
`Fused.end` and `Fused.deinit` are closed by exact pins and source-level contracts
and witnesses in `FusedDomEndContracts` and `FusedDomDeinitContracts`.  The three
builder byte-conversion rows `newBigInt`, `newFloatLexeme` and `newUtf8String`
are closed by exact source pins, source-level byte contracts, oracle/image
provenance and concrete M1-backed witnesses in `BuilderByteSourceContracts`;
`KeyCache` is closed by exact source pins, the supplied x86-64 declaration
layout fact, the document-relative pointer codec, the byte-level slot/scalar
validity model, the layout-level allocation/findKey/rememberKey/deinit
simulations and concrete M1 witnesses in `KeyCacheClosure`;
`zigolean_tiny_materialize` is the remaining 1 wall row.  The rows below name
the remaining missing source features; the `builderInputWallZ0Features` census
lists only the features those rows require (same exclusions as the C1d feature forms).
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types
import Zjson.MemoryBridge.BuilderSourceWalls.DomConstructors
import Zjson.MemoryBridge.BuilderSourceWalls.DomFused
import Zjson.MemoryBridge.BuilderSourceWalls.JsonExt
import Zjson.MemoryBridge.BuilderSourceWalls.FusedExt

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.MemoryBridge

/-- The builder/input source wall manifest, in exact base order across the
per-family modules under `BuilderSourceWalls/`. -/
def builderInputWalls : List BuilderSourceWall :=
  builderInputWallsDomConstructors ++
    builderInputWallsDomFused ++
    builderInputWallsJsonExt ++
    builderInputWallsFusedExt

/-- The builder/input source wall rows closed after R4c by the refcount-lane
source contracts in `RefcountLane`. -/
def closedBuilderSourceWalls : List String :=
  ["retainCached", "newNone", "newTrue", "newFalse"]

theorem closedBuilderSourceWalls_count :
    closedBuilderSourceWalls.length = 4 := by decide

/-- The six shipped builder source rows closed by the source contracts in
`Utf8Strict`, `ListOwnership`, `DictOwnership`, `ReleaseInline` and
`FusedSourceContracts`. -/
def closedBuilderOwnershipWalls : List String :=
  ["utf8StepStrict", "scanUtf8Body", "newListFromRefs", "newDictFromRefs",
    "Fused.releaseRange", "Fused.finishValue"]

theorem closedBuilderOwnershipWalls_count :
    closedBuilderOwnershipWalls.length = 6 := by decide

/-- The nine shipped builder source rows closed by the source contracts in
`UnicodeSourceContracts` and `FusedControlContracts`. -/
def closedBuilderUnicodeControlWalls : List String :=
  ["newAsciiString", "newUnicodeKnown", "newUnicodeFromCodes",
    "Fused.init", "Fused.cacheUsable", "Fused.begin", "Fused.beginArray",
    "Fused.buildList", "Fused.buildDict"]

theorem closedBuilderUnicodeControlWalls_count :
    closedBuilderUnicodeControlWalls.length = 9 := by decide

/-- The three shipped key-cache rows closed by the source contracts in
`FusedCacheContracts`. -/
def closedBuilderCacheWalls : List String :=
  ["Fused.findKey", "Fused.rememberKey", "Fused.keyCache"]

theorem closedBuilderCacheWalls_count :
    closedBuilderCacheWalls.length = 3 := by decide

/-- The `KeyCache` declaration row closed by the exact pins, supplied x86-64
layout fact, document-relative pointer codec, byte-level invariant,
operation/deinit simulations and concrete M1 witnesses in `KeyCacheClosure`. -/
def closedBuilderKeyCacheLayoutWalls : List String :=
  ["KeyCache"]

theorem closedBuilderKeyCacheLayoutWalls_count :
    closedBuilderKeyCacheLayoutWalls.length = 1 := by decide

/-- The six `zigolean_json_ext.zig` rows closed by the source pins,
denotations and memory/reference contracts in `JsonExtSourceContracts`. -/
def closedBuilderJsonExtWalls : List String :=
  ["Py_buffer", "raiseFusedFailure", "isSubtype", "docView", "fusedLoads",
    "zigolean_fused_materialize"]

theorem closedBuilderJsonExtWalls_count :
    closedBuilderJsonExtWalls.length = 6 := by decide

/-- The three builder byte-conversion constructors closed by exact source pins,
source-level byte contracts and witnesses in `BuilderByteSourceContracts`. -/
def closedBuilderByteConstructorWalls : List String :=
  ["newBigInt", "newFloatLexeme", "newUtf8String"]

theorem closedBuilderByteConstructorWalls_count :
    closedBuilderByteConstructorWalls.length = 3 := by decide

theorem builderInputWalls_nonempty : builderInputWalls.length > 0 := by
  decide

theorem builderInputWalls_count : builderInputWalls.length = 1 := by
  decide

/-- Exact Z0 source-model features still required by each remaining
builder/input/parser wall row.  This is the residual feature census reported to
the parser/source closure lane for the 1 anchored row still in
`builderInputWalls`, aggregated in exact base order across the per-family
modules. -/
def builderInputWallZ0Features : List (String × List String) :=
  builderInputWallZ0FeaturesDomConstructors ++
    builderInputWallZ0FeaturesDomFused ++
    builderInputWallZ0FeaturesJsonExt ++
    builderInputWallZ0FeaturesFusedExt

theorem builderInputWallZ0Features_cover :
    (builderInputWallZ0Features.map Prod.fst) =
      builderInputWalls.map (fun w => w.symbol) := by decide

theorem builderInputWallZ0Features_count :
    builderInputWallZ0Features.length = 1 := by decide

/-- The seven fused-builder method rows closed by the source contracts in
`FusedDomContracts`, `FusedDomEndContracts` and `FusedDomDeinitContracts`. -/
def closedBuilderDomFusedWalls : List String :=
  ["Fused.ensure", "Fused.pushBuilt", "Fused.reserve", "Fused.pushCached",
    "Fused.push", "Fused.end", "Fused.deinit"]

theorem closedBuilderDomFusedWalls_count :
    closedBuilderDomFusedWalls.length = 7 := by decide

/-- Find the first 1-indexed line of `src` containing `anchor`, or `none`. -/
private def findAnchorLine? (src anchor : String) : Option Nat :=
  let rec go (lines : List String) (i : Nat) : Option Nat :=
    match lines with
    | [] => none
    | line :: rest =>
        if (line.splitOn anchor).length > 1 then some i else go rest (i + 1)
  go (src.splitOn "\n") 1

-- Every wall anchor occurs at its recorded line range in the working file.
#eval do
  for w in builderInputWalls do
    let src ← IO.FS.readFile w.source
    match findAnchorLine? src w.lineAnchor with
    | none =>
        throw (IO.userError
          s!"Builder source wall anchor missing: {w.source} :: {w.lineAnchor}")
    | some n =>
        if n < w.startLine || w.endLine < n then
          throw (IO.userError
            s!"Builder source wall anchor line out of range: {w.source}:{n} not in [{w.startLine}, {w.endLine}] :: {w.lineAnchor}")
  IO.println s!"Builder/input source walls: {builderInputWalls.length} rows, all anchors and line ranges present"

/-- The narrowed 13-feature residual census for the remaining
`zigolean_tiny_materialize` row after closing the ABI/call and key-cache
features. -/
theorem builderInputWallZ0FeaturesFusedExt_residual : builderInputWallZ0FeaturesFusedExt = [⟨"zigolean_tiny_materialize", ["tiny-materialize-full-wrapper", "tiny-run-full-source-composition", "tiny-value-method-dispatch-composition", "tiny-array-full-method", "tiny-object-full-method", "tiny-string-full-method", "tiny-escaped-string-full-method", "tiny-number-full-method", "tiny-helper-denotation-integration", "tiny-method-to-constructor-composition", "tiny-recursive-item-frame", "tiny-error-unwind-clearError-composition", "tiny-materialize-result-ownership-lifetime"]⟩] := by decide

end Zjson.MemoryBridge
