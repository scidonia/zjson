/-
Parser entry and method source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures
import Zjson.Theory.ZigSubset.SourceClosure.ParserCodeBufClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserMethodClosures
import Zjson.ParserProof.FusedRefinement.ParserHelperSourcePins
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.FusedRefinement.ParserKeyCacheInv
import Zjson.ParserProof.FusedRefinement.ParserDomInvContracts
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserInvOpsWiring

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining parser entry and method slices outside Z0 denotation, each
with the exact source anchor and the source or semantic blocker.

Source pins and closed slices: `ParserSourceSlices` pins the full `Parser.run`,
`Parser.parseValueHere`, `Parser.parseArray` and `Parser.parseObject` slices
plus the receiver/failure/whitespace slices; `KeyCacheSource` pins the
key-cache implementation and its `Parser.run`, `Parser.parseObject` and
`Parser.parseString` call-site fragments and proves the key-cache
`begin`/`lookup`/`store`/`clear` contracts; `ParserHelperSourcePins` pins the
complete `Parser.parseString` path (`fastCodes`, `fastEscaped`, `parseString`,
`parseStringHigh`, `parseEscapedStaged`) and `Parser.parseNumber` path
(`FastNumber`, `fastNumberAt`, `parseNumber`, `parseNumberGeneral`) with
elaboration-time slice text and anchor checks. `ParserLiteralClosures` closes
`literalAt`/`literalWord`, `ParserCodeBufClosure` closes `codeBuf`,
`FindClose`/`TailClose`/`PolicyCheck` provide the closed helper contracts, and
`ParserMethodClosures` closes `parseLiteral`/`parseLiteralRun`; `ErrorSets`
resolves the source error-set declarations.

Invariant and composed layer: `ParserInvariants` defines `ParserRefusalThread`,
`ParserSawHighMonotone`/`ParserSawHighFrame`, `ParserKeyCacheFrameOrUpdate`,
`ParserInv`, and `ParserComposedOutcome`. `ParserKeyCacheInv` supplies
`parserRememberKeyInv_contract`, `keyCacheBeginInv_contract` and
`keyCacheLookupInv_contract`. `ParserDomInvContracts` composes `parserSkipWs`,
the refusal writers, `NewEmptyListCall`/`NewEmptyDictCall`, `sinkBeginCallInv`,
`sinkPushBuiltCallInv`, `sinkPushCachedCallInv`, and `EndPostData` with
`endCallInv`/`endArrayInv`/`endObjectInv`; `ParserEndPostData` derives
`EndPostData` for every source-denoted `Fused.end` outcome and
`ParserEndAdapters` supplies total `endArrayAdapter`/`endObjectAdapter`
instances satisfying `EndOutcomeSpec`. `ParserHelperAdapters` defines
`ParseStringCallSpec`, `ParseNumberCallSpec`, `LiteralCallSpec`,
`EndOutcomeSpec`, `ParserInvOps`, the concrete `parseLiteral` adapter, the
`parseLiteralRun` adapter (whose post-run key-cache validity and combined
ownership follow from `RunCore`/`RunPushed` via
`literalRunKeyCachePost_of_run`), and the helper-outcome derivations.
`ParserComposedModel` mirrors the four entry/container control flows over
`ParserInvOps` with `H.rememberKey`; `ParserMethodInvContracts` proves
`runParserMethodInv_spec`, the three source-invariant method contracts and
`parserRunSourceInv_contract`; `ParserInvWitnesses` supplies `ParserInv`/
DOM-construction/push witnesses and contract instances.

Concrete adapters and wiring: `ParserSourceCursorAdapters` supplies concrete
document-level `parseStringCursorAdapter`/`parseNumberCursorAdapter` functions
with full `ParseStringCallSpec`/`ParseNumberCallSpec` proofs for cursor,
refusal-thread, `sawHigh`, key-cache-frame and sink-memory obligations.
`ParserInvOpsWiring` defines success-prioritizing source `newEmptyList`/
`newEmptyDict` adapters, a total `parseLiteralRunTotalAdapter` (using the
closed `parseLiteral` slice on the unreachable empty-frame stack), the
`parserRememberKeyInv` cache insertion, and wires the total end adapters,
literal adapters and cursor adapters into the concrete `sourceInvOps`
instance. Its non-vacuity witnesses cover successful list/dict DOM construction
with root push, `parserRememberKeyInv` wiring through `sourceInvOps`, and
accepting and refusing cursor outcomes for strings and numbers, including
`sourceInvOps` parseString/parseNumber assessments.

No row is discharged completely by these modules. The entry/container
contracts are conditional on `ParserInvOps`; the concrete string/number
adapters implement the document cursor/refusal layer only and do not perform
the source DOM construction/push/policy/key-cache effects; the full source
model/denotation of `parseString` and `parseNumber`, the combined
document/invocation payload memory image, and their exact refusal payloads
remain open; the `parseLiteralRun` total adapter's empty-frame branch is an
unreachable-state extension rather than a proved source path; and
`Parser.parseString`/`Parser.parseNumber` have source pins but no complete
source model, denotation, ownership/lifetime contract or full-path
non-vacuity witnesses. -/
def parserSourceWallsParserMethods : List ParserSourceWall :=
  [ ⟨"Parser.run", "python/src/zigolean_fused_ext.zig",
      "fn run(self: *Parser) ScanError!void {", 233, 240, "errorSetUnionSource",
      "`Parser.run` is pinned by `ParserSourceSlices` and `KeyCacheSource`, with `parserRun_source_contract`, and modeled by `parserRunSourceInv` over `ParserInvOps` in `ParserComposedModel`. `ParserMethodInvContracts` supplies `parserRunInitInv_parserInv` and `parserRunSourceInv_contract`, `ParserInvariants` supplies `ParserInv` and refusal threading, `ParserKeyCacheInv` supplies `keyCacheBeginInv_contract`, `ParserEndPostData`/`ParserEndAdapters` supply total end adapters with `EndPostData`, and `ParserInvOpsWiring` supplies the concrete `sourceInvOps` wiring of end adapters, total literal adapters, success-prioritizing DOM empty constructors, `parserRememberKeyInv`, and document-level cursor adapters for `parseString`/`parseNumber`. Still missing: source-faithful full `parseString`/`parseNumber` adapters with DOM push/policy/key-cache effects and exact refusal/ownership semantics; a successful DOM-construction run witness through those full helpers; and closure of the combined document/invocation payload memory image for the helper paths"⟩,
    ⟨"Parser.parseValueHere", "python/src/zigolean_fused_ext.zig",
      "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {", 244, 269, "methodReceiver",
      "`Parser.parseValueHere` is pinned by `ParserSourceSlices` and modeled by `parseValueHereAuxInv`/`parseValueHereSourceInv` over `ParserInvOps` in `ParserComposedModel`, with `parseValueHereSourceInv_contract` carrying `ParserInv`, refusal threading, `sawHigh` monotonicity and strict cursor progress. `ParserDomInvContracts` supplies `NewEmptyListCall`/`NewEmptyDictCall` and `sinkPushBuiltCallInv`, `ParserMethodInvContracts` supplies `pushBuiltDom_failCall_stepGood`/`composed`, and `ParserInvOpsWiring` supplies concrete success-prioritizing empty-list/dict adapters with root-push witnesses, total `parseLiteralRun`, and cursor-level string/number adapters. Still missing: full source-faithful `parseString`/`parseNumber` adapters (DOM construction, push, key-cache and exact refusal payloads); the source-path treatment of the empty-frame `parseLiteralRun` branch; and a run witness exercising the full source helper paths"⟩,
    ⟨"Parser.parseArray", "python/src/zigolean_fused_ext.zig",
      "fn parseArray(self: *Parser, depth: u64) ScanError!void {", 271, 336, "methodReceiver",
      "`Parser.parseArray` is pinned by `ParserSourceSlices` and modeled by `parseArrayAuxInv`/`parseArrayLoopInv`/`arrayTailChoiceInv` over `ParserInvOps` in `ParserComposedModel`, with `parseArraySourceInv_contract`, `arrayTailChoiceInv_spec`, `tryFailCall_sinkBegin_stepGood`, `pushBuiltDom_failCall_stepGood` and `endArray_shift_stepGood`; `ParserDomInvContracts` supplies `sinkBeginCallInv` and `endArrayInv`, and `ParserInvOpsWiring` wires `endArrayAdapter` into `sourceInvOps` together with total literal adapters and concrete DOM empty constructors. Still missing: full source `parseString`/`parseNumber` adapters with exact error/key-cache/ownership semantics; a source path for the empty-frame `parseLiteralRun` branch; and a successful array DOM-push/root run witness through the full source helpers"⟩,
    ⟨"Parser.parseObject", "python/src/zigolean_fused_ext.zig",
      "fn parseObject(self: *Parser, depth: u64) ScanError!void {", 338, 441, "methodReceiver",
      "`Parser.parseObject` is pinned by `ParserSourceSlices` and `KeyCacheSource` and modeled by `parseObjectAuxInv`/`parseObjectLoopInv`/`parseObjectKeyInv`/`objectTailChoiceInv` over `ParserInvOps` in `ParserComposedModel`, where the key fast path composes `keyCacheLookup` with `H.rememberKey`. `ParserKeyCacheInv` supplies `parserRememberKeyInv_contract` and `keyCacheLookupInv_contract`; `ParserMethodInvContracts` supplies the key/colon/tail/end contracts; `ParserDomInvContracts` supplies `sinkPushCachedCallInv`/`sinkBeginCallInv`/`endObjectInv`; and `ParserInvOpsWiring` wires `endObjectAdapter` and `parserRememberKeyInv` into `sourceInvOps`, proves its key-cache spec, and supplies empty-list/dict DOM push witnesses plus a `sourceInvOps` key-cache wiring witness. Still missing: full source `parseString(true/false)`/`parseNumber` adapters with key-cache, DOM ownership and exact refusal semantics; a source path for the empty-frame `parseLiteralRun` branch; and a successful object DOM-push run witness through the full source helpers"⟩,
    ⟨"Parser.parseString", "python/src/zigolean_fused_ext.zig",
      "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {", 659, 767, "comptime cache_keys: bool",
      "`ParserHelperSourcePins` pins the complete `Parser.parseString` path (`fastCodes`, `fastEscaped`, `Parser.parseString` lines 659-767, `parseStringHigh`, `parseEscapedStaged`); `KeyCacheSource` models `keyCacheLookup`/`keyCacheStore`; `ParserLiteralClosures`/`FindClose`/`TailClose`/`PolicyCheck`/`ParserCodeBufClosure` close the helper slices; `ParserHelperAdapters` defines `ParseStringCallSpec`; and `ParserSourceCursorAdapters.parseStringCursorAdapter` supplies a concrete document cursor/refusal adapter with a full `ParseStringCallSpec` proof for both `cacheKeys` values, while `ParserInvOpsWiring` adds accepting/refusing non-vacuity witnesses. Still missing: the full source model/denotation of `parseString`/`fastEscaped`/`parseStringHigh`/`parseEscapedStaged` including the 32-byte vector load/reduce/ctz scan; the source DOM `newAsciiString`/`newUnicodeKnown`/`newUnicodeFromCodes` constructor, `pushBuilt`/`pushCached`, key-cache update, policy and Unicode ownership/lifetime composition over the combined document/invocation memory image; exact source refusal payloads; and non-vacuity witnesses for the high/escaped/cached/key-cache paths"⟩,
    ⟨"Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
      "inline fn parseNumber(self: *Parser) ScanError!void {", 1215, 1231, "floatFormat",
      "`ParserHelperSourcePins` pins `Parser.FastNumber`, `Parser.fastNumberAt`, `Parser.parseNumber` and `Parser.parseNumberGeneral`; `ParserHelperAdapters` defines `ParseNumberCallSpec`; and `ParserSourceCursorAdapters.parseNumberCursorAdapter` supplies a concrete document cursor/refusal adapter with a full `ParseNumberCallSpec` proof, with accepting/refusing non-vacuity witnesses in `ParserInvOpsWiring`. Still missing: the full source model/denotation of `fastNumberAt`/`parseNumber`/`parseNumberGeneral`/`FastNumber` including the `pow10`/`pow10u` tables, `std.math`/`@floatFromInt`/f64 arithmetic and overflow/`exp_big` branches; an exact byte-to-number denotation tying signed/unsigned/float/big-int/lexeme results to document bytes; source `newSigned`/`newUnsigned`/`newFloat`/`newBigInt`/`newFloatLexeme` and `pushBuilt` composition with exact `bad_number` refusal payloads and ownership/lifetime threading; and non-vacuity witnesses for integer/floating/big-integer/lexeme acceptance and refusal"⟩ ]

/-- The residual feature census for the six parser method wall rows. -/
def parserSourceWallZ0FeaturesParserMethods : List (String × List String) :=
  [ ("Parser.run",
      ["full-parseString-source-adapter", "full-parseNumber-source-adapter",
       "DOM-push-policy-keycache-effects", "exact-refusal-ownership-semantics",
       "successful-DOM-construction-run-witness",
       "combined-document-invocation-payload-memory-image", "errorSetUnionSource"]),
    ("Parser.parseValueHere",
      ["method-receiver-dispatch", "full-parseString-source-adapter",
       "full-parseNumber-source-adapter", "parseString-DOM-construction-push-keycache",
       "parseNumber-numeric-result-exact-refusal",
       "empty-frame-parseLiteralRun-source-path", "full-source-helper-run-witness"]),
    ("Parser.parseArray",
      ["method-receiver-dispatch", "full-parseString-source-adapter",
       "full-parseNumber-source-adapter", "parseString-exact-error-keycache-ownership",
       "parseNumber-exact-error-keycache-ownership",
       "empty-frame-parseLiteralRun-source-path", "successful-array-DOM-push-root-witness"]),
    ("Parser.parseObject",
      ["method-receiver-dispatch", "full-parseString-true-false-source-adapter",
       "full-parseNumber-source-adapter", "key-cache-lookup-remember-DOM-ownership",
       "exact-refusal-semantics", "empty-frame-parseLiteralRun-source-path",
       "successful-object-DOM-push-run-witness"]),
    ("Parser.parseString",
      ["comptime-cache_keys-bool", "comptime-cache_keys-specialization",
       "parseString-full-source-model", "fastEscaped-source-model",
       "parseStringHigh-source-model", "parseEscapedStaged-source-model",
       "vector-32-byte-load-reduce-ctz-scan",
       "DOM-newAsciiString-newUnicodeKnown-newUnicodeFromCodes-construction",
       "pushBuilt-pushCached-composition", "key-cache-lookup-store-update",
       "policyCheck-noncharacter-composition",
       "Unicode-ownership-lifetime-composition",
       "combined-document-invocation-payload-memory-image",
       "exact-source-refusal-payloads",
       "high-escaped-cached-keycache-nonvacuity-witnesses"]),
    ("Parser.parseNumber",
      ["floatFormat",
       "full-source-model-fastNumberAt-parseNumber-parseNumberGeneral-FastNumber",
       "pow10-pow10u-tables", "std-math-semantics",
       "floatFromInt-intFromFloat-primitive-lowering", "f64-arithmetic-and-comparison",
       "overflow-and-exp_big-branches",
       "byte-to-number-denotation-signed-unsigned-float-bigint-lexeme",
       "DOM-newSigned-newUnsigned-newFloat-newBigInt-newFloatLexeme-and-pushBuilt-composition",
       "exact-bad_number-refusal-payloads", "ownership-lifetime-threading",
       "integer-floating-bigint-lexeme-acceptance-refusal-witnesses"]) ]

end Zjson.ParserProof.FusedRefinement
