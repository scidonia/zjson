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
`literalRunKeyCachePost_of_run`, with `frames ≠ []` still required), and the
helper-outcome derivations. `ParserComposedModel` mirrors the four
entry/container control flows over `ParserInvOps` with `H.rememberKey`;
`ParserMethodInvContracts` proves `runParserMethodInv_spec`, the three
source-invariant method contracts and `parserRunSourceInv_contract`;
`ParserInvWitnesses` supplies `ParserInv`/DOM-construction/push witnesses, the
total stub `witnessInvOps`, and run/adapter witnesses.

No row is discharged completely by these modules. The entry/container contracts
are conditional on `ParserInvOps`; no concrete source adapter exists for
`parseString` or `parseNumber`; the `parseLiteralRun` adapter still requires a
frames-nonempty invariant not present in `ParserInv`; the total `endArray` and
`endObject` adapters are not yet wired into a source-faithful `ParserInvOps`;
`witnessInvOps` uses a one-byte helper step, always-error DOM constructors,
`BadTape` ends and identity `rememberKey`; and
`Parser.parseString`/`Parser.parseNumber` have source pins but no full source
model, denotation, ownership/lifetime contract or non-vacuity witnesses. -/
def parserSourceWallsParserMethods : List ParserSourceWall :=
  [ ⟨"Parser.run", "python/src/zigolean_fused_ext.zig",
      "fn run(self: *Parser) ScanError!void {", "errorSetUnionSource",
      "`Parser.run` is pinned by `ParserSourceSlices` and `KeyCacheSource`, with `parserRun_source_contract`, and modeled by `parserRunSourceInv` over `ParserInvOps` in `ParserComposedModel`. `ParserMethodInvContracts` supplies `parserRunInitInv_parserInv` and `parserRunSourceInv_contract` (`ParserRunComposedOutcome`: `ParserInv`, refusal thread, `sawHigh` monotonicity, cursor progress/completion, `cacheOn` frame), `ParserInvariants` supplies `ParserInv` and refusal threading, `ParserKeyCacheInv` supplies `keyCacheBeginInv_contract`, and `ParserDomInvContracts`/`ParserInvWitnesses` supply skipWs/DOM composition and run accept/refusal witnesses; `ParserEndPostData`/`ParserEndAdapters` supply total `endArray`/`endObject` adapters with `EndPostData` for all source-denoted `Fused.end` outcomes. Still missing: concrete source adapters for `parseString` and `parseNumber` (`ParseStringCallSpec`/`ParseNumberCallSpec`); the `parseLiteralRun` adapter's frames-nonempty obligation; wiring the end adapters and real helpers into a source-faithful `ParserInvOps` with exact key-cache/ownership/refusal semantics and a successful DOM-construction witness, since `witnessInvOps` uses one-byte helpers, error-only DOM constructors, `BadTape` ends and identity `rememberKey`"⟩,
    ⟨"Parser.parseValueHere", "python/src/zigolean_fused_ext.zig",
      "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "`Parser.parseValueHere` is pinned by `ParserSourceSlices` and modeled by `parseValueHereAuxInv`/`parseValueHereSourceInv` over `ParserInvOps` in `ParserComposedModel`, with `parseValueHereSourceInv_contract` in `ParserMethodInvContracts` carrying `ParserInv`, refusal threading, `sawHigh` monotonicity and strict cursor progress. `ParserDomInvContracts` supplies `NewEmptyListCall`/`NewEmptyDictCall` and `sinkPushBuiltCallInv`, while `ParserMethodInvContracts` supplies `pushBuiltDom_failCall_stepGood` and `pushBuiltDom_failCall_composed`, and `ParserInvWitnesses` supplies `witness_parseValueHere_depth_refuse`, DOM construction/push witnesses and the contract instance. Still missing: concrete source adapters for `parseString`/`parseNumber` (and the nested-container `parseLiteralRun` adapter's frames-nonempty obligation); wiring the total `endArray`/`endObject` adapters into `ParserInvOps`; and a source-faithful `ParserInvOps` with exact refusal payloads, ownership/key-cache state and a successful DOM-construction run witness, since `witnessInvOps` uses one-byte helpers, error-only DOM constructors, `BadTape` ends and identity `rememberKey`"⟩,
    ⟨"Parser.parseArray", "python/src/zigolean_fused_ext.zig",
      "fn parseArray(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "`Parser.parseArray` is pinned by `ParserSourceSlices` and modeled by `parseArrayAuxInv`/`parseArrayLoopInv`/`arrayTailChoiceInv` over `ParserInvOps` in `ParserComposedModel`, with `parseArraySourceInv_contract`, `arrayTailChoiceInv_spec`, `tryFailCall_sinkBegin_stepGood`, `pushBuiltDom_failCall_stepGood` and `endArray_shift_stepGood` in `ParserMethodInvContracts`; `ParserDomInvContracts` supplies `sinkBeginCallInv` and `endArrayInv`, `ParserInvariants`/`ParserKeyCacheInv` supply the state/key-cache invariants, and `ParserInvWitnesses` supplies `witness_parseArray_contract_instance`, `witness_parserRun_empty_array_accept` and DOM push witnesses. Still missing: wiring the total `endArray` adapter (`endArrayAdapter_spec`) into `ParserInvOps`; concrete `parseString` and `parseNumber` adapters; the `parseLiteralRun` adapter's frames-nonempty invariant; and a source-faithful `ParserInvOps` with exact error/key-cache/ownership semantics and a successful array DOM-push/root witness, since `witnessInvOps` uses one-byte helpers, error-only DOM constructors, `BadTape` ends and identity `rememberKey`"⟩,
    ⟨"Parser.parseObject", "python/src/zigolean_fused_ext.zig",
      "fn parseObject(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "`Parser.parseObject` is pinned by `ParserSourceSlices` and `KeyCacheSource` and modeled by `parseObjectAuxInv`/`parseObjectLoopInv`/`parseObjectKeyInv`/`objectTailChoiceInv` over `ParserInvOps` in `ParserComposedModel`, where the key fast path composes `keyCacheLookup` with `H.rememberKey`. `ParserKeyCacheInv` supplies `parserRememberKeyInv_contract` and `keyCacheLookupInv_contract`; `ParserMethodInvContracts` supplies `parseObjectKeyInv_stepGood`, `parseObjectColon_stepGood`, `objectTailChoiceInv_spec`, `endObject_shift_stepGood` and `parseObjectSourceInv_contract`; `ParserDomInvContracts` supplies `sinkPushCachedCallInv`/`sinkBeginCallInv`/`endObjectInv`; and `ParserInvWitnesses` supplies `witness_parseObject_contract_instance` and key-cache/DOM witnesses. Still missing: concrete `parseString(true)`/`parseString(false)` and `parseNumber` adapters; wiring the total `endObject` adapter (`endObjectAdapter_spec`) into `ParserInvOps`; the nested-array `parseLiteralRun` frames-nonempty obligation; and a source-faithful `ParserInvOps` wiring `parserRememberKeyInv` instead of identity `witnessRememberKey` with exact key-cache/DOM ownership and a successful object DOM-push witness"⟩,
    ⟨"Parser.parseString", "python/src/zigolean_fused_ext.zig",
      "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {", "comptimeType",
      "`ParserHelperSourcePins` pins the complete `Parser.parseString` path (`fastCodes`, `fastEscaped`, `Parser.parseString` lines 659-767, `parseStringHigh`, `parseEscapedStaged`) with elaboration-time text and anchor checks; `KeyCacheSource` pins the key-cache fragment and models `keyCacheLookup`/`keyCacheStore`; `ParserLiteralClosures` closes `literalAt`/`literalWord`, and `FindClose`/`TailClose`/`PolicyCheck`/`ParserCodeBufClosure` provide closed helper contracts. `ParserHelperAdapters` defines `ParseStringCallSpec` with the `ParserInvOps.parseString_spec` obligation, `ParserInvariants`/`ParserKeyCacheInv` define the target `ParserInv`/`ParserKeyCacheFrameOrUpdate` state and key-cache frames, `ParserMethodInvContracts` derives `parseStringCallSpec_stepGood`, and `ParserInvWitnesses.witness_parseString_spec` only supplies the one-byte `witnessStep` stub. Still missing: a full source model/denotation of `parseString`, `fastEscaped`, `parseStringHigh` and `parseEscapedStaged` including the `cache_keys` specialization and 32-byte vector load/reduce/ctz scan; a concrete source-to-`ScanOutcome` adapter proving `ParseStringCallSpec` for `cacheKeys = true/false` (key-cache update, `sawHigh`, refusal threading, DOM `newAsciiString`/`newUnicodeKnown`/`newUnicodeFromCodes`, `pushBuilt`/`pushCached`, sink/Unicode ownership and lifetime preservation); exact refusal payloads; and non-vacuity witnesses for success/refusal and both key-cache paths"⟩,
    ⟨"Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
      "inline fn parseNumber(self: *Parser) ScanError!void {", "floatFormat",
      "`ParserHelperSourcePins` pins `Parser.FastNumber`, `Parser.fastNumberAt`, `Parser.parseNumber` and `Parser.parseNumberGeneral` with elaboration-time text and anchor checks; `ParserPrereqDefs`/`ParserMethodsModel` leave the method as an oracle call. `ParserHelperAdapters` defines `ParseNumberCallSpec` with the `ParserInvOps.parseNumber_spec` obligation, `ParserInvariants`/`ParserKeyCacheInv` define the target `sawHigh`/key-cache frame and `ParserInv` state, `ParserMethodInvContracts` derives `parseNumberCallSpec_stepGood`, and `ParserInvWitnesses.witness_parseNumber_spec` only supplies the one-byte `witnessStep` stub. Still missing: a full source model/denotation of `fastNumberAt`, `parseNumber`, `parseNumberGeneral` and `FastNumber` including the `pow10`/`pow10u` tables, `std.math`/`@floatFromInt`/f64 arithmetic and overflow/`exp_big` branches; an exact byte-to-number denotation tying signed/unsigned/float/big-int/lexeme results to document bytes rather than abstracting them; a concrete adapter proving `ParseNumberCallSpec` with exact `bad_number` refusal payloads, cursor/`sawHigh`/key-cache/ownership threading and `newSigned`/`newUnsigned`/`newFloat`/`newBigInt`/`newFloatLexeme` composition; and non-vacuity witnesses for integer/floating/big-integer/lexeme acceptance and refusal"⟩ ]

end Zjson.ParserProof.FusedRefinement
