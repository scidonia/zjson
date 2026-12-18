/-
Parser entry and method source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures
import Zjson.Theory.ZigSubset.SourceClosure.ParserCodeBufClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserMethodClosures

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining parser entry and method slices outside Z0 denotation, each
with the exact source anchor and the source or semantic blocker. The shipped
`Parser.literalAt` dispatch and `Parser.literalWord` literal check are closed by
`SourceClosure.ParserLiteralClosures`, `Parser.codeBuf` by
`SourceClosure.ParserCodeBufClosure`, and `Parser.parseLiteral`/`Parser.parseLiteralRun`
by `SourceClosure.ParserMethodClosures`; the source error-set declarations are
resolved by `SourceClosure.ErrorSets`. `ParserSourceSlices` pins the full
`Parser.run`, `Parser.parseValueHere`, `Parser.parseArray` and `Parser.parseObject`
slices and the receiver/failure/whitespace slices, while `KeyCacheSource` pins
the key-cache implementation and the `Parser.run`, `Parser.parseObject` and
`Parser.parseString` call-site fragments. `ParserMethodsModel`/`ParserMethodsContracts`
model the four entry/container control flows and their frame/termination contracts
with helper and DOM/end calls abstracted by `ParserOps`; `ParserSinkContracts` and
`ParserPrereqWitnesses` supply standalone sink/DOM and partial method witnesses.
No row is discharged by these modules: `Parser.parseString` and `Parser.parseNumber`
are unmodeled outside the `ParserOps` oracle, and the entry/container rows still
lack concrete helper/DOM bridges, ownership and state invariants, exact refusal
handling and successful DOM-construction witnesses. -/
def parserSourceWallsParserMethods : List ParserSourceWall :=
  [ ⟨"Parser.run", "python/src/zigolean_fused_ext.zig",
      "fn run(self: *Parser) ScanError!void {", "errorSetUnionSource",
      "the `Parser.run` slice and `parserRunSource` control flow are pinned and its `parserRun_source_contract`/`parserRun_keyCacheBegin_contract` exist, but helper calls and DOM/end operations remain unconstrained `ParserOps`, `ParserSinkContracts` and `KeyCacheSource` are not composed into the method state, and `RunOutcomeSpec` omits exact key-cache validity/update, `sawHigh`/sink/memory ownership invariants and error-refusal contents; no successful DOM-construction witness exists"⟩,
    ⟨"Parser.parseValueHere", "python/src/zigolean_fused_ext.zig",
      "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "`Parser.parseValueHere` is pinned and modeled by `parseValueHereAux`/`parseValueHereSource` with `parseValueHere_source_contract`, depth and empty-container witnesses, and `pushBuiltDom_failCall_spec`, but helper calls and `dom.newEmptyDict`/`dom.newEmptyList` remain unconstrained `ParserOps`, `ParserSinkContracts` DOM/pushBuilt facts are not composed, and exact refusal payloads, `sawHigh`/sink/memory ownership invariants and a successful DOM-construction witness remain missing"⟩,
    ⟨"Parser.parseArray", "python/src/zigolean_fused_ext.zig",
      "fn parseArray(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "`Parser.parseArray` is pinned and modeled by `parseArrayAux`/`arrayTailChoice` with `parseArray_source_contract`, bad-lead and empty witnesses, but helper calls and `endArray` remain unconstrained `ParserOps`/`FusedEndResult` parameters, `sinkBeginCall_contract`/`endCall_contract` are not composed, and exact error refusals, `sawHigh`/sink/memory ownership invariants and a successful DOM-push/root witness remain missing"⟩,
    ⟨"Parser.parseObject", "python/src/zigolean_fused_ext.zig",
      "fn parseObject(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "`Parser.parseObject` is pinned and modeled by `parseObjectKey`/`parseObjectAux` with `parseObject_source_contract`, the key-cache fragment and `parserObject_singleKey_lookup_contract`, but `parseString(true)`, scalar helpers and `endObject` remain unconstrained `ParserOps`, `beginObject`/`pushBuilt`/key-cache ownership contracts are not composed, and exact refusals, `sawHigh`/sink/memory invariants and a successful DOM-push witness remain missing"⟩,
    ⟨"Parser.parseString", "python/src/zigolean_fused_ext.zig",
      "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {", "comptimeType",
      "only the key-cache fragment (lines 721-763) is pinned by `KeyCacheSource`; no full `ParserSourceSlices` pin or source model covers `Parser.parseString` (lines 659-767), and `ParserMethodsModel` leaves it as an unconstrained `ParserOps` helper. The `cache_keys` comptime specialization, 32-byte vector load/reduce/ctz scan, `fastEscaped`/`parseStringHigh`/`parseEscapedStaged` bodies, closed `findClose`/`tailClose`/`policyCheck`/`codeBuf` contracts, key-cache and Unicode/sink ownership contracts over `sawHigh`/cursor/refusal threading, and non-vacuity witnesses remain prerequisites"⟩,
    ⟨"Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
      "inline fn parseNumber(self: *Parser) ScanError!void {", "floatFormat",
      "no full `ParserSourceSlices` or `KeyCacheSource` pin or source model covers `Parser.parseNumber` (lines 1215-1231) or `parseNumberGeneral` (lines 1233-1384), and `ParserMethodsModel` leaves it as an unconstrained `ParserOps` helper. `fastNumberAt` (lines 1104-1213), the `pow10`/`pow10u` tables, struct/enum returns and Zig `std.math`/`@floatFromInt`/f64 conversion arithmetic, `newSigned`/`newUnsigned`/`newFloat`/`newBigInt`/`newFloatLexeme` call composition, an exact byte-to-number conversion denotation (the lexeme contracts abstract the result rather than tying it to the document bytes), and non-vacuity witnesses remain prerequisites"⟩ ]

end Zjson.ParserProof.FusedRefinement
