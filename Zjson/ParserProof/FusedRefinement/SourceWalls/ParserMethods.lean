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
by `SourceClosure.ParserMethodClosures`. The process-global key cache is modeled
by `KeyCacheSource` with call-site contracts for `Parser.run`,
`Parser.parseObject` and `Parser.parseString`, and the source error-set
declarations are resolved by `SourceClosure.ErrorSets`; the remaining rows
record the method-level source prerequisites those contracts do not supply. -/
def parserSourceWallsParserMethods : List ParserSourceWall :=
  [ ⟨"Parser.run", "python/src/zigolean_fused_ext.zig",
      "fn run(self: *Parser) ScanError!void {", "errorSetUnionSource",
      "the source model does not cover ScanError/try propagation through parseValueHere, sink.cacheUsable receiver binding, or the composite parser-state source model of cacheUsable/skipWs/keyCacheBegin/fail"⟩,
    ⟨"Parser.parseValueHere", "python/src/zigolean_fused_ext.zig",
      "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "error-return propagation through the parser method calls (parseObject/parseArray/parseString/parseNumber/parseLiteral), pushBuilt/dom-constructor call composition in the empty-container arms, fail/failDepth refusal returns, and switch control flow are not modeled"⟩,
    ⟨"Parser.parseArray", "python/src/zigolean_fused_ext.zig",
      "fn parseArray(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "try/ScanError propagation, parser method calls (parseLiteralRun/parseNumber/parseString/parseObject/parseArray), sink beginArray/endArray/pushBuilt and dom-constructor call composition, skipWs/fail/failDepth parser-state composition, and the array loop control flow are not modeled"⟩,
    ⟨"Parser.parseObject", "python/src/zigolean_fused_ext.zig",
      "fn parseObject(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "try/ScanError propagation, parser method calls (parseString/parseNumber/parseLiteral/parseObject/parseArray), optional-pointer capture over keyCacheLookup and key_cache_enabled state threading, skipWs/fail/failDepth parser-state composition, and sink beginObject/endObject/pushBuilt and dom-constructor composition are not modeled"⟩,
    ⟨"Parser.parseString", "python/src/zigolean_fused_ext.zig",
      "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {", "comptimeType",
      "comptime cache_keys specialization, vector 32-byte load/reduce/ctz blocks, catch and optional-pointer captures, slice values, the fastEscaped/parseStringHigh/parseEscapedStaged helper bodies, and composition of the closed findClose/tailClose/policyCheck, key-cache and sink/Unicode contracts over Parser.saw_high/cursor/refusal state are not modeled"⟩,
    ⟨"Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
      "inline fn parseNumber(self: *Parser) ScanError!void {", "floatFormat",
      "try propagation, fastNumberAt and parseNumberGeneral helper bodies, struct/enum returns, the pow10u table, std.math/@floatFromInt/f64 conversion arithmetic, and an exact numeric conversion denotation for the walled newBigInt/newFloatLexeme constructors (the lexeme contracts abstract the converted result and do not tie it to the document bytes) are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
