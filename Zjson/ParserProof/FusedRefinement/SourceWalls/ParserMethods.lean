/-
Parser entry and method source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining parser entry and method slices outside Z0 denotation, each
with the exact source anchor and the source or semantic blocker. The shipped
`Parser.literalAt` dispatch and `Parser.literalWord` literal check are closed by
`SourceClosure.ParserLiteralClosures`. -/
def parserSourceWallsParserMethods : List ParserSourceWall :=
  [ ⟨"Parser.run", "python/src/zigolean_fused_ext.zig",
      "fn run(self: *Parser) ScanError!void {", "errorSetUnionSource",
      "try/catch propagation, sink/keyCache method calls, and the source error-set alias declaration are not modeled"⟩,
    ⟨"Parser.parseValueHere", "python/src/zigolean_fused_ext.zig",
      "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "try, parser/sink/dom method calls whose signatures and bodies are unencoded, and optional value forms are not modeled"⟩,
    ⟨"Parser.parseArray", "python/src/zigolean_fused_ext.zig",
      "fn parseArray(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "try, recursive parser/sink method calls, and sink stack/container methods are not modeled"⟩,
    ⟨"Parser.parseObject", "python/src/zigolean_fused_ext.zig",
      "fn parseObject(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "try, recursive parser/sink method calls, optional pointer captures, and key-cache calls are not modeled"⟩,
    ⟨"Parser.codeBuf", "python/src/zigolean_fused_ext.zig",
      "fn codeBuf(self: *Parser, need: usize) Fail![]u32 {", "errorSetUnionSource",
      "the Scratch.ensure method call, @sizeOf, @alignCast and slice return are not modeled"⟩,
    ⟨"Parser.parseString", "python/src/zigolean_fused_ext.zig",
      "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {", "comptimeType",
      "comptime value parameter, catch, slice values and optional-pointer captures are not modeled"⟩,
    ⟨"Parser.parseLiteral", "python/src/zigolean_fused_ext.zig",
      "inline fn parseLiteral(self: *Parser) ScanError!void {", "methodReceiver",
      "try, local record return, and the unencoded sink pushCached method are not modeled"⟩,
    ⟨"Parser.parseLiteralRun", "python/src/zigolean_fused_ext.zig",
      "fn parseLiteralRun(self: *Parser) ScanError!void {", "methodReceiver",
      "errdefer, try, pointer/slice stack stores, and unencoded sink reserve/stack methods are not modeled"⟩,
    ⟨"Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
      "inline fn parseNumber(self: *Parser) ScanError!void {", "floatFormat",
      "try, std.math, @floatFromInt, f64 arithmetic and f64/table literals are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
