/-
Source-text-pinned Z0 encodings of shipped parser and encoder functions.

Each function below has an exact source slice (with file path, inclusive line
range, source text, and SHA-256) and a Z0 `Func` produced at build time by
`Encoding.encodeSource?` from the repository's JSON-fragment Zig parser
(`Encoding.encodeSourceExt?` for the opt-in extension slices). The
`#guard`s check that parsing the exact source slice and encoding its AST yields
the recorded Z0 program; `Checks.lean` checks each slice text at its recorded
line range, and the recorded SHA-256 digests are verified out of band
(`sed -n 'start,endp' file | sha256sum`); the denotation theorems below prove
what those programs compute where present. The `Parser.skipWs`,
`Parser.tailClose`, and `tiny_ext` `skipWs`/`isRunEnd` pins have encoding
guards and source denotations in `SkipWs`, `TailClose`, and `TinyParser`. The
parser/encoder is not a verified Zig compiler; it establishes the
source-AST-to-Z0 link for these slices only.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.SourceClosure.Noncharacter
import Zjson.Theory.ZigSubset.SourceClosure.OptionBits
import Zjson.Theory.ZigSubset.Encoder.EscapeSource
import Zjson.ParserProof.Core.Phases
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 10000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.Encoder

/-! ## Exact source slices -/

def isWsFusedSourceText : String :=
  "fn isWs(c: u8) bool {\n" ++
  "    return c == ' ' or c == '\\n' or c == '\\r' or c == '\\t';\n" ++
  "}\n"

def isWsSinkSourceText : String :=
  "fn isWs(c: u8) bool {\n" ++
  "    return c == ' ' or c == '\\n' or c == '\\r' or c == '\\t';\n" ++
  "}\n"

def isDigitFusedSourceText : String :=
  "fn isDigit(c: u8) bool {\n" ++
  "    return c >= '0' and c <= '9';\n" ++
  "}\n"

def isRunEndFusedSourceText : String :=
  "inline fn isRunEnd(c: u8) bool {\n" ++
  "    return token_end[c];\n" ++
  "}\n"

def needsEscapeDumpsSourceText : String :=
  "inline fn needsEscape(b: u8) bool {\n" ++
  "    return escape_table[b][7] != 0;\n" ++
  "}\n"

def optionsDumpsSourceText : String :=
  "pub const opt_indent_2: u64 = 1;\n" ++
  "pub const opt_non_str_keys: u64 = 4;\n" ++
  "pub const opt_sort_keys: u64 = 32;\n" ++
  "pub const opt_strict_integer: u64 = 64;\n" ++
  "pub const opt_append_newline: u64 = 1024;\n" ++
  "\n" ++
  "/// The flags a `dumps` call sets, decoded once at the adapter boundary.\n" ++
  "pub const Options = struct {\n" ++
  "    indent_2: bool = false,\n" ++
  "    non_str_keys: bool = false,\n" ++
  "    sort_keys: bool = false,\n" ++
  "    strict_integer: bool = false,\n" ++
  "    append_newline: bool = false,\n" ++
  "\n" ++
  "    pub fn fromBits(bits: u64) Options {\n" ++
  "        return .{\n" ++
  "            .indent_2 = bits & opt_indent_2 != 0,\n" ++
  "            .non_str_keys = bits & opt_non_str_keys != 0,\n" ++
  "            .sort_keys = bits & opt_sort_keys != 0,\n" ++
  "            .strict_integer = bits & opt_strict_integer != 0,\n" ++
  "            .append_newline = bits & opt_append_newline != 0,\n" ++
  "        };\n" ++
  "    }\n" ++
  "};\n"

def tokenEndFusedSourceText : String :=
  "const token_end: [256]bool = blk: {\n" ++
  "    var t: [256]bool = @splat(false);\n" ++
  "    for ([_]u8{ ' ', '\\t', '\\n', '\\r', '{', '}', '[', ']', ',', ':', '\"' }) |c| t[c] = true;\n" ++
  "    break :blk t;\n" ++
  "};\n"

def escapeTableDumpsSourceText : String :=
  "const escape_table: [256][8]u8 = blk: {\n" ++
  "    var table: [256][8]u8 = undefined;\n" ++
  "    for (0..256) |i| table[i] = .{ 0, 0, 0, 0, 0, 0, 0, 0 };\n" ++
  "    for (0..0x20) |i| {\n" ++
  "        table[i] = .{ '\\\\', 'u', '0', '0', hex[i >> 4], hex[i & 0xf], 0, 6 };\n" ++
  "    }\n" ++
  "    table['\"'] = .{ '\\\\', '\"', 0, 0, 0, 0, 0, 2 };\n" ++
  "    table['\\\\'] = .{ '\\\\', '\\\\', 0, 0, 0, 0, 0, 2 };\n" ++
  "    table[0x08] = .{ '\\\\', 'b', 0, 0, 0, 0, 0, 2 };\n" ++
  "    table[0x09] = .{ '\\\\', 't', 0, 0, 0, 0, 0, 2 };\n" ++
  "    table[0x0a] = .{ '\\\\', 'n', 0, 0, 0, 0, 0, 2 };\n" ++
  "    table[0x0c] = .{ '\\\\', 'f', 0, 0, 0, 0, 0, 2 };\n" ++
  "    table[0x0d] = .{ '\\\\', 'r', 0, 0, 0, 0, 0, 2 };\n" ++
  "    break :blk table;\n" ++
  "};\n"

def hexNibbleFusedSourceText : String :=
  "const hex_nibble: [256]u8 = blk: {\n" ++
  "    var t: [256]u8 = @splat(0xFF);\n" ++
  "    var c: usize = 0;\n" ++
  "    while (c < 256) : (c += 1) {\n" ++
  "        const b: u8 = @intCast(c);\n" ++
  "        t[c] = switch (b) {\n" ++
  "            '0'...'9' => b - '0',\n" ++
  "            'a'...'f' => b - 'a' + 10,\n" ++
  "            'A'...'F' => b - 'A' + 10,\n" ++
  "            else => 0xFF,\n" ++
  "        };\n" ++
  "    }\n" ++
  "    break :blk t;\n" ++
  "};\n"

def specialMaskFusedSourceText : String :=
  "inline fn specialMask(v: @Vector(32, u8)) u32 {\n" ++
  "    const qm = v == @as(@Vector(32, u8), @splat('\"'));\n" ++
  "    const bm = v == @as(@Vector(32, u8), @splat('\\\\'));\n" ++
  "    const cm = v < @as(@Vector(32, u8), @splat(0x20));\n" ++
  "    return @bitCast(qm | bm | cm);\n" ++
  "}\n"

def hex4AtFusedSourceText : String :=
  "const Hex4 = struct {\n" ++
  "    cp: u32,\n" ++
  "    ok: bool,\n" ++
  "};\n" ++
  "\n" ++
  "inline fn hex4At(p: [*]const u8) Hex4 {\n" ++
  "    const w = @as(*align(1) const u32, @ptrCast(p)).*;\n" ++
  "    const h0: u32 = hex_nibble[@intCast(w & 0xFF)];\n" ++
  "    const h1: u32 = hex_nibble[@intCast((w >> 8) & 0xFF)];\n" ++
  "    const h2: u32 = hex_nibble[@intCast((w >> 16) & 0xFF)];\n" ++
  "    const h3: u32 = hex_nibble[@intCast(w >> 24)];\n" ++
  "    // An invalid byte is 0xFF, so the OR exceeds a nibble exactly then.\n" ++
  "    return .{\n" ++
  "        .cp = (h0 << 12) | (h1 << 8) | (h2 << 4) | h3,\n" ++
  "        .ok = (h0 | h1 | h2 | h3) < 16,\n" ++
  "    };\n" ++
  "}\n"

def refusalFusedSourceText : String :=
  "const Refusal = struct {\n" ++
  "    reason: c_int = 0,\n" ++
  "    offset: u64 = 0,\n" ++
  "    depth: bool = false,\n" ++
  "};\n"

def parserFieldsFusedSourceText : String :=
  "const Parser = struct {\n" ++
  "    doc: [*]const u8,\n" ++
  "    n: u64,\n" ++
  "    i: u64 = 0,\n" ++
  "    snk: *Fused,\n" ++
  "    /// A string body held a byte with the high bit set; only a string body\n" ++
  "    /// can, so this is exactly \"the document is not ASCII\".\n" ++
  "    saw_high: bool = false,\n" ++
  "    refusal: Refusal = .{},\n" ++
  "    /// Whether object keys take the caching constructor.  The cache can only\n" ++
  "    /// become unusable, so the plain path is selected once and never left.\n" ++
  "    cache_on: bool = false,\n"

def failDepthFusedSourceText : String :=
  "    fn fail(self: *Parser, reason: c_int, offset: u64) ScanError {\n" ++
  "        self.refusal = .{ .reason = reason, .offset = offset };\n" ++
  "        return error.Refused;\n" ++
  "    }\n" ++
  "\n" ++
  "    fn failDepth(self: *Parser, offset: u64) ScanError {\n" ++
  "        self.refusal = .{ .reason = sink.reason_depth_exceeded, .offset = offset, .depth = true };\n" ++
  "        return error.Refused;\n" ++
  "    }\n"

def skipWsFusedSourceText : String :=
  "    inline fn skipWs(self: *Parser) void {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        var i = self.i;\n" ++
  "        if (i < n and isWs(d[@intCast(i)])) {\n" ++
  "            i += 1;\n" ++
  "            while (i < n and isWs(d[@intCast(i)])) i += 1;\n" ++
  "            self.i = i;\n" ++
  "        }\n" ++
  "    }\n"

def tailCloseFusedSourceText : String :=
  "    fn tailClose(self: *Parser, start: u64) ScanError!u64 {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        var j = start;\n" ++
  "        while (j < n) {\n" ++
  "            const c = d[@intCast(j)];\n" ++
  "            if (c == '\"') return j;\n" ++
  "            if (c == '\\\\') {\n" ++
  "                j += 2;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            j += 1;\n" ++
  "        }\n" ++
  "        return self.fail(sink.reason_unexpected_end, self.i);\n" ++
  "    }\n"

def sinkReasonUnexpectedEndSourceText : String :=
  "pub const reason_unexpected_end: c_int = 1;\n"

def neLitSinkSourceText : String :=
  "inline fn neLit(q: [*]const u8, n: u64, lit: u64, ln: u32, ei: *u64) bool {\n" ++
  "    if (n == ln) {\n" ++
  "        const w: u64 = @as(*align(1) const u64, @ptrCast(q)).*;\n" ++
  "        const mask: u64 = (@as(u64, 1) << @as(u6, @intCast(8 * ln))) - 1;\n" ++
  "        if ((w & mask) == lit) return true;\n" ++
  "    }\n" ++
  "    var i: u32 = 0;\n" ++
  "    while (i < ln) : (i += 1) {\n" ++
  "        if (@as(u64, i) >= n) {\n" ++
  "            ei.* = i;\n" ++
  "            return false;\n" ++
  "        }\n" ++
  "        if (q[@intCast(i)] != @as(u8, @truncate(lit >> @as(u6, @intCast(8 * i))))) {\n" ++
  "            ei.* = i;\n" ++
  "            return false;\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (n != @as(u64, ln)) {\n" ++
  "        ei.* = ln;\n" ++
  "        return false;\n" ++
  "    }\n" ++
  "    return true;\n" ++
  "}\n"
def hasNoncharByteSinkSourceText : String :=
  "pub fn hasNoncharByte(p: [*]const u8, n: u64) bool {\n" ++
  "    var i: u64 = 0;\n" ++
  "    while (i + 32 <= n) : (i += 32) {\n" ++
  "        const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p + @as(usize, @intCast(i)))).*;\n" ++
  "        const eq = (v == @as(@Vector(32, u8), @splat(0xB7))) |\n" ++
  "            (v == @as(@Vector(32, u8), @splat(0xBF)));\n" ++
  "        const bits: u32 = @bitCast(eq);\n" ++
  "        if (bits != 0) return true;\n" ++
  "    }\n" ++
  "    while (i < n) : (i += 1) {\n" ++
  "        if (p[@intCast(i)] == 0xB7 or p[@intCast(i)] == 0xBF) return true;\n" ++
  "    }\n" ++
  "    return false;\n" ++
  "}\n"


def numGrammarSinkSourceText : String :=
  "inline fn numGrammar(p: [*]const u8, n: u64, errp: *u64) bool {\n" ++
  "    var i: u64 = 0;\n" ++
  "    if (n > 0 and p[0] == '-') i = 1;\n" ++
  "    if (i < n and p[@intCast(i)] == '0' and i + 1 == n) return true;\n" ++
  "    if (i < n and p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {\n" ++
  "        const at: [*]const u8 = p + @as(usize, @intCast(i));\n" ++
  "        const v: @Vector(16, u8) = @as(*align(1) const @Vector(16, u8), @ptrCast(at)).*;\n" ++
  "        const ge_bits: u16 = @bitCast(v >= @as(@Vector(16, u8), @splat('0')));\n" ++
  "        const le_bits: u16 = @bitCast(v <= @as(@Vector(16, u8), @splat('9')));\n" ++
  "        const m: u16 = ge_bits & le_bits;\n" ++
  "        const run: u64 = if (m == 0xFFFF) 16 else @as(u64, @ctz(~m & 0xFFFF));\n" ++
  "        if (i + run == n) return true;\n" ++
  "    }\n" ++
  "    i = 0;\n" ++
  "    if (i < n and p[@intCast(i)] == '-') i += 1;\n" ++
  "    if (i >= n) {\n" ++
  "        errp.* = i;\n" ++
  "        return false;\n" ++
  "    }\n" ++
  "    if (p[@intCast(i)] == '0') {\n" ++
  "        i += 1;\n" ++
  "    } else if (p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {\n" ++
  "        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;\n" ++
  "    } else {\n" ++
  "        errp.* = i;\n" ++
  "        return false;\n" ++
  "    }\n" ++
  "    if (i < n and p[@intCast(i)] == '.') {\n" ++
  "        i += 1;\n" ++
  "        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {\n" ++
  "            errp.* = i;\n" ++
  "            return false;\n" ++
  "        }\n" ++
  "        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;\n" ++
  "    }\n" ++
  "    if (i < n and (p[@intCast(i)] == 'e' or p[@intCast(i)] == 'E')) {\n" ++
  "        i += 1;\n" ++
  "        if (i < n and (p[@intCast(i)] == '+' or p[@intCast(i)] == '-')) i += 1;\n" ++
  "        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {\n" ++
  "            errp.* = i;\n" ++
  "            return false;\n" ++
  "        }\n" ++
  "        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;\n" ++
  "    }\n" ++
  "    if (i != n) {\n" ++
  "        errp.* = i;\n" ++
  "        return false;\n" ++
  "    }\n" ++
  "    return true;\n" ++
  "}\n"

def utf8SeqLenDomSourceText : String :=
  "pub inline fn utf8SeqLen(c: u8) usize {\n" ++
  "    if (c < 0x80) return 1;\n" ++
  "    if (c < 0xE0) return 2;\n" ++
  "    if (c < 0xF0) return 3;\n" ++
  "    return 4;\n" ++
  "}\n"

def utf8SeqCpDomSourceText : String :=
  "pub inline fn utf8SeqCp(p: [*]const u8) u32 {\n" ++
  "    const c = p[0];\n" ++
  "    if (c < 0x80) return c;\n" ++
  "    if (c < 0xE0) return (@as(u32, c & 0x1F) << 6) | @as(u32, p[1] & 0x3F);\n" ++
  "    if (c < 0xF0)\n" ++
  "        return (@as(u32, c & 0x0F) << 12) |\n" ++
  "            (@as(u32, p[1] & 0x3F) << 6) |\n" ++
  "            @as(u32, p[2] & 0x3F);\n" ++
  "    return (@as(u32, c & 0x07) << 18) |\n" ++
  "        (@as(u32, p[1] & 0x3F) << 12) |\n" ++
  "        (@as(u32, p[2] & 0x3F) << 6) |\n" ++
  "        @as(u32, p[3] & 0x3F);\n" ++
  "}\n"

def unicodeWidthDomSourceText : String :=
  "inline fn unicodeWidth(maxchar: u32) u32 {\n" ++
  "    return if (maxchar > 0x10FFFF) 0x10FFFF else maxchar;\n" ++
  "}\n"

def sinkReasonDepthSourceText : String :=
  "pub const reason_depth_exceeded: c_int = 18;\n"
def loadsErrorSourceText : String :=
  "const LoadsError = extern struct {\n" ++
  "    result: c_int,\n" ++
  "    reason: c_int,\n" ++
  "    offset: u64,\n" ++
  "};\n"

/-- Exact text of `PyObject` (`python/src/zigolean_dom.zig:29-32`). -/
def pyObjectDomSourceText : String :=
  "pub const PyObject = extern struct {\n" ++
  "    ob_refcnt: isize,\n" ++
  "    ob_type: ?*anyopaque,\n" ++
  "};\n"

/-- Exact text of the sink's ABI struct declarations
(`python/src/zigolean_sink.zig:30-56`): `S1Carry`, `S1Masks`, `LoadsLimits`
and `LoadsError`. -/
def sinkAbiStructsSourceText : String :=
  "const S1Carry = extern struct {\n" ++
  "    esc_open: u64,\n" ++
  "    esc_ppar: u64,\n" ++
  "    im_carry: u64,\n" ++
  "};\n" ++
  "\n" ++
  "const S1Masks = extern struct {\n" ++
  "    quote: u64,\n" ++
  "    delim: u64,\n" ++
  "    in_string: u64,\n" ++
  "    ws: u64,\n" ++
  "    backslash: u64,\n" ++
  "    ctl: u64,\n" ++
  "};\n" ++
  "\n" ++
  "/// `tape_sink.h`'s limits and error.\n" ++
  "const LoadsLimits = extern struct {\n" ++
  "    max_input_bytes: u64,\n" ++
  "    max_depth: u64,\n" ++
  "    max_tokens: u64,\n" ++
  "};\n" ++
  "\n" ++
  "const LoadsError = extern struct {\n" ++
  "    result: c_int,\n" ++
  "    reason: c_int,\n" ++
  "    offset: u64,\n" ++
  "};\n"

/-- Exact text of the sink's ABI layout assertions
(`python/src/zigolean_sink.zig:936-945`). -/
def sinkComptimeBlockSourceText : String :=
  "comptime {\n" ++
  "    // The C headers' layouts are the ABI; a change here is a change at the\n" ++
  "    // walk's boundary, not a local detail.\n" ++
  "    if (@sizeOf(S1Carry) != 24) @compileError(\"s1_carry layout\");\n" ++
  "    if (@sizeOf(S1Masks) != 48) @compileError(\"s1_masks layout\");\n" ++
  "    if (@sizeOf(LoadsLimits) != 24) @compileError(\"loads_limits layout\");\n" ++
  "    if (@sizeOf(LoadsError) != 16) @compileError(\"loads_error layout\");\n" ++
  "    if (@offsetOf(LoadsError, \"offset\") != 8) @compileError(\"loads_error offset\");\n" ++
  "    if (@sizeOf(u32) != 4 or @sizeOf(u64) != 8) @compileError(\"record width\");\n" ++
  "}\n"

def sinkWalkConstantsSourceText : String :=
  "const walk_ok: c_int = 0;\n" ++
  "const walk_invalid: c_int = 1;\n" ++
  "const walk_limit: c_int = 2;\n" ++
  "const walk_aborted: c_int = 3;\n" ++
  "const walk_failed: c_int = 4;\n"

def walkInvalidLimitSourceText : String :=
  "fn walkInvalid(err: *LoadsError, reason: c_int, offset: u64) c_int {\n" ++
  "    err.result = walk_invalid;\n" ++
  "    err.reason = reason;\n" ++
  "    err.offset = offset;\n" ++
  "    return walk_invalid;\n" ++
  "}\n" ++
  "\n" ++
  "fn walkLimit(err: *LoadsError, reason: c_int, offset: u64) c_int {\n" ++
  "    err.result = walk_limit;\n" ++
  "    err.reason = reason;\n" ++
  "    err.offset = offset;\n" ++
  "    return walk_limit;\n" ++
  "}\n"

def digitRunFusedSourceText : String :=
  "const DigitRun = struct {\n" ++
  "    x: u64,\n" ++
  "    len: u6,\n" ++
  "};\n" ++
  "\n" ++
  "inline fn digitRun(v: u64) DigitRun {\n" ++
  "    const x = v -% 0x3030303030303030;\n" ++
  "    // A digit's byte has a zero high nibble in both `x` and `x + 6`; every\n" ++
  "    // other byte sets one. A borrow from a byte below '0' only reaches later\n" ++
  "    // bytes, and only after a byte that is already not a digit.\n" ++
  "    const h = (x | (x +% 0x0606060606060606)) & 0xF0F0F0F0F0F0F0F0;\n" ++
  "    if (h == 0) return .{ .x = x, .len = 8 };\n" ++
  "    return .{ .x = x, .len = @intCast(@ctz(h) >> 3) };\n" ++
  "}\n"

def digitValueFusedSourceText : String :=
  "inline fn digitValue(x: u64, len: u6) u64 {\n" ++
  "    // Move the run's digits to the eight-byte word's most significant end, so\n" ++
  "    // the pairwise multiply-add below reads them as the run's own value; the\n" ++
  "    // bytes past the run are masked first because they are not digits.\n" ++
  "    const keep: u64 = if (len == 8)\n" ++
  "        ~@as(u64, 0)\n" ++
  "    else\n" ++
  "        (@as(u64, 1) << @as(u6, @intCast(8 * @as(u32, len)))) - 1;\n" ++
  "    const shift: u6 = @intCast(8 * (8 - @as(u32, len)) & 63);\n" ++
  "    const m = (x & keep) << shift;\n" ++
  "    // Pairs first, then two 8-byte-lane multiply-adds pair the four pairs;\n" ++
  "    // the product's high half is the eight-digit value.\n" ++
  "    const a = m *% 10 +% (m >> 8);\n" ++
  "    const lane = 0x000000FF000000FF;\n" ++
  "    const t = ((a & lane) *% 0x000F424000000064) +%\n" ++
  "        (((a >> 16) & lane) *% 0x0000271000000001);\n" ++
  "    return t >> 32;\n" ++
  "}\n"

def sinkRejectConstantsSourceText : String :=
  "const reject_none: u64 = 0;\n" ++
  "const reject_unexpected_byte: u64 = 2;\n" ++
  "const reject_bad_literal: u64 = 3;\n" ++
  "const reject_noncharacter: u64 = 9;\n" ++
  "pub const reject_byte_order_mark: u64 = 16;\n"

def sinkReasonConstantsSourceText : String :=
  "const reason_none: c_int = 0;\n" ++
  "pub const reason_unexpected_end: c_int = 1;\n" ++
  "pub const reason_unexpected_byte: c_int = 2;\n" ++
  "pub const reason_bad_literal: c_int = 3;\n" ++
  "pub const reason_bad_number: c_int = 4;\n" ++
  "const reason_unterminated_string: c_int = 5;\n" ++
  "pub const reason_bad_escape: c_int = 6;\n" ++
  "pub const reason_bad_utf8: c_int = 7;\n" ++
  "pub const reason_unpaired_surrogate: c_int = 8;\n" ++
  "pub const reason_control_character: c_int = 9;\n" ++
  "pub const reason_expected_colon: c_int = 10;\n" ++
  "pub const reason_expected_comma: c_int = 11;\n" ++
  "const reason_expected_close_bracket: c_int = 12;\n" ++
  "const reason_expected_close_brace: c_int = 13;\n" ++
  "pub const reason_trailing_data: c_int = 14;\n" ++
  "pub const reason_byte_order_mark: c_int = 15;\n" ++
  "pub const reason_noncharacter: c_int = 16;\n"

def utf8TailCompleteSinkSourceText : String :=
  "pub fn utf8TailComplete(b: [*]const u8, n: u64) bool {\n" ++
  "    if (n == 0) return true;\n" ++
  "    var i = n - 1;\n" ++
  "    var cont: u64 = 0;\n" ++
  "    while (i > 0 and (b[@intCast(i)] & 0xC0) == 0x80 and cont < 3) {\n" ++
  "        i -= 1;\n" ++
  "        cont += 1;\n" ++
  "    }\n" ++
  "    const c = b[@intCast(i)];\n" ++
  "    const need: u64 = if (c < 0x80)\n" ++
  "        1\n" ++
  "    else if (c >= 0xC2 and c <= 0xDF)\n" ++
  "        2\n" ++
  "    else if (c >= 0xE0 and c <= 0xEF)\n" ++
  "        3\n" ++
  "    else if (c >= 0xF0 and c <= 0xF4)\n" ++
  "        4\n" ++
  "    else\n" ++
  "        return false;\n" ++
  "    return (n - i) == need;\n" ++
  "}\n"

def rejectOfSinkSourceText : String :=
  "pub fn rejectOf(r: c_int) u64 {\n" ++
  "    return switch (r) {\n" ++
  "        reason_unexpected_end => 1,\n" ++
  "        reason_unexpected_byte => reject_unexpected_byte,\n" ++
  "        reason_bad_literal => reject_bad_literal,\n" ++
  "        reason_bad_number => 4,\n" ++
  "        reason_unterminated_string => 5,\n" ++
  "        reason_bad_escape => 6,\n" ++
  "        reason_bad_utf8 => 7,\n" ++
  "        reason_unpaired_surrogate => 8,\n" ++
  "        reason_noncharacter => reject_noncharacter,\n" ++
  "        reason_control_character => 10,\n" ++
  "        reason_expected_colon => 11,\n" ++
  "        reason_expected_comma => 12,\n" ++
  "        reason_expected_close_bracket => 13,\n" ++
  "        reason_expected_close_brace => 14,\n" ++
  "        reason_trailing_data => 15,\n" ++
  "        reason_byte_order_mark => reject_byte_order_mark,\n" ++
  "        else => reject_none,\n" ++
  "    };\n" ++
  "}\n"

def isAsciiFusedSourceText : String :=
  "fn isAscii(doc: [*]const u8, n: u64) bool {\n" ++
  "    var i: u64 = 0;\n" ++
  "    var acc: @Vector(32, u8) = @splat(0);\n" ++
  "    while (i + 32 <= n) : (i += 32) {\n" ++
  "        const p = doc + @as(usize, @intCast(i));\n" ++
  "        const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;\n" ++
  "        acc |= v;\n" ++
  "    }\n" ++
  "    if ((@reduce(.Or, acc) & 0x80) != 0) return false;\n" ++
  "    while (i < n) : (i += 1) {\n" ++
  "        if ((doc[@intCast(i)] & 0x80) != 0) return false;\n" ++
  "    }\n" ++
  "    return true;\n" ++
  "}\n"

def tinyIsWsSourceText : String :=
  "inline fn isWs(c: u8) bool {\n" ++
  "    return c == ' ' or c == '\\n' or c == '\\r' or c == '\\t';\n" ++
  "}\n"

def tinyIsDigitSourceText : String :=
  "inline fn isDigit(c: u8) bool {\n" ++
  "    return c >= '0' and c <= '9';\n" ++
  "}\n"

def bodyNoncharacterSourceText : String :=
  "const body_noncharacter: c_uint = 1;\n"

def reasonNoncharacterSourceText : String :=
  "pub const reason_noncharacter: c_int = 16;\n"

def policyCheckFusedSourceText : String :=
  "    fn policyCheck(self: *Parser, body_start: u64, close: u64, body_high: bool) ScanError!void {\n" ++
  "        // A noncharacter's UTF-8 encoding always holds 0xB7 or 0xBF, so only\n" ++
  "        // a body with a high byte can hold one; scanning the others is a\n" ++
  "        // guaranteed no-op the staged walk performs for every body.\n" ++
  "        if (!body_high) return;\n" ++
  "        var nc: u64 = 0;\n" ++
  "        var sur: u64 = 0;\n" ++
  "        const found = llzig_body_scan(\n" ++
  "            self.doc + @as(usize, @intCast(body_start)),\n" ++
  "            close - body_start,\n" ++
  "            &nc,\n" ++
  "            &sur,\n" ++
  "        );\n" ++
  "        if ((found & body_noncharacter) != 0)\n" ++
  "            return self.fail(sink.reason_noncharacter, body_start + nc);\n" ++
  "    }\n"

def leanllvmJsonUtf8ExternSourceText : String :=
  "extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;\n"

def llzigBodyScanExternSourceText : String :=
  "extern fn llzig_body_scan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) c_uint;\n"

def tinyMaterializeExternSourceText : String :=
  "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;\n"

def tinyFieldsSourceText : String :=
  "const Tiny = struct {\n" ++
  "    doc: [*]const u8,\n" ++
  "    n: u64,\n" ++
  "    i: u64 = 0,\n"

def tinySkipWsSourceText : String :=
  "    fn skipWs(self: *Tiny) void {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        var i = self.i;\n" ++
  "        while (i < n) {\n" ++
  "            if (!isWs(d[@intCast(i)])) break;\n" ++
  "            i += 1;\n" ++
  "        }\n" ++
  "        self.i = i;\n" ++
  "    }\n"

def walkLoadsErrorSourceText : String :=
  "const loads_error = extern struct {\n" ++
  "    result: c_int,\n" ++
  "    reason: c_int,\n" ++
  "    offset: u64,\n" ++
  "};\n"

def walkConstantsSourceText : String :=
  "const LOADS_OK: c_int = 0;\n" ++
  "const LOADS_INVALID: c_int = 1;\n" ++
  "const LOADS_LIMIT: c_int = 2;\n" ++
  "const LOADS_ABORTED: c_int = 3;\n"

def walkInvalidLimitWalkSourceText : String :=
  "fn walkInvalid(err: *loads_error, reason: c_int, offset: u64) c_int {\n" ++
  "    err.result = LOADS_INVALID;\n" ++
  "    err.reason = reason;\n" ++
  "    err.offset = offset;\n" ++
  "    return LOADS_INVALID;\n" ++
  "}\n" ++
  "\n" ++
  "fn walkLimit(err: *loads_error, reason: c_int, offset: u64) c_int {\n" ++
  "    err.result = LOADS_LIMIT;\n" ++
  "    err.reason = reason;\n" ++
  "    err.offset = offset;\n" ++
  "    return LOADS_LIMIT;\n" ++
  "}\n"

def shortUtf8FusedSourceText : String :=
  "fn shortUtf8(p: [*]const u8, n: u64) bool {\n" ++
  "    var i: u64 = 0;\n" ++
  "    while (i < n) {\n" ++
  "        const c = p[@intCast(i)];\n" ++
  "        if (c < 0x80) {\n" ++
  "            i += 1;\n" ++
  "            continue;\n" ++
  "        }\n" ++
  "        var need: u64 = 0;\n" ++
  "        var lo: u8 = 0x80;\n" ++
  "        var hi: u8 = 0xBF;\n" ++
  "        switch (c) {\n" ++
  "            0xC2...0xDF => need = 2,\n" ++
  "            0xE0 => {\n" ++
  "                need = 3;\n" ++
  "                lo = 0xA0;\n" ++
  "            },\n" ++
  "            0xE1...0xEC => need = 3,\n" ++
  "            0xED => {\n" ++
  "                need = 3;\n" ++
  "                hi = 0x9F;\n" ++
  "            },\n" ++
  "            0xEE...0xEF => need = 3,\n" ++
  "            0xF0 => {\n" ++
  "                need = 4;\n" ++
  "                lo = 0x90;\n" ++
  "            },\n" ++
  "            0xF1...0xF3 => need = 4,\n" ++
  "            0xF4 => {\n" ++
  "                need = 4;\n" ++
  "                hi = 0x8F;\n" ++
  "            },\n" ++
  "            else => return false,\n" ++
  "        }\n" ++
  "        if (i + need > n) return false;\n" ++
  "        const second = p[@intCast(i + 1)];\n" ++
  "        if (second < lo or second > hi) return false;\n" ++
  "        var k: u64 = 2;\n" ++
  "        while (k < need) : (k += 1) {\n" ++
  "            if ((p[@intCast(i + k)] & 0xC0) != 0x80) return false;\n" ++
  "        }\n" ++
  "        i += need;\n" ++
  "    }\n" ++
  "    return true;\n" ++
  "}\n"

/-- SHA-256 digests of the exact slices above (inclusive line ranges, newline
terminated), verified out of band with `sed -n 'start,endp' file | sha256sum`. -/
def isWsFusedSha256 : String :=
  "38f6e054d39416cefe0b55fd60c79b0c4e24fb98c6b6d283307fe630c95b5285"
def isWsSinkSha256 : String :=
  "38f6e054d39416cefe0b55fd60c79b0c4e24fb98c6b6d283307fe630c95b5285"
def isDigitFusedSha256 : String :=
  "2b3e325fa945be9247dbee65a1b751ca696bcbeede94d6cfe13ff8f07ded38e6"
def isRunEndFusedSha256 : String :=
  "ab9ffe263e6b23b260ae31489945720c214017885ff716e9a542d2f47962b3f2"
def needsEscapeDumpsSha256 : String :=
  "a7398387613cabc4c53d7828194fcc572a1eeb755fc3b74e519aeb2a714e04b3"
def optionsDumpsSha256 : String :=
  "5102acf2c00c3ae6ca39cfb5282f37f325f904d7d1f23b298b406541232ffe53"
def tokenEndFusedSha256 : String :=
  "d76a75ac3620601e4fbbc09c40357b0b15017e6c75d118bcdd8ba836e4f475eb"
def escapeTableDumpsSha256 : String :=
  "b3f7f4beb24887925057f48ec605b9c621a4cbcd6cea2d8cf80be2525def9fab"
def hexNibbleFusedSha256 : String :=
  "b2f144f6352c451c9b54f2af3cc097c2882abea8fad86e21871294754570a72f"
def hex4AtFusedSha256 : String :=
  "52611643bdbc8bad930029a2e8d124ef08bc9416f291fd6008e6ad3e7209bd58"

def specialMaskFusedSha256 : String :=
  "143eac932e8b1eb83e9e7f02b5560c59fd2ae046cd268fb03e7066b6fdd013af"

def loadsErrorSha256 : String :=
  "ea785eb732dac7c9ec0accea1fe8860cc1b18a9f7e97ab31c654a9f3e3c7f68c"
def sinkWalkConstantsSha256 : String :=
  "d560fd7a81b6fa96154221f021b4935befd81d7eab46b3264e201aa31e4c6a3f"
def walkInvalidLimitSha256 : String :=
  "c501e3d10c2d014a851ab1ecd61643cb37f21ef7963f9a54aaa14be794101432"

def refusalFusedSha256 : String :=
  "339d1bc69e76592a520979daa692751f4c74ac93cb86e49f06d3e34feee71710"
def parserFieldsFusedSha256 : String :=
  "06b81f24eee5054b373b416b07be24bdcb330289623a7863be31c48b84bcb6f0"
def failDepthFusedSha256 : String :=
  "ee5dd6bcb8044de8ad7cc952f0d951d691432e57fa2e3d6d466531eed0e97bf5"
def skipWsFusedSha256 : String :=
  "190a592c207eb27b02af08f1b01b2ad25510061e53236f641a40e333a9eeebc4"
def tailCloseFusedSha256 : String :=
  "ce217357b6740666355ff511322780e1de73e6409d08dbca0ba974ebb851d4be"
def bodyNoncharacterSha256 : String :=
  "e0afdffe0c4ee3117d039d607f6805cc861f39c7c0d09ae5661553de1f109b3e"
def reasonNoncharacterSha256 : String :=
  "a7ab48816131b843a067e4a910f5e6f08244067801ff225ec743d9946f5de03c"
def policyCheckFusedSha256 : String :=
  "94be430159200d8d3191d35c05ee9ec181a9987fe2c9b84fc23f260cde0e1983"
def leanllvmJsonUtf8ExternSha256 : String :=
  "a29bc602c71a478c42e6d5741a8ea724ad57324014fa0c994e9f0fdba93d38f9"
def llzigBodyScanExternSha256 : String :=
  "c09e9873e8f049dc0c91ec71df48b4e83ac093ad75087b7c7b8d1e887f93d2dd"
def tinyMaterializeExternSha256 : String :=
  "7fdf5959b2f686535283c055f2b58ecfb5ab1e36f2823d8049c362e676e8f77f"
def sinkReasonUnexpectedEndSha256 : String :=
  "1f282e2043eb73106fd2213c3af99104254a4cc3f0f3ea7985afc7530d9e590c"
def neLitSinkSha256 : String :=
  "95428b06bb0718a133e3e435ca7ea78b9a2320ac683ae2b30a402e21ebe4e16a"
def hasNoncharByteSinkSha256 : String :=
  "14fefab939cae1e0f7289867ec081ab7de87ff331859168769cc1c6ffbddd976"

def numGrammarSinkSha256 : String :=
  "b777445d03404f1ee67fdef1bdcf04f447fd1c045a0e2961a441c291a26859d8"

def utf8SeqLenDomSha256 : String :=
  "fa200697037289cf82ce3ea1eca1c1d2da3ab579aad424415667de85641b2323"
def utf8SeqCpDomSha256 : String :=
  "29fca068906e093141d3a0d32457f1272a8fa2816977eb6c9bb1e52935a6beae"
def unicodeWidthDomSha256 : String :=
  "3a072fdfe430b47a4a07659c8f31ce13785914bd94414e381e44de5a3ee7b609"

def sinkReasonDepthSha256 : String :=
  "0f171ffaa87ab86a237d573a19609f3b1c333a73362c8238dc198c61cd787852"

def digitRunFusedSha256 : String :=
  "c04a48384f3498c141add387edea3723e464a19c0cacadf9c8fc56e957e72453"
def digitValueFusedSha256 : String :=
  "4503315b50c2d543c71e9ea6e5e601b3e0260c0deb9c754518c73655067ab9c8"

def sinkRejectConstantsSha256 : String :=
  "30fccf2a42fe706cc5c491fa9af9a9002443d95ec650aaaa353fcbfa5ac6f491"
def sinkReasonConstantsSha256 : String :=
  "f9bb347261378a751b43b7c344876cb098a648c36183199a49dff53f31b0e0ec"
def utf8TailCompleteSinkSha256 : String :=
  "0d33ba0d16892d22714a28a01581e545b1e22da2f42bad672a2d0a1d566e0521"
def rejectOfSinkSha256 : String :=
  "5ade61e8e6f719740a46067e1100649a7cab87d709fba86ca98abd9d40cb9c9a"
def isAsciiFusedSha256 : String :=
  "890b1254bfc97c0c997dbcca249b0d14af3f8edfcefe86d061845ab66d1fee9c"
def shortUtf8FusedSha256 : String :=
  "c2d0c23252c81caf4656d39be885aee77279cced5f6fa8c33cf28b40b1f8fda5"

def tinyIsWsSha256 : String :=
  "2766070736146b3e7136a596059b7dfbf69ab4a9ec7617ddd1b21de0b924f96c"
def tinyIsDigitSha256 : String :=
  "04a10726b3b14399830b39be6dd19127583ba07d6fe20a372fdf37c461c79f9e"
def tinyFieldsSha256 : String :=
  "4fe0d8918fbd0a2d781f44d2452e7cc22fbf71738dfa5b4a0588344e03342e62"
def tinySkipWsSha256 : String :=
  "d203c9398c369c9e9bd5d61e4fbc280f6b65b0d06941fd69285d01e03a267bb4"
def walkConstantsSha256 : String :=
  "ae9065a08426722f8ae1c3ad7b891b1642afc33c3ffcaa92ffeba2a2151b46f9"
def walkLoadsErrorSha256 : String :=
  "48a49c19baabea11e33be0392502f29ff118ac9eea86374430de53a0e940b2d5"
def walkInvalidLimitWalkSha256 : String :=
  "8361b7885afb6afce8554c579412f98c5c1114f5508439f4b57ab85f923fc4c5"

/-! ## Source-pinned table data -/

/-- `token_end[b]` uses the existing fused parser byte model. -/
def tokenEndByte (b : Nat) : Bool :=
  Zjson.ParserProof.ModelFused.isRunEnd (UInt8.ofNat b)

def tokenEndValue : TableVal :=
  .array ((List.range 256).map fun i =>
    .scalar (if tokenEndByte i then 1 else 0))

def tokenEndTable : TableDecl :=
  { name := "token_end"
    ty := .array 256 .bool
    value := tokenEndValue }

def escapeTableValue : TableVal :=
  .array ((List.range 256).map fun i =>
    let row := Zjson.Theory.ZigSubset.Encoder.sourceEscapeRow (UInt8.ofNat i)
    .array (row.map fun x => .scalar x.toNat))

def escapeTable : TableDecl :=
  { name := "escape_table"
    ty := .array 256 (.array 8 Ty.u8)
    value := escapeTableValue }

/-- The shipped `hex_nibble` byte table, with the source switch's `0xFF` for
every byte outside the three digit ranges. -/
def hexNibbleByte (b : UInt8) : Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then b.toNat - 0x30
  else if 0x61 ≤ b ∧ b ≤ 0x66 then b.toNat - 0x61 + 10
  else if 0x41 ≤ b ∧ b ≤ 0x46 then b.toNat - 0x41 + 10
  else 0xFF

def hexNibbleValue : TableVal :=
  .array ((List.range 256).map fun i =>
    .scalar (hexNibbleByte (UInt8.ofNat i)))

def hexNibbleTable : TableDecl :=
  { name := "hex_nibble"
    ty := .array 256 Ty.u8
    value := hexNibbleValue }

/-- The shipped `pow10` table of decimal powers in `python/src/zigolean_dumps.zig`. -/
def pow10Values : List Nat :=
  [ 1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000,
    1000000000, 10000000000, 100000000000, 1000000000000,
    10000000000000, 100000000000000, 1000000000000000,
    10000000000000000, 100000000000000000, 1000000000000000000,
    10000000000000000000 ]

def pow10Value : TableVal :=
  .array (pow10Values.map fun n => .scalar n)

def pow10Table : TableDecl :=
  { name := "pow10"
    ty := .array 20 Ty.u64
    value := pow10Value }

/-! ## Encoder span policies -/

private abbrev s100 : Span := ⟨0, 100⟩
private abbrev s8 : Span := ⟨0, 8⟩
private abbrev s1 : Span := ⟨0, 1⟩

private def uniformSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def optionsSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s8, exprSpan := s1,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def noncharacterSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s8, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def plainCtx (sp : EncSpans) (tables : List TableDecl := []) : EncCtx :=
  { tables := tables, spans := sp }

/-- One pinned source slice: symbol, repository-relative file, inclusive line
range, exact text, and its SHA-256 digest (digest checked out of band). -/
structure SourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sourceText : String
  sha256 : String
deriving Repr

def failDomSourceText : String :=
  "pub const Fail = error{ PyError, NoMemory, BadTape };\n"

def scanErrorFusedSourceText : String :=
  "const ScanError = Fail || error{Refused};\n"

def encodeErrorDumpsSourceText : String :=
  "pub const EncodeError = error{\n" ++
  "    NoMemory,\n" ++
  "    UnsupportedType,\n" ++
  "    NonStringKey,\n" ++
  "    NonStringKeyType,\n" ++
  "    IntKeyRange,\n" ++
  "    StrictInteger,\n" ++
  "    CircularReference,\n" ++
  "    DepthExceeded,\n" ++
  "    NonFiniteFloat,\n" ++
  "    UnbalancedContainer,\n" ++
  "    DefaultRecursionLimit,\n" ++
  "    TimeTzinfoSet,\n" ++
  "};\n"

def pow10DumpsSourceText : String :=
  "const pow10 = [20]u64{\n" ++
  "    1,\n" ++
  "    10,\n" ++
  "    100,\n" ++
  "    1000,\n" ++
  "    10000,\n" ++
  "    100000,\n" ++
  "    1000000,\n" ++
  "    10000000,\n" ++
  "    100000000,\n" ++
  "    1000000000,\n" ++
  "    10000000000,\n" ++
  "    100000000000,\n" ++
  "    1000000000000,\n" ++
  "    10000000000000,\n" ++
  "    100000000000000,\n" ++
  "    1000000000000000,\n" ++
  "    10000000000000000,\n" ++
  "    100000000000000000,\n" ++
  "    1000000000000000000,\n" ++
  "    10000000000000000000,\n" ++
  "};\n"

def pow10DumpsSha256 : String :=
  "d3d8772aa4015dfbbc5d5ef670c965a8803697bc2aa6aaa3d95689b33660a5e0"

def pow10FusedSourceText : String :=
  "const pow10 = [_]f64{\n" ++
  "    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,\n" ++
  "    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,\n" ++
  "    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,\n" ++
  "};\n"

def pow10FusedSha256 : String :=
  "38632447ca0bbc3640648c0198f317d80856c34d3978550829b8f873156efc08"

def decimalDigitCountDumpsSourceText : String :=
  "/// Decimal digit count of a `u64`: a base-2 logarithm scaled by log10(2)\n" ++
  "/// gives a guess that one comparison against a power of ten corrects.\n" ++
  "inline fn decimalDigitCount(v: u64) usize {\n" ++
  "    const log2v: u32 = 63 - @clz(v | 1);\n" ++
  "    var d: usize = @intCast((log2v * 1233) >> 12);\n" ++
  "    if (v >= pow10[d + 1]) d += 1;\n" ++
  "    return d + 1;\n" ++
  "}\n"

def decimalDigitCountDumpsSha256 : String :=
  "5c02b88ee527cd605d1242bc7b4e025061a4e44ca6f4eb6fea0a87e3aa12b3a5"

def digitCountDumpsSourceText : String :=
  "inline fn digitCount(negative: bool, magnitude: u64) usize {\n" ++
  "    return decimalDigitCount(magnitude) + @intFromBool(negative);\n" ++
  "}\n"

def digitCountDumpsSha256 : String :=
  "b79e5a8d14707cad201f58d820a7d747a716f811965615a92204f327bdeb3a66"

def sinkCtxSourceText : String :=
  "fn Ctx(comptime S: type) type {\n" ++
  "    return struct {\n" ++
  "        sink: *S,\n" ++
  "        win: [*]const u8,\n" ++
  "        n: u64,\n" ++
  "        b: [*]const u8,\n" ++
  "        ep: [*]const u32,\n" ++
  "        xp: [*]const u32,\n" ++
  "        nxp: u64,\n" ++
  "        depth_lim: u64,\n" ++
  "        k: u64,\n" ++
  "        xj: u64,\n" ++
  "        any_hi: bool,\n" ++
  "        refuse_reason: *u64,\n" ++
  "        refuse_offset: *u64,\n" ++
  "        sink_error: *?Fail,\n" ++
  "        err: *LoadsError,\n" ++
  "    };\n" ++
  "}\n"

def sinkCtxSha256 : String :=
  "ccb023a08089ccbddfed0a709b7eabdc3c661342b17485d7a1e36ec131ea7096"

def sinkFailSourceText : String :=
  "inline fn sinkFail(c: anytype, e: Fail) c_int {\n" ++
  "    c.sink_error.* = e;\n" ++
  "    return walk_failed;\n" ++
  "}\n"

def sinkFailSha256 : String :=
  "7a29648bce704bf8668df41752ff57d7ca17cf0e3982668b81957b352b109948"

def sinkMaterializeSourceText : String :=
  "pub fn materialize(doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {\n" ++
  "    return materializeWith(Sink, doc, n, out);\n" ++
  "}\n"

def sinkMaterializeSha256 : String :=
  "ca799f0330b723928f47e62942c091abdfd94abc9afe2a13b9679adb157081c3"

def findCloseFusedSourceText : String :=
  "    fn findClose(self: *Parser, base0: u64, mask0: u32, pos0: u64) ScanError!u64 {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        var base = base0;\n" ++
  "        var mask = mask0;\n" ++
  "        var pos = pos0;\n" ++
  "        while (true) {\n" ++
  "            const c = d[@intCast(pos)];\n" ++
  "            if (c == '\"') return pos;\n" ++
  "            var advance = false;\n" ++
  "            if (c == '\\\\') {\n" ++
  "                // The escaped byte is at `pos + 1`; resume past it.\n" ++
  "                const next = pos + 2;\n" ++
  "                if (next >= base + 32) {\n" ++
  "                    base = next;\n" ++
  "                    advance = true;\n" ++
  "                } else {\n" ++
  "                    const clear: u5 = @intCast(next - base);\n" ++
  "                    mask &= ~((@as(u32, 1) << clear) - 1);\n" ++
  "                }\n" ++
  "            } else {\n" ++
  "                // A control byte does not end the body; the decoder reports\n" ++
  "                // it at its own offset.\n" ++
  "                mask &= mask - 1;\n" ++
  "            }\n" ++
  "            if (!advance and mask != 0) {\n" ++
  "                pos = base + @as(u64, @ctz(mask));\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            // The current block is spent: load the next one.\n" ++
  "            if (advance) {\n" ++
  "                if (base + 32 > n) return self.tailClose(base);\n" ++
  "            } else {\n" ++
  "                base += 32;\n" ++
  "                if (base + 32 > n) return self.tailClose(base);\n" ++
  "            }\n" ++
  "            const p = d + @as(usize, @intCast(base));\n" ++
  "            mask = specialMask(@as(*align(1) const @Vector(32, u8), @ptrCast(p)).*);\n" ++
  "            while (mask == 0) {\n" ++
  "                base += 32;\n" ++
  "                if (base + 32 > n) return self.tailClose(base);\n" ++
  "                const q = d + @as(usize, @intCast(base));\n" ++
  "                mask = specialMask(@as(*align(1) const @Vector(32, u8), @ptrCast(q)).*);\n" ++
  "            }\n" ++
  "            pos = base + @as(u64, @ctz(mask));\n" ++
  "        }\n" ++
  "    }\n"

def sourcePins : List SourcePin :=
  [ ⟨"isWs (fused)", "python/src/zigolean_fused_ext.zig", 82, 84,
      isWsFusedSourceText, isWsFusedSha256⟩,
    ⟨"isWs (sink)", "python/src/zigolean_sink.zig", 302, 304,
      isWsSinkSourceText, isWsSinkSha256⟩,
    ⟨"isDigit", "python/src/zigolean_fused_ext.zig", 86, 88,
      isDigitFusedSourceText, isDigitFusedSha256⟩,
    ⟨"isRunEnd", "python/src/zigolean_fused_ext.zig", 98, 100,
      isRunEndFusedSourceText, isRunEndFusedSha256⟩,
    ⟨"isNoncharacter", "python/src/zigolean_fused_ext.zig", 102, 104,
      isNoncharacterSourceText,
      "4b6ee2ae390fffdb60db8d966fc8a9587f3848d0d2537c1dba07052370e6640a"⟩,
    ⟨"needsEscape", "python/src/zigolean_dumps.zig", 1278, 1280,
      needsEscapeDumpsSourceText, needsEscapeDumpsSha256⟩,
    ⟨"Options.fromBits", "python/src/zigolean_dumps.zig", 41, 64,
      optionsDumpsSourceText, optionsDumpsSha256⟩,
    ⟨"token_end", "python/src/zigolean_fused_ext.zig", 92, 96,
      tokenEndFusedSourceText, tokenEndFusedSha256⟩,
    ⟨"escape_table", "python/src/zigolean_dumps.zig", 940, 954,
      escapeTableDumpsSourceText, escapeTableDumpsSha256⟩,
    ⟨"hex_nibble", "python/src/zigolean_fused_ext.zig", 116, 129,
      hexNibbleFusedSourceText, hexNibbleFusedSha256⟩,
    ⟨"Hex4/hex4At", "python/src/zigolean_fused_ext.zig", 133, 149,
      hex4AtFusedSourceText, hex4AtFusedSha256⟩,
    ⟨"LoadsError", "python/src/zigolean_sink.zig", 52, 56,
      loadsErrorSourceText, loadsErrorSha256⟩,
    ⟨"PyObject", "python/src/zigolean_dom.zig", 29, 32,
      pyObjectDomSourceText,
      "547eb0c24d624469a70541bdd589d1e04bb25efe38ad1b5e15abd38c71cb1924"⟩,
    ⟨"sink ABI structs", "python/src/zigolean_sink.zig", 30, 56,
      sinkAbiStructsSourceText,
      "af20ca2cda9c6c77f2debd493db1c2d2a800052ea8ffd3f5832524702a99ff1b"⟩,
    ⟨"sink ABI assertions", "python/src/zigolean_sink.zig", 936, 945,
      sinkComptimeBlockSourceText,
      "15b3cb551adc240df4bff0235fe46e8d4b5f81337bbc5b267a58bf6ae312e442"⟩,
    ⟨"sink walk constants", "python/src/zigolean_sink.zig", 107, 111,
      sinkWalkConstantsSourceText, sinkWalkConstantsSha256⟩,
    ⟨"sink.walkInvalid/walkLimit", "python/src/zigolean_sink.zig", 283, 295,
      walkInvalidLimitSourceText, walkInvalidLimitSha256⟩,
    ⟨"Refusal", "python/src/zigolean_fused_ext.zig", 74, 78,
      refusalFusedSourceText, refusalFusedSha256⟩,
    ⟨"Parser fields", "python/src/zigolean_fused_ext.zig", 199, 210,
      parserFieldsFusedSourceText, parserFieldsFusedSha256⟩,
    ⟨"Parser.fail/Parser.failDepth", "python/src/zigolean_fused_ext.zig", 212, 220,
      failDepthFusedSourceText, failDepthFusedSha256⟩,
    ⟨"Parser.skipWs", "python/src/zigolean_fused_ext.zig", 222, 231,
      skipWsFusedSourceText, skipWsFusedSha256⟩,
    ⟨"Parser.tailClose", "python/src/zigolean_fused_ext.zig", 524, 538,
      tailCloseFusedSourceText, tailCloseFusedSha256⟩,
    ⟨"sink.reason_depth_exceeded", "python/src/zigolean_sink.zig", 103, 103,
      sinkReasonDepthSourceText, sinkReasonDepthSha256⟩,
    ⟨"sink.reason_unexpected_end", "python/src/zigolean_sink.zig", 87, 87,
      sinkReasonUnexpectedEndSourceText, sinkReasonUnexpectedEndSha256⟩,
    ⟨"sink.neLit", "python/src/zigolean_sink.zig", 362, 384,
      neLitSinkSourceText, neLitSinkSha256⟩,
    ⟨"sink.hasNoncharByte", "python/src/zigolean_sink.zig", 210, 223,
      hasNoncharByteSinkSourceText, hasNoncharByteSinkSha256⟩,
    ⟨"specialMask", "python/src/zigolean_fused_ext.zig", 108, 113,
      specialMaskFusedSourceText, specialMaskFusedSha256⟩,
    ⟨"sink.numGrammar", "python/src/zigolean_sink.zig", 308, 357,
      numGrammarSinkSourceText, numGrammarSinkSha256⟩,
    ⟨"digitRun", "python/src/zigolean_fused_ext.zig", 162, 175,
      digitRunFusedSourceText, digitRunFusedSha256⟩,
    ⟨"digitValue", "python/src/zigolean_fused_ext.zig", 180, 197,
      digitValueFusedSourceText, digitValueFusedSha256⟩,
    ⟨"sink reject constants", "python/src/zigolean_sink.zig", 78, 82,
      sinkRejectConstantsSourceText, sinkRejectConstantsSha256⟩,
    ⟨"sink reason constants", "python/src/zigolean_sink.zig", 86, 102,
      sinkReasonConstantsSourceText, sinkReasonConstantsSha256⟩,
    ⟨"sink.utf8TailComplete", "python/src/zigolean_sink.zig", 186, 206,
      utf8TailCompleteSinkSourceText, utf8TailCompleteSinkSha256⟩,
    ⟨"sink.rejectOf", "python/src/zigolean_sink.zig", 226, 246,
      rejectOfSinkSourceText, rejectOfSinkSha256⟩,
    ⟨"isAscii", "python/src/zigolean_fused_ext.zig", 1391, 1404,
      isAsciiFusedSourceText, isAsciiFusedSha256⟩,
    ⟨"utf8SeqLen", "python/src/zigolean_dom.zig", 1039, 1044,
      utf8SeqLenDomSourceText, utf8SeqLenDomSha256⟩,
    ⟨"utf8SeqCp", "python/src/zigolean_dom.zig", 1047, 1059,
      utf8SeqCpDomSourceText, utf8SeqCpDomSha256⟩,
    ⟨"unicodeWidth", "python/src/zigolean_dom.zig", 1228, 1230,
      unicodeWidthDomSourceText, unicodeWidthDomSha256⟩,
    ⟨"shortUtf8", "python/src/zigolean_fused_ext.zig", 1411, 1455,
      shortUtf8FusedSourceText, shortUtf8FusedSha256⟩,
    ⟨"tiny token_end", "python/src/zigolean_tiny_ext.zig", 43, 47,
      tokenEndFusedSourceText, tokenEndFusedSha256⟩,
    ⟨"tiny isWs", "python/src/zigolean_tiny_ext.zig", 49, 51,
      tinyIsWsSourceText, tinyIsWsSha256⟩,
    ⟨"tiny isDigit", "python/src/zigolean_tiny_ext.zig", 53, 55,
      tinyIsDigitSourceText, tinyIsDigitSha256⟩,
    ⟨"tiny isRunEnd", "python/src/zigolean_tiny_ext.zig", 57, 59,
      isRunEndFusedSourceText, isRunEndFusedSha256⟩,
    ⟨"tiny isNoncharacter", "python/src/zigolean_tiny_ext.zig", 61, 63,
      isNoncharacterSourceText,
      "4b6ee2ae390fffdb60db8d966fc8a9587f3848d0d2537c1dba07052370e6640a"⟩,
    ⟨"tiny fields", "python/src/zigolean_tiny_ext.zig", 99, 102,
      tinyFieldsSourceText, tinyFieldsSha256⟩,
    ⟨"tiny skipWs", "python/src/zigolean_tiny_ext.zig", 104, 113,
      tinySkipWsSourceText, tinySkipWsSha256⟩,
    ⟨"walk constants", "python/src/zigolean_walk.zig", 50, 53,
      walkConstantsSourceText, walkConstantsSha256⟩,
    ⟨"walk loads_error", "python/src/zigolean_walk.zig", 103, 107,
      walkLoadsErrorSourceText, walkLoadsErrorSha256⟩,
    ⟨"walk isWs", "python/src/zigolean_walk.zig", 193, 195,
      isWsFusedSourceText, isWsFusedSha256⟩,
    ⟨"walk walkInvalid/walkLimit", "python/src/zigolean_walk.zig", 197, 209,
      walkInvalidLimitWalkSourceText, walkInvalidLimitWalkSha256⟩,
    ⟨"dom Fail", "python/src/zigolean_dom.zig", 19, 19,
      failDomSourceText,
      "92c0ccc69ef9220062a70befe960da5ccba23bdf853421fd3f434bd8cb7a3738"⟩,
    ⟨"fused ScanError", "python/src/zigolean_fused_ext.zig", 80, 80,
      scanErrorFusedSourceText,
      "bd79c7eb5c172e98343e677807bdcdb721633ef6ba07f1a7ab470d88dbfa98fd"⟩,
    ⟨"dumps EncodeError", "python/src/zigolean_dumps.zig", 24, 37,
      encodeErrorDumpsSourceText,
      "1705026b28cd61967b673df9eda898b2ff4823117174898f0b16cd4e1ececca4"⟩,
    ⟨"pow10", "python/src/zigolean_dumps.zig", 1106, 1127,
      pow10DumpsSourceText, pow10DumpsSha256⟩,
    ⟨"fused pow10", "python/src/zigolean_fused_ext.zig", 154, 158,
      pow10FusedSourceText, pow10FusedSha256⟩,
    ⟨"decimalDigitCount", "python/src/zigolean_dumps.zig", 1172, 1179,
      decimalDigitCountDumpsSourceText, decimalDigitCountDumpsSha256⟩,
    ⟨"digitCount", "python/src/zigolean_dumps.zig", 238, 240,
      digitCountDumpsSourceText, digitCountDumpsSha256⟩,
    ⟨"Parser.findClose", "python/src/zigolean_fused_ext.zig", 475, 521,
      findCloseFusedSourceText,
      "45c1f2e9bf1b48d903a2931d01c14bcf3cb8abe239a3f53e9cb5888dbbd58d22"⟩,
    ⟨"sink.Ctx", "python/src/zigolean_sink.zig", 263, 281,
      sinkCtxSourceText, sinkCtxSha256⟩,
    ⟨"sink.sinkFail", "python/src/zigolean_sink.zig", 297, 300,
      sinkFailSourceText, sinkFailSha256⟩,
    ⟨"sink.materialize", "python/src/zigolean_sink.zig", 743, 745,
      sinkMaterializeSourceText, sinkMaterializeSha256⟩ ]



private def isLowerHexDigest (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem sourcePins_count : sourcePins.length = 61 := by decide


set_option maxHeartbeats 1000000 in
theorem sourcePins_digests :
    sourcePins.all (fun p => isLowerHexDigest p.sha256) = true := by
  decide

/-! ## Encoded programs -/

def isWsFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u8⟩]
    ret := .bool
    body :=
      .ret s100
        (.binop s100 .bool .or
          (.binop s100 .bool .or
            (.binop s100 .bool .or
              (.binop s100 .bool .eq (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x20))
              (.binop s100 .bool .eq (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x0A)))
            (.binop s100 .bool .eq (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x0D)))
          (.binop s100 .bool .eq (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x09))) }

def isWsProgram : Program :=
  { funcs := [isWsFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def isDigitFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u8⟩]
    ret := .bool
    body :=
      .ret s100
        (.binop s100 .bool .and
          (.binop s100 .bool .ge (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x30))
          (.binop s100 .bool .le (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x39))) }

def isDigitProgram : Program :=
  { funcs := [isDigitFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def isRunEndFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u8⟩]
    ret := .bool
    body :=
      .ret s100
        (.index s100 .bool
          (.tableConst s100 (.array 256 .bool) "token_end")
          (.local s100 0 Ty.u8)) }

def isRunEndProgram : Program :=
  { funcs := [isRunEndFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [tokenEndTable] }

def needsEscapeFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u8⟩]
    ret := .bool
    body :=
      .ret s100
        (.binop s100 .bool .ne
          (.index s100 Ty.u8
            (.index s100 (.array 8 Ty.u8)
              (.tableConst s100 (.array 256 (.array 8 Ty.u8)) "escape_table")
              (.local s100 0 Ty.u8))
            (.intLit s100 Ty.usize 7))
          (.intLit s100 Ty.u8 0)) }

def needsEscapeProgram : Program :=
  { funcs := [needsEscapeFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [escapeTable] }

def digitRunTy : Ty :=
  .strct "DigitRun" false [("x", Ty.u64), ("len", .int false 6)]

def digitRunFunc : Func :=
  let xInit : Expr :=
    .binop s100 Ty.u64 .subWrap
      (.local s100 0 Ty.u64)
      (.intLit s100 Ty.u64 3472328296227680304)
  let hInit : Expr :=
    .binop s100 Ty.u64 .bitAnd
      (.binop s100 Ty.u64 .bitOr
        (.local s100 1 Ty.u64)
        (.binop s100 Ty.u64 .addWrap
          (.local s100 1 Ty.u64)
          (.intLit s100 Ty.u64 434041037028460038)))
      (.intLit s100 Ty.u64 17361641481138401520)
  let cond : Expr :=
    .binop s100 .bool .eq
      (.local s100 2 Ty.u64)
      (.intLit s100 Ty.u64 0)
  let retEight : Stmt :=
    .ret s100
      (.structLit s100 digitRunTy
        [("x", .local s100 1 Ty.u64),
         ("len", .intLit s100 (.int false 6) 8)])
  let retCtz : Stmt :=
    .ret s100
      (.structLit s100 digitRunTy
        [("x", .local s100 1 Ty.u64),
         ("len",
           .cast s100 .intCast (.int false 6)
             (.binop s100 Ty.u64 .shr
               (.builtin s100 Ty.u64 .ctz [.local s100 2 Ty.u64])
               (.intLit s100 Ty.u64 3)))])
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u64⟩]
    ret := digitRunTy
    body :=
      .decl s100 .const 1 Ty.u64 xInit
        (.decl s100 .const 2 Ty.u64 hInit
          (.seq s100
            (.ite s100 cond retEight (.skip s100))
            retCtz)) }

def digitRunProgram : Program :=
  { funcs := [digitRunFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def digitValueFunc : Func :=
  let u6 : Ty := .int false 6
  let lenLocal : Expr := .local s100 1 u6
  let keepCond : Expr :=
    .binop s100 .bool .eq
      (.local s100 1 u6)
      (.intLit s100 u6 8)
  let keepThen : Expr :=
    .unop s100 Ty.u64 .bitNot
      (.cast s100 .ascribe Ty.u64
        (.intLit s100 Ty.u64 0))
  let keepElse : Expr :=
    .binop s100 Ty.u64 .sub
      (.binop s100 Ty.u64 .shl
        (.cast s100 .ascribe Ty.u64
          (.intLit s100 Ty.u64 1))
        (.cast s100 .ascribe u6
          (.cast s100 .intCast u6
            (.binop s100 Ty.u32 .mul
              (.intLit s100 Ty.u32 8)
              (.cast s100 .ascribe Ty.u32 lenLocal)))))
      (.intLit s100 Ty.u64 1)
  let keepInit : Expr :=
    .ifE s100 Ty.u64 keepCond keepThen keepElse
  let shiftInit : Expr :=
    .cast s100 .intCast u6
      (.binop s100 Ty.u32 .bitAnd
        (.binop s100 Ty.u32 .mul
          (.intLit s100 Ty.u32 8)
          (.binop s100 Ty.u32 .sub
            (.intLit s100 Ty.u32 8)
            (.cast s100 .ascribe Ty.u32 lenLocal)))
        (.intLit s100 Ty.u32 63))
  let mInit : Expr :=
    .binop s100 Ty.u64 .shl
      (.binop s100 Ty.u64 .bitAnd
        (.local s100 0 Ty.u64)
        (.local s100 2 Ty.u64))
      (.cast s100 .ascribe Ty.u64
        (.local s100 3 u6))
  let aInit : Expr :=
    .binop s100 Ty.u64 .addWrap
      (.binop s100 Ty.u64 .mulWrap
        (.local s100 4 Ty.u64)
        (.intLit s100 Ty.u64 10))
      (.binop s100 Ty.u64 .shr
        (.local s100 4 Ty.u64)
        (.intLit s100 Ty.u64 8))
  let laneInit : Expr :=
    .intLit s100 Ty.u64 1095216660735
  let tInit : Expr :=
    .binop s100 Ty.u64 .addWrap
      (.binop s100 Ty.u64 .mulWrap
        (.binop s100 Ty.u64 .bitAnd
          (.local s100 5 Ty.u64)
          (.local s100 6 Ty.u64))
        (.intLit s100 Ty.u64 4294967296000100))
      (.binop s100 Ty.u64 .mulWrap
        (.binop s100 Ty.u64 .bitAnd
          (.binop s100 Ty.u64 .shr
            (.local s100 5 Ty.u64)
            (.intLit s100 Ty.u64 16))
          (.local s100 6 Ty.u64))
        (.intLit s100 Ty.u64 42949672960001))
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u64⟩, ⟨s100, 1, u6⟩]
    ret := Ty.u64
    body :=
      .decl s100 .const 2 Ty.u64 keepInit
        (.decl s100 .const 3 u6 shiftInit
          (.decl s100 .const 4 Ty.u64 mInit
            (.decl s100 .const 5 Ty.u64 aInit
              (.decl s100 .const 6 Ty.u64 laneInit
                (.decl s100 .const 7 Ty.u64 tInit
                  (.ret s100
                    (.binop s100 Ty.u64 .shr
                      (.local s100 7 Ty.u64)
                      (.intLit s100 Ty.u64 32)))))))) }

def digitValueProgram : Program :=
  { funcs := [digitValueFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def hex4Ty : Ty :=
  .strct "Hex4" false [("cp", Ty.u32), ("ok", .bool)]

def hex4AtFunc : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let wExpr : Expr :=
    .deref s100 Ty.u32
      (.cast s100 .ascribe (.ptr true Ty.u32)
        (.cast s100 .ptrCast (.ptr true Ty.u32)
          (.local s100 0 pTy)))
  let nibbleAt (shift : Nat) : Expr :=
    let w := Expr.local s100 1 Ty.u32
    let masked :=
      if shift = 0 then
        Expr.binop s100 Ty.u32 .bitAnd w (Expr.intLit s100 Ty.u32 0xFF)
      else if shift = 24 then
        Expr.binop s100 Ty.u32 .shr w (Expr.intLit s100 Ty.u32 shift)
      else
        Expr.binop s100 Ty.u32 .bitAnd
          (Expr.binop s100 Ty.u32 .shr w (Expr.intLit s100 Ty.u32 shift))
          (Expr.intLit s100 Ty.u32 0xFF)
    let idx :=
      Expr.cast s100 .intCast Ty.usize masked
    let elemExpr :=
      Expr.index s100 Ty.u8
        (Expr.tableConst s100 (.array 256 Ty.u8) "hex_nibble") idx
    Expr.cast s100 .ascribe Ty.u32 elemExpr
  let h0 := Expr.local s100 2 Ty.u32
  let h1 := Expr.local s100 3 Ty.u32
  let h2 := Expr.local s100 4 Ty.u32
  let h3 := Expr.local s100 5 Ty.u32
  let cpExpr : Expr :=
    Expr.binop s100 Ty.u32 .bitOr
      (Expr.binop s100 Ty.u32 .bitOr
        (Expr.binop s100 Ty.u32 .bitOr
          (Expr.binop s100 Ty.u32 .shl h0 (Expr.intLit s100 Ty.u32 12))
          (Expr.binop s100 Ty.u32 .shl h1 (Expr.intLit s100 Ty.u32 8)))
        (Expr.binop s100 Ty.u32 .shl h2 (Expr.intLit s100 Ty.u32 4)))
      h3
  let okExpr : Expr :=
    Expr.binop s100 .bool .lt
      (Expr.binop s100 Ty.u32 .bitOr
        (Expr.binop s100 Ty.u32 .bitOr
          (Expr.binop s100 Ty.u32 .bitOr h0 h1) h2) h3)
      (Expr.intLit s100 Ty.u32 16)
  let retBody : Stmt :=
    .ret s100 (.structLit s100 hex4Ty [("cp", cpExpr), ("ok", okExpr)])
  let declH3 : Stmt := .decl s100 .const 5 Ty.u32 (nibbleAt 24) retBody
  let declH2 : Stmt := .decl s100 .const 4 Ty.u32 (nibbleAt 16) declH3
  let declH1 : Stmt := .decl s100 .const 3 Ty.u32 (nibbleAt 8) declH2
  let declH0 : Stmt := .decl s100 .const 2 Ty.u32 (nibbleAt 0) declH1
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩]
    ret := hex4Ty
    body := .decl s100 .const 1 Ty.u32 wExpr declH0 }

def hex4AtProgram : Program :=
  { funcs := [hex4AtFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [hexNibbleTable] }

/-- The source-encoded `sink.neLit` slice: the padded fast path compare and the
byte loop with its `ei` write-backs, in Z0. -/
def neLitFunc : Func :=
  let qTy : Ty := .manyPtr true Ty.u8
  let eiTy : Ty := .ptr false Ty.u64
  let q : Expr := .local s100 0 qTy
  let n : Expr := .local s100 1 Ty.u64
  let lit : Expr := .local s100 2 Ty.u64
  let ln : Expr := .local s100 3 Ty.u32
  let ei : Expr := .local s100 4 eiTy
  let ln64 : Expr := .cast s100 .ascribe Ty.u64 ln
  let iLoc : Expr := .local s100 5 Ty.u32
  let i64 : Expr := .cast s100 .ascribe Ty.u64 iLoc
  let u6Ty : Ty := Ty.int false 6
  let wExpr : Expr :=
    .deref s100 Ty.u64
      (.cast s100 .ascribe (.ptr true Ty.u64)
        (.cast s100 .ptrCast (.ptr true Ty.u64) q))
  let mul8 (e : Expr) : Expr :=
    .binop s100 Ty.u32 .mul (.intLit s100 Ty.u32 8) e
  let toU6 (e : Expr) : Expr :=
    .cast s100 .ascribe u6Ty (.cast s100 .intCast u6Ty e)
  let maskExpr : Expr :=
    .binop s100 Ty.u64 .sub
      (.binop s100 Ty.u64 .shl
        (.cast s100 .ascribe Ty.u64 (.intLit s100 Ty.u64 1))
        (toU6 (mul8 ln)))
      (.intLit s100 Ty.u64 1)
  let w : Expr := .local s100 5 Ty.u64
  let mask : Expr := .local s100 6 Ty.u64
  let skip : Stmt := .skip s100
  let retTrue : Stmt := .ret s100 (.boolLit s100 true)
  let retFalse : Stmt := .ret s100 (.boolLit s100 false)
  let innerIf : Stmt :=
    .seq s100
      (.ite s100
        (.binop s100 .bool .eq (.binop s100 Ty.u64 .bitAnd w mask) lit)
        retTrue skip)
      skip
  let thenOuter : Stmt :=
    .decl s100 .const 5 Ty.u64 wExpr
      (.decl s100 .const 6 Ty.u64 maskExpr innerIf)
  let condOuter : Expr := .binop s100 .bool .eq n ln64
  let storeI : Stmt := .store s100 ei (.intLit s100 Ty.usize 0) i64
  let storeLn : Stmt := .store s100 ei (.intLit s100 Ty.usize 0) ln64
  let thenWrite : Stmt := .seq s100 storeI retFalse
  let cond1 : Expr :=
    .binop s100 .bool .ge (.cast s100 .ascribe Ty.u64 iLoc) n
  let if1 : Stmt :=
    .ite s100 cond1 thenWrite skip
  let truncExpr : Expr :=
    .cast s100 .truncate Ty.u8
      (.binop s100 Ty.u64 .shr lit (toU6 (mul8 iLoc)))
  let rhs2 : Expr := .cast s100 .ascribe Ty.u8 truncExpr
  let idxExpr : Expr :=
    .index s100 Ty.u8 q (.cast s100 .intCast Ty.usize iLoc)
  let cond2 : Expr := .binop s100 .bool .ne idxExpr rhs2
  let then2 : Stmt := .seq s100 storeI retFalse
  let if2 : Stmt :=
    .seq s100 (.ite s100 cond2 then2 skip) skip
  let bodyBranch : Stmt :=
    .seq s100 if1 if2
  let condWhile : Expr := .binop s100 .bool .lt iLoc ln
  let contRhs : Expr :=
    .binop s100 Ty.u32 .add iLoc (.intLit s100 Ty.u32 1)
  let contStmt : Stmt := .seq s100 (.assign s100 5 contRhs) skip
  let whileStmt : Stmt :=
    .while s100 condWhile none (.seq s100 bodyBranch contStmt)
  let cond3 : Expr := .binop s100 .bool .ne n ln64
  let then3 : Stmt := .seq s100 storeLn retFalse
  let if3 : Stmt :=
    .seq s100 (.ite s100 cond3 then3 skip) retTrue
  let afterWhile : Stmt := if3
  let declI : Stmt :=
    .decl s100 .var 5 Ty.u32 (.intLit s100 Ty.u32 0)
      (.seq s100 whileStmt afterWhile)
  let outerIf : Stmt :=
    .seq s100 (.ite s100 condOuter thenOuter skip) declI
  { span := s100
    id := 0
    params := [⟨s100, 0, qTy⟩, ⟨s100, 1, Ty.u64⟩, ⟨s100, 2, Ty.u64⟩,
      ⟨s100, 3, Ty.u32⟩, ⟨s100, 4, eiTy⟩]
    ret := .bool
    body := outerIf }

def neLitProgram : Program :=
  { funcs := [neLitFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-- The source-encoded `sink.numGrammar` slice: the optional sign and scalar
forms, the 16-lane digit-run vector probe, and the decimal fraction/exponent
scans, with `if` expression, `@bitCast`, `@ctz`, and bitwise-not in Z0. -/
def numGrammarFunc : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let errpTy : Ty := .ptr false Ty.u64
  let p : Expr := .local s100 0 pTy
  let n : Expr := .local s100 1 Ty.u64
  let errp : Expr := .local s100 2 errpTy
  let i : Expr := .local s100 3 Ty.u64
  let atPtr : Expr := .local s100 4 pTy
  let v : Expr := .local s100 5 (.vector 16 Ty.u8)
  let geBits : Expr := .local s100 6 Ty.u16
  let leBits : Expr := .local s100 7 Ty.u16
  let m : Expr := .local s100 8 Ty.u16
  let run : Expr := .local s100 9 Ty.u64
  let skip : Stmt := .skip s100
  let pAtI : Expr :=
    .index s100 Ty.u8 p (.cast s100 .intCast Ty.usize i)
  let assignInc : Stmt :=
    .assign s100 3 (.binop s100 Ty.u64 .add i (.intLit s100 Ty.u64 1))
  let incI : Stmt := .seq s100 assignInc skip
  let retTrue : Stmt := .ret s100 (.boolLit s100 true)
  let retFalse : Stmt := .ret s100 (.boolLit s100 false)
  let storeI : Stmt :=
    .store s100 errp (.intLit s100 Ty.usize 0) i
  let storeRetFalse : Stmt := .seq s100 storeI retFalse
  let cond2 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .gt n (.intLit s100 Ty.u64 0))
      (.binop s100 .bool .eq
        (.index s100 Ty.u8 p (.intLit s100 Ty.usize 0))
        (.intLit s100 Ty.u8 0x2D))
  let cond3 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .and
        (.binop s100 .bool .lt i n)
        (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x30)))
      (.binop s100 .bool .eq
        (.binop s100 Ty.u64 .add i (.intLit s100 Ty.u64 1))
        n)
  let cond4 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .and
        (.binop s100 .bool .lt i n)
        (.binop s100 .bool .ge pAtI (.intLit s100 Ty.u8 0x31)))
      (.binop s100 .bool .le pAtI (.intLit s100 Ty.u8 0x39))
  let atInit : Expr :=
    .binop s100 pTy .add p
      (.cast s100 .ascribe Ty.usize
        (.cast s100 .intCast Ty.usize i))
  let vPtrTy : Ty := .ptr true (.vector 16 Ty.u8)
  let vInit : Expr :=
    .deref s100 (.vector 16 Ty.u8)
      (.cast s100 .ascribe vPtrTy
        (.cast s100 .ptrCast vPtrTy atPtr))
  let splat0 : Expr :=
    .cast s100 .ascribe (.vector 16 Ty.u8)
      (.builtin s100 (.vector 16 Ty.u8) .splat
        [.intLit s100 Ty.u8 0x30])
  let splat9 : Expr :=
    .cast s100 .ascribe (.vector 16 Ty.u8)
      (.builtin s100 (.vector 16 Ty.u8) .splat
        [.intLit s100 Ty.u8 0x39])
  let geInit : Expr :=
    .cast s100 .bitCast Ty.u16
      (.binop s100 (.vector 16 .bool) .ge v splat0)
  let leInit : Expr :=
    .cast s100 .bitCast Ty.u16
      (.binop s100 (.vector 16 .bool) .le v splat9)
  let mInit : Expr :=
    .binop s100 Ty.u16 .bitAnd geBits leBits
  let ctzArg : Expr :=
    .binop s100 Ty.u16 .bitAnd
      (.unop s100 Ty.u16 .bitNot m)
      (.intLit s100 Ty.u16 0xFFFF)
  let runInit : Expr :=
    .ifE s100 Ty.u64
      (.binop s100 .bool .eq m (.intLit s100 Ty.u16 0xFFFF))
      (.intLit s100 Ty.u64 16)
      (.cast s100 .ascribe Ty.u64
        (.builtin s100 Ty.u16 .ctz [ctzArg]))
  let condInner : Expr :=
    .binop s100 .bool .eq
      (.binop s100 Ty.u64 .add i run)
      n
  let innerIf : Stmt :=
    .seq s100
      (.ite s100 condInner retTrue skip)
      skip
  let block4 : Stmt :=
    .decl s100 .const 4 pTy atInit
      (.decl s100 .const 5 (.vector 16 Ty.u8) vInit
        (.decl s100 .const 6 Ty.u16 geInit
          (.decl s100 .const 7 Ty.u16 leInit
            (.decl s100 .const 8 Ty.u16 mInit
              (.decl s100 .const 9 Ty.u64 runInit innerIf)))))
  let cond6 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .lt i n)
      (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x2D))
  let cond7 : Expr := .binop s100 .bool .ge i n
  let cond8 : Expr :=
    .binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x30)
  let condB : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .ge pAtI (.intLit s100 Ty.u8 0x31))
      (.binop s100 .bool .le pAtI (.intLit s100 Ty.u8 0x39))
  let condLoop : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .and
        (.binop s100 .bool .lt i n)
        (.binop s100 .bool .ge pAtI (.intLit s100 Ty.u8 0x30)))
      (.binop s100 .bool .le pAtI (.intLit s100 Ty.u8 0x39))
  let whileLoopStmt : Stmt :=
    .seq s100 (.while s100 condLoop none incI) skip
  let innerIfB : Stmt :=
    .seq s100
      (.ite s100 condB whileLoopStmt storeRetFalse)
      skip
  let cond9 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .lt i n)
      (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x2E))
  let condD : Expr :=
    .binop s100 .bool .or
      (.binop s100 .bool .or
        (.binop s100 .bool .ge i n)
        (.binop s100 .bool .lt pAtI (.intLit s100 Ty.u8 0x30)))
      (.binop s100 .bool .gt pAtI (.intLit s100 Ty.u8 0x39))
  let innerDStmt : Stmt :=
    .seq s100
      (.ite s100 condD storeRetFalse skip)
      whileLoopStmt
  let block9 : Stmt :=
    .seq s100 assignInc innerDStmt
  let cond10 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .lt i n)
      (.binop s100 .bool .or
        (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x65))
        (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x45)))
  let condF : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .lt i n)
      (.binop s100 .bool .or
        (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x2B))
        (.binop s100 .bool .eq pAtI (.intLit s100 Ty.u8 0x2D)))
  let block10 : Stmt :=
    .seq s100 assignInc
      (.seq s100
        (.ite s100 condF incI skip)
        innerDStmt)
  let cond11 : Expr := .binop s100 .bool .ne i n
  let body11 : Stmt :=
    .seq s100 (.ite s100 cond11 storeRetFalse skip) retTrue
  let body10 : Stmt :=
    .seq s100 (.ite s100 cond10 block10 skip) body11
  let body9 : Stmt :=
    .seq s100 (.ite s100 cond9 block9 skip) body10
  let body8 : Stmt :=
    .seq s100 (.ite s100 cond8 incI innerIfB) body9
  let body7 : Stmt :=
    .seq s100 (.ite s100 cond7 storeRetFalse skip) body8
  let body6 : Stmt :=
    .seq s100 (.ite s100 cond6 incI skip) body7
  let body5 : Stmt :=
    .seq s100 (.assign s100 3 (.intLit s100 Ty.u64 0)) body6
  let body4 : Stmt :=
    .seq s100 (.ite s100 cond4 block4 skip) body5
  let body3 : Stmt :=
    .seq s100 (.ite s100 cond3 retTrue skip) body4
  let then2 : Stmt :=
    .seq s100 (.assign s100 3 (.intLit s100 Ty.u64 1)) skip
  let body2 : Stmt :=
    .seq s100 (.ite s100 cond2 then2 skip) body3
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩, ⟨s100, 1, Ty.u64⟩, ⟨s100, 2, errpTy⟩]
    ret := .bool
    body :=
      .decl s100 .var 3 Ty.u64 (.intLit s100 Ty.u64 0) body2 }

def numGrammarProgram : Program :=
  { funcs := [numGrammarFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-- The source-encoded `sink.hasNoncharByte` slice: a 32-byte vector scan for
`0xB7`/`0xBF` followed by the scalar tail loop. -/
def hasNoncharByteFunc : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let pExpr : Expr := .local s100 0 pTy
  let nExpr : Expr := .local s100 1 Ty.u64
  let iExpr : Expr := .local s100 2 Ty.u64
  let skip : Stmt := .skip s100
  let retTrue : Stmt := .ret s100 (.boolLit s100 true)
  let retFalse : Stmt := .ret s100 (.boolLit s100 false)
  let idxUsize : Expr :=
    .cast s100 .ascribe Ty.usize
      (.cast s100 .intCast Ty.usize iExpr)
  let atExpr : Expr :=
    .binop s100 pTy .add pExpr idxUsize
  let vecPtrTy : Ty := .ptr true (.vector 32 Ty.u8)
  let vecExpr : Expr :=
    .deref s100 (.vector 32 Ty.u8)
      (.cast s100 .ascribe vecPtrTy
        (.cast s100 .ptrCast vecPtrTy atExpr))
  let splatCast (b : Nat) : Expr :=
    .cast s100 .ascribe (.vector 32 Ty.u8)
      (.builtin s100 (.vector 32 Ty.u8) .splat
        [.intLit s100 Ty.u8 b])
  let eqExpr : Expr :=
    .binop s100 (.vector 32 .bool) .bitOr
      (.binop s100 (.vector 32 .bool) .eq
        (.local s100 3 (.vector 32 Ty.u8))
        (splatCast 0xB7))
      (.binop s100 (.vector 32 .bool) .eq
        (.local s100 3 (.vector 32 Ty.u8))
        (splatCast 0xBF))
  let bitsExpr : Expr :=
    .cast s100 .bitCast Ty.u32
      (.local s100 4 (.vector 32 .bool))
  let ifCond : Expr :=
    .binop s100 .bool .ne
      (.local s100 5 Ty.u32)
      (.intLit s100 Ty.u32 0)
  let ifStmt : Stmt :=
    .seq s100 (.ite s100 ifCond retTrue skip) skip
  let body1 : Stmt :=
    .decl s100 .const 3 (.vector 32 Ty.u8) vecExpr
      (.decl s100 .const 4 (.vector 32 .bool) eqExpr
        (.decl s100 .const 5 Ty.u32 bitsExpr ifStmt))
  let cond1 : Expr :=
    .binop s100 .bool .le
      (.binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 32))
      nExpr
  let cont1 : Stmt :=
    .seq s100
      (.assign s100 2
        (.binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 32)))
      skip
  let fullBody1 : Stmt := .seq s100 body1 cont1
  let while1 : Stmt := .while s100 cond1 none fullBody1
  let idxExpr : Expr :=
    .index s100 Ty.u8 pExpr
      (.cast s100 .intCast Ty.usize iExpr)
  let condL : Expr :=
    .binop s100 .bool .eq idxExpr (.intLit s100 Ty.u8 0xB7)
  let condR : Expr :=
    .binop s100 .bool .eq idxExpr (.intLit s100 Ty.u8 0xBF)
  let if2Cond : Expr := .binop s100 .bool .or condL condR
  let if2 : Stmt :=
    .seq s100 (.ite s100 if2Cond retTrue skip) skip
  let cond2 : Expr := .binop s100 .bool .lt iExpr nExpr
  let cont2 : Stmt :=
    .seq s100
      (.assign s100 2
        (.binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 1)))
      skip
  let fullBody2 : Stmt := .seq s100 if2 cont2
  let while2 : Stmt := .while s100 cond2 none fullBody2
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩, ⟨s100, 1, Ty.u64⟩]
    ret := .bool
    body :=
      .decl s100 .var 2 Ty.u64 (.intLit s100 Ty.u64 0)
        (.seq s100 while1 (.seq s100 while2 retFalse)) }

def hasNoncharByteProgram : Program :=
  { funcs := [hasNoncharByteFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }


/-- The source-encoded `specialMask` slice: lane-wise vector comparisons and
bitwise OR over a 32-lane `u8` parameter, `@splat` materialized as a builtin,
and a boolean-vector `@bitCast` to `u32`. -/
def specialMaskFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .vector 32 Ty.u8⟩]
    ret := Ty.u32
    body :=
      .decl s100 .const 1 (.vector 32 .bool)
        (.binop s100 (.vector 32 .bool) .eq
          (.local s100 0 (.vector 32 Ty.u8))
          (.cast s100 .ascribe (.vector 32 Ty.u8)
            (.builtin s100 (.vector 32 Ty.u8) .splat
              [.intLit s100 Ty.u8 0x22])))
        (.decl s100 .const 2 (.vector 32 .bool)
          (.binop s100 (.vector 32 .bool) .eq
            (.local s100 0 (.vector 32 Ty.u8))
            (.cast s100 .ascribe (.vector 32 Ty.u8)
              (.builtin s100 (.vector 32 Ty.u8) .splat
                [.intLit s100 Ty.u8 0x5C])))
          (.decl s100 .const 3 (.vector 32 .bool)
            (.binop s100 (.vector 32 .bool) .lt
              (.local s100 0 (.vector 32 Ty.u8))
              (.cast s100 .ascribe (.vector 32 Ty.u8)
                (.builtin s100 (.vector 32 Ty.u8) .splat
                  [.intLit s100 Ty.u8 0x20])))
            (.ret s100
              (.cast s100 .bitCast Ty.u32
                (.binop s100 (.vector 32 .bool) .bitOr
                  (.binop s100 (.vector 32 .bool) .bitOr
                    (.local s100 1 (.vector 32 .bool))
                    (.local s100 2 (.vector 32 .bool)))
                  (.local s100 3 (.vector 32 .bool)))))))}

def specialMaskId2Func : Func := { specialMaskFunc with id := 2 }

def specialMaskProgram : Program :=
  { funcs := [specialMaskFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-- The typed `LoadsError` record declaration pinned at `sink:52-56`. -/
def loadsErrorTy : Ty :=
  .strct "LoadsError" true
    [("result", Ty.cInt), ("reason", Ty.cInt), ("offset", Ty.u64)]

def loadsErrorPtrTy : Ty := .ptr false loadsErrorTy

def walkInvalidGlobal : GlobalDecl := ⟨"walk_invalid", Ty.cInt, 1⟩
def walkLimitGlobal : GlobalDecl := ⟨"walk_limit", Ty.cInt, 2⟩

def sinkWalkGlobals : List GlobalDecl :=
  [⟨"walk_ok", Ty.cInt, 0⟩, walkInvalidGlobal,
   walkLimitGlobal, ⟨"walk_aborted", Ty.cInt, 3⟩,
   ⟨"walk_failed", Ty.cInt, 4⟩]

/-- The pinned x86-64 C layout for `LoadsError`: two 32-bit `c_int` fields
at byte offsets 0 and 4, then a 64-bit `u64` at byte offset 8. This is an
externally supplied `LayoutTable` ABI fact, not derived from the source
declaration; the declaration itself is encoded by `encodeSourceCtx?` below. -/
def loadsErrorLayout : LayoutTable :=
  [("LoadsError", ⟨16, [("result", 0), ("reason", 4), ("offset", 8)]⟩)]

def walkInvalidFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, loadsErrorPtrTy⟩,
      ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩]
    ret := Ty.cInt
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt "walk_invalid"))
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt "walk_invalid")))) }

def walkLimitFunc : Func :=
  { span := s100
    id := 1
    params := [⟨s100, 0, loadsErrorPtrTy⟩,
      ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩]
    ret := Ty.cInt
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt "walk_limit"))
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt "walk_limit")))) }

def sinkWalkProgram : Program :=
  { funcs := [walkInvalidFunc, walkLimitFunc],
    externs := [], asserts := [], entry := 0,
    layout := loadsErrorLayout,
    globals := sinkWalkGlobals,
    tables := [] }

/-- The plain `Refusal` verdict record declaration pinned at `fused_ext:74-78`. -/
def refusalTy : Ty :=
  .strct "Refusal" false
    [("reason", Ty.cInt), ("offset", Ty.u64), ("depth", .bool)]

/-- The `Parser` record type whose field block is pinned verbatim at
`fused_ext:199-210`. The full declaration also contains method bodies outside
the source subset, so the type is constructed here and its layout is supplied
by `parserErrorLayout`. `Fused` is an external imported type, represented as
an opaque pointer target because the error-flow slices do not dereference
`snk`. -/
def parserTy : Ty :=
  .strct "Parser" false
    [("doc", .manyPtr true Ty.u8), ("n", Ty.u64), ("i", Ty.u64),
     ("snk", .ptr false .opaque), ("saw_high", .bool),
     ("refusal", refusalTy), ("cache_on", .bool)]

/-- The externally supplied plain-struct field layouts for `Refusal` and
`Parser`. Zig plain-struct layout is target-defined rather than derived from
the declaration; these offsets follow declaration order with natural scalar
alignment (reason 0, offset 8, depth 16, size 24; Parser fields at
0/8/16/24/32/40/64, size 72). They are model facts, not source-derived ABI. -/
def refusalLayoutEntry : LayoutEntry :=
  ⟨24, [("reason", 0), ("offset", 8), ("depth", 16)]⟩

def parserLayoutEntry : LayoutEntry :=
  ⟨72, [("doc", 0), ("n", 8), ("i", 16), ("snk", 24),
        ("saw_high", 32), ("refusal", 40), ("cache_on", 64)]⟩

def parserErrorLayout : LayoutTable :=
  [("Refusal", refusalLayoutEntry), ("Parser", parserLayoutEntry)]

/-- The `Tiny` record type whose field block is pinned verbatim at
`tiny_ext:99-102`. -/
def tinyTy : Ty :=
  .strct "Tiny" false
    [("doc", .manyPtr true Ty.u8), ("n", Ty.u64), ("i", Ty.u64)]

/-- The externally supplied plain-struct field layout of `Tiny`: document
pointer at 0, `n` at 8, `i` at 16, size 24. -/
def tinyLayoutEntry : LayoutEntry :=
  ⟨24, [("doc", 0), ("n", 8), ("i", 16)]⟩

def tinyLayout : LayoutTable := [("Tiny", tinyLayoutEntry)]

def tinyPtrTy : Ty := .ptr false tinyTy

/-- `ScanError = Fail || error{Refused}` with `dom.Fail = error{PyError,
NoMemory, BadTape}`. Z0 carries a finite error set inside an error-union type;
the unit payload stands for the function's error-only result. -/
def errorNameTable : List (String × Nat) :=
  [("PyError", 0), ("NoMemory", 1), ("BadTape", 2), ("Refused", 3)]

def scanErrorCodes : ErrorSet := [0, 1, 2, 3]
def scanErrorTy : Ty := .errorUnion scanErrorCodes .unit
def refusedCode : Nat := 3

def reasonDepthGlobal : GlobalDecl :=
  ⟨"reason_depth_exceeded", Ty.cInt, 18⟩

def fusedErrorGlobals : List GlobalDecl := [reasonDepthGlobal]

def parserPtrTy : Ty := .ptr false parserTy

def failFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, parserPtrTy⟩,
      ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩]
    ret := scanErrorTy
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 parserPtrTy) "refusal"
          (.structLit s100 refusalTy
            [("reason", .local s100 1 Ty.cInt),
             ("offset", .local s100 2 Ty.u64),
             ("depth", .boolLit s100 false)]))
        (.ret s100 (.errLit s100 scanErrorTy refusedCode)) }

def failDepthFunc : Func :=
  { span := s100
    id := 1
    params := [⟨s100, 0, parserPtrTy⟩, ⟨s100, 1, Ty.u64⟩]
    ret := scanErrorTy
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 parserPtrTy) "refusal"
          (.structLit s100 refusalTy
            [("reason", .comptimeConst s100 Ty.cInt "reason_depth_exceeded"),
             ("offset", .local s100 1 Ty.u64),
             ("depth", .boolLit s100 true)]))
        (.ret s100 (.errLit s100 scanErrorTy refusedCode)) }

def fusedErrorProgram : Program :=
  { funcs := [failFunc, failDepthFunc],
    externs := [], asserts := [], entry := 0,
    layout := parserErrorLayout,
    globals := fusedErrorGlobals,
    tables := [] }

/-- The source-encoded `Parser.skipWs` slice: pointer-valued `doc` field read,
calls to the already encoded `isWs`, a guarded short-circuit `while`, and the
scalar `self.i` store. -/
def skipWsFunc : Func :=
  let s : Span := s100
  let selfTy : Ty := parserPtrTy
  let docTy : Ty := .manyPtr true Ty.u8
  let selfE : Expr := .local s 0 selfTy
  let docE : Expr := .field s docTy selfE "doc"
  let nE : Expr := .field s Ty.u64 selfE "n"
  let iE : Expr := .field s Ty.u64 selfE "i"
  let dLoc : Expr := .local s 1 docTy
  let nLoc : Expr := .local s 2 Ty.u64
  let iLoc : Expr := .local s 3 Ty.u64
  let cond : Expr := .binop s .bool .lt iLoc nLoc
  let dAt : Expr := .index s Ty.u8 dLoc
    (.cast s .intCast Ty.usize iLoc)
  let callIsWs : Expr := .call s 0 Ty.bool [dAt]
  let condWs : Expr := .binop s .bool .and cond callIsWs
  let inc : Stmt :=
    .assign s 3 (.binop s Ty.u64 .add iLoc (.intLit s Ty.u64 1))
  let incSeq : Stmt := .seq s inc (.skip s)
  let whileS : Stmt := .while s condWs none incSeq
  let storeSeq : Stmt :=
    .seq s (.storeField s selfE "i" iLoc) (.skip s)
  let thenS : Stmt := .seq s inc (.seq s whileS storeSeq)
  let ifS : Stmt :=
    .seq s (.ite s condWs thenS (.skip s)) (.skip s)
  let declI : Stmt := .decl s .var 3 Ty.u64 iE ifS
  let declN : Stmt := .decl s .const 2 Ty.u64 nE declI
  let declD : Stmt := .decl s .const 1 docTy docE declN
  { span := s
    id := 1
    params := [⟨s, 0, selfTy⟩]
    ret := .unit
    body := declD }

def skipWsProgram : Program :=
  { funcs := [isWsFunc, skipWsFunc],
    externs := [], asserts := [], entry := 1,
    layout := parserErrorLayout,
    globals := [], tables := [] }

/-- The source-encoded `Tiny.skipWs` slice. `Tiny` is the 24-byte record whose
field block is pinned at `tiny_ext:99-102`; `i` starts at the parsed offset and
the slice writes the post-whitespace index back through the pointer. -/
def tinySkipWsFunc : Func :=
  let s : Span := s100
  let selfTy : Ty := tinyPtrTy
  let docTy : Ty := .manyPtr true Ty.u8
  let selfE : Expr := .local s 0 selfTy
  let docE : Expr := .field s docTy selfE "doc"
  let nE : Expr := .field s Ty.u64 selfE "n"
  let iE : Expr := .field s Ty.u64 selfE "i"
  let dLoc : Expr := .local s 1 docTy
  let nLoc : Expr := .local s 2 Ty.u64
  let iLoc : Expr := .local s 3 Ty.u64
  let dAt : Expr := .index s Ty.u8 dLoc
    (.cast s .intCast Ty.usize iLoc)
  let callIsWs : Expr := .call s 0 Ty.bool [dAt]
  let notIsWs : Expr := .unop s Ty.bool .not callIsWs
  let cond : Expr := .binop s Ty.bool .lt iLoc nLoc
  let assignS : Stmt :=
    .seq s
      (.assign s 3 (.binop s Ty.u64 .add iLoc (.intLit s Ty.u64 1)))
      (.skip s)
  let whileBody : Stmt :=
    .seq s (.ite s notIsWs (.brk s) (.skip s)) assignS
  let storeSeq : Stmt :=
    .seq s (.storeField s selfE "i" iLoc) (.skip s)
  let whileRet : Stmt :=
    .seq s (.while s cond none whileBody) storeSeq
  let declI : Stmt := .decl s .var 3 Ty.u64 iE whileRet
  let declN : Stmt := .decl s .const 2 Ty.u64 nE declI
  let declD : Stmt := .decl s .const 1 docTy docE declN
  { span := s
    id := 1
    params := [⟨s, 0, selfTy⟩]
    ret := .unit
    body := declD }

def tinySkipWsProgram : Program :=
  { funcs := [isWsFunc, tinySkipWsFunc],
    externs := [], asserts := [], entry := 1,
    layout := tinyLayout,
    globals := [], tables := [] }

def tailCloseRetTy : Ty := .errorUnion scanErrorCodes Ty.u64

def tailCloseGlobals : List GlobalDecl :=
  [⟨"reason_unexpected_end", Ty.cInt, 1⟩]

/-- The source-encoded `Parser.tailClose` slice: the bounded tail scan that
returns at the closing quote, skips an escaped byte by `j += 2`, and refuses
with `sink.reason_unexpected_end` and `self.i` on falling past the document. -/
def tailCloseFunc : Func :=
  let s : Span := s100
  let selfTy : Ty := parserPtrTy
  let docTy : Ty := .manyPtr true Ty.u8
  let selfE : Expr := .local s 0 selfTy
  let docE : Expr := .field s docTy selfE "doc"
  let nE : Expr := .field s Ty.u64 selfE "n"
  let dLoc : Expr := .local s 2 docTy
  let nLoc : Expr := .local s 3 Ty.u64
  let jLoc : Expr := .local s 4 Ty.u64
  let cLoc : Expr := .local s 5 Ty.u8
  let cE : Expr := .index s Ty.u8 dLoc
    (.cast s .intCast Ty.usize jLoc)
  let condJ : Expr := .binop s .bool .lt jLoc nLoc
  let condQuote : Expr := .binop s .bool .eq cLoc (.intLit s Ty.u8 0x22)
  let condBack : Expr := .binop s .bool .eq cLoc (.intLit s Ty.u8 0x5C)
  let backAssign : Stmt :=
    .assign s 4 (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 2))
  let backBranch : Stmt := .seq s backAssign (.cont s)
  let incJ : Stmt :=
    .seq s
      (.assign s 4 (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 1)))
      (.skip s)
  let afterQuote : Stmt :=
    .seq s (.ite s condQuote (.ret s jLoc) (.skip s))
      (.seq s (.ite s condBack backBranch (.skip s)) incJ)
  let whileBody : Stmt :=
    .decl s .const 5 Ty.u8 cE afterQuote
  let whileS : Stmt := .while s condJ none whileBody
  let failCall : Expr :=
    .call s 0 scanErrorTy
      [.local s 0 selfTy,
       .comptimeConst s Ty.cInt "reason_unexpected_end",
       .field s Ty.u64 selfE "i"]
  let failRet : Stmt := .ret s failCall
  let whileRet : Stmt := .seq s whileS failRet
  let jInit : Expr := .local s 1 Ty.u64
  let declJ : Stmt := .decl s .var 4 Ty.u64 jInit whileRet
  let declN : Stmt := .decl s .const 3 Ty.u64 nE declJ
  let declD : Stmt := .decl s .const 2 docTy docE declN
  { span := s
    id := 1
    params := [⟨s, 0, selfTy⟩, ⟨s, 1, Ty.u64⟩]
    ret := tailCloseRetTy
    body := declD }

def tailCloseProgram : Program :=
  { funcs := [failFunc, tailCloseFunc],
    externs := [], asserts := [], entry := 1,
    layout := parserErrorLayout,
    globals := tailCloseGlobals,
    tables := [] }

/-- The body-scan extern declaration pinned at `fused_ext:57`. Its semantics
are the explicit `ExternOracle` boundary; only the declaration is modeled. -/
def bodyScanExternDecl : ExternDecl :=
  { id := 1000,
    params := [.manyPtr true Ty.u8, Ty.u64, .ptr false Ty.u64, .ptr false Ty.u64],
    ret := Ty.cUint, variadic := false, cCall := true }

def bodyNoncharacterGlobal : GlobalDecl :=
  ⟨"body_noncharacter", Ty.cUint, 1⟩

def reasonNoncharacterGlobal : GlobalDecl :=
  ⟨"reason_noncharacter", Ty.cInt, 16⟩

def policyCheckGlobals : List GlobalDecl :=
  [bodyNoncharacterGlobal, reasonNoncharacterGlobal]

/-- The syntax-encoded `Parser.policyCheck` slice: the early return on a
high-byte-free body, the two u64 out-parameters `nc` and `sur` lowered to
pointer locals passed to the `llzig_body_scan` extern, and the refusal through
`Parser.fail` reading the extern-updated `nc` as `body_start + nc.*` when the
scan reports a noncharacter. The function body ends without an explicit
return, so an error-union success return is the implicit `ok` of unit. -/
def policyCheckFunc : Func :=
  let s : Span := s100
  let selfTy : Ty := parserPtrTy
  let selfE : Expr := .local s 0 selfTy
  let bodyStartLoc : Expr := .local s 1 Ty.u64
  let closeLoc : Expr := .local s 2 Ty.u64
  let bodyHighLoc : Expr := .local s 3 .bool
  let ncPtrTy : Ty := .ptr false Ty.u64
  let surPtrTy : Ty := .ptr false Ty.u64
  let ncPtrE : Expr := .local s 4 ncPtrTy
  let surPtrE : Expr := .local s 5 surPtrTy
  let foundLoc : Expr := .local s 6 Ty.cUint
  let unitLit : Expr := .unitLit s
  let skip : Stmt := .skip s
  let retUnit : Stmt := .ret s unitLit
  let notHigh : Expr := .unop s .bool .not bodyHighLoc
  let ncInit : Expr := .addrOf s ncPtrTy (.intLit s Ty.u64 0)
  let surInit : Expr := .addrOf s surPtrTy (.intLit s Ty.u64 0)
  let ncRead : Expr := .deref s Ty.u64 ncPtrE
  let earlySeq : Stmt :=
    .seq s (.ite s notHigh retUnit skip)
      (.decl s .var 4 ncPtrTy ncInit
        (.decl s .var 5 surPtrTy surInit
          (.decl s .const 6 Ty.cUint
            (.callExtern s 1000 Ty.cUint
              [.binop s (.manyPtr true Ty.u8) .add
                  (.field s (.manyPtr true Ty.u8) selfE "doc")
                  (.cast s .ascribe Ty.usize
                    (.cast s .intCast Ty.usize bodyStartLoc)),
               .binop s Ty.u64 .sub closeLoc bodyStartLoc,
               ncPtrE,
               surPtrE])
            (.seq s
              (.ite s
                (.binop s .bool .ne
                  (.binop s Ty.cUint .bitAnd foundLoc
                    (.comptimeConst s Ty.cUint "body_noncharacter"))
                  (.intLit s Ty.cUint 0))
                (.ret s
                  (.call s 0 scanErrorTy
                    [selfE,
                     .comptimeConst s Ty.cInt "reason_noncharacter",
                     .binop s Ty.u64 .add bodyStartLoc ncRead]))
                skip)
              skip))))
  { span := s
    id := 1
    params := [⟨s, 0, selfTy⟩, ⟨s, 1, Ty.u64⟩,
      ⟨s, 2, Ty.u64⟩, ⟨s, 3, .bool⟩]
    ret := scanErrorTy
    body := earlySeq }

def policyCheckProgram : Program :=
  { funcs := [failFunc, policyCheckFunc],
    externs := [bodyScanExternDecl],
    asserts := [],
    entry := 1,
    layout := parserErrorLayout,
    globals := policyCheckGlobals,
    tables := [] }

theorem policyCheck_program_wf : policyCheckProgram.wf = true := by decide


/-! ## Extension slice programs -/

/-- The ordered `Reject` and `reason_*` scalar constants pinned at
`sink:78-82` and `sink:86-102`. -/
def rejectOfGlobals : List GlobalDecl :=
  [⟨"reject_none", Ty.u64, 0⟩,
   ⟨"reject_unexpected_byte", Ty.u64, 2⟩,
   ⟨"reject_bad_literal", Ty.u64, 3⟩,
   ⟨"reject_noncharacter", Ty.u64, 9⟩,
   ⟨"reject_byte_order_mark", Ty.u64, 16⟩,
   ⟨"reason_none", Ty.cInt, 0⟩,
   ⟨"reason_unexpected_end", Ty.cInt, 1⟩,
   ⟨"reason_unexpected_byte", Ty.cInt, 2⟩,
   ⟨"reason_bad_literal", Ty.cInt, 3⟩,
   ⟨"reason_bad_number", Ty.cInt, 4⟩,
   ⟨"reason_unterminated_string", Ty.cInt, 5⟩,
   ⟨"reason_bad_escape", Ty.cInt, 6⟩,
   ⟨"reason_bad_utf8", Ty.cInt, 7⟩,
   ⟨"reason_unpaired_surrogate", Ty.cInt, 8⟩,
   ⟨"reason_control_character", Ty.cInt, 9⟩,
   ⟨"reason_expected_colon", Ty.cInt, 10⟩,
   ⟨"reason_expected_comma", Ty.cInt, 11⟩,
   ⟨"reason_expected_close_bracket", Ty.cInt, 12⟩,
   ⟨"reason_expected_close_brace", Ty.cInt, 13⟩,
   ⟨"reason_trailing_data", Ty.cInt, 14⟩,
   ⟨"reason_byte_order_mark", Ty.cInt, 15⟩,
   ⟨"reason_noncharacter", Ty.cInt, 16⟩]

def rejectOfArms : List (Pat × Expr) :=
  [(Pat.intExact 1, .intLit s100 Ty.u64 1),
   (Pat.intExact 2, .comptimeConst s100 Ty.u64 "reject_unexpected_byte"),
   (Pat.intExact 3, .comptimeConst s100 Ty.u64 "reject_bad_literal"),
   (Pat.intExact 4, .intLit s100 Ty.u64 4),
   (Pat.intExact 5, .intLit s100 Ty.u64 5),
   (Pat.intExact 6, .intLit s100 Ty.u64 6),
   (Pat.intExact 7, .intLit s100 Ty.u64 7),
   (Pat.intExact 8, .intLit s100 Ty.u64 8),
   (Pat.intExact 16, .comptimeConst s100 Ty.u64 "reject_noncharacter"),
   (Pat.intExact 9, .intLit s100 Ty.u64 10),
   (Pat.intExact 10, .intLit s100 Ty.u64 11),
   (Pat.intExact 11, .intLit s100 Ty.u64 12),
   (Pat.intExact 12, .intLit s100 Ty.u64 13),
   (Pat.intExact 13, .intLit s100 Ty.u64 14),
   (Pat.intExact 14, .intLit s100 Ty.u64 15),
   (Pat.intExact 15, .comptimeConst s100 Ty.u64 "reject_byte_order_mark")]

def rejectOfDflt : Expr :=
  .comptimeConst s100 Ty.u64 "reject_none"

/-- The source-encoded `sink.rejectOf` slice: a switch expression over the
signed 32-bit argument with 16 constant arms and an else default returning
`reject_none`. -/
def rejectOfFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.cInt⟩]
    ret := Ty.u64
    body :=
      .ret s100
        (.switchE s100 Ty.u64 (.local s100 0 Ty.cInt)
          rejectOfArms (some rejectOfDflt)) }

def rejectOfProgram : Program :=
  { funcs := [rejectOfFunc],
    externs := [], asserts := [], entry := 0,
    layout := [],
    globals := rejectOfGlobals,
    tables := [] }

/-- The source-encoded `sink.utf8TailComplete` slice: the empty fast return,
the at-most-three continuation-byte scan, the lowered `need` selection with
its `return false` leaf, and the final length equality. -/
def utf8TailCompleteFunc : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let bExpr : Expr := .local s100 0 pTy
  let nExpr : Expr := .local s100 1 Ty.u64
  let iExpr : Expr := .local s100 2 Ty.u64
  let contExpr : Expr := .local s100 3 Ty.u64
  let cExpr : Expr := .local s100 4 Ty.u8
  let needExpr : Expr := .local s100 5 Ty.u64
  let skip : Stmt := .skip s100
  let retTrue : Stmt := .ret s100 (.boolLit s100 true)
  let retFalse : Stmt := .ret s100 (.boolLit s100 false)
  let idxI : Expr :=
    .index s100 Ty.u8 bExpr (.cast s100 .intCast Ty.usize iExpr)
  let cond0 : Expr :=
    .binop s100 .bool .eq nExpr (.intLit s100 Ty.u64 0)
  let initI : Expr :=
    .binop s100 Ty.u64 .sub nExpr (.intLit s100 Ty.u64 1)
  let condWhile : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .and
        (.binop s100 .bool .gt iExpr (.intLit s100 Ty.u64 0))
        (.binop s100 .bool .eq
          (.binop s100 Ty.u8 .bitAnd idxI (.intLit s100 Ty.u8 0xC0))
          (.intLit s100 Ty.u8 0x80)))
      (.binop s100 .bool .lt contExpr (.intLit s100 Ty.u64 3))
  let decI : Expr :=
    .binop s100 Ty.u64 .sub iExpr (.intLit s100 Ty.u64 1)
  let incCont : Expr :=
    .binop s100 Ty.u64 .add contExpr (.intLit s100 Ty.u64 1)
  let whileBody : Stmt :=
    .seq s100
      (.assign s100 2 decI)
      (.seq s100
        (.assign s100 3 incCont)
        skip)
  let cond1 : Expr :=
    .binop s100 .bool .lt cExpr (.intLit s100 Ty.u8 0x80)
  let cond2 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .ge cExpr (.intLit s100 Ty.u8 0xC2))
      (.binop s100 .bool .le cExpr (.intLit s100 Ty.u8 0xDF))
  let cond3 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .ge cExpr (.intLit s100 Ty.u8 0xE0))
      (.binop s100 .bool .le cExpr (.intLit s100 Ty.u8 0xEF))
  let cond4 : Expr :=
    .binop s100 .bool .and
      (.binop s100 .bool .ge cExpr (.intLit s100 Ty.u8 0xF0))
      (.binop s100 .bool .le cExpr (.intLit s100 Ty.u8 0xF4))
  let needTree : Stmt :=
    .ite s100 cond1
      (.assign s100 5 (.intLit s100 Ty.u64 1))
      (.ite s100 cond2
        (.assign s100 5 (.intLit s100 Ty.u64 2))
        (.ite s100 cond3
          (.assign s100 5 (.intLit s100 Ty.u64 3))
          (.ite s100 cond4
            (.assign s100 5 (.intLit s100 Ty.u64 4))
            retFalse)))
  let retEq : Stmt :=
    .ret s100
      (.binop s100 .bool .eq
        (.binop s100 Ty.u64 .sub nExpr iExpr)
        needExpr)
  let restNeed : Stmt :=
    .decl s100 .var 5 Ty.u64 (.intLit s100 Ty.u64 0)
      (.seq s100 needTree retEq)
  let restC : Stmt :=
    .decl s100 .const 4 Ty.u8 idxI restNeed
  let whileStmt : Stmt :=
    .while s100 condWhile none whileBody
  let restWhile : Stmt :=
    .seq s100 whileStmt restC
  let restCont : Stmt :=
    .decl s100 .var 3 Ty.u64 (.intLit s100 Ty.u64 0) restWhile
  let restI : Stmt :=
    .decl s100 .var 2 Ty.u64 initI restCont
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩, ⟨s100, 1, Ty.u64⟩]
    ret := .bool
    body :=
      .seq s100
        (.ite s100 cond0 retTrue skip)
        restI }

def utf8TailCompleteProgram : Program :=
  { funcs := [utf8TailCompleteFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-- The source-encoded `isAscii` slice: 32-byte vector block OR scan, the
`@reduce(.Or, acc) & 0x80` test, the scalar tail scan, and the final true
return. -/
def isAsciiFunc : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let docExpr : Expr := .local s100 0 pTy
  let nExpr : Expr := .local s100 1 Ty.u64
  let iExpr : Expr := .local s100 2 Ty.u64
  let accTy : Ty := .vector 32 Ty.u8
  let accExpr : Expr := .local s100 3 accTy
  let skip : Stmt := .skip s100
  let retTrue : Stmt := .ret s100 (.boolLit s100 true)
  let retFalse : Stmt := .ret s100 (.boolLit s100 false)
  let idxUsize : Expr :=
    .cast s100 .ascribe Ty.usize
      (.cast s100 .intCast Ty.usize iExpr)
  let pInit : Expr :=
    .binop s100 pTy .add docExpr idxUsize
  let vecPtrTy : Ty := .ptr true (.vector 32 Ty.u8)
  let vecExpr : Expr :=
    .deref s100 (.vector 32 Ty.u8)
      (.cast s100 .ascribe vecPtrTy
        (.cast s100 .ptrCast vecPtrTy (.local s100 4 pTy)))
  let orRhs : Expr :=
    .binop s100 accTy .bitOr accExpr (.local s100 5 accTy)
  let blockBody : Stmt :=
    .decl s100 .const 4 pTy pInit
      (.decl s100 .const 5 accTy vecExpr
        (.seq s100 (.assign s100 3 orRhs) skip))
  let add32 : Expr :=
    .binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 32)
  let condWhile1 : Expr :=
    .binop s100 .bool .le add32 nExpr
  let cont1 : Stmt :=
    .seq s100
      (.assign s100 2 add32)
      skip
  let fullBody1 : Stmt :=
    .seq s100 blockBody cont1
  let while1 : Stmt :=
    .while s100 condWhile1 none fullBody1
  let reduceExpr : Expr :=
    .builtin s100 Ty.u8 .reduceOr [accExpr]
  let condReduce : Expr :=
    .binop s100 .bool .ne
      (.binop s100 Ty.u8 .bitAnd reduceExpr (.intLit s100 Ty.u8 0x80))
      (.intLit s100 Ty.u8 0)
  let idxDoc : Expr :=
    .index s100 Ty.u8 docExpr (.cast s100 .intCast Ty.usize iExpr)
  let condInner : Expr :=
    .binop s100 .bool .ne
      (.binop s100 Ty.u8 .bitAnd idxDoc (.intLit s100 Ty.u8 0x80))
      (.intLit s100 Ty.u8 0)
  let innerIf : Stmt :=
    .seq s100 (.ite s100 condInner retFalse skip) skip
  let condWhile2 : Expr :=
    .binop s100 .bool .lt iExpr nExpr
  let add1 : Expr :=
    .binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 1)
  let cont2 : Stmt :=
    .seq s100 (.assign s100 2 add1) skip
  let fullBody2 : Stmt :=
    .seq s100 innerIf cont2
  let while2 : Stmt :=
    .while s100 condWhile2 none fullBody2
  let restAfterReduce : Stmt :=
    .seq s100
      (.ite s100 condReduce retFalse skip)
      (.seq s100 while2 retTrue)
  let bodyAfterAcc : Stmt :=
    .seq s100 while1 restAfterReduce
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩, ⟨s100, 1, Ty.u64⟩]
    ret := .bool
    body :=
      .decl s100 .var 2 Ty.u64 (.intLit s100 Ty.u64 0)
        (.decl s100 .var 3 accTy
          (.builtin s100 accTy .splat [.intLit s100 Ty.u8 0])
          bodyAfterAcc) }

def isAsciiProgram : Program :=
  { funcs := [isAsciiFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-! ## Builder scalar slices -/

def utf8SeqLenFunc : Func :=
  let cond (n : Nat) : Expr :=
    .binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 n)
  let ret (n : Nat) : Stmt := .ret s100 (.intLit s100 Ty.usize n)
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u8⟩]
    ret := Ty.usize
    body :=
      .seq s100
        (.ite s100 (cond 0x80) (ret 1) (.skip s100))
        (.seq s100
          (.ite s100 (cond 0xE0) (ret 2) (.skip s100))
          (.seq s100
            (.ite s100 (cond 0xF0) (ret 3) (.skip s100))
            (ret 4))) }

def utf8SeqLenProgram : Program :=
  { funcs := [utf8SeqLenFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def utf8SeqCpFunc : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let p0 : Expr := .index s100 Ty.u8 (.local s100 0 pTy) (.intLit s100 Ty.usize 0)
  let p1 : Expr := .index s100 Ty.u8 (.local s100 0 pTy) (.intLit s100 Ty.usize 1)
  let p2 : Expr := .index s100 Ty.u8 (.local s100 0 pTy) (.intLit s100 Ty.usize 2)
  let p3 : Expr := .index s100 Ty.u8 (.local s100 0 pTy) (.intLit s100 Ty.usize 3)
  let c : Expr := .local s100 1 Ty.u8
  let mask (e : Expr) (m : Nat) : Expr :=
    .binop s100 Ty.u8 .bitAnd e (.intLit s100 Ty.u8 m)
  let asU32 (e : Expr) : Expr := .cast s100 .ascribe Ty.u32 e
  let shl (e : Expr) (k : Nat) : Expr :=
    .binop s100 Ty.u32 .shl (asU32 e) (.intLit s100 Ty.u32 k)
  let b0 : Expr := asU32 (mask c 0x1F)
  let b1 : Expr := asU32 (mask p1 0x3F)
  let b2 : Expr := asU32 (mask p2 0x3F)
  let b3 : Expr := asU32 (mask p3 0x3F)
  let cond (m : Nat) : Expr :=
    .binop s100 .bool .lt c (.intLit s100 Ty.u8 m)
  let ret (e : Expr) : Stmt := .ret s100 e
  let r1 : Expr := asU32 c
  let r2 : Expr := .binop s100 Ty.u32 .bitOr
    (.binop s100 Ty.u32 .shl (asU32 (mask c 0x1F)) (.intLit s100 Ty.u32 6))
    b1
  let r3 : Expr := .binop s100 Ty.u32 .bitOr
    (.binop s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .shl (asU32 (mask c 0x0F)) (.intLit s100 Ty.u32 12))
      (.binop s100 Ty.u32 .shl (asU32 (mask p1 0x3F)) (.intLit s100 Ty.u32 6)))
    b2
  let r4 : Expr := .binop s100 Ty.u32 .bitOr
    (.binop s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .shl (asU32 (mask c 0x07)) (.intLit s100 Ty.u32 18))
        (.binop s100 Ty.u32 .shl (asU32 (mask p1 0x3F)) (.intLit s100 Ty.u32 12)))
      (.binop s100 Ty.u32 .shl (asU32 (mask p2 0x3F)) (.intLit s100 Ty.u32 6)))
    b3
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩]
    ret := Ty.u32
    body :=
      .decl s100 .const 1 Ty.u8 p0
        (.seq s100
          (.ite s100 (cond 0x80) (ret r1) (.skip s100))
          (.seq s100
            (.ite s100 (cond 0xE0) (ret r2) (.skip s100))
            (.seq s100
              (.ite s100 (cond 0xF0) (ret r3) (.skip s100))
              (ret r4)))) }

def utf8SeqCpProgram : Program :=
  { funcs := [utf8SeqCpFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def unicodeWidthFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, Ty.u32⟩]
    ret := Ty.u32
    body :=
      .ret s100
        (.ifE s100 Ty.u32
          (.binop s100 .bool .gt (.local s100 0 Ty.u32)
            (.intLit s100 Ty.u32 0x10FFFF))
          (.intLit s100 Ty.u32 0x10FFFF)
          (.local s100 0 Ty.u32)) }

def unicodeWidthProgram : Program :=
  { funcs := [unicodeWidthFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-- The source-encoded `shortUtf8` slice: strict UTF-8 validity over an
initialized `n`-byte document buffer with `n + 4 < 2^64`, lowering the
lead-byte switch statement, continue paths, continuation loop, and length
check. -/
def shortUtf8Func : Func :=
  let pTy : Ty := .manyPtr true Ty.u8
  let pExpr : Expr := .local s100 0 pTy
  let nExpr : Expr := .local s100 1 Ty.u64
  let iExpr : Expr := .local s100 2 Ty.u64
  let cExpr : Expr := .local s100 3 Ty.u8
  let needExpr : Expr := .local s100 4 Ty.u64
  let loExpr : Expr := .local s100 5 Ty.u8
  let hiExpr : Expr := .local s100 6 Ty.u8
  let secondExpr : Expr := .local s100 7 Ty.u8
  let kExpr : Expr := .local s100 8 Ty.u64
  let skip : Stmt := .skip s100
  let retTrue : Stmt := .ret s100 (.boolLit s100 true)
  let retFalse : Stmt := .ret s100 (.boolLit s100 false)
  let idxI : Expr :=
    .index s100 Ty.u8 pExpr (.cast s100 .intCast Ty.usize iExpr)
  let condWhile : Expr := .binop s100 .bool .lt iExpr nExpr
  let addI1 : Expr := .binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 1)
  let contIf : Stmt := .seq s100 (.assign s100 2 addI1) (.cont s100)
  let condC : Expr := .binop s100 .bool .lt cExpr (.intLit s100 Ty.u8 0x80)
  let assignNeed : Nat → Stmt := fun v =>
    .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 v)) skip
  let assignLo : Nat → Stmt := fun v =>
    .seq s100 (.assign s100 5 (.intLit s100 Ty.u8 v)) skip
  let assignHi : Nat → Stmt := fun v =>
    .seq s100 (.assign s100 6 (.intLit s100 Ty.u8 v)) skip
  let armBlockE0 : Stmt :=
    .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 3)) (assignLo 0xA0)
  let armBlockED : Stmt :=
    .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 3)) (assignHi 0x9F)
  let armBlockF0 : Stmt :=
    .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 4)) (assignLo 0x90)
  let armBlockF4 : Stmt :=
    .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 4)) (assignHi 0x8F)
  let switchArms : List (Pat × Stmt) :=
    [(.intRange 0xC2 0xDF, assignNeed 2),
     (.intExact 0xE0, armBlockE0),
     (.intRange 0xE1 0xEC, assignNeed 3),
     (.intExact 0xED, armBlockED),
     (.intRange 0xEE 0xEF, assignNeed 3),
     (.intExact 0xF0, armBlockF0),
     (.intRange 0xF1 0xF3, assignNeed 4),
     (.intExact 0xF4, armBlockF4)]
  let switchStmt : Stmt :=
    .switchStmt s100 cExpr switchArms (some retFalse)
  let addINeed : Expr :=
    .binop s100 Ty.u64 .add iExpr needExpr
  let condLen : Expr := .binop s100 .bool .gt addINeed nExpr
  let idxSecond : Expr :=
    .index s100 Ty.u8 pExpr
      (.cast s100 .intCast Ty.usize
        (.binop s100 Ty.u64 .add iExpr (.intLit s100 Ty.u64 1)))
  let condSecond : Expr :=
    .binop s100 .bool .or
      (.binop s100 .bool .lt secondExpr loExpr)
      (.binop s100 .bool .gt secondExpr hiExpr)
  let contK : Stmt :=
    .seq s100
      (.assign s100 8
        (.binop s100 Ty.u64 .add kExpr (.intLit s100 Ty.u64 1)))
      skip
  let idxIK : Expr :=
    .index s100 Ty.u8 pExpr
      (.cast s100 .intCast Ty.usize
        (.binop s100 Ty.u64 .add iExpr kExpr))
  let condInner : Expr :=
    .binop s100 .bool .ne
      (.binop s100 Ty.u8 .bitAnd idxIK (.intLit s100 Ty.u8 0xC0))
      (.intLit s100 Ty.u8 0x80)
  let innerIf : Stmt :=
    .seq s100 (.ite s100 condInner retFalse skip) skip
  let condK : Expr := .binop s100 .bool .lt kExpr needExpr
  let whileK : Stmt :=
    .while s100 condK none (.seq s100 innerIf contK)
  let assignINeed : Stmt :=
    .seq s100 (.assign s100 2 addINeed) skip
  let afterK : Stmt := .seq s100 whileK assignINeed
  let varK : Stmt :=
    .decl s100 .var 8 Ty.u64 (.intLit s100 Ty.u64 2) afterK
  let ifSecond : Stmt :=
    .seq s100 (.ite s100 condSecond retFalse skip) varK
  let constSecond : Stmt :=
    .decl s100 .const 7 Ty.u8 idxSecond ifSecond
  let ifLen : Stmt :=
    .seq s100 (.ite s100 condLen retFalse skip) constSecond
  let switchSeq : Stmt := .seq s100 switchStmt ifLen
  let varHi : Stmt :=
    .decl s100 .var 6 Ty.u8 (.intLit s100 Ty.u8 0xBF) switchSeq
  let varLo : Stmt :=
    .decl s100 .var 5 Ty.u8 (.intLit s100 Ty.u8 0x80) varHi
  let varNeed : Stmt :=
    .decl s100 .var 4 Ty.u64 (.intLit s100 Ty.u64 0) varLo
  let ifC : Stmt :=
    .seq s100 (.ite s100 condC contIf skip) varNeed
  let constC : Stmt := .decl s100 .const 3 Ty.u8 idxI ifC
  let whileOuter : Stmt :=
    .seq s100 (.while s100 condWhile none constC) retTrue
  { span := s100
    id := 0
    params := [⟨s100, 0, pTy⟩, ⟨s100, 1, Ty.u64⟩]
    ret := .bool
    body :=
      .decl s100 .var 2 Ty.u64 (.intLit s100 Ty.u64 0) whileOuter }

def shortUtf8Program : Program :=
  { funcs := [shortUtf8Func], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

/-- The `loads_error` record declaration pinned at `zigolean_walk.zig:103-107`. -/
def walkFileLoadsErrorTy : Ty :=
  .strct "loads_error" true
    [("result", Ty.cInt), ("reason", Ty.cInt), ("offset", Ty.u64)]

def walkFileLoadsErrorPtrTy : Ty := .ptr false walkFileLoadsErrorTy

/-- The pinned x86-64 C layout for the walk's `loads_error` record: two 32-bit
`c_int` fields at offsets 0 and 4, then `offset` at 8. The layout is an
externally supplied ABI fact, like `loadsErrorLayout`. -/
def walkFileLoadsErrorLayout : LayoutTable :=
  [("loads_error", ⟨16, [("result", 0), ("reason", 4), ("offset", 8)]⟩)]

def walkFileGlobals : List GlobalDecl :=
  [⟨"LOADS_OK", Ty.cInt, 0⟩, ⟨"LOADS_INVALID", Ty.cInt, 1⟩,
   ⟨"LOADS_LIMIT", Ty.cInt, 2⟩, ⟨"LOADS_ABORTED", Ty.cInt, 3⟩]

def walkFileInvalidFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, walkFileLoadsErrorPtrTy⟩,
      ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩]
    ret := Ty.cInt
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt "LOADS_INVALID"))
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt "LOADS_INVALID")))) }

def walkFileLimitFunc : Func :=
  { span := s100
    id := 1
    params := [⟨s100, 0, walkFileLoadsErrorPtrTy⟩,
      ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩]
    ret := Ty.cInt
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt "LOADS_LIMIT"))
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt "LOADS_LIMIT")))) }

def walkFileProgram : Program :=
  { funcs := [walkFileInvalidFunc, walkFileLimitFunc],
    externs := [], asserts := [], entry := 0,
    layout := walkFileLoadsErrorLayout,
    globals := walkFileGlobals,
    tables := [] }

/-! ## Build-time parse + encode checks -/

private def matchesProgram (p : Program) (fs : List Func)
    (gs : List GlobalDecl) (ts : List TableDecl) : Bool :=
  p.funcs == fs && p.globals == gs && p.tables == ts &&
    p.externs.isEmpty && p.asserts.isEmpty && p.layout.isEmpty && p.entry == 0

#guard (match encodeSource? (plainCtx uniformSpans) isWsFusedSourceText with
  | some p => matchesProgram p [isWsFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) isWsSinkSourceText with
  | some p => matchesProgram p [isWsFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) isDigitFusedSourceText with
  | some p => matchesProgram p [isDigitFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans [tokenEndTable]) isRunEndFusedSourceText with
  | some p => matchesProgram p [isRunEndFunc] [] [tokenEndTable]
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans [escapeTable]) needsEscapeDumpsSourceText with
  | some p => matchesProgram p [needsEscapeFunc] [] [escapeTable]
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) digitRunFusedSourceText with
  | some p => matchesProgram p [digitRunFunc] [] []
  | none => false)

private def digitValueCtx : EncCtx :=
  { plainCtx uniformSpans with comptimeLocalTypes := [("lane", Ty.u64)] }

#guard (match encodeSource? digitValueCtx digitValueFusedSourceText with
  | some p => matchesProgram p [digitValueFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx noncharacterSpans) isNoncharacterSourceText with
  | some p => matchesProgram p [isNoncharacterFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx optionsSpans) optionsDumpsSourceText with
  | some p => matchesProgram p [fromBitsFunc] maskGlobals []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans [hexNibbleTable]) hex4AtFusedSourceText with
  | some p => matchesProgram p [hex4AtFunc] [] [hexNibbleTable]
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) neLitSinkSourceText with
  | some p => matchesProgram p [neLitFunc] [] []
  | none => false)
#guard (match encodeSource? (plainCtx uniformSpans) numGrammarSinkSourceText with
  | some p => matchesProgram p [numGrammarFunc] [] []
  | none => false)
#guard (match encodeSource? (plainCtx uniformSpans) hasNoncharByteSinkSourceText with
  | some p => matchesProgram p [hasNoncharByteFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) specialMaskFusedSourceText with
  | some p => matchesProgram p [specialMaskFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) utf8SeqLenDomSourceText with
  | some p => matchesProgram p [utf8SeqLenFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) utf8SeqCpDomSourceText with
  | some p => matchesProgram p [utf8SeqCpFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) unicodeWidthDomSourceText with
  | some p => matchesProgram p [unicodeWidthFunc] [] []
  | none => false)

private def sinkWalkCtx : EncCtx :=
  { tables := [], types := [("LoadsError", loadsErrorTy)],
    globals := sinkWalkGlobals,
    layout := loadsErrorLayout, spans := uniformSpans }

#guard (match encodeSourceCtx? (plainCtx uniformSpans) loadsErrorSourceText with
  | some c => c.types.find? (fun p => p.1 == "LoadsError") ==
      some ("LoadsError", loadsErrorTy)
  | none => false)

#guard (match encodeSourceCtx? (plainCtx uniformSpans) sinkWalkConstantsSourceText with
  | some c => c.globals == sinkWalkGlobals
  | none => false)

#guard (match encodeSource? sinkWalkCtx walkInvalidLimitSourceText with
  | some p => p.funcs == [walkInvalidFunc, walkLimitFunc] &&
      p.globals == sinkWalkGlobals &&
      p.layout == loadsErrorLayout &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty && p.entry == 0
  | none => false)

private def failDomCtx? : Option EncCtx :=
  encodeSourceExtCtx? (plainCtx uniformSpans) failDomSourceText

#guard (match failDomCtx? with
  | some c =>
      c.types.find? (fun p => p.1 == "Fail") ==
          some ("Fail", .errorUnion [0, 1, 2] .unit) &&
        c.errorNames == [("PyError", 0), ("NoMemory", 1), ("BadTape", 2)]
  | none => false)

private def scanErrorCtx? : Option EncCtx :=
  match failDomCtx? with
  | some c => encodeSourceExtCtx? c scanErrorFusedSourceText
  | none => none

#guard (match scanErrorCtx? with
  | some c =>
      c.types.find? (fun p => p.1 == "ScanError") ==
          some ("ScanError", scanErrorTy) &&
        c.errorNames == errorNameTable
  | none => false)

#guard (match encodeSourceExtCtx? (plainCtx uniformSpans)
    encodeErrorDumpsSourceText with
  | some c =>
      c.types.find? (fun p => p.1 == "EncodeError") ==
          some ("EncodeError", .errorUnion (List.range 12) .unit) &&
        c.errorNames.length == 12
  | none => false)

private def errorFlowCtx : EncCtx :=
  { tables := [],
    types := [("Parser", parserTy), ("Refusal", refusalTy),
      ("ScanError", scanErrorTy)],
    globals := fusedErrorGlobals,
    defaults := [("Refusal", [("reason", 0), ("offset", 0), ("depth", 0)])],
    errorNames := errorNameTable,
    layout := parserErrorLayout,
    spans := uniformSpans }

private def skipWsCtx : EncCtx :=
  { tables := [],
    types := [("Parser", parserTy)],
    baseFuncs := [isWsFunc],
    funcSigs := [("isWs", 0, [Ty.u8], .bool)],
    layout := parserErrorLayout,
    spans := uniformSpans }

private def tailCloseCtx : EncCtx :=
  { tables := [],
    types := [("Parser", parserTy), ("Refusal", refusalTy),
      ("ScanError", scanErrorTy)],
    globals := tailCloseGlobals,
    errorNames := errorNameTable,
    layout := parserErrorLayout,
    baseFuncs := [failFunc],
    funcSigs := [("fail", 0, [parserPtrTy, Ty.cInt, Ty.u64], scanErrorTy)],
    spans := uniformSpans }

private def policyCheckCtx : EncCtx :=
  { tables := [],
    types := [("Parser", parserTy), ("Refusal", refusalTy),
      ("ScanError", scanErrorTy)],
    globals := policyCheckGlobals,
    errorNames := errorNameTable,
    layout := parserErrorLayout,
    baseFuncs := [failFunc],
    funcSigs := [("fail", 0, [parserPtrTy, Ty.cInt, Ty.u64], scanErrorTy)],
    externs := [bodyScanExternDecl],
    externSigs :=
      [("llzig_body_scan", 1000,
        [.manyPtr true Ty.u8, Ty.u64, .ptr false Ty.u64, .ptr false Ty.u64],
        Ty.cUint)],
    spans := uniformSpans }

#guard (match encodeSourceExt? policyCheckCtx policyCheckFusedSourceText with
  | some p => p.funcs == [failFunc, policyCheckFunc] &&
      p.externs == [bodyScanExternDecl] &&
      p.globals == policyCheckGlobals &&
      p.layout == parserErrorLayout &&
      p.asserts.isEmpty && p.tables.isEmpty && p.entry == 1
  | none => false)

#guard (match encodeSourceCtx? (plainCtx uniformSpans)
    sinkReasonUnexpectedEndSourceText with
  | some c => c.globals == tailCloseGlobals
  | none => false)

#guard (match encodeSourceExt? tailCloseCtx tailCloseFusedSourceText with
  | some p => p.funcs == [failFunc, tailCloseFunc] &&
      p.globals == tailCloseGlobals &&
      p.layout == parserErrorLayout &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty && p.entry == 1
  | none => false)


#guard (match encodeSourceCtx? (plainCtx uniformSpans) refusalFusedSourceText with
  | some c =>
      c.types.find? (fun p => p.1 == "Refusal") == some ("Refusal", refusalTy) &&
        c.defaults == [("Refusal", [("reason", 0), ("offset", 0), ("depth", 0)])]
  | none => false)


#guard (match encodeSourceCtx? (plainCtx uniformSpans) sinkReasonDepthSourceText with
  | some c => c.globals == fusedErrorGlobals
  | none => false)

#guard (match encodeSource? errorFlowCtx failDepthFusedSourceText with
  | some p => p.funcs == [failFunc, failDepthFunc] &&
      p.globals == fusedErrorGlobals &&
      p.layout == parserErrorLayout &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty && p.entry == 0
  | none => false)

#guard (match encodeSourceExt? skipWsCtx skipWsFusedSourceText with
  | some p => p.funcs == [isWsFunc, skipWsFunc] &&
      p.globals.isEmpty && p.layout == parserErrorLayout &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty && p.entry == 1
  | none => false)

private def tinySkipWsCtx : EncCtx :=
  { tables := [],
    types := [("Tiny", tinyTy)],
    baseFuncs := [isWsFunc],
    funcSigs := [("isWs", 0, [Ty.u8], .bool)],
    layout := tinyLayout,
    spans := uniformSpans }

#guard (match encodeSourceExt? tinySkipWsCtx tinySkipWsSourceText with
  | some p => p.funcs == [isWsFunc, tinySkipWsFunc] &&
      p.globals.isEmpty && p.layout == tinyLayout &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty && p.entry == 1
  | none => false)

private def rejectConstantsCtx? : Option EncCtx :=
  match encodeSourceCtx? (plainCtx uniformSpans) sinkRejectConstantsSourceText with
  | some c => encodeSourceCtx? c sinkReasonConstantsSourceText
  | none => none

#guard (match rejectConstantsCtx? with
  | some c => c.globals == rejectOfGlobals
  | none => false)

private def rejectOfCtx : EncCtx :=
  { plainCtx uniformSpans with globals := rejectOfGlobals }

#guard (match encodeSourceExt? rejectOfCtx rejectOfSinkSourceText with
  | some p => matchesProgram p [rejectOfFunc] rejectOfGlobals []
  | none => false)

#guard (match encodeSourceExt? (plainCtx uniformSpans) utf8TailCompleteSinkSourceText with
  | some p => matchesProgram p [utf8TailCompleteFunc] [] []
  | none => false)

#guard (match encodeSourceExt? (plainCtx uniformSpans) isAsciiFusedSourceText with
  | some p => matchesProgram p [isAsciiFunc] [] []
  | none => false)

#guard (match encodeSourceExt? (plainCtx uniformSpans) shortUtf8FusedSourceText with
  | some p => matchesProgram p [shortUtf8Func] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) tinyIsWsSourceText with
  | some p => matchesProgram p [isWsFunc] [] []
  | none => false)

#guard (match encodeSource? (plainCtx uniformSpans) tinyIsDigitSourceText with
  | some p => matchesProgram p [isDigitFunc] [] []
  | none => false)

/-- Encoder self-check for the scalar pointer-field read and compound-field
assignment lowering: `self.i += 1` becomes a field read, unsigned add, and
field store. -/
private def bumpBoxTy : Ty := .strct "Box" false [("i", Ty.u64)]

private def bumpCtx : EncCtx :=
  { tables := [], types := [("Box", bumpBoxTy)],
    layout := [("Box", ⟨8, [("i", 0)]⟩)], spans := uniformSpans }

#guard (match encodeSource? bumpCtx
    "fn bump(self: *Box) void {\n    self.i += 1;\n}\n" with
  | some p =>
      match p.funcs with
      | [f] =>
          f.body ==
            .seq s100
              (.storeField s100 (.local s100 0 (.ptr false bumpBoxTy)) "i"
                (.binop s100 Ty.u64 .add
                  (.field s100 Ty.u64 (.local s100 0 (.ptr false bumpBoxTy)) "i")
                  (.intLit s100 Ty.u64 1)))
              (.skip s100)
      | _ => false
  | none => false)

private def walkFileCtx : EncCtx :=
  { tables := [], types := [("loads_error", walkFileLoadsErrorTy)],
    globals := walkFileGlobals, layout := walkFileLoadsErrorLayout,
    spans := uniformSpans }

#guard (match encodeSourceCtx? (plainCtx uniformSpans) walkLoadsErrorSourceText with
  | some c => c.types.find? (fun p => p.1 == "loads_error") ==
      some ("loads_error", walkFileLoadsErrorTy)
  | none => false)

#guard (match encodeSourceCtx? (plainCtx uniformSpans) walkConstantsSourceText with
  | some c => c.globals == walkFileGlobals
  | none => false)

#guard (match encodeSource? walkFileCtx walkInvalidLimitWalkSourceText with
  | some p => p.funcs == [walkFileInvalidFunc, walkFileLimitFunc] &&
      p.globals == walkFileGlobals &&
      p.layout == walkFileLoadsErrorLayout &&
      p.externs.isEmpty && p.asserts.isEmpty && p.tables.isEmpty && p.entry == 0
  | none => false)

/-! ## Pure-expression evaluation and the encoded predicate denotations -/

private def exprDepth : Expr → Nat
  | .binop _ _ _ a b => 1 + max (exprDepth a) (exprDepth b)
  | .index _ _ a b => 1 + max (exprDepth a) (exprDepth b)
  | _ => 1

private def evalPureExpr (p : Program) (st : State) : Expr → Option (Val × State)
  | .unitLit _ => some (.scalar .unit, st)
  | .boolLit _ b => some (.scalar (.bool b), st)
  | .intLit _ t n => (Val.ofIntAt? t n).map (fun v => (v, st))
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some (b.val, st)
      | none => none
  | .binop _ _ op a b =>
      match evalPureExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalPureExpr p st1 b with
          | none => none
          | some (vb, st2) =>
              match evalBin op va vb with
              | .ok v => some (v, st2)
              | .error _ => none
  | .tableConst _ ty name =>
      match p.tables.find? (fun d => d.name == name) with
      | some d =>
          if d.ty == ty then
            (d.value.toVal? ty).map (fun v => (v, st))
          else none
      | none => none
  | .index _ _ base idx =>
      match evalPureExpr p st base with
      | none => none
      | some (vb, st1) =>
          match evalPureExpr p st1 idx with
          | none => none
          | some (vi, st2) =>
              match evalIndex st2.heap vb vi with
              | .ok v => some (v, st2)
              | .error _ => none
  | _ => none

private def evalPureExpr_state_aux (p : Program) (e : Expr) :
    ∀ (st : State) (v : Val) (st' : State),
      evalPureExpr p st e = some (v, st') → st' = st :=
  match e with
  | .unitLit _ => by
      intro st v st' h
      simp only [evalPureExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .boolLit _ _ => by
      intro st v st' h
      simp only [evalPureExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .intLit _ t n => by
      intro st v st' h
      simp only [evalPureExpr] at h
      cases hv : Val.ofIntAt? t n with
      | none => simp [hv] at h
      | some x =>
          simp only [hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .local _ x _ => by
      intro st v st' h
      simp only [evalPureExpr] at h
      cases hl : Env.lookup st.env x with
      | none => simp [hl] at h
      | some b =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .binop _ _ op a b => by
      intro st v st' h
      simp only [evalPureExpr] at h
      cases ha : evalPureExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hb : evalPureExpr p st1 b with
          | none => simp [hb] at h
          | some rb =>
              obtain ⟨vb, st2⟩ := rb
              simp only [hb] at h
              cases ho : evalBin op va vb with
              | error f => simp [ho] at h
              | ok v0 =>
                  simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalPureExpr_state_aux p b st1 vb st2 hb).trans
                    (evalPureExpr_state_aux p a st va st1 ha)
  | .tableConst _ ty name => by
      intro st v st' h
      simp only [evalPureExpr] at h
      cases ht : p.tables.find? (fun d => d.name == name) with
      | none => simp [ht] at h
      | some d =>
          by_cases hty : d.ty == ty
          · cases hv : d.value.toVal? ty with
            | none => simp [ht, hty, hv] at h
            | some v0 =>
                simp only [ht, hty, hv, if_true, Option.map_some,
                  Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                rfl
          · simp [ht, hty] at h
  | .index _ _ base idx => by
      intro st v st' h
      simp only [evalPureExpr] at h
      cases hbase : evalPureExpr p st base with
      | none => simp [hbase] at h
      | some rb =>
          obtain ⟨vb, st1⟩ := rb
          simp only [hbase] at h
          cases hidx : evalPureExpr p st1 idx with
          | none => simp [hidx] at h
          | some ri =>
              obtain ⟨vi, st2⟩ := ri
              simp only [hidx] at h
              cases hev : evalIndex st2.heap vb vi with
              | error f => simp [hev] at h
              | ok v0 =>
                  simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalPureExpr_state_aux p idx st1 vi st2 hidx).trans
                    (evalPureExpr_state_aux p base st vb st1 hbase)
  | .f64Lit _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .strLit _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .errLit _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .nullLit _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .undefinedLit _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .cast _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .unop _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .len _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .subslice _ _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .field _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .unwrapOpt _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .orelseE _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .catchE _ _ _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .tryE _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .switchE _ _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .ifE _ _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .call _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .callExtern _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .callIndirect _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .builtin _ _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .typeRef _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .structLit _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .arrayLit _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .addrOf _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .deref _ _ _ => by intro st v st' h; simp [evalPureExpr] at h
  | .comptimeConst _ _ _ => by intro st v st' h; simp [evalPureExpr] at h

private theorem evalPureExpr_state (p : Program) (st st' : State) (e : Expr) (v : Val)
    (h : evalPureExpr p st e = some (v, st')) : st' = st :=
  evalPureExpr_state_aux p e st v st' h

private theorem runTask_expr_pure (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val) (st' : State),
      exprDepth e ≤ fuel →
      evalPureExpr p st e = some (v, st') →
      runTask p o fuel (.expr st e) = .ev (.ok v st') := by
  intro fuel
  induction fuel with
  | zero =>
      intro e st v st' hd he
      have hpos : 0 < exprDepth e := by
        cases e <;> simp [exprDepth] <;> omega
      omega
  | succ F ih =>
      intro e st v st' hd he
      cases e with
      | unitLit s =>
          simp only [evalPureExpr, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [runTask.eq_def]
      | boolLit s b =>
          simp only [evalPureExpr, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [runTask.eq_def]
      | intLit s t n =>
          simp only [evalPureExpr] at he
          cases hv : Val.ofIntAt? t n with
          | none => simp [hv] at he
          | some x =>
              simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
              simp [hv]
      | «local» s x t =>
          simp only [evalPureExpr] at he
          cases hl : Env.lookup st.env x with
          | none => simp [hl] at he
          | some b =>
              simp only [hl, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
              simp [hl]
      | binop s ty op a b =>
          simp only [exprDepth] at hd
          have hmax : max (exprDepth a) (exprDepth b) ≤ F := by omega
          have hda : exprDepth a ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hdb : exprDepth b ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          simp only [evalPureExpr] at he
          cases ha : evalPureExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              cases hb : evalPureExpr p st1 b with
              | none => simp [ha, hb] at he
              | some rb =>
                  obtain ⟨vb, st2⟩ := rb
                  cases ho : evalBin op va vb with
                  | error f => simp [ha, hb, ho] at he
                  | ok v0 =>
                      simp only [ha, hb, ho, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hst1 : st1 = st := evalPureExpr_state p st st1 a va ha
                      have hst2 : st2 = st1 := evalPureExpr_state p st1 st2 b vb hb
                      subst st1
                      subst st2
                      have hRa := ih a st va st hda ha
                      have hRb := ih b st vb st hdb hb
                      exact runTask_expr_binop p o F st s ty op a b va vb v0
                        hRa hRb ho
      | tableConst s ty name =>
          simp only [evalPureExpr] at he
          cases ht : p.tables.find? (fun d => d.name == name) with
          | none => simp [ht] at he
          | some d =>
              by_cases hty : d.ty == ty
              · cases hv : d.value.toVal? ty with
                | none => simp [ht, hty, hv] at he
                | some v0 =>
                    simp only [ht, hty, hv, if_true, Option.map_some,
                      Option.some.injEq, Prod.mk.injEq] at he
                    obtain ⟨rfl, rfl⟩ := he
                    rw [runTask.eq_def]
                    simp [ht, hty, hv]
              · simp [ht, hty] at he
      | index s ty base idx =>
          simp only [exprDepth] at hd
          have hmax : max (exprDepth base) (exprDepth idx) ≤ F := by omega
          have hdb : exprDepth base ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hdi : exprDepth idx ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          simp only [evalPureExpr] at he
          cases hb : evalPureExpr p st base with
          | none => simp [hb] at he
          | some rb =>
              obtain ⟨vb, st1⟩ := rb
              cases hi : evalPureExpr p st1 idx with
              | none => simp [hb, hi] at he
              | some ri =>
                  obtain ⟨vi, st2⟩ := ri
                  cases hev : evalIndex st2.heap vb vi with
                  | error f => simp [hb, hi, hev] at he
                  | ok v0 =>
                      simp only [hb, hi, hev, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRb := ih base st vb st1 hdb hb
                      have hRi := ih idx st1 vi st2 hdi hi
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRb, hRi, hev]
      | f64Lit s bits => simp [evalPureExpr] at he
      | strLit s str => simp [evalPureExpr] at he
      | errLit s t n => simp [evalPureExpr] at he
      | nullLit s t => simp [evalPureExpr] at he
      | undefinedLit s t => simp [evalPureExpr] at he
      | unop s t op a => simp [evalPureExpr] at he
      | cast s k t a => simp [evalPureExpr] at he
      | len s a => simp [evalPureExpr] at he
      | subslice s t a lo hi => simp [evalPureExpr] at he
      | field s t a name => simp [evalPureExpr] at he
      | unwrapOpt s t a => simp [evalPureExpr] at he
      | orelseE s t a d => simp [evalPureExpr] at he
      | catchE s t errs a x d => simp [evalPureExpr] at he
      | tryE s t errs a => simp [evalPureExpr] at he
      | switchE s t scrut arms dflt => simp [evalPureExpr] at he
      | call s fid t args => simp [evalPureExpr] at he
      | callExtern s fid t args => simp [evalPureExpr] at he
      | callIndirect s t callee args => simp [evalPureExpr] at he
      | builtin s t b args => simp [evalPureExpr] at he
      | typeRef s ref => simp [evalPureExpr] at he
      | structLit s t fields => simp [evalPureExpr] at he
      | arrayLit s t elems => simp [evalPureExpr] at he
      | addrOf s t a => simp [evalPureExpr] at he
      | deref s t a => simp [evalPureExpr] at he
      | comptimeConst s t name => simp [evalPureExpr] at he
      | ifE s t cond thenE elseE => simp [evalPureExpr] at he

private theorem nat_beq_eq_decide (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    have hrefl : (a == a) = true := by simp
    rw [hrefl]
    simp
  · have hfalse : (a == b) = false := by
      cases hb : (a == b) with
      | false => rfl
      | true => exact absurd ((beq_iff_eq).mp hb) h
    rw [hfalse, decide_eq_false h]

private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true :=
      Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem val_int_ne_decide (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
  have h : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [h, val_int_eq_decide]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : decide (x = y) = false := decide_eq_false hxy
    have hdn : decide (x ≠ y) = true := decide_eq_true hxy
    rw [hd, hdn]; rfl

private theorem ofIntAt_u8 (n : Nat) (hn : n < 2 ^ 8) :
    Val.ofIntAt? Ty.u8 n = some (.scalar (.int false 8 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, hn]

@[simp] private theorem evalBin_eq_u (w a b : Nat) :
    evalBin .eq (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

@[simp] private theorem evalBin_ne_u (w a b : Nat) :
    evalBin .ne (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]

@[simp] private theorem evalBin_ge_u (w a b : Nat) :
    evalBin .ge (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

@[simp] private theorem evalBin_le_u (w a b : Nat) :
    evalBin .le (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a ≤ b)))) := by
  simp [evalBin, Val.asNat?]

@[simp] private theorem evalBin_and_bool (a b : Bool) :
    evalBin .and (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a && b))) := by
  simp [evalBin, Val.asBool?]

@[simp] private theorem evalBin_or_bool (a b : Bool) :
    evalBin .or (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a || b))) := by
  simp [evalBin, Val.asBool?]

private theorem runRaw_ret_pure (p : Program) (f : Func) (e : Expr)
    (arg v : Val)
    (hentry : p.entry = 0) (hfunc : p.func? 0 = some f)
    (hbody : f.body = .ret f.span e) (hlen : f.params.length = 1)
    (hExpr : runTask p ExternOracle.never 60
      (.expr { initialState with env := Env.ofParams f.params [arg], defers := [] } e) =
      .ev (.ok v { initialState with env := Env.ofParams f.params [arg], defers := [] }))
    (hty : v.hasTy f.ret = true) :
    runRaw p ExternOracle.never 63 [arg] = .ok v initialState := by
  let stP : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  have hExpr' : runTask p ExternOracle.never 60 (.expr stP e) = .ev (.ok v stP) := hExpr
  have hRet : runTask p ExternOracle.never 61 (.stmt stP (.ret f.span e)) =
      .ex (.returned v stP) :=
    runTask_stmt_ret p ExternOracle.never 60 stP f.span e v stP hExpr'
  have hBody : runTask p ExternOracle.never 61 (.stmt stP f.body) =
      .ex (.returned v stP) := by
    rw [hbody]
    exact hRet
  have hBlock : runTask p ExternOracle.never 62
      (.stmt stP (Stmt.block f.span f.body)) = .ex (.returned v stP) := by
    have hb : runTask p ExternOracle.never 61
        (.stmt { stP with defers := [] } f.body) = .ex (.returned v stP) := by
      have hdef : stP.defers = [] := rfl
      simpa [hdef] using hBody
    exact runTask_stmt_block_returned p ExternOracle.never 60 stP f.span f.body v stP hb rfl
  have hCall : runTask p ExternOracle.never 63 (.call 0 [arg] initialState) =
      .run (.ok v { stP with env := initialState.env, defers := initialState.defers }) := by
    exact runTask_call_returned p ExternOracle.never 62 0 [arg] initialState f v stP
      hfunc (by simp [hlen]) (by simpa [stP] using hBlock) hty
  have hrun : runRaw p ExternOracle.never 63 [arg] =
      .ok v { stP with env := initialState.env, defers := initialState.defers } := by
    simp only [runRaw, call, hentry]
    rw [hCall]
    rfl
  simpa [stP] using hrun

theorem isWs_call_task (p : Program) (st : State) (c fuel : Nat)
    (hfunc : p.func? 0 = some isWsFunc) (hc : c < 2 ^ 8)
    (hfuel : 63 ≤ fuel) :
    runTask p ExternOracle.never fuel
        (.call 0 [Val.scalar (.int false 8 c)] st) =
      .run (.ok (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c)))
        { st with env := st.env, defers := st.defers }) := by
  let f := isWsFunc
  let e := Expr.binop s100 .bool .or
    (Expr.binop s100 .bool .or
      (Expr.binop s100 .bool .or
        (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x20))
        (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x0A)))
      (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x0D)))
    (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x09))
  let arg : Val := .scalar (.int false 8 c)
  let stP : State :=
    { st with env := Env.ofParams f.params [arg], defers := [] }
  let result : Val := .scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))
  obtain ⟨K, rfl⟩ : ∃ K, fuel = K + 3 := ⟨fuel - 3, by omega⟩
  have heval : evalPureExpr p stP e = some (result, stP) := by
    simp [evalPureExpr, e, stP, f, isWsFunc, result, arg, Env.ofParams,
      Env.lookup, Val.ofIntAt?, SVal.ofIntAt?, ofIntAt_u8 c hc,
      Zjson.ParserProof.Core.isWsSpace, nat_beq_eq_decide]
  have hdep : exprDepth e ≤ K := by
    have h60 : exprDepth e ≤ 60 := by decide
    omega
  have hExpr : runTask p ExternOracle.never K (.expr stP e) =
      .ev (.ok result stP) :=
    runTask_expr_pure p ExternOracle.never K e stP result stP hdep heval
  have hty : result.hasTy f.ret = true := by
    simp [result, f, isWsFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hRet : runTask p ExternOracle.never (K + 1)
      (.stmt stP (.ret f.span e)) = .ex (.returned result stP) :=
    runTask_stmt_ret p ExternOracle.never K stP f.span e result stP hExpr
  have hBody : f.body = .ret f.span e := rfl
  have hStmt : runTask p ExternOracle.never (K + 1)
      (.stmt stP f.body) = .ex (.returned result stP) := by
    rw [hBody]; exact hRet
  have hBlock : runTask p ExternOracle.never (K + 2)
      (.stmt stP (Stmt.block f.span f.body)) =
      .ex (.returned result stP) := by
    have hb : runTask p ExternOracle.never (K + 1)
        (.stmt { stP with defers := [] } f.body) =
        .ex (.returned result stP) := by
      have hdef : stP.defers = [] := rfl
      simpa [hdef] using hStmt
    exact runTask_stmt_block_returned p ExternOracle.never K stP f.span
      f.body result stP hb rfl
  have hlen : ([arg] : List Val).length = f.params.length := rfl
  have hCall := runTask_call_returned p ExternOracle.never (K + 2) 0 [arg]
    st f result stP hfunc hlen (by
      have hbody : runTask p ExternOracle.never (K + 2)
          (.stmt { st with env := Env.ofParams f.params [arg], defers := [] }
            (Stmt.block f.span f.body)) =
          .ex (.returned result stP) := by
        simpa [stP] using hBlock
      exact hbody) hty
  simpa [stP, arg, result, f] using hCall

theorem isWs_program_wf : isWsProgram.wf = true := by decide

theorem isWs_program_denotation (c : Nat) (hc : c < 2 ^ 8) :
    ∃ v st, runRaw isWsProgram ExternOracle.never 63
        [Val.scalar (.int false 8 c)] = .ok v st ∧
      v = .scalar (.bool (Zjson.ParserProof.Core.isWsSpace c)) := by
  let p := isWsProgram
  let f := isWsFunc
  let e := Expr.binop s100 .bool .or
    (Expr.binop s100 .bool .or
      (Expr.binop s100 .bool .or
        (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x20))
        (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x0A)))
      (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x0D)))
    (Expr.binop s100 .bool .eq (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x09))
  let arg : Val := .scalar (.int false 8 c)
  let stP : State := { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let result : Val := .scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))
  have heval : evalPureExpr p stP e = some (result, stP) := by
    simp [evalPureExpr, e, stP, f, p, isWsFunc, result, arg, Env.ofParams, Env.lookup,
      Val.ofIntAt?, SVal.ofIntAt?, ofIntAt_u8 c hc,
      Zjson.ParserProof.Core.isWsSpace, nat_beq_eq_decide]
  have hExpr : runTask p ExternOracle.never 60 (.expr stP e) = .ev (.ok result stP) :=
    runTask_expr_pure p ExternOracle.never 60 e stP result stP (by decide) heval
  have hty : result.hasTy f.ret = true := by
    simp [result, f, isWsFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hfunc : p.func? 0 = some f := by simp [p, isWsProgram, f, isWsFunc, Program.func?]
  have hlen : f.params.length = 1 := rfl
  have hentry : p.entry = 0 := rfl
  have hrun := runRaw_ret_pure p f e arg result hentry hfunc rfl hlen hExpr hty
  exact ⟨result, initialState, hrun, rfl⟩

theorem isDigit_program_wf : isDigitProgram.wf = true := by decide

theorem isDigit_program_denotation (c : Nat) (hc : c < 2 ^ 8) :
    ∃ v st, runRaw isDigitProgram ExternOracle.never 63
        [Val.scalar (.int false 8 c)] = .ok v st ∧
      v = .scalar (.bool
        (Zjson.ParserProof.ModelFused.isDigit (UInt8.ofNat c))) := by
  let p := isDigitProgram
  let f := isDigitFunc
  let e := Expr.binop s100 .bool .and
    (Expr.binop s100 .bool .ge (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x30))
    (Expr.binop s100 .bool .le (Expr.local s100 0 Ty.u8) (Expr.intLit s100 Ty.u8 0x39))
  let arg : Val := .scalar (.int false 8 c)
  let stP : State := { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let result : Val := .scalar (.bool
    (Zjson.ParserProof.ModelFused.isDigit (UInt8.ofNat c)))
  have hc' : UInt8.ofNat c = UInt8.ofNat c := rfl
  have hto : (UInt8.ofNat c).toNat = c := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 8)]
  have h30 : ((0x30 : UInt8) ≤ UInt8.ofNat c) ↔ (0x30 : Nat) ≤ c := by
    rw [UInt8.le_iff_toNat_le, hto]
    simp
  have h39 : (UInt8.ofNat c ≤ (0x39 : UInt8)) ↔ c ≤ 0x39 := by
    rw [UInt8.le_iff_toNat_le, hto]
    simp
  have hresult : Zjson.ParserProof.ModelFused.isDigit (UInt8.ofNat c) =
      (decide (0x30 ≤ c) && decide (c ≤ 0x39)) := by
    unfold Zjson.ParserProof.ModelFused.isDigit
    by_cases h1 : (0x30 : Nat) ≤ c
    · have h1' : ((0x30 : UInt8) ≤ UInt8.ofNat c) := h30.mpr h1
      by_cases h2 : c ≤ 0x39
      · have h2' : UInt8.ofNat c ≤ (0x39 : UInt8) := h39.mpr h2
        simp [h1, h2, h1', h2']
      · have h2' : ¬ (UInt8.ofNat c ≤ (0x39 : UInt8)) := fun hh => h2 (h39.mp hh)
        simp [h1, h2, h1', h2']
    · have h1' : ¬ ((0x30 : UInt8) ≤ UInt8.ofNat c) := fun hh => h1 (h30.mp hh)
      simp [h1, h1']
  have heval' : evalPureExpr p stP e = some (result, stP) := by
    simp [evalPureExpr, e, stP, f, p, isDigitFunc, result, arg, Env.ofParams, Env.lookup,
      Val.ofIntAt?, SVal.ofIntAt?, ofIntAt_u8 c hc, hresult]
  have hExpr : runTask p ExternOracle.never 60 (.expr stP e) = .ev (.ok result stP) :=
    runTask_expr_pure p ExternOracle.never 60 e stP result stP (by decide) heval'
  have hty : result.hasTy f.ret = true := by
    simp [result, f, isDigitFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hfunc : p.func? 0 = some f := by simp [p, isDigitProgram, f, isDigitFunc, Program.func?]
  have hlen : f.params.length = 1 := rfl
  have hentry : p.entry = 0 := rfl
  have hrun := runRaw_ret_pure p f e arg result hentry hfunc rfl hlen hExpr hty
  exact ⟨result, initialState, hrun, rfl⟩

/-! ## Table materialization and the table-backed predicates -/

private theorem toValList?_map_bool :
    ∀ (xs : List Nat) (f : Nat → Bool),
      TableVal.toValList? .bool
          (xs.map fun i => .scalar (if f i then 1 else 0)) =
        some (xs.map fun i => .scalar (.bool (f i)))
  | [], _ => rfl
  | x :: xs, f => by
      have hx : TableVal.toVal? .bool (.scalar (if f x then 1 else 0)) =
          some (.scalar (.bool (f x))) := by
        cases h : f x <;> simp [TableVal.toVal?, SVal.ofIntAt?, h]
      simpa [List.map_cons, TableVal.toValList?, hx, toValList?_map_bool xs f]

private theorem tokenEndValue_toVal :
    tokenEndValue.toVal? (.array 256 .bool) =
      some (.array .bool
        ((List.range 256).map fun i => .scalar (.bool (tokenEndByte i)))) := by
  unfold tokenEndValue
  simp [TableVal.toVal?, toValList?_map_bool]

private theorem range_map_get? {α : Type} (f : Nat → α) {n i : Nat}
    (hi : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem evalIndex_array_int (h : Zjson.Semantics.Model.Heap)
    (elem : Ty) (elems : List Val) (w i : Nat) :
    evalIndex h (.array elem elems) (.scalar (.int false w i)) =
      match elems[i]? with
      | some v => .ok v
      | none => .error (.mem .outOfBounds) := by
  simp only [evalIndex, Val.asNat?]
  cases elems[i]? <;> rfl

private theorem toValList?_map_u8 :
    ∀ (xs : List UInt8),
      TableVal.toValList? Ty.u8
          (xs.map fun x => .scalar x.toNat) =
        some (xs.map fun x => Val.scalar (.int false 8 x.toNat))
  | [] => rfl
  | x :: xs => by
      have hx : x.toNat < 2 ^ 8 := x.toNat_lt
      have hhead : TableVal.toVal? Ty.u8 (.scalar x.toNat) =
          some (.scalar (.int false 8 x.toNat)) := by
        simp [TableVal.toVal?, SVal.ofIntAt?, hx]
      simpa [List.map_cons, TableVal.toValList?, hhead, toValList?_map_u8 xs]

private theorem rowToVal? (b : UInt8) :
    TableVal.toVal? (.array 8 Ty.u8)
      (.array ((sourceEscapeRow b).map fun x => .scalar x.toNat)) =
    some (.array Ty.u8
      ((sourceEscapeRow b).map fun x => Val.scalar (.int false 8 x.toNat))) := by
  have hlen : (sourceEscapeRow b).length = 8 :=
    (Zjson.Theory.ZigSubset.Encoder.escape_table_spec b).1
  simp [TableVal.toVal?, hlen, toValList?_map_u8]

private theorem toValList?_escapeRows :
    ∀ (xs : List Nat),
      TableVal.toValList? (.array 8 Ty.u8)
        (xs.map fun i =>
          let row := sourceEscapeRow (UInt8.ofNat i)
          .array (row.map fun x => .scalar x.toNat)) =
      some (xs.map fun i =>
        let row := sourceEscapeRow (UInt8.ofNat i)
        Val.array Ty.u8 (row.map fun x => Val.scalar (.int false 8 x.toNat)))
  | [] => rfl
  | x :: xs => by
      have hx := rowToVal? (UInt8.ofNat x)
      simpa [List.map_cons, TableVal.toValList?, hx, toValList?_escapeRows xs]

private theorem escapeTableValue_toVal :
    escapeTableValue.toVal? (.array 256 (.array 8 Ty.u8)) =
      some (.array (.array 8 Ty.u8)
        ((List.range 256).map fun i =>
          let row := sourceEscapeRow (UInt8.ofNat i)
          Val.array Ty.u8 (row.map fun x => Val.scalar (.int false 8 x.toNat)))) := by
  unfold escapeTableValue
  simp [TableVal.toVal?, toValList?_escapeRows]

theorem isRunEnd_program_wf : isRunEndProgram.wf = true := by decide

theorem isRunEnd_program_denotation (b : UInt8) :
    ∃ v st, runRaw isRunEndProgram ExternOracle.never 63
        [Val.scalar (.int false 8 b.toNat)] = .ok v st ∧
      v = .scalar (.bool (Zjson.ParserProof.ModelFused.isRunEnd b)) := by
  let p := isRunEndProgram
  let f := isRunEndFunc
  let e := Expr.index s100 .bool
    (Expr.tableConst s100 (.array 256 .bool) "token_end")
    (Expr.local s100 0 Ty.u8)
  let arg : Val := .scalar (.int false 8 b.toNat)
  let stP : State := { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let rows : List Val :=
    (List.range 256).map fun i => .scalar (.bool (tokenEndByte i))
  let result : Val := .scalar (.bool (Zjson.ParserProof.ModelFused.isRunEnd b))
  have hb_lt : b.toNat < 256 := b.toNat_lt
  have heval0 : evalPureExpr p stP e = some (.scalar (.bool (tokenEndByte b.toNat)), stP) := by
    simp [evalPureExpr, e, p, isRunEndProgram, isRunEndFunc, tokenEndTable,
      f, arg, stP, Env.ofParams, Env.lookup, tokenEndValue_toVal, evalIndex_array_int,
      range_map_get? (fun i => Val.scalar (.bool (tokenEndByte i))) hb_lt,
      ty_beq_self]
  have hresult : Zjson.ParserProof.ModelFused.isRunEnd b = tokenEndByte b.toNat := by
    unfold tokenEndByte
    rw [show UInt8.ofNat b.toNat = b from UInt8.ofNat_toNat]
  have heval : evalPureExpr p stP e = some (result, stP) := by
    have hr : result = .scalar (.bool (tokenEndByte b.toNat)) := by
      simp [result, hresult]
    rw [hr]
    exact heval0
  have hExpr : runTask p ExternOracle.never 60 (.expr stP e) = .ev (.ok result stP) :=
    runTask_expr_pure p ExternOracle.never 60 e stP result stP (by decide) heval
  have hty : result.hasTy f.ret = true := by
    simp [result, f, isRunEndFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hfunc : p.func? 0 = some f := by
    simp [p, isRunEndProgram, f, isRunEndFunc, Program.func?]
  have hlen : f.params.length = 1 := rfl
  have hentry : p.entry = 0 := rfl
  have hrun := runRaw_ret_pure p f e arg result hentry hfunc rfl hlen hExpr hty
  exact ⟨result, initialState, hrun, rfl⟩

private theorem map_u8_get? (xs : List UInt8) {i : Nat} (hi : i < xs.length) :
    (xs.map fun x => Val.scalar (.int false 8 x.toNat))[i]? =
      some (Val.scalar (.int false 8 (xs.getD i 0).toNat)) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  have hgd : xs.getD i 0 = xs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [hgd]
  rfl

private theorem escapeRow_lookup_seven (b : UInt8) :
    ((sourceEscapeRow b).map fun x => Val.scalar (.int false 8 x.toNat))[7]? =
      some (Val.scalar (.int false 8 ((sourceEscapeRow b).getD 7 0).toNat)) := by
  have hlen := (Zjson.Theory.ZigSubset.Encoder.escape_table_spec b).1
  have h7 : 7 < (sourceEscapeRow b).length := by omega
  exact map_u8_get? (sourceEscapeRow b) h7

theorem needsEscape_program_wf : needsEscapeProgram.wf = true := by decide

theorem needsEscape_program_denotation (b : UInt8) :
    ∃ v st, runRaw needsEscapeProgram ExternOracle.never 63
        [Val.scalar (.int false 8 b.toNat)] = .ok v st ∧
      v = .scalar (.bool (needsEscapeSrc b)) := by
  let p := needsEscapeProgram
  let f := needsEscapeFunc
  let e := Expr.binop s100 .bool .ne
    (Expr.index s100 Ty.u8
      (Expr.index s100 (.array 8 Ty.u8)
        (Expr.tableConst s100 (.array 256 (.array 8 Ty.u8)) "escape_table")
        (Expr.local s100 0 Ty.u8))
      (Expr.intLit s100 Ty.usize 7))
    (Expr.intLit s100 Ty.u8 0)
  let arg : Val := .scalar (.int false 8 b.toNat)
  let stP : State := { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let x : Nat := ((sourceEscapeRow b).getD 7 0).toNat
  let result : Val := .scalar (.bool (needsEscapeSrc b))
  have hb_lt : b.toNat < 256 := b.toNat_lt
  have hrowLen : rowLen b = x :=
    (Zjson.Theory.ZigSubset.Encoder.escape_table_spec b).2.1
  have hresult : decide (x ≠ 0) = needsEscapeSrc b := by
    unfold needsEscapeSrc
    rw [hrowLen]
    by_cases hx : x = 0 <;> simp [hx]
  have hrowLen8 : (sourceEscapeRow b).length = 8 :=
    (Zjson.Theory.ZigSubset.Encoder.escape_table_spec b).1
  have heval0 : evalPureExpr p stP e =
      some (.scalar (.bool (decide (x ≠ 0))), stP) := by
    simp [evalPureExpr, e, p, needsEscapeProgram, needsEscapeFunc, escapeTable,
      f, arg, stP, Env.ofParams, Env.lookup,
      Val.ofIntAt?, SVal.ofIntAt?, escapeTableValue_toVal, evalIndex_array_int,
      range_map_get? (fun i =>
        Val.array Ty.u8 ((sourceEscapeRow (UInt8.ofNat i)).map
          fun y => Val.scalar (.int false 8 y.toNat))) hb_lt,
      ty_beq_self, UInt8.ofNat_toNat, escapeRow_lookup_seven b, x,
      List.getD_eq_getElem?_getD]
  have heval : evalPureExpr p stP e = some (result, stP) := by
    have hr : result = .scalar (.bool (decide (x ≠ 0))) := by
      simp [result, hresult]
    rw [hr]
    exact heval0
  have hExpr : runTask p ExternOracle.never 60 (.expr stP e) = .ev (.ok result stP) :=
    runTask_expr_pure p ExternOracle.never 60 e stP result stP (by decide) heval
  have hty : result.hasTy f.ret = true := by
    simp [result, f, needsEscapeFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hfunc : p.func? 0 = some f := by
    simp [p, needsEscapeProgram, f, needsEscapeFunc, Program.func?]
  have hlen : f.params.length = 1 := rfl
  have hentry : p.entry = 0 := rfl
  have hrun := runRaw_ret_pure p f e arg result hentry hfunc rfl hlen hExpr hty
  exact ⟨result, initialState, hrun, rfl⟩

/-! ## Non-vacuity witnesses and f64/table admission checks -/

theorem witness_sval_ofIntAt_f64_zero :
    SVal.ofIntAt? .f64 0 = some (.f64 0) := by
  decide

theorem witness_sval_ofIntAt_f64_max :
    SVal.ofIntAt? .f64 (2 ^ 64 - 1) = some (.f64 (UInt64.ofNat (2 ^ 64 - 1))) := by
  decide

theorem witness_sval_ofIntAt_f64_out_of_range :
    SVal.ofIntAt? .f64 (2 ^ 64) = none := by
  decide

theorem witness_globalDecl_f64_wf :
    (GlobalDecl.mk "f" .f64 0x3ff0000000000000).wf = true ∧
      (GlobalDecl.mk "f" .f64 (2 ^ 64)).wf = false := by
  decide

theorem witness_tokenEndTable_wf : tokenEndTable.wf = true := by decide

theorem witness_escapeTable_wf : escapeTable.wf = true := by decide

theorem witness_isWs_true :
    ∃ st, runRaw isWsProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x20)] = .ok (.scalar (.bool true)) st := by
  obtain ⟨v, st, hrun, hv⟩ := isWs_program_denotation 0x20 (by decide)
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  have hsp : Zjson.ParserProof.Core.isWsSpace 0x20 = true := by decide
  simpa [hsp] using hrun

theorem witness_isWs_false :
    ∃ st, runRaw isWsProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x41)] = .ok (.scalar (.bool false)) st := by
  obtain ⟨v, st, hrun, hv⟩ := isWs_program_denotation 0x41 (by decide)
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  have hsp : Zjson.ParserProof.Core.isWsSpace 0x41 = false := by decide
  simpa [hsp] using hrun

theorem witness_isDigit_true :
    ∃ st, runRaw isDigitProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x30)] = .ok (.scalar (.bool true)) st := by
  obtain ⟨v, st, hrun, hv⟩ := isDigit_program_denotation 0x30 (by decide)
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  simpa [Zjson.ParserProof.ModelFused.isDigit] using hrun

theorem witness_isDigit_false :
    ∃ st, runRaw isDigitProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x41)] = .ok (.scalar (.bool false)) st := by
  obtain ⟨v, st, hrun, hv⟩ := isDigit_program_denotation 0x41 (by decide)
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  simpa [Zjson.ParserProof.ModelFused.isDigit] using hrun

theorem witness_isRunEnd_true :
    ∃ st, runRaw isRunEndProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x7B)] = .ok (.scalar (.bool true)) st := by
  obtain ⟨v, st, hrun, hv⟩ := isRunEnd_program_denotation 0x7B
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  have hr : Zjson.ParserProof.ModelFused.isRunEnd 0x7B = true := by decide
  simpa [hr] using hrun

theorem witness_isRunEnd_false :
    ∃ st, runRaw isRunEndProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x41)] = .ok (.scalar (.bool false)) st := by
  obtain ⟨v, st, hrun, hv⟩ := isRunEnd_program_denotation 0x41
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  have hr : Zjson.ParserProof.ModelFused.isRunEnd 0x41 = false := by decide
  simpa [hr] using hrun

theorem witness_needsEscape_true :
    ∃ st, runRaw needsEscapeProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x22)] = .ok (.scalar (.bool true)) st := by
  obtain ⟨v, st, hrun, hv⟩ := needsEscape_program_denotation 0x22
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  have he : needsEscapeSrc 0x22 = true := by decide
  simpa [he] using hrun

theorem witness_needsEscape_false :
    ∃ st, runRaw needsEscapeProgram ExternOracle.never 63
      [Val.scalar (.int false 8 0x41)] = .ok (.scalar (.bool false)) st := by
  obtain ⟨v, st, hrun, hv⟩ := needsEscape_program_denotation 0x41
  refine ⟨st, ?_⟩
  rw [hv] at hrun
  have he : needsEscapeSrc 0x41 = false := by decide
  simpa [he] using hrun

end Zjson.Theory.ZigSubset.SourceClosure
