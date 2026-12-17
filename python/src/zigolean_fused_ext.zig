// zigolean_fused_ext.zig -- the fused construction entry point as its own
// translation unit.
//
// The retained paths stage the document into a 64-byte-block position stream
// and then walk that stream.  This module is the single pass instead: it reads
// the document's bytes once, decides every token's extent where it finds it,
// and builds the Python value at that point.  There is no position stream, no
// escape-position list and no classification pass over an already-scanned
// span: a scalar's span is scanned once, by the code that converts it.  The
// retained path's document copy and position stream are gone; the one read it
// still shares is the UTF-8 validator's padded copy, and only a refused
// document reaches it.  A non-ASCII string body is read again by the walk that
// validates it and measures its width, and by the compact fill; CPython's own
// constructor makes the same second read.
//
// What the retained walk establishes, this module establishes too, with the
// same refusal reason and offset:
//
//   * the leading byte-order mark, before anything else; the fused parser
//     names every offset in 64-bit fields, so its only document-length bound
//     is the allocation the value graph needs;
//   * the document's UTF-8 validity ahead of any structural verdict, so an
//     invalid byte anywhere refuses at `n` even when the parser stopped
//     earlier for a structural reason: a string body is validated by the walk
//     that measures it, and a refused document re-checks the whole document
//     before its structural verdict;
//   * the raw-noncharacter policy over string bodies: a noncharacter's UTF-8
//     encoding always holds `0xB7` or `0xBF`, so only a body with a high byte
//     can hold one, and the staged walk's document-wide trigger scans the
//     same bodies for the same verdicts;
//   * the escape, control-character, surrogate and escaped-noncharacter rules
//     of `llzig_validate_body`, at the escape's own byte;
//   * the grammar's first offending byte for a bad number or literal;
//   * the container state machine's `expected_colon`, `expected_comma`,
//     `unexpected_byte`, `unexpected_end`, `trailing_data` and
//     `depth_exceeded` offsets.
//
// A Python construction failure (the interpreter's integer digit limit, or a
// Python allocation failure) is not a document verdict: it is recorded, the
// value becomes a null placeholder, and scanning continues so a later document
// refusal still wins.  A successful document then surfaces the recorded
// failure.  That is the retained walk's `pending` rule.
//
// The object is built separately from the extension object so the retained
// direct path keeps its own code layout; it is imported by the build backend
// as a root object and is not a package entry point.

const std = @import("std");
const sink = @import("zigolean_sink.zig");
const dom = @import("zigolean_dom.zig");

const PyObject = dom.PyObject;
const Fail = dom.Fail;
const Fused = dom.Fused;

extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;
extern fn llzig_body_scan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) c_uint;
extern fn malloc(n: usize) ?*anyopaque;
extern fn free(p: ?*anyopaque) void;

/// The bounded direct builder for short documents, in its own translation
/// unit so its code does not shift this parser's hot functions.  It returns
/// a value, or null after unwinding so this parser decides the document.
extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;

/// Documents at most this long are offered to the bounded direct builder.
const tiny_bound: u64 = dom.tiny_document_bytes;

/// The raw-noncharacter bit `tape_bodyscan.h` reports.
const body_noncharacter: c_uint = 1;

/// One document verdict.  `reason` is 0 on success; otherwise it is a walk
/// reason code and `depth` says the verdict is the depth limit.
const Refusal = struct {
    reason: c_int = 0,
    offset: u64 = 0,
    depth: bool = false,
};

const ScanError = Fail || error{Refused};

fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

fn isDigit(c: u8) bool {
    return c >= '0' and c <= '9';
}

/// The bytes that end a scalar run: whitespace, the six structural bytes and
/// the quote.  A scalar token is the run between two of them.
const token_end: [256]bool = blk: {
    var t: [256]bool = @splat(false);
    for ([_]u8{ ' ', '\t', '\n', '\r', '{', '}', '[', ']', ',', ':', '"' }) |c| t[c] = true;
    break :blk t;
};

inline fn isRunEnd(c: u8) bool {
    return token_end[c];
}

fn isNoncharacter(cp: u32) bool {
    return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;
}

/// A JSON string body's special bytes: the closing quote, a backslash, or a
/// control character.  One 32-byte block yields their positions as a mask.
inline fn specialMask(v: @Vector(32, u8)) u32 {
    const qm = v == @as(@Vector(32, u8), @splat('"'));
    const bm = v == @as(@Vector(32, u8), @splat('\\'));
    const cm = v < @as(@Vector(32, u8), @splat(0x20));
    return @bitCast(qm | bm | cm);
}

/// A hex digit's value, or `0xFF` when the byte is not one.
const hex_nibble: [256]u8 = blk: {
    var t: [256]u8 = @splat(0xFF);
    var c: usize = 0;
    while (c < 256) : (c += 1) {
        const b: u8 = @intCast(c);
        t[c] = switch (b) {
            '0'...'9' => b - '0',
            'a'...'f' => b - 'a' + 10,
            'A'...'F' => b - 'A' + 10,
            else => 0xFF,
        };
    }
    break :blk t;
};

/// Four hex digits at `p`, which must have four readable bytes.  `ok` is
/// false when any digit is not hexadecimal.
const Hex4 = struct {
    cp: u32,
    ok: bool,
};

inline fn hex4At(p: [*]const u8) Hex4 {
    const w = @as(*align(1) const u32, @ptrCast(p)).*;
    const h0: u32 = hex_nibble[@intCast(w & 0xFF)];
    const h1: u32 = hex_nibble[@intCast((w >> 8) & 0xFF)];
    const h2: u32 = hex_nibble[@intCast((w >> 16) & 0xFF)];
    const h3: u32 = hex_nibble[@intCast(w >> 24)];
    // An invalid byte is 0xFF, so the OR exceeds a nibble exactly then.
    return .{
        .cp = (h0 << 12) | (h1 << 8) | (h2 << 4) | h3,
        .ok = (h0 | h1 | h2 | h3) < 16,
    };
}

/// The exact powers of ten a decimal's binary scaling can use.  Each is
/// representable, so a product or quotient of two of them with an exact
/// mantissa is the correctly rounded decimal value.
const pow10 = [_]f64{
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
};

/// A digit run's bytes and length: `x` holds `v - '0'` per byte (the length
/// bytes' values are 0..9) and `len` counts the leading digit bytes.
const DigitRun = struct {
    x: u64,
    len: u6,
};

inline fn digitRun(v: u64) DigitRun {
    const x = v -% 0x3030303030303030;
    // A digit's byte has a zero high nibble in both `x` and `x + 6`; every
    // other byte sets one. A borrow from a byte below '0' only reaches later
    // bytes, and only after a byte that is already not a digit.
    const h = (x | (x +% 0x0606060606060606)) & 0xF0F0F0F0F0F0F0F0;
    if (h == 0) return .{ .x = x, .len = 8 };
    return .{ .x = x, .len = @intCast(@ctz(h) >> 3) };
}

const pow10u = [_]u64{ 1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000 };

/// The integer value of the first `len` digits of `x`, for `len` 1..8.
inline fn digitValue(x: u64, len: u6) u64 {
    // Move the run's digits to the eight-byte word's most significant end, so
    // the pairwise multiply-add below reads them as the run's own value; the
    // bytes past the run are masked first because they are not digits.
    const keep: u64 = if (len == 8)
        ~@as(u64, 0)
    else
        (@as(u64, 1) << @as(u6, @intCast(8 * @as(u32, len)))) - 1;
    const shift: u6 = @intCast(8 * (8 - @as(u32, len)) & 63);
    const m = (x & keep) << shift;
    // Pairs first, then two 8-byte-lane multiply-adds pair the four pairs;
    // the product's high half is the eight-digit value.
    const a = m *% 10 +% (m >> 8);
    const lane = 0x000000FF000000FF;
    const t = ((a & lane) *% 0x000F424000000064) +%
        (((a >> 16) & lane) *% 0x0000271000000001);
    return t >> 32;
}

const Parser = struct {
    doc: [*]const u8,
    n: u64,
    i: u64 = 0,
    snk: *Fused,
    /// A string body held a byte with the high bit set; only a string body
    /// can, so this is exactly "the document is not ASCII".
    saw_high: bool = false,
    refusal: Refusal = .{},
    /// Whether object keys take the caching constructor.  The cache can only
    /// become unusable, so the plain path is selected once and never left.
    cache_on: bool = false,

    fn fail(self: *Parser, reason: c_int, offset: u64) ScanError {
        self.refusal = .{ .reason = reason, .offset = offset };
        return error.Refused;
    }

    fn failDepth(self: *Parser, offset: u64) ScanError {
        self.refusal = .{ .reason = sink.reason_depth_exceeded, .offset = offset, .depth = true };
        return error.Refused;
    }

    inline fn skipWs(self: *Parser) void {
        const d = self.doc;
        const n = self.n;
        var i = self.i;
        if (i < n and isWs(d[@intCast(i)])) {
            i += 1;
            while (i < n and isWs(d[@intCast(i)])) i += 1;
            self.i = i;
        }
    }

    fn run(self: *Parser) ScanError!void {
        self.cache_on = self.snk.cacheUsable();
        keyCacheBegin(self.n);
        self.skipWs();
        try self.parseValueHere(0);
        self.skipWs();
        if (self.i < self.n) return self.fail(sink.reason_trailing_data, self.i);
    }

    /// One value at the cursor, which the caller has left at a token start:
    /// the first non-whitespace byte, or the document's end.
    inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {
        const i = self.i;
        if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
        switch (self.doc[@intCast(i)]) {
            '{' => {
                if (depth >= sink.max_depth) return self.failDepth(i);
                if (i + 1 < self.n and self.doc[@intCast(i + 1)] == '}') {
                    self.i = i + 2;
                    return self.snk.pushBuilt(dom.newEmptyDict());
                }
                return self.parseObject(depth);
            },
            '[' => {
                if (depth >= sink.max_depth) return self.failDepth(i);
                if (i + 1 < self.n and self.doc[@intCast(i + 1)] == ']') {
                    self.i = i + 2;
                    return self.snk.pushBuilt(dom.newEmptyList());
                }
                return self.parseArray(depth);
            },
            '"' => return self.parseString(false),
            '-', '0'...'9' => return self.parseNumber(),
            't', 'f', 'n' => return self.parseLiteral(),
            else => return self.fail(sink.reason_unexpected_byte, i),
        }
    }

    fn parseArray(self: *Parser, depth: u64) ScanError!void {
        self.i += 1;
        self.skipWs();
        if (self.i < self.n and self.doc[@intCast(self.i)] == ']') {
            // An empty array needs no frame: its length is already known.
            self.i += 1;
            return self.snk.pushBuilt(dom.newEmptyList());
        }
        try self.snk.beginArray();
        while (true) {
            // A value position dispatches directly on its lead byte: a literal
            // starts a literal run that consumes its own commas, and the
            // scalar/container cases avoid a second cursor load and dispatch.
            const li = self.i;
            if (li >= self.n) return self.fail(sink.reason_unexpected_byte, li);
            const lead = self.doc[@intCast(li)];
            switch (lead) {
                't', 'f', 'n' => try self.parseLiteralRun(),
                '-', '0'...'9' => try self.parseNumber(),
                '"' => try self.parseString(false),
                '{' => {
                    if (depth + 1 >= sink.max_depth) return self.failDepth(li);
                    if (li + 1 < self.n and self.doc[@intCast(li + 1)] == '}') {
                        self.i = li + 2;
                        try self.snk.pushBuilt(dom.newEmptyDict());
                    } else {
                        try self.parseObject(depth + 1);
                    }
                },
                '[' => {
                    if (depth + 1 >= sink.max_depth) return self.failDepth(li);
                    if (li + 1 < self.n and self.doc[@intCast(li + 1)] == ']') {
                        self.i = li + 2;
                        try self.snk.pushBuilt(dom.newEmptyList());
                    } else {
                        try self.parseArray(depth + 1);
                    }
                },
                else => return self.fail(sink.reason_unexpected_byte, li),
            }
            const vi = self.i;
            if (vi < self.n) {
                const vc = self.doc[@intCast(vi)];
                if (vc == ']') {
                    self.i = vi + 1;
                    return self.snk.endArray();
                }
                if (vc == ',') {
                    self.i = vi + 1;
                    self.skipWs();
                    continue;
                }
            }
            self.skipWs();
            const i = self.i;
            if (i >= self.n) return self.fail(sink.reason_expected_comma, i);
            const c = self.doc[@intCast(i)];
            if (c == ']') {
                self.i = i + 1;
                return self.snk.endArray();
            }
            if (c != ',') return self.fail(sink.reason_expected_comma, i);
            self.i = i + 1;
            self.skipWs();
        }
    }

    fn parseObject(self: *Parser, depth: u64) ScanError!void {
        self.i += 1;
        self.skipWs();
        var i = self.i;
        if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
        if (self.doc[@intCast(i)] == '}') {
            // An empty object needs no frame.
            self.i = i + 1;
            return self.snk.pushBuilt(dom.newEmptyDict());
        }
        if (self.doc[@intCast(i)] != '"') return self.fail(sink.reason_unexpected_byte, i);
        try self.snk.beginObject();
        while (true) {
            const key_q = self.i;
            if (key_cache_enabled and key_q + 2 < self.n and
                self.doc[@intCast(key_q)] == '"' and
                self.doc[@intCast(key_q + 2)] == '"')
            {
                const kc = self.doc[@intCast(key_q + 1)];
                if (kc >= 0x20 and kc < 0x80 and kc != '"' and kc != '\\') {
                    const kp = self.doc + @as(usize, @intCast(key_q + 1));
                    if (keyCacheLookup(kp, 1)) |key| {
                        try self.snk.pushCached(key);
                        if (self.snk.cacheUsable()) self.snk.rememberKey(kp, 1, key);
                        self.i = key_q + 3;
                    } else {
                        try self.parseString(true);
                    }
                } else {
                    try self.parseString(true);
                }
            } else {
                try self.parseString(true);
            }
            const ki = self.i;
            if (ki < self.n and self.doc[@intCast(ki)] == ':') {
                self.i = ki + 1;
            } else {
                self.skipWs();
                i = self.i;
                if (i >= self.n) return self.fail(sink.reason_expected_colon, i);
                if (self.doc[@intCast(i)] != ':') return self.fail(sink.reason_expected_colon, i);
                self.i = i + 1;
            }
            self.skipWs();
            const li = self.i;
            if (li >= self.n) return self.fail(sink.reason_unexpected_byte, li);
            const lead = self.doc[@intCast(li)];
            switch (lead) {
                '"' => try self.parseString(false),
                '-', '0'...'9' => try self.parseNumber(),
                't', 'f', 'n' => try self.parseLiteral(),
                '{' => {
                    if (depth + 1 >= sink.max_depth) return self.failDepth(li);
                    if (li + 1 < self.n and self.doc[@intCast(li + 1)] == '}') {
                        self.i = li + 2;
                        try self.snk.pushBuilt(dom.newEmptyDict());
                    } else {
                        try self.parseObject(depth + 1);
                    }
                },
                '[' => {
                    if (depth + 1 >= sink.max_depth) return self.failDepth(li);
                    if (li + 1 < self.n and self.doc[@intCast(li + 1)] == ']') {
                        self.i = li + 2;
                        try self.snk.pushBuilt(dom.newEmptyList());
                    } else {
                        try self.parseArray(depth + 1);
                    }
                },
                else => return self.fail(sink.reason_unexpected_byte, li),
            }
            const vi = self.i;
            if (vi < self.n) {
                const vc = self.doc[@intCast(vi)];
                if (vc == '}') {
                    self.i = vi + 1;
                    return self.snk.endObject();
                }
                if (vc == ',') {
                    self.i = vi + 1;
                    self.skipWs();
                    i = self.i;
                    if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
                    if (self.doc[@intCast(i)] != '"') return self.fail(sink.reason_unexpected_byte, i);
                    continue;
                }
            }
            self.skipWs();
            i = self.i;
            if (i >= self.n) return self.fail(sink.reason_expected_comma, i);
            const c = self.doc[@intCast(i)];
            if (c == '}') {
                self.i = i + 1;
                return self.snk.endObject();
            }
            if (c != ',') return self.fail(sink.reason_expected_comma, i);
            self.i = i + 1;
            self.skipWs();
            i = self.i;
            if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
            if (self.doc[@intCast(i)] != '"') return self.fail(sink.reason_unexpected_byte, i);
        }
    }

    /// The raw-noncharacter policy: the staged walk runs `tw_body_scan` over a
    /// body after the body's escapes validate, and only when the document
    /// holds a byte a noncharacter's UTF-8 encoding needs.
    fn policyCheck(self: *Parser, body_start: u64, close: u64, body_high: bool) ScanError!void {
        // A noncharacter's UTF-8 encoding always holds 0xB7 or 0xBF, so only
        // a body with a high byte can hold one; scanning the others is a
        // guaranteed no-op the staged walk performs for every body.
        if (!body_high) return;
        var nc: u64 = 0;
        var sur: u64 = 0;
        const found = llzig_body_scan(
            self.doc + @as(usize, @intCast(body_start)),
            close - body_start,
            &nc,
            &sur,
        );
        if ((found & body_noncharacter) != 0)
            return self.fail(sink.reason_noncharacter, body_start + nc);
    }

    /// A code-point window over the scratch, sized to this body's byte
    /// count (a body never decodes to more code points than it has bytes).
    fn codeBuf(self: *Parser, need: usize) Fail![]u32 {
        const bytes = try self.snk.scratch.ensure(need * @sizeOf(u32));
        const p: [*]u32 = @ptrCast(@alignCast(bytes.ptr));
        return p[0..need];
    }

    /// The closing quote of a body whose first special byte is at `pos`, in
    /// the block starting at `base` with special-byte mask `mask`.  A
    /// backslash escapes exactly the next byte, so an escaped quote never
    /// closes the body.  Only a block's special positions are examined.
    fn findClose(self: *Parser, base0: u64, mask0: u32, pos0: u64) ScanError!u64 {
        const d = self.doc;
        const n = self.n;
        var base = base0;
        var mask = mask0;
        var pos = pos0;
        while (true) {
            const c = d[@intCast(pos)];
            if (c == '"') return pos;
            var advance = false;
            if (c == '\\') {
                // The escaped byte is at `pos + 1`; resume past it.
                const next = pos + 2;
                if (next >= base + 32) {
                    base = next;
                    advance = true;
                } else {
                    const clear: u5 = @intCast(next - base);
                    mask &= ~((@as(u32, 1) << clear) - 1);
                }
            } else {
                // A control byte does not end the body; the decoder reports
                // it at its own offset.
                mask &= mask - 1;
            }
            if (!advance and mask != 0) {
                pos = base + @as(u64, @ctz(mask));
                continue;
            }
            // The current block is spent: load the next one.
            if (advance) {
                if (base + 32 > n) return self.tailClose(base);
            } else {
                base += 32;
                if (base + 32 > n) return self.tailClose(base);
            }
            const p = d + @as(usize, @intCast(base));
            mask = specialMask(@as(*align(1) const @Vector(32, u8), @ptrCast(p)).*);
            while (mask == 0) {
                base += 32;
                if (base + 32 > n) return self.tailClose(base);
                const q = d + @as(usize, @intCast(base));
                mask = specialMask(@as(*align(1) const @Vector(32, u8), @ptrCast(q)).*);
            }
            pos = base + @as(u64, @ctz(mask));
        }
    }

    /// The document's tail, where fewer than 32 bytes remain.
    fn tailClose(self: *Parser, start: u64) ScanError!u64 {
        const d = self.doc;
        const n = self.n;
        var j = start;
        while (j < n) {
            const c = d[@intCast(j)];
            if (c == '"') return j;
            if (c == '\\') {
                j += 2;
                continue;
            }
            j += 1;
        }
        return self.fail(sink.reason_unexpected_end, self.i);
    }

    /// A code-point window in the scratch frame buffer, shared by the
    /// single-pass escape decoder.  A body never holds a nested string, so
    /// the window is free for the duration of one string's decode.
    inline fn fastCodes(self: *Parser) []u32 {
        const p: [*]u32 = @ptrCast(@alignCast(&self.snk.scratch.frame_buf));
        return p[0..64];
    }

    /// Accept-only single-pass decoder for a body with an escape.  A valid
    /// body of at most 64 code points is built directly; any invalid escape,
    /// noncharacter, control byte, malformed UTF-8 or longer body returns
    /// false so the staged scan and decoder below report it with their own
    /// reason and offset.
    inline fn fastEscaped(self: *Parser, q: u64, codes: []u32) ScanError!bool {
        const d = self.doc;
        const n = self.n;
        var i = q + 1;
        var o: usize = 0;
        var maxchar: u32 = 0;
        var raw_high = false;
        while (i < n) {
            const c = d[@intCast(i)];
            if (c == '"') {
                try self.snk.pushBuilt(dom.newUnicodeFromCodes(codes.ptr, o, maxchar));
                if (raw_high) self.saw_high = true;
                self.i = i + 1;
                return true;
            }
            if (c < 0x20) return false;
            if (c != '\\') {
                if (c < 0x80) {
                    if (o >= codes.len) return false;
                    codes[o] = c;
                    o += 1;
                    i += 1;
                    continue;
                }
                raw_high = true;
                const step = dom.utf8StepStrict(d, @intCast(i), @intCast(n)) orelse
                    return false;
                if (isNoncharacter(step.cp)) return false;
                if (o >= codes.len) return false;
                codes[o] = step.cp;
                o += 1;
                if (step.cp > maxchar) maxchar = step.cp;
                i += step.len;
                continue;
            }
            i += 1;
            if (i >= n) return false;
            const e = d[@intCast(i)];
            var cp: u32 = undefined;
            switch (e) {
                '"' => {
                    cp = '"';
                    i += 1;
                },
                '\\' => {
                    cp = '\\';
                    i += 1;
                },
                '/' => {
                    cp = '/';
                    i += 1;
                },
                'b' => {
                    cp = 0x08;
                    i += 1;
                },
                'f' => {
                    cp = 0x0C;
                    i += 1;
                },
                'n' => {
                    cp = '\n';
                    i += 1;
                },
                'r' => {
                    cp = '\r';
                    i += 1;
                },
                't' => {
                    cp = '\t';
                    i += 1;
                },
                'u' => {
                    if (i + 4 >= n) return false;
                    const hi = hex4At(d + @as(usize, @intCast(i + 1)));
                    if (!hi.ok) return false;
                    var u = hi.cp;
                    i += 5;
                    if (u >= 0xD800 and u <= 0xDFFF) {
                        if (u >= 0xDC00) return false;
                        if (i + 1 >= n) return false;
                        if (d[@intCast(i)] != '\\' or d[@intCast(i + 1)] != 'u')
                            return false;
                        if (i + 5 >= n) return false;
                        const lo = hex4At(d + @as(usize, @intCast(i + 2)));
                        if (!lo.ok or lo.cp < 0xDC00 or lo.cp > 0xDFFF)
                            return false;
                        u = 0x10000 + ((u - 0xD800) << 10) + (lo.cp - 0xDC00);
                        i += 6;
                    }
                    if (isNoncharacter(u)) return false;
                    cp = u;
                },
                else => return false,
            }
            if (o >= codes.len) return false;
            codes[o] = cp;
            o += 1;
            if (cp >= 0x80 and cp > maxchar) maxchar = cp;
        }
        return false;
    }

    /// The one string constructor.  `cache_keys` selects the key-caching
    /// specialization.  Plain short ASCII keys share a bounded process cache;
    /// non-ASCII and escaped bodies fall back to the out-of-line paths.
    inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const q = self.i;
        const body_start = q + 1;
        var i = body_start;

        // Skip 32 ordinary bytes at a time: a body byte matters only if it is
        // the closing quote, a backslash, or a control character.  The same
        // loads record the body's high bytes, which decide the string's
        // construction and whether the raw-noncharacter policy must run.
        var hv: @Vector(32, u8) = @splat(0);
        var close: u64 = 0;
        var special = false;
        var high = false;
        var found = false;
        while (i + 32 <= n) {
            const p = d + @as(usize, @intCast(i));
            const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;
            hv |= v;
            const m = specialMask(v);
            if (m == 0) {
                i += 32;
                continue;
            }
            const at = i + @as(u64, @ctz(m));
            if (d[@intCast(at)] == '"') {
                // The first special byte is an unescaped quote: every byte
                // before it is ordinary, so no escape or control byte exists.
                close = at;
                found = true;
                break;
            }
            // A backslash or control byte: the closing quote lies past it.
            special = true;
            if (d[@intCast(at)] == '\\') {
                if (try self.fastEscaped(q, self.fastCodes())) return;
            }
            close = try self.findClose(i, m, at);
            found = true;
            break;
        }
        if (!found) {
            // Fewer than 32 bytes remain, or no special byte was found.
            var j = i;
            while (true) {
                if (j >= n) return self.fail(sink.reason_unexpected_end, q);
                const c = d[@intCast(j)];
                if (c == '"') break;
                if (c == '\\') {
                    special = true;
                    if (try self.fastEscaped(q, self.fastCodes())) return;
                    j += 2;
                    continue;
                }
                if (c < 0x20) special = true;
                if (c >= 0x80) high = true;
                j += 1;
            }
            close = j;
        }

        if (!special) {
            if ((@reduce(.Or, hv) & 0x80) != 0) high = true;
            const len: usize = @intCast(close - body_start);
            const body = d + @as(usize, @intCast(body_start));
            const cacheable = if (cache_keys)
                len <= dom.key_cache_max_key and self.snk.cacheUsable()
            else
                false;
            if (cacheable) {
                if (self.snk.findKey(body, len)) |key| {
                    // `pushCached` takes the reference it hands the stack.
                    try self.snk.pushCached(key);
                    self.i = close + 1;
                    return;
                }
            }
            // A short plain ASCII key is offered the shared key cache, which
            // keeps its string and hash across documents while it stays
            // resident; the cache is bounded and never holds a value.
            if (cache_keys and !high and len <= key_cache_max_len) {
                if (keyCacheLookup(body, len)) |key| {
                    try self.snk.pushCached(key);
                    if (cacheable) self.snk.rememberKey(body, len, key);
                    self.i = close + 1;
                    return;
                }
            }
            if (high) {
                try self.parseStringHigh(body_start, close, cache_keys);
            } else {
                const built: Fail!*PyObject = dom.newAsciiString(body, len);
                try self.snk.pushBuilt(built);
                if (cache_keys) {
                    const obj: ?*PyObject = built catch null;
                    if (obj) |key| {
                        if (cacheable) self.snk.rememberKey(body, len, key);
                        if (len <= key_cache_max_len)
                            keyCacheStore(body, len, key);
                    }
                }
            }
            self.i = close + 1;
            return;
        }

        return self.parseEscapedStaged(q, body_start, close);
    }

    /// The non-ASCII body's UTF-8 validation and construction, out of line so
    /// the plain ASCII path stays small in every parsing loop.
    noinline fn parseStringHigh(
        self: *Parser,
        body_start: u64,
        close: u64,
        cache_keys: bool,
    ) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const len: usize = @intCast(close - body_start);
        const body = d + @as(usize, @intCast(body_start));
        self.saw_high = true;
        const m = dom.scanUtf8Body(body, len);
        if (!m.ok) return self.fail(sink.reason_bad_utf8, n);
        try self.policyCheck(body_start, close, true);
        // A construction failure is deferred exactly as a value's is:
        // `pushBuilt` records it and leaves a null placeholder, so a
        // later document refusal still wins.  Only a built key is cached.
        const built: Fail!*PyObject =
            dom.newUnicodeKnown(body, len, m.nchars, m.maxchar);
        try self.snk.pushBuilt(built);
        if (cache_keys) {
            const obj: ?*PyObject = built catch null;
            if (obj) |key| {
                if (len <= dom.key_cache_max_key and self.snk.cacheUsable())
                    self.snk.rememberKey(body, len, key);
            }
        }
    }

    /// The staged escape decoder for bodies the single-pass fast path
    /// declined.  Its refusals and offsets are the caller-visible ones.
    noinline fn parseEscapedStaged(
        self: *Parser,
        q: u64,
        body_start: u64,
        close: u64,
    ) ScanError!void {
        const d = self.doc;
        const n = self.n;
        var stack_codes: [64]u32 = undefined;
        // An escape or control byte: decode the body into code points.  The
        // escape decoder already knows each code point, so the string is
        // filled from them directly, with no UTF-8 round trip.
        const max_codes: usize = @intCast(close - body_start + 1);
        const codes: []u32 = if (max_codes <= stack_codes.len)
            stack_codes[0..max_codes]
        else
            try self.codeBuf(max_codes);
        var o: usize = 0;
        var maxchar: u32 = 0;
        var raw_high = false;
        var i = body_start;
        // The closing quote is known, so the loop needs no end-of-document or
        // quote test: a bare quote cannot appear before `close`.  A `\u`
        // escape still checks the document's end for the staged validator's
        // unterminated-string verdict.
        while (i < close) {
            const c = d[@intCast(i)];
            if (c < 0x20) return self.fail(sink.reason_control_character, i);
            if (c != '\\') {
                if (c < 0x80) {
                    codes[o] = c;
                    o += 1;
                    i += 1;
                    if (c > maxchar) maxchar = c;
                } else {
                    raw_high = true;
                    const step = dom.utf8StepStrict(d, @intCast(i), @intCast(close)) orelse {
                        // The encoding is invalid, or would cross the closing
                        // quote, which is not a continuation byte.  The
                        // staged validator reports that verdict at the
                        // document's end, before any structural one, so no
                        // code point is consumed past the body.
                        self.saw_high = true;
                        return self.fail(sink.reason_bad_utf8, n);
                    };
                    codes[o] = step.cp;
                    o += 1;
                    i += step.len;
                    if (step.cp > maxchar) maxchar = step.cp;
                }
                continue;
            }
            const qpos = i;
            i += 1;
            if (i >= n) return self.fail(sink.reason_unexpected_end, q);
            const e = d[@intCast(i)];
            switch (e) {
                '"' => {
                    codes[o] = '"';
                    o += 1;
                    i += 1;
                },
                '\\' => {
                    codes[o] = '\\';
                    o += 1;
                    i += 1;
                },
                '/' => {
                    codes[o] = '/';
                    o += 1;
                    i += 1;
                },
                'b' => {
                    codes[o] = 0x08;
                    o += 1;
                    i += 1;
                },
                'f' => {
                    codes[o] = 0x0C;
                    o += 1;
                    i += 1;
                },
                'n' => {
                    codes[o] = '\n';
                    o += 1;
                    i += 1;
                },
                'r' => {
                    codes[o] = '\r';
                    o += 1;
                    i += 1;
                },
                't' => {
                    codes[o] = '\t';
                    o += 1;
                    i += 1;
                },
                'u' => {
                    // Four hex digits.  A quote among them closes the body
                    // before the escape completes, which the staged validator
                    // reports at the backslash; reaching the document's end
                    // instead means the string itself was never terminated.
                    var cp: u32 = 0;
                    if (i + 4 < n) {
                        const hx = hex4At(d + @as(usize, @intCast(i + 1)));
                        if (!hx.ok) return self.fail(sink.reason_bad_escape, qpos);
                        cp = hx.cp;
                    } else {
                        // Near the document's end the digit-by-digit order
                        // decides between `unexpected_end` and a bad digit.
                        var t: u64 = 1;
                        while (t <= 4) : (t += 1) {
                            const p = i + t;
                            if (p >= n) return self.fail(sink.reason_unexpected_end, q);
                            const hx: u32 = switch (d[@intCast(p)]) {
                                '0'...'9' => d[@intCast(p)] - '0',
                                'a'...'f' => d[@intCast(p)] - 'a' + 10,
                                'A'...'F' => d[@intCast(p)] - 'A' + 10,
                                else => return self.fail(sink.reason_bad_escape, qpos),
                            };
                            cp = (cp << 4) | hx;
                        }
                    }
                    i += 5;
                    if (cp >= 0xD800 and cp <= 0xDFFF) {
                        if (cp >= 0xDC00) return self.fail(sink.reason_unpaired_surrogate, qpos);
                        // A high surrogate is only accepted as the first half of
                        // a pair; anything else before the body's end is an
                        // unpaired surrogate at the first escape.
                        if (i >= n) return self.fail(sink.reason_unexpected_end, q);
                        if (d[@intCast(i)] != '\\') return self.fail(sink.reason_unpaired_surrogate, qpos);
                        if (i + 1 >= n) return self.fail(sink.reason_unexpected_end, q);
                        if (d[@intCast(i + 1)] != 'u') return self.fail(sink.reason_unpaired_surrogate, qpos);
                        var lo: u32 = 0;
                        if (i + 5 < n) {
                            const hx = hex4At(d + @as(usize, @intCast(i + 2)));
                            if (!hx.ok) return self.fail(sink.reason_unpaired_surrogate, qpos);
                            lo = hx.cp;
                        } else {
                            var lt: u64 = 2;
                            while (lt <= 5) : (lt += 1) {
                                const p = i + lt;
                                if (p >= n) return self.fail(sink.reason_unexpected_end, q);
                                const hx: u32 = switch (d[@intCast(p)]) {
                                    '0'...'9' => d[@intCast(p)] - '0',
                                    'a'...'f' => d[@intCast(p)] - 'a' + 10,
                                    'A'...'F' => d[@intCast(p)] - 'A' + 10,
                                    else => return self.fail(sink.reason_unpaired_surrogate, qpos),
                                };
                                lo = (lo << 4) | hx;
                            }
                        }
                        if (lo < 0xDC00 or lo > 0xDFFF)
                            return self.fail(sink.reason_unpaired_surrogate, qpos);
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                        i += 6;
                    }
                    if (isNoncharacter(cp)) return self.fail(sink.reason_noncharacter, qpos);
                    codes[o] = cp;
                    o += 1;
                    if (cp > maxchar) maxchar = cp;
                },
                else => return self.fail(sink.reason_bad_escape, qpos),
            }
        }
        if (raw_high) {
            self.saw_high = true;
            try self.policyCheck(body_start, close, true);
        }
        try self.snk.pushBuilt(dom.newUnicodeFromCodes(codes.ptr, o, maxchar));
        self.i = close + 1;
    }

    /// A validated literal: the cursor after it and the cached singleton it
    /// denotes.
    const Literal = struct {
        after: u64,
        obj: *PyObject,
    };

    inline fn parseLiteral(self: *Parser) ScanError!void {
        const lit = try literalAt(self, self.doc, self.n, self.i);
        self.i = lit.after;
        try self.snk.pushCached(lit.obj);
    }

    /// Check the literal at `start` and return its cached singleton.  The
    /// literal's own bytes and the byte that ends the token come from one
    /// eight-byte load when the literal and that byte are in the document;
    /// the byte loop stays the refusal path that names the differing offset.
    inline fn literalAt(
        self: *Parser,
        d: [*]const u8,
        n: u64,
        start: u64,
    ) ScanError!Literal {
        return switch (d[@intCast(start)]) {
            't' => literalWord(self, d, n, start, "true", 0x65757274, dom.cached_true),
            'f' => literalWord(self, d, n, start, "false", 0x65736C6166, dom.cached_false),
            else => literalWord(self, d, n, start, "null", 0x6C6C756E, dom.cached_none),
        };
    }

    inline fn literalWord(
        self: *Parser,
        d: [*]const u8,
        n: u64,
        start: u64,
        comptime text: []const u8,
        comptime word: u64,
        obj: *PyObject,
    ) ScanError!Literal {
        const ln: u64 = text.len;
        const after = start + ln;
        if (start + 8 <= n) {
            const w = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(start)))).*;
            const mask: u64 = (@as(u64, 1) << @as(u6, 8 * ln)) - 1;
            if ((w & mask) != word) {
                inline for (0..ln) |e| {
                    if (d[@intCast(start + e)] != text[e])
                        return self.fail(sink.reason_bad_literal, start + e);
                }
            }
            const sep: u8 = @intCast((w >> @as(u6, 8 * ln)) & 0xFF);
            if (!isRunEnd(sep)) return self.fail(sink.reason_bad_literal, after);
        } else {
            inline for (0..ln) |e| {
                if (start + e >= n or d[@intCast(start + e)] != text[e])
                    return self.fail(sink.reason_bad_literal, start + e);
            }
            if (after < n and !isRunEnd(d[@intCast(after)]))
                return self.fail(sink.reason_bad_literal, after);
        }
        return .{ .after = after, .obj = obj };
    }

    /// A run of literals in an array.  The caller enters at a literal's first
    /// byte; after each literal only whitespace and a comma can precede the
    /// next one, so the run keeps its cursor, the document and the sink's
    /// stack in locals and consumes those bytes and every dispatch between
    /// them.  It stops on the first token that is not a literal, leaving the
    /// cursor where the array loop expects it: on the token that ends the run,
    /// or on the comma whose successor is not a literal.
    fn parseLiteralRun(self: *Parser) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const snk = self.snk;
        var stack = snk.stack;
        var count = snk.stack_len;
        var i = self.i;
        // The run is entered from inside an array frame, so every pushed
        // value belongs on that frame's stack.  The run writes past
        // `snk.stack_len` and only ever calls `reserve` after publishing that
        // length, so growth copies the values it already stored; a refusal
        // publishes the length too, so teardown releases them.
        errdefer snk.stack_len = count;
        while (true) {
            const lit = try literalAt(self, d, n, i);
            if (count == stack.len) {
                snk.stack_len = count;
                try snk.reserve(count + 1);
                stack = snk.stack;
            }
            dom.retainCached(lit.obj);
            stack[count] = lit.obj;
            count += 1;
            i = lit.after;

            var j = i;
            while (j < n and isWs(d[@intCast(j)])) j += 1;
            if (j >= n or d[@intCast(j)] != ',') {
                i = j;
                break;
            }
            var k = j + 1;
            while (k < n and isWs(d[@intCast(k)])) k += 1;
            if (k >= n) {
                i = j;
                break;
            }
            const c = d[@intCast(k)];
            if (c != 't' and c != 'f' and c != 'n') {
                i = j;
                break;
            }
            i = k;
        }
        snk.stack_len = count;
        self.i = i;
    }

    const FastNumber = struct {
        kind: enum { none, integer, floating } = .none,
        end: u64 = 0,
        ival: i64 = 0,
        fval: f64 = 0,
    };

    /// The common decimal forms without an exponent: up to 18 integer digits
    /// for an integer, or up to 15 total digits with a fraction for the exact
    /// float path.  Every other lexeme returns `.none` so the general parser
    /// produces its own refusal reason and offset.
    inline fn fastNumberAt(d: [*]const u8, n: u64, start: u64) FastNumber {
        var i = start;
        const neg = d[@intCast(i)] == '-';
        if (neg) i += 1;
        if (i >= n) return .{};
        const c0 = d[@intCast(i)];
        var mant: u64 = 0;
        var nd: u32 = 0;
        if (c0 > '9') return .{};
        if (c0 == '0') {
            mant = 0;
            nd = 1;
            i += 1;
            if (i < n and isDigit(d[@intCast(i)])) return .{};
        } else if (c0 >= '1') {
            if (i + 8 <= n) {
                const v = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(i)))).*;
                const dr = digitRun(v);
                mant = digitValue(dr.x, dr.len);
                nd = dr.len;
                i += dr.len;
                if (dr.len == 8) {
                    var more = true;
                    while (i + 8 <= n) {
                        const v2 = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(i)))).*;
                        const dr2 = digitRun(v2);
                        if (dr2.len == 0) {
                            more = false;
                            break;
                        }
                        if (nd + dr2.len > 18) return .{};
                        mant = mant * pow10u[dr2.len] + digitValue(dr2.x, dr2.len);
                        nd += dr2.len;
                        i += dr2.len;
                        if (dr2.len < 8) {
                            more = false;
                            break;
                        }
                    }
                    if (more) {
                        while (i < n) {
                            const ch = d[@intCast(i)];
                            if (!isDigit(ch)) break;
                            if (nd >= 18) return .{};
                            mant = mant * 10 + @as(u64, ch - '0');
                            nd += 1;
                            i += 1;
                        }
                    }
                }
            } else {
                while (i < n) {
                    const ch = d[@intCast(i)];
                    if (!isDigit(ch)) break;
                    if (nd >= 18) return .{};
                    mant = mant * 10 + @as(u64, ch - '0');
                    nd += 1;
                    i += 1;
                }
            }
        } else {
            return .{};
        }
        var frac: u32 = 0;
        var single: u64 = 0;
        var is_float = false;
        if (i < n and d[@intCast(i)] == '.') {
            is_float = true;
            i += 1;
            if (i >= n or !isDigit(d[@intCast(i)])) return .{};
            if (nd >= 15) return .{};
            const dg0: u64 = d[@intCast(i)] - '0';
            if (i + 1 >= n or !isDigit(d[@intCast(i + 1)])) {
                single = dg0;
                frac = 1;
                i += 1;
            } else {
                while (i < n) : (i += 1) {
                    const ch = d[@intCast(i)];
                    if (!isDigit(ch)) break;
                    if (nd >= 15) return .{};
                    mant = mant * 10 + @as(u64, ch - '0');
                    nd += 1;
                    frac += 1;
                }
            }
        }
        const tail: u8 = if (i < n) d[@intCast(i)] else 0;
        if (tail == 'e' or tail == 'E') return .{};
        if (i < n and !isRunEnd(tail)) return .{};
        if (is_float) {
            var v: f64 = undefined;
            if (frac == 1) {
                if (single == 0) {
                    v = @as(f64, @floatFromInt(mant));
                } else if (single == 5) {
                    v = @as(f64, @floatFromInt(mant)) + 0.5;
                } else {
                    v = @as(f64, @floatFromInt(mant * 10 + single)) / 10.0;
                }
            } else {
                v = @floatFromInt(mant);
                if (frac != 0) v /= pow10[@as(usize, @intCast(frac))];
            }
            if (neg) v = -v;
            return .{ .kind = .floating, .end = i, .fval = v };
        }
        const signed: i64 = @intCast(mant);
        return .{ .kind = .integer, .end = i, .ival = if (neg) -signed else signed };
    }

    inline fn parseNumber(self: *Parser) ScanError!void {
        const fnr = fastNumberAt(self.doc, self.n, self.i);
        switch (fnr.kind) {
            .integer => {
                self.i = fnr.end;
                try self.snk.pushBuilt(dom.newSigned(fnr.ival));
                return;
            },
            .floating => {
                self.i = fnr.end;
                try self.snk.pushBuilt(dom.newFloat(fnr.fval));
                return;
            },
            .none => {},
        }
        return self.parseNumberGeneral();
    }

    noinline fn parseNumberGeneral(self: *Parser) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const start = self.i;
        var i = start;
        const neg = d[@intCast(start)] == '-';
        if (neg) i += 1;
        var mant: u64 = 0;
        var overflow = false;
        var nd: u32 = 0;
        var frac: i32 = 0;
        var is_float = false;

        // One left-to-right grammar pass that also accumulates the exact
        // digit string, so a lexeme's bytes are read once.
        if (i >= n) return self.fail(sink.reason_bad_number, i);
        const c0 = d[@intCast(i)];
        if (c0 == '0') {
            i += 1;
            nd = 1;
        } else if (c0 >= '1' and c0 <= '9') {
            // The run's digits in eight-byte windows.  A window ends the run
            // when its first non-digit byte arrives, so a five-digit lexeme is
            // one load and one constant divide rather than five serial
            // multiply-adds.
            while (i + 8 <= n) {
                const v = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(i)))).*;
                const dr = digitRun(v);
                if (dr.len == 0) break;
                const value = digitValue(dr.x, dr.len);
                if (nd == 0) {
                    mant = value;
                } else if (!overflow) {
                    const scale = pow10u[dr.len];
                    if (mant > (std.math.maxInt(u64) - value) / scale) {
                        overflow = true;
                    } else {
                        mant = mant * scale + value;
                    }
                }
                nd += dr.len;
                i += dr.len;
                if (dr.len < 8) break;
            }
            while (i < n) {
                const ch = d[@intCast(i)];
                if (!isDigit(ch)) break;
                const dg: u64 = ch - '0';
                if (nd < 19) {
                    // Nineteen digits are below 2^64, so this cannot overflow.
                    mant = mant * 10 + dg;
                } else if (!overflow) {
                    if (mant > (std.math.maxInt(u64) - dg) / 10) {
                        overflow = true;
                    } else {
                        mant = mant * 10 + dg;
                    }
                }
                nd += 1;
                i += 1;
            }
        } else {
            return self.fail(sink.reason_bad_number, i);
        }
        if (i < n and d[@intCast(i)] == '.') {
            is_float = true;
            i += 1;
            if (i >= n or !isDigit(d[@intCast(i)]))
                return self.fail(sink.reason_bad_number, i);
            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {
                const dg: u64 = d[@intCast(i)] - '0';
                if (nd < 19) {
                    mant = mant * 10 + dg;
                } else if (!overflow) {
                    if (mant > (std.math.maxInt(u64) - dg) / 10) {
                        overflow = true;
                    } else {
                        mant = mant * 10 + dg;
                    }
                }
                nd += 1;
                frac += 1;
            }
        }
        var exp: i32 = 0;
        var exp_big = false;
        if (i < n and (d[@intCast(i)] == 'e' or d[@intCast(i)] == 'E')) {
            is_float = true;
            i += 1;
            var esign: i32 = 1;
            if (i < n and (d[@intCast(i)] == '+' or d[@intCast(i)] == '-')) {
                if (d[@intCast(i)] == '-') esign = -1;
                i += 1;
            }
            if (i >= n or !isDigit(d[@intCast(i)]))
                return self.fail(sink.reason_bad_number, i);
            var e: i32 = 0;
            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {
                if (e < 100000) {
                    e = e * 10 + @as(i32, d[@intCast(i)] - '0');
                } else {
                    exp_big = true;
                }
            }
            exp = if (exp_big) 0 else esign * e;
        }
        // The lexeme ends where the token run ends; any other byte here is
        // the grammar's first offending byte.
        if (i < n and !isRunEnd(d[@intCast(i)]))
            return self.fail(sink.reason_bad_number, i);
        const len: usize = @intCast(i - start);
        self.i = i;

        if (is_float) {
            const e10 = exp - frac;
            if (!overflow and !exp_big and nd <= 15 and e10 >= -22 and e10 <= 22) {
                var v: f64 = @floatFromInt(mant);
                if (e10 > 0) {
                    v *= pow10[@intCast(e10)];
                } else if (e10 < 0) {
                    v /= pow10[@intCast(-e10)];
                }
                if (neg) v = -v;
                try self.snk.pushBuilt(dom.newFloat(v));
            } else {
                try self.snk.pushBuilt(dom.newFloatLexeme(d, start, len, &self.snk.scratch));
            }
            return;
        }
        if (overflow) {
            try self.snk.pushBuilt(dom.newBigInt(d, start, len, &self.snk.scratch));
            return;
        }
        if (neg) {
            const limit: u64 = @as(u64, 1) << 63;
            if (mant > limit) {
                try self.snk.pushBuilt(dom.newBigInt(d, start, len, &self.snk.scratch));
            } else if (mant == limit) {
                try self.snk.pushBuilt(dom.newSigned(std.math.minInt(i64)));
            } else {
                try self.snk.pushBuilt(dom.newSigned(-@as(i64, @intCast(mant))));
            }
            return;
        }
        // The interpreter's cached small integers are reached through the
        // signed constructor; the unsigned one is only needed past 2^63.
        if (mant <= std.math.maxInt(i64)) {
            try self.snk.pushBuilt(dom.newSigned(@intCast(mant)));
        } else {
            try self.snk.pushBuilt(dom.newUnsigned(mant));
        }
    }
};

/// A whole-document ASCII test.  The staged walk learns this from the lanes it
/// already loads; here it is one vector read of the document.  It decides
/// whether a refused document needs the whole-document UTF-8 recheck: a
/// document of pure ASCII cannot hold an invalid encoding.
fn isAscii(doc: [*]const u8, n: u64) bool {
    var i: u64 = 0;
    var acc: @Vector(32, u8) = @splat(0);
    while (i + 32 <= n) : (i += 32) {
        const p = doc + @as(usize, @intCast(i));
        const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;
        acc |= v;
    }
    if ((@reduce(.Or, acc) & 0x80) != 0) return false;
    while (i < n) : (i += 1) {
        if ((doc[@intCast(i)] & 0x80) != 0) return false;
    }
    return true;
}

/// Strict UTF-8 validity for a document of at most 64 bytes: an overlong
/// form, a surrogate, a code point past U+10FFFF, a stray continuation byte
/// and a truncated sequence are all invalid, the same verdict the staged word
/// and its tail rule reach.  A short body is walked in place, which avoids
/// staging three bytes before it and a whole 64-byte block after it.
fn shortUtf8(p: [*]const u8, n: u64) bool {
    var i: u64 = 0;
    while (i < n) {
        const c = p[@intCast(i)];
        if (c < 0x80) {
            i += 1;
            continue;
        }
        var need: u64 = 0;
        var lo: u8 = 0x80;
        var hi: u8 = 0xBF;
        switch (c) {
            0xC2...0xDF => need = 2,
            0xE0 => {
                need = 3;
                lo = 0xA0;
            },
            0xE1...0xEC => need = 3,
            0xED => {
                need = 3;
                hi = 0x9F;
            },
            0xEE...0xEF => need = 3,
            0xF0 => {
                need = 4;
                lo = 0x90;
            },
            0xF1...0xF3 => need = 4,
            0xF4 => {
                need = 4;
                hi = 0x8F;
            },
            else => return false,
        }
        if (i + need > n) return false;
        const second = p[@intCast(i + 1)];
        if (second < lo or second > hi) return false;
        var k: u64 = 2;
        while (k < need) : (k += 1) {
            if ((p[@intCast(i + k)] & 0xC0) != 0x80) return false;
        }
        i += need;
    }
    return true;
}

/// `leanllvm_json_utf8` reads three bytes before its body and whole 64-byte
/// blocks through the end, so a non-ASCII document is copied into the padded
/// shape it expects.  Only a refused document reaches this check, and the
/// caller has established that it is not pure ASCII.  A document of at most
/// 64 bytes is walked in place.  A longer one is copied, into this frame's
/// buffer while it fits and otherwise onto the heap.
fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {
    if (n <= 64) return shortUtf8(doc, n);
    const before: usize = 3;
    const after: usize = 64;
    const len: usize = @intCast(n);
    const total = before + len + after;
    var stack: [512]u8 = undefined;
    var raw: [*]u8 = undefined;
    var heap: ?*anyopaque = null;
    if (total <= stack.len) {
        raw = &stack;
    } else {
        heap = malloc(total) orelse return error.NoMemory;
        raw = @ptrCast(heap.?);
    }
    defer if (heap) |p| free(p);
    @memset(raw[0..before], 0);
    @memset(raw[before + len .. total], 0);
    @memcpy(raw[before .. before + len], doc[0..len]);
    const win = raw + before;
    if (leanllvm_json_utf8(win, n, 0) != 0) return false;
    return sink.utf8TailComplete(win, n);
}

/// Decode one document in a single pass.  A document refusal leaves the
/// `Outcome` fields as this frame set them; an internal failure is reported
/// through the `fail_*` statuses `zigolean_sink.zig` defines.
fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {
    out.status = sink.status_ok;
    out.reason = 0;
    out.offset = 0;

    if (n >= 3 and doc[0] == 0xEF and doc[1] == 0xBB and doc[2] == 0xBF) {
        out.status = sink.status_invalid;
        out.reason = sink.reject_byte_order_mark;
        return null;
    }

    // A whole document that is one exact tiny form needs neither the frame
    // nor the parser: the empty containers, the empty string and the three
    // literal documents are built at once.  Surrounding whitespace is the
    // only other thing such a document may hold.  The pre-scan is bounded to
    // a small document so the general pass pays nothing for it.  Every other
    // document, including every refusal, falls through to the single pass
    // below with its original first-offending-byte verdict.
    if (n <= tiny_bound) {
        var s: u64 = 0;
        while (s < n and isWs(doc[@intCast(s)])) s += 1;
        var e: u64 = n;
        while (e > s and isWs(doc[@intCast(e - 1)])) e -= 1;
        const len = e - s;
        if (len == 2) {
            if (doc[@intCast(s)] == '[' and doc[@intCast(s + 1)] == ']')
                return try dom.newEmptyList();
            if (doc[@intCast(s)] == '{' and doc[@intCast(s + 1)] == '}')
                return try dom.newEmptyDict();
            if (doc[@intCast(s)] == '"' and doc[@intCast(s + 1)] == '"')
                return try dom.newAsciiString(doc + @as(usize, @intCast(s + 1)), 0);
        }
        if (len == 4 and doc[@intCast(s)] == 't' and doc[@intCast(s + 1)] == 'r' and
            doc[@intCast(s + 2)] == 'u' and doc[@intCast(s + 3)] == 'e')
            return try dom.newTrue();
        if (len == 5 and doc[@intCast(s)] == 'f' and doc[@intCast(s + 1)] == 'a' and
            doc[@intCast(s + 2)] == 'l' and doc[@intCast(s + 3)] == 's' and
            doc[@intCast(s + 4)] == 'e')
            return try dom.newFalse();
        if (len == 4 and doc[@intCast(s)] == 'n' and doc[@intCast(s + 1)] == 'u' and
            doc[@intCast(s + 2)] == 'l' and doc[@intCast(s + 3)] == 'l')
            return try dom.newNone();
    }

    // A short document that the exact tiny forms did not cover is built
    // directly: no value stack, no frames, no per-event dispatch.  The
    // builder is accept-only, so a document it cannot build is decoded again
    // by the single pass below, whose refusal is the caller-visible one.
    if (n > 0 and n <= tiny_bound) {
        if (zigolean_tiny_materialize(doc, n)) |value| return value;
    }

    var snk: Fused = undefined;
    snk.setup(n);
    defer snk.deinit();
    var parser = Parser{ .doc = doc, .n = n, .snk = &snk };

    parser.run() catch |e| switch (e) {
        error.Refused => {
            // A document verdict about UTF-8 precedes every structural one:
            // the parser may have stopped before the invalid byte, so a
            // refusal re-checks the whole document.
            if (parser.saw_high or !isAscii(doc, n)) {
                if (!try validUtf8(doc, n)) {
                    out.status = sink.status_invalid;
                    out.reason = sink.reason_bad_utf8;
                    out.offset = n;
                    return null;
                }
            }
            if (parser.refusal.depth) {
                out.status = sink.status_depth_exceeded;
                out.offset = parser.refusal.offset;
            } else {
                out.status = sink.status_invalid;
                out.reason = sink.rejectOf(parser.refusal.reason);
                out.offset = parser.refusal.offset;
            }
            return null;
        },
        error.PyError => return error.PyError,
        error.NoMemory => return error.NoMemory,
        error.BadTape => return error.BadTape,
    };
    return try snk.finishValue();
}

fn materialize(doc: [*]const u8, n: u64, out: *sink.Outcome) callconv(.c) ?*PyObject {
    return materializeInner(doc, n, out) catch |e| {
        out.status = switch (e) {
            error.NoMemory => sink.fail_no_memory,
            error.BadTape => sink.fail_bad_tape,
            error.PyError => sink.fail_py_error,
        };
        out.reason = 0;
        out.offset = 0;
        return null;
    };
}

comptime {
    // Hidden: the extension links the call statically, and the symbol stays out
    // of the dynamic table so the retained module's PLT layout is unchanged.
    @export(&materialize, .{
        .name = "zigolean_fused_materialize",
        .linkage = .strong,
        .visibility = .hidden,
    });
}

// ---------------------------------------------------------------------------
// Shared key cache.  A bounded direct-mapped table of short plain ASCII member
// names, each holding its own reference to the built Python string.  The table
// is per process and protected by the GIL that every decode holds.  A document
// that sees too many consecutive misses stops consulting it for the rest of
// that decode, so a document of many distinct names pays no probing cost.
// ---------------------------------------------------------------------------

const key_cache_max_len: usize = 64;
const key_cache_slots: usize = 2048;
const key_cache_miss_budget: u32 = 1024;
/// Larger documents keep their own per-document key cache instead.
const key_cache_doc_limit: u64 = 128 * 1024;

var key_cache_single: [128]?*PyObject = @splat(null);

const KeyCacheSlot = struct {
    obj: ?*PyObject = null,
    len: u8 = 0,
    hash: u32 = 0,
    bytes: [key_cache_max_len]u8 = @splat(0),
};

var key_cache_table: [key_cache_slots]KeyCacheSlot = @splat(.{});
var key_cache_enabled: bool = true;
var key_cache_misses: u32 = 0;
var key_cache_torn_down: bool = false;

fn keyCacheHash(p: [*]const u8, len: usize) u32 {
    var h: u64 = 0xcbf29ce484222325;
    var i: usize = 0;
    while (i < len) : (i += 1) {
        h ^= p[i];
        h *%= 0x100000001b3;
    }
    return @truncate(h ^ (h >> 32));
}

fn keyCacheBegin(doc_len: u64) callconv(.c) void {
    if (key_cache_torn_down) {
        key_cache_enabled = false;
        key_cache_misses = 0;
        return;
    }
    key_cache_enabled = doc_len <= key_cache_doc_limit;
    key_cache_misses = 0;
}

fn keyCacheLookup(p: [*]const u8, len: usize) callconv(.c) ?*PyObject {
    if (!key_cache_enabled or len > key_cache_max_len) return null;
    if (len == 1 and p[0] < 128) {
        if (key_cache_single[p[0]]) |obj| {
            key_cache_misses = 0;
            return obj;
        }
        key_cache_misses += 1;
        if (key_cache_misses >= key_cache_miss_budget) key_cache_enabled = false;
        return null;
    }
    const h = keyCacheHash(p, len);
    const slot = &key_cache_table[@as(usize, h) & (key_cache_slots - 1)];
    if (slot.obj) |obj| {
        if (slot.hash == h and @as(usize, slot.len) == len) {
            var same = true;
            var i: usize = 0;
            while (i < len) : (i += 1) {
                if (slot.bytes[i] != p[i]) {
                    same = false;
                    break;
                }
            }
            if (same) {
                key_cache_misses = 0;
                return obj;
            }
        }
    }
    key_cache_misses += 1;
    if (key_cache_misses >= key_cache_miss_budget) key_cache_enabled = false;
    return null;
}

fn keyCacheStore(p: [*]const u8, len: usize, obj: *PyObject) callconv(.c) void {
    if (!key_cache_enabled or len > key_cache_max_len) return;
    if (len == 1 and p[0] < 128) {
        const old = key_cache_single[p[0]];
        if (old) |o| {
            if (o == obj) return;
        }
        dom.retainCached(obj);
        key_cache_single[p[0]] = obj;
        if (old) |o| dom.release(o);
        return;
    }
    const h = keyCacheHash(p, len);
    const slot = &key_cache_table[@as(usize, h) & (key_cache_slots - 1)];
    const old = slot.obj;
    if (old) |o| {
        if (o == obj) return;
    }
    dom.retainCached(obj);
    var i: usize = 0;
    while (i < len) : (i += 1) slot.bytes[i] = p[i];
    slot.len = @intCast(len);
    slot.hash = h;
    slot.obj = obj;
    if (old) |o| dom.release(o);
}

fn keyCacheClear() callconv(.c) void {
    var i: usize = 0;
    while (i < key_cache_slots) : (i += 1) {
        if (key_cache_table[i].obj) |obj| {
            key_cache_table[i].obj = null;
            dom.release(obj);
        }
    }
    var c: usize = 0;
    while (c < key_cache_single.len) : (c += 1) {
        if (key_cache_single[c]) |obj| {
            key_cache_single[c] = null;
            dom.release(obj);
        }
    }
    key_cache_enabled = false;
    key_cache_torn_down = true;
    key_cache_misses = 0;
}
comptime {
    @export(&keyCacheBegin, .{
        .name = "zigolean_keycache_begin",
        .linkage = .strong,
        .visibility = .hidden,
    });
    @export(&keyCacheLookup, .{
        .name = "zigolean_keycache_lookup",
        .linkage = .strong,
        .visibility = .hidden,
    });
    @export(&keyCacheStore, .{
        .name = "zigolean_keycache_store",
        .linkage = .strong,
        .visibility = .hidden,
    });
    @export(&keyCacheClear, .{
        .name = "zigolean_keycache_clear",
        .linkage = .strong,
        .visibility = .hidden,
    });
}
