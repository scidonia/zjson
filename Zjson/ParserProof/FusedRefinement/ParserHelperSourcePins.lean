/-
Exact source slices for the fused parser's string and number helpers:
`Parser.fastCodes`, `Parser.fastEscaped`, `Parser.parseString`,
`Parser.parseStringHigh`, `Parser.parseEscapedStaged`, `Parser.FastNumber`,
`Parser.fastNumberAt`, `Parser.parseNumber`, and `Parser.parseNumberGeneral`
in `python/src/zigolean_fused_ext.zig`.

The slice texts are stored verbatim and checked against the working tree at
elaboration time, together with their file hashes and line ranges.  The
SHA-256 strings are verified out of band by slicing the working file and
running `sha256sum`.
-/
set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

structure ParserHelperSourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
  fileSha256 : String
  fileLines : Nat
deriving Repr, DecidableEq

def parserHelperSourcePins : List ParserHelperSourcePin :=
  [ { symbol := "Parser.fastCodes", path := "python/src/zigolean_fused_ext.zig",
      startLine := 543, endLine := 546,
      sliceSha256 := "c1259e939df9ed05e2798ef0155ce7da0a5242fc03aa1475e4a754b511f400f0",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.fastEscaped", path := "python/src/zigolean_fused_ext.zig",
      startLine := 553, endLine := 654,
      sliceSha256 := "ed653d32985cd716b9ce8e14bf6390093c5d8fb1ba70483f6e948497ec392ac1",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseString", path := "python/src/zigolean_fused_ext.zig",
      startLine := 659, endLine := 767,
      sliceSha256 := "5f5893bf89865903ad150caebe42760238920d422b38fa1ae4f4f22204424c4d",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseStringHigh", path := "python/src/zigolean_fused_ext.zig",
      startLine := 771, endLine := 798,
      sliceSha256 := "9a6907414d2be4a6218b8e43e566116ddd839fc977a88065f6453f60b57a6adb",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseEscapedStaged", path := "python/src/zigolean_fused_ext.zig",
      startLine := 802, endLine := 973,
      sliceSha256 := "668e629861fa1a84b8c31e6d4fff38e3d7f1c969057057172a977956661066d3",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.FastNumber", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1093, endLine := 1098,
      sliceSha256 := "1f704df1472a00406a2bcfcf05fdb6911fbba4ad191ae9e07e5884ceaf9580e8",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.fastNumberAt", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1104, endLine := 1213,
      sliceSha256 := "67e8baf573afca9fd9668f17cd1d071855d171d735a2103475b92a36e8b0daa5",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseNumber", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1215, endLine := 1231,
      sliceSha256 := "f6d02b0f1f630c90c897ae6fd88456f0f9aa278b9f1e57961fa619494a97419f",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseNumberGeneral", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1233, endLine := 1384,
      sliceSha256 := "29eecaea877cf1b55aa527a3dcd121fecf89ca897e369e168cc38a6f15dbe0d9",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  ]

def parserHelperSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("Parser.fastCodes", "python/src/zigolean_fused_ext.zig", 543, 546, r#"    inline fn fastCodes(self: *Parser) []u32 {
        const p: [*]u32 = @ptrCast(@alignCast(&self.snk.scratch.frame_buf));
        return p[0..64];
    }
"#)
  , ("Parser.fastEscaped", "python/src/zigolean_fused_ext.zig", 553, 654, r#"    inline fn fastEscaped(self: *Parser, q: u64, codes: []u32) ScanError!bool {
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
"#)
  , ("Parser.parseString", "python/src/zigolean_fused_ext.zig", 659, 767, r#"    inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {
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
"#)
  , ("Parser.parseStringHigh", "python/src/zigolean_fused_ext.zig", 771, 798, r#"    noinline fn parseStringHigh(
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
"#)
  , ("Parser.parseEscapedStaged", "python/src/zigolean_fused_ext.zig", 802, 973, r#"    noinline fn parseEscapedStaged(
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
"#)
  , ("Parser.FastNumber", "python/src/zigolean_fused_ext.zig", 1093, 1098, r#"    const FastNumber = struct {
        kind: enum { none, integer, floating } = .none,
        end: u64 = 0,
        ival: i64 = 0,
        fval: f64 = 0,
    };
"#)
  , ("Parser.fastNumberAt", "python/src/zigolean_fused_ext.zig", 1104, 1213, r#"    inline fn fastNumberAt(d: [*]const u8, n: u64, start: u64) FastNumber {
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
"#)
  , ("Parser.parseNumber", "python/src/zigolean_fused_ext.zig", 1215, 1231, r#"    inline fn parseNumber(self: *Parser) ScanError!void {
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
"#)
  , ("Parser.parseNumberGeneral", "python/src/zigolean_fused_ext.zig", 1233, 1384, r#"    noinline fn parseNumberGeneral(self: *Parser) ScanError!void {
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
"#)
  ]

theorem parserHelperSourcePinShape :
    parserHelperSourcePins.length = 9 ∧
    parserHelperSourcePins.all (fun p =>
      p.sliceSha256.length = 64 && p.fileSha256.length = 64 &&
      0 < p.startLine && p.startLine ≤ p.endLine &&
      p.endLine ≤ p.fileLines) = true := by
  decide

private def helperSliceJoinLinesTerminated : List String → String
  | [] => ""
  | x :: xs => x ++ "\n" ++ helperSliceJoinLinesTerminated xs

private def helperSliceFileLines (src : String) : List String :=
  let parts := src.splitOn "\n"
  parts.take (parts.length - 1)

private def helperSliceContainsSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def helperAnchorChecks : List (String × List String) :=
  [ ("Parser.fastCodes",
      [ "inline fn fastCodes(self: *Parser) []u32 {",
        "const p: [*]u32 = @ptrCast(@alignCast(&self.snk.scratch.frame_buf));",
        "return p[0..64];" ])
  , ("Parser.fastEscaped",
      [ "inline fn fastEscaped(self: *Parser, q: u64, codes: []u32) ScanError!bool {",
        "var raw_high = false;",
        "try self.snk.pushBuilt(dom.newUnicodeFromCodes(codes.ptr, o, maxchar));",
        "if (raw_high) self.saw_high = true;",
        "'u' => {",
        "else => return false,",
        "return false;" ])
  , ("Parser.parseString",
      [ "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {",
        "const m = specialMask(v);",
        "if (try self.fastEscaped(q, self.fastCodes())) return;",
        "close = try self.findClose(i, m, at);",
        "try self.parseStringHigh(body_start, close, cache_keys);",
        "keyCacheStore(body, len, key);",
        "return self.parseEscapedStaged(q, body_start, close);" ])
  , ("Parser.parseStringHigh",
      [ "noinline fn parseStringHigh(",
        "self.saw_high = true;",
        "const m = dom.scanUtf8Body(body, len);",
        "if (!m.ok) return self.fail(sink.reason_bad_utf8, n);",
        "try self.policyCheck(body_start, close, true);",
        "dom.newUnicodeKnown(body, len, m.nchars, m.maxchar);",
        "self.snk.rememberKey(body, len, key);" ])
  , ("Parser.parseEscapedStaged",
      [ "noinline fn parseEscapedStaged(",
        "try self.codeBuf(max_codes);",
        "sink.reason_control_character",
        "sink.reason_bad_escape",
        "sink.reason_unpaired_surrogate",
        "sink.reason_noncharacter",
        "dom.newUnicodeFromCodes(codes.ptr, o, maxchar));",
        "self.i = close + 1;" ])
  , ("Parser.FastNumber",
      [ "const FastNumber = struct {",
        "kind: enum { none, integer, floating } = .none,",
        "end: u64 = 0,",
        "ival: i64 = 0,",
        "fval: f64 = 0," ])
  , ("Parser.fastNumberAt",
      [ "inline fn fastNumberAt(d: [*]const u8, n: u64, start: u64) FastNumber {",
        "const dr = digitRun(v);",
        "pow10u[dr2.len]",
        "return .{ .kind = .floating, .end = i, .fval = v };",
        "return .{ .kind = .integer, .end = i, .ival = if (neg) -signed else signed };" ])
  , ("Parser.parseNumber",
      [ "inline fn parseNumber(self: *Parser) ScanError!void {",
        "const fnr = fastNumberAt(self.doc, self.n, self.i);",
        ".integer => {",
        "dom.newSigned(fnr.ival)",
        "dom.newFloat(fnr.fval)",
        "return self.parseNumberGeneral();" ])
  , ("Parser.parseNumberGeneral",
      [ "noinline fn parseNumberGeneral(self: *Parser) ScanError!void {",
        "sink.reason_bad_number",
        "dom.newFloatLexeme(d, start, len, &self.snk.scratch)",
        "dom.newBigInt(d, start, len, &self.snk.scratch)",
        "dom.newSigned(std.math.minInt(i64))",
        "dom.newUnsigned(mant)" ])
  ]

#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  let lines := helperSliceFileLines src
  for entry in parserHelperSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    match parserHelperSourcePins.find? (fun (p : ParserHelperSourcePin) => p.symbol == sym) with
    | none => throw (IO.userError s!"no pin metadata for {sym}")
    | some pin =>
        if path != "python/src/zigolean_fused_ext.zig" then
          throw (IO.userError s!"unexpected source path for {sym}: {path}")
        if pin.path != path || pin.startLine != startLine || pin.endLine != endLine then
          throw (IO.userError s!"pin metadata mismatch for {sym}")
        if lines.length != pin.fileLines then
          throw (IO.userError s!"{path} has {lines.length} lines, expected {pin.fileLines}")
        if startLine = 0 || endLine < startLine || lines.length < endLine then
          throw (IO.userError s!"bad slice range for {sym}: {startLine}-{endLine}")
        let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
        if seg.length != endLine - startLine + 1 then
          throw (IO.userError s!"short slice for {sym}: {startLine}-{endLine}")
        let actual := helperSliceJoinLinesTerminated seg
        if actual != expected then
          throw (IO.userError s!"slice text mismatch for {sym} ({path}:{startLine}-{endLine})")
        match helperAnchorChecks.find? (fun (p : String × List String) => p.1 == sym) with
        | none => throw (IO.userError s!"no anchor list for {sym}")
        | some (_, needles) =>
            for needle in needles do
              if !helperSliceContainsSubstr actual needle then
                throw (IO.userError s!"missing anchor in {sym}: {needle}")
  if parserHelperSourceSliceTexts.length != parserHelperSourcePins.length then
    throw (IO.userError "slice pin and text counts differ")
  if helperAnchorChecks.length != parserHelperSourcePins.length then
    throw (IO.userError "anchor list and slice pin counts differ")
  IO.println s!"parser helper source pins: {parserHelperSourcePins.length} rows, all slice texts and anchors match"

end Zjson.ParserProof.FusedRefinement
