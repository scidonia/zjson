/-
Exact source slices for the fused parser's error-flow and method
prerequisites: `Refusal`, `ScanError`, the `Parser` receiver fields,
`Parser.fail`, `Parser.failDepth`, `Parser.skipWs`, `Parser.run`,
`Parser.parseValueHere`, `Parser.parseArray`, and `Parser.parseObject` in
`python/src/zigolean_fused_ext.zig`, plus the `sink.max_depth` and
`sink.reason_*` constants in `python/src/zigolean_sink.zig`.

The slice texts are stored verbatim and checked against the working tree at
elaboration time, together with their file hashes and line ranges.  The
SHA-256 strings are verified out of band by slicing the working file and
running `sha256sum`.
-/
set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

structure ParserSourceSlicePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
  fileSha256 : String
  fileLines : Nat
deriving Repr, DecidableEq

def parserSourceSlices : List ParserSourceSlicePin :=
  [ { symbol := "fused.ScanError", path := "python/src/zigolean_fused_ext.zig",
      startLine := 80, endLine := 80,
      sliceSha256 := "bd79c7eb5c172e98343e677807bdcdb721633ef6ba07f1a7ab470d88dbfa98fd",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "fused.Refusal", path := "python/src/zigolean_fused_ext.zig",
      startLine := 74, endLine := 78,
      sliceSha256 := "339d1bc69e76592a520979daa692751f4c74ac93cb86e49f06d3e34feee71710",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "fused.ParserFields", path := "python/src/zigolean_fused_ext.zig",
      startLine := 199, endLine := 210,
      sliceSha256 := "06b81f24eee5054b373b416b07be24bdcb330289623a7863be31c48b84bcb6f0",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.fail", path := "python/src/zigolean_fused_ext.zig",
      startLine := 212, endLine := 215,
      sliceSha256 := "4c9faf1a409f5fda6c2e015dc9c5dee36e2a54fafe4821e92ca605c47454eaee",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.failDepth", path := "python/src/zigolean_fused_ext.zig",
      startLine := 217, endLine := 220,
      sliceSha256 := "6e6b6b2342da5009b6346f992a7d5d10c7235dc7c5311a89d3a864f3d45c1384",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.skipWs", path := "python/src/zigolean_fused_ext.zig",
      startLine := 222, endLine := 231,
      sliceSha256 := "190a592c207eb27b02af08f1b01b2ad25510061e53236f641a40e333a9eeebc4",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.run", path := "python/src/zigolean_fused_ext.zig",
      startLine := 233, endLine := 240,
      sliceSha256 := "c4cc65100d9ed41bad0ec167945d59dcb2b2ac9074ee813c7ee1b9bc7a1cebc0",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseValueHere", path := "python/src/zigolean_fused_ext.zig",
      startLine := 244, endLine := 269,
      sliceSha256 := "ab7ce009e734e3c4b0c42d7347f3552634560911625f0a0853347a0facadd52e",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseArray", path := "python/src/zigolean_fused_ext.zig",
      startLine := 271, endLine := 336,
      sliceSha256 := "1f1d616a770aac5f9193733d4e7977c1977eb6a15d9edf231a04943ee868c5d1",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseObject", path := "python/src/zigolean_fused_ext.zig",
      startLine := 338, endLine := 441,
      sliceSha256 := "a26e0ca356b23a80fca72794e41f4a556eb3beab76ecae9496bbf951fd2f7672",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "sink.max_depth", path := "python/src/zigolean_sink.zig",
      startLine := 65, endLine := 65,
      sliceSha256 := "28cf9569371ba65e3a205a059d60ef3ad4685b7189a746c1e09f11eebc3f15d7",
      fileSha256 := "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a",
      fileLines := 945 }
  , { symbol := "sink.reason_constants", path := "python/src/zigolean_sink.zig",
      startLine := 86, endLine := 104,
      sliceSha256 := "7ef799ab9bde03e5745570accb8a5f2028a3ab5632ec4530c971bd78eab4fade",
      fileSha256 := "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a",
      fileLines := 945 }
  ]

def parserSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("fused.ScanError", "python/src/zigolean_fused_ext.zig", 80, 80, r#"const ScanError = Fail || error{Refused};
"#)
  , ("fused.Refusal", "python/src/zigolean_fused_ext.zig", 74, 78, r#"const Refusal = struct {
    reason: c_int = 0,
    offset: u64 = 0,
    depth: bool = false,
};
"#)
  , ("fused.ParserFields", "python/src/zigolean_fused_ext.zig", 199, 210, r#"const Parser = struct {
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
"#)
  , ("Parser.fail", "python/src/zigolean_fused_ext.zig", 212, 215, r#"    fn fail(self: *Parser, reason: c_int, offset: u64) ScanError {
        self.refusal = .{ .reason = reason, .offset = offset };
        return error.Refused;
    }
"#)
  , ("Parser.failDepth", "python/src/zigolean_fused_ext.zig", 217, 220, r#"    fn failDepth(self: *Parser, offset: u64) ScanError {
        self.refusal = .{ .reason = sink.reason_depth_exceeded, .offset = offset, .depth = true };
        return error.Refused;
    }
"#)
  , ("Parser.skipWs", "python/src/zigolean_fused_ext.zig", 222, 231, r#"    inline fn skipWs(self: *Parser) void {
        const d = self.doc;
        const n = self.n;
        var i = self.i;
        if (i < n and isWs(d[@intCast(i)])) {
            i += 1;
            while (i < n and isWs(d[@intCast(i)])) i += 1;
            self.i = i;
        }
    }
"#)
  , ("Parser.run", "python/src/zigolean_fused_ext.zig", 233, 240, r#"    fn run(self: *Parser) ScanError!void {
        self.cache_on = self.snk.cacheUsable();
        keyCacheBegin(self.n);
        self.skipWs();
        try self.parseValueHere(0);
        self.skipWs();
        if (self.i < self.n) return self.fail(sink.reason_trailing_data, self.i);
    }
"#)
  , ("Parser.parseValueHere", "python/src/zigolean_fused_ext.zig", 244, 269, r#"    inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {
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
"#)
  , ("Parser.parseArray", "python/src/zigolean_fused_ext.zig", 271, 336, r#"    fn parseArray(self: *Parser, depth: u64) ScanError!void {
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
"#)
  , ("Parser.parseObject", "python/src/zigolean_fused_ext.zig", 338, 441, r#"    fn parseObject(self: *Parser, depth: u64) ScanError!void {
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
"#)
  , ("sink.max_depth", "python/src/zigolean_sink.zig", 65, 65, r#"pub const max_depth: u64 = 1024;
"#)
  , ("sink.reason_constants", "python/src/zigolean_sink.zig", 86, 104, r#"const reason_none: c_int = 0;
pub const reason_unexpected_end: c_int = 1;
pub const reason_unexpected_byte: c_int = 2;
pub const reason_bad_literal: c_int = 3;
pub const reason_bad_number: c_int = 4;
const reason_unterminated_string: c_int = 5;
pub const reason_bad_escape: c_int = 6;
pub const reason_bad_utf8: c_int = 7;
pub const reason_unpaired_surrogate: c_int = 8;
pub const reason_control_character: c_int = 9;
pub const reason_expected_colon: c_int = 10;
pub const reason_expected_comma: c_int = 11;
const reason_expected_close_bracket: c_int = 12;
const reason_expected_close_brace: c_int = 13;
pub const reason_trailing_data: c_int = 14;
pub const reason_byte_order_mark: c_int = 15;
pub const reason_noncharacter: c_int = 16;
pub const reason_depth_exceeded: c_int = 18;
const reason_sink_abort: c_int = 20;
"#)
  ]

theorem parserSourceSlicePinShape :
    parserSourceSlices.length = 12 ∧
    parserSourceSlices.all (fun p =>
      p.sliceSha256.length = 64 && p.fileSha256.length = 64 &&
      0 < p.startLine && p.startLine ≤ p.endLine &&
      p.endLine ≤ p.fileLines) = true := by
  decide

private def sliceJoinLinesTerminated : List String → String
  | [] => ""
  | x :: xs => x ++ "\n" ++ sliceJoinLinesTerminated xs

private def sliceFileLines (src : String) : List String :=
  let parts := src.splitOn "\n"
  parts.take (parts.length - 1)

private def sliceContainsSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def sliceAnchorChecks : List (String × List String) :=
  [ ("fused.ScanError", [ "const ScanError = Fail || error{Refused};" ])
  , ("fused.Refusal", [ "const Refusal = struct {", "depth: bool = false," ])
  , ("fused.ParserFields",
      [ "const Parser = struct {", "snk: *Fused,", "saw_high: bool = false,",
        "refusal: Refusal = .{},", "cache_on: bool = false," ])
  , ("Parser.fail",
      [ "fn fail(self: *Parser, reason: c_int, offset: u64) ScanError {",
        "self.refusal = .{ .reason = reason, .offset = offset };",
        "return error.Refused;" ])
  , ("Parser.failDepth",
      [ "fn failDepth(self: *Parser, offset: u64) ScanError {",
        "sink.reason_depth_exceeded", ".depth = true", "return error.Refused;" ])
  , ("Parser.skipWs",
      [ "inline fn skipWs(self: *Parser) void {", "while (i < n and isWs(d[@intCast(i)])) i += 1;",
        "self.i = i;" ])
  , ("Parser.run",
      [ "fn run(self: *Parser) ScanError!void {",
        "self.cache_on = self.snk.cacheUsable();", "keyCacheBegin(self.n);",
        "try self.parseValueHere(0);",
        "if (self.i < self.n) return self.fail(sink.reason_trailing_data, self.i);" ])
  , ("Parser.parseValueHere",
      [ "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {",
        "if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);",
        "if (depth >= sink.max_depth) return self.failDepth(i);",
        "return self.snk.pushBuilt(dom.newEmptyDict());",
        "return self.snk.pushBuilt(dom.newEmptyList());",
        "return self.parseObject(depth);", "return self.parseArray(depth);",
        "'\"' => return self.parseString(false),",
        "'-', '0'...'9' => return self.parseNumber(),",
        "'t', 'f', 'n' => return self.parseLiteral()," ])
  , ("Parser.parseArray",
      [ "fn parseArray(self: *Parser, depth: u64) ScanError!void {",
        "self.i += 1;", "return self.snk.pushBuilt(dom.newEmptyList());",
        "try self.snk.beginArray();",
        "'t', 'f', 'n' => try self.parseLiteralRun(),",
        "'-', '0'...'9' => try self.parseNumber(),",
        "'\"' => try self.parseString(false),",
        "try self.snk.pushBuilt(dom.newEmptyDict());",
        "try self.parseObject(depth + 1);", "try self.parseArray(depth + 1);",
        "return self.snk.endArray();",
        "self.skipWs();" ])
  , ("Parser.parseObject",
      [ "fn parseObject(self: *Parser, depth: u64) ScanError!void {",
        "self.i += 1;", "return self.snk.pushBuilt(dom.newEmptyDict());",
        "try self.snk.beginObject();",
        "if (key_cache_enabled and key_q + 2 < self.n and",
        "if (keyCacheLookup(kp, 1)) |key| {",
        "try self.snk.pushCached(key);",
        "if (self.snk.cacheUsable()) self.snk.rememberKey(kp, 1, key);",
        "self.i = key_q + 3;", "try self.parseString(true);",
        "self.i = ki + 1;", "'\"' => try self.parseString(false),",
        "try self.parseObject(depth + 1);", "try self.parseArray(depth + 1);",
        "return self.snk.endObject();" ])
  , ("sink.max_depth", [ "pub const max_depth: u64 = 1024;" ])
  , ("sink.reason_constants",
      [ "pub const reason_unexpected_byte: c_int = 2;",
        "pub const reason_expected_colon: c_int = 10;",
        "pub const reason_expected_comma: c_int = 11;",
        "pub const reason_trailing_data: c_int = 14;",
        "pub const reason_depth_exceeded: c_int = 18;" ])
  ]

#eval do
  let fusedSrc ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  let sinkSrc ← IO.FS.readFile "python/src/zigolean_sink.zig"
  let fusedLines := sliceFileLines fusedSrc
  let sinkLines := sliceFileLines sinkSrc
  for entry in parserSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let lines :=
      if path == "python/src/zigolean_fused_ext.zig" then fusedLines else sinkLines
    match parserSourceSlices.find? (fun (p : ParserSourceSlicePin) => p.symbol == sym) with
    | none => throw (IO.userError s!"no pin metadata for {sym}")
    | some pin =>
        if pin.path != path || pin.startLine != startLine || pin.endLine != endLine then
          throw (IO.userError s!"pin metadata mismatch for {sym}")
        if lines.length != pin.fileLines then
          throw (IO.userError s!"{path} has {lines.length} lines, expected {pin.fileLines}")
        if startLine = 0 || endLine < startLine || lines.length < endLine then
          throw (IO.userError s!"bad slice range for {sym}: {startLine}-{endLine}")
        let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
        if seg.length != endLine - startLine + 1 then
          throw (IO.userError s!"short slice for {sym}: {startLine}-{endLine}")
        let actual := sliceJoinLinesTerminated seg
        if actual != expected then
          throw (IO.userError s!"slice text mismatch for {sym} ({path}:{startLine}-{endLine})")
        match sliceAnchorChecks.find? (fun (p : String × List String) => p.1 == sym) with
        | none => throw (IO.userError s!"no anchor list for {sym}")
        | some (_, needles) =>
            for needle in needles do
              if !sliceContainsSubstr actual needle then
                throw (IO.userError s!"missing anchor in {sym}: {needle}")
  if parserSourceSliceTexts.length != parserSourceSlices.length then
    throw (IO.userError "slice pin and text counts differ")
  IO.println s!"parser source slices: {parserSourceSlices.length} rows, all slice texts and anchors match"

end Zjson.ParserProof.FusedRefinement
