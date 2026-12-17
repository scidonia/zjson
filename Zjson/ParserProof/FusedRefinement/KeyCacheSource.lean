/-
Source-level model and contracts for the process-global key cache in
`python/src/zigolean_fused_ext.zig` (lines 1608-1749) and its call sites in
`Parser.run`, `Parser.parseObject` and `Parser.parseString`.

The cache is a fixed table of 2048 direct-mapped slots plus 128 single-byte
slots, a doc-size enable switch, a consecutive-miss budget and a permanent
torn-down flag.  Entries hold an owned reference modelled through
`Invocation.retainCachedModel` and `Invocation.releaseOne`; clear releases
every cached occurrence through `releaseOneAll`.
-/
import Zjson.CPython.Checks
import Zjson.CPython.Heap
import Zjson.CPython.Multiplicity
import Zjson.MemoryBridge.BuilderMultiplicity

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open Zjson.CPython

/-! ## Source pins -/

structure KeyCacheSourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
  fileSha256 : String
  fileLines : Nat
deriving Repr, DecidableEq

def keyCacheSourcePins : List KeyCacheSourcePin :=
  [ { symbol := "key_cache_constants", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1608, endLine := 1612,
      sliceSha256 := "c69b0f477fe603178af09008b94a04b3d7ec0a376ac70b9c52cb3b53fa8af722",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "key_cache_globals", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1614, endLine := 1626,
      sliceSha256 := "90eaf5b6a71771335f8b7317d79262dfd15b2ed55ff15bef888da04e9d07ca82",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "keyCacheHash", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1628, endLine := 1636,
      sliceSha256 := "089054d2d12036d1494af83f34380dccb89b129e28e65fded376e832d24c04b4",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "keyCacheBegin", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1638, endLine := 1646,
      sliceSha256 := "77361bbcf0ed424bdfef69b813204db16282b585ccd951189fee16a9cd394990",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "keyCacheLookup", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1648, endLine := 1680,
      sliceSha256 := "de423239301d4d437bc9668aa07d0ba5973d85d5466e0b1ee1c45c62423b81f8",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "keyCacheStore", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1682, endLine := 1707,
      sliceSha256 := "ea9f1f299b3b73aa991de98d749ad696d9672d81fbacbe4ac5ee2211b4dddbec",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "keyCacheClear", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1709, endLine := 1727,
      sliceSha256 := "ae8697fa713a1fc24d722e77b27cb4bb3b269737de0b47ac0fc985a24edc27ec",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "keyCacheExports", path := "python/src/zigolean_fused_ext.zig",
      startLine := 1728, endLine := 1749,
      sliceSha256 := "33113b078c2be7b28edc635d1f8ebcd68949206f8c94188d3b3fffec0e47e6b8",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.run", path := "python/src/zigolean_fused_ext.zig",
      startLine := 233, endLine := 240,
      sliceSha256 := "c4cc65100d9ed41bad0ec167945d59dcb2b2ac9074ee813c7ee1b9bc7a1cebc0",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseObject", path := "python/src/zigolean_fused_ext.zig",
      startLine := 350, endLine := 371,
      sliceSha256 := "2300681f7060d35c484fee713b583a387af7fd349ecc545dc1cf900fd4f52814",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseString", path := "python/src/zigolean_fused_ext.zig",
      startLine := 721, endLine := 763,
      sliceSha256 := "f4067d5755aedf3d3b6bf1d5f9180e0f302297489a212a38e1287a4869595612",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  ]

def keyCacheSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [
    ("key_cache_constants", "python/src/zigolean_fused_ext.zig", 1608, 1612, r#"const key_cache_max_len: usize = 64;
const key_cache_slots: usize = 2048;
const key_cache_miss_budget: u32 = 1024;
/// Larger documents keep their own per-document key cache instead.
const key_cache_doc_limit: u64 = 128 * 1024;
"#),
    ("key_cache_globals", "python/src/zigolean_fused_ext.zig", 1614, 1626, r#"var key_cache_single: [128]?*PyObject = @splat(null);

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
"#),
    ("keyCacheHash", "python/src/zigolean_fused_ext.zig", 1628, 1636, r#"fn keyCacheHash(p: [*]const u8, len: usize) u32 {
    var h: u64 = 0xcbf29ce484222325;
    var i: usize = 0;
    while (i < len) : (i += 1) {
        h ^= p[i];
        h *%= 0x100000001b3;
    }
    return @truncate(h ^ (h >> 32));
}
"#),
    ("keyCacheBegin", "python/src/zigolean_fused_ext.zig", 1638, 1646, r#"fn keyCacheBegin(doc_len: u64) callconv(.c) void {
    if (key_cache_torn_down) {
        key_cache_enabled = false;
        key_cache_misses = 0;
        return;
    }
    key_cache_enabled = doc_len <= key_cache_doc_limit;
    key_cache_misses = 0;
}
"#),
    ("keyCacheLookup", "python/src/zigolean_fused_ext.zig", 1648, 1680, r#"fn keyCacheLookup(p: [*]const u8, len: usize) callconv(.c) ?*PyObject {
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
"#),
    ("keyCacheStore", "python/src/zigolean_fused_ext.zig", 1682, 1707, r#"fn keyCacheStore(p: [*]const u8, len: usize, obj: *PyObject) callconv(.c) void {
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
"#),
    ("keyCacheClear", "python/src/zigolean_fused_ext.zig", 1709, 1727, r#"fn keyCacheClear() callconv(.c) void {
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
"#),
    ("keyCacheExports", "python/src/zigolean_fused_ext.zig", 1728, 1749, r#"comptime {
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
"#),
    ("Parser.run", "python/src/zigolean_fused_ext.zig", 233, 240, r#"    fn run(self: *Parser) ScanError!void {
        self.cache_on = self.snk.cacheUsable();
        keyCacheBegin(self.n);
        self.skipWs();
        try self.parseValueHere(0);
        self.skipWs();
        if (self.i < self.n) return self.fail(sink.reason_trailing_data, self.i);
    }
"#),
    ("Parser.parseObject", "python/src/zigolean_fused_ext.zig", 350, 371, r#"        while (true) {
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
"#),
    ("Parser.parseString", "python/src/zigolean_fused_ext.zig", 721, 763, r#"        if (!special) {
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
"#)
  ]

theorem keyCacheSourcePinShape :
    keyCacheSourcePins.length = 11 ∧
    keyCacheSourcePins.all (fun p =>
      p.sliceSha256.length = 64 && p.fileSha256.length = 64 &&
      p.fileLines = 1749 && p.startLine ≤ p.endLine &&
      p.endLine ≤ p.fileLines && 0 < p.startLine) = true := by
  decide

private def keyCacheJoinLinesTerminated : List String → String
  | [] => ""
  | x :: xs => x ++ "\n" ++ keyCacheJoinLinesTerminated xs

private def keyCacheFileLines (src : String) : List String :=
  let parts := src.splitOn "\n"
  parts.take (parts.length - 1)

private def keyCacheContainsSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def keyCacheAnchorChecks : List (String × List String) :=
  [ ("key_cache_constants",
      [ "const key_cache_max_len: usize = 64;",
        "const key_cache_slots: usize = 2048;",
        "const key_cache_miss_budget: u32 = 1024;",
        "const key_cache_doc_limit: u64 = 128 * 1024;" ])
  , ("key_cache_globals",
      [ "var key_cache_single: [128]?*PyObject = @splat(null);",
        "const KeyCacheSlot = struct {",
        "obj: ?*PyObject = null,",
        "len: u8 = 0,",
        "hash: u32 = 0,",
        "bytes: [key_cache_max_len]u8 = @splat(0),",
        "var key_cache_table: [key_cache_slots]KeyCacheSlot = @splat(.{});",
        "var key_cache_enabled: bool = true;",
        "var key_cache_misses: u32 = 0;",
        "var key_cache_torn_down: bool = false;" ])
  , ("keyCacheHash",
      [ "fn keyCacheHash(p: [*]const u8, len: usize) u32 {",
        "var h: u64 = 0xcbf29ce484222325;",
        "h ^= p[i];",
        "h *%= 0x100000001b3;",
        "return @truncate(h ^ (h >> 32));" ])
  , ("keyCacheBegin",
      [ "fn keyCacheBegin(doc_len: u64) callconv(.c) void {",
        "if (key_cache_torn_down) {",
        "key_cache_enabled = doc_len <= key_cache_doc_limit;",
        "key_cache_misses = 0;" ])
  , ("keyCacheLookup",
      [ "fn keyCacheLookup(p: [*]const u8, len: usize) callconv(.c) ?*PyObject {",
        "if (!key_cache_enabled or len > key_cache_max_len) return null;",
        "if (len == 1 and p[0] < 128) {",
        "if (slot.obj) |obj| {",
        "key_cache_misses = 0;",
        "key_cache_misses += 1;",
        "if (key_cache_misses >= key_cache_miss_budget) key_cache_enabled = false;",
        "const h = keyCacheHash(p, len);",
        "const slot = &key_cache_table[@as(usize, h) & (key_cache_slots - 1)];",
        "if (slot.hash == h and @as(usize, slot.len) == len)",
        "if (slot.bytes[i] != p[i]) {" ])
  , ("keyCacheStore",
      [ "fn keyCacheStore(p: [*]const u8, len: usize, obj: *PyObject) callconv(.c) void {",
        "if (!key_cache_enabled or len > key_cache_max_len) return;",
        "key_cache_single[p[0]] = obj;",
        "if (o == obj) return;",
        "dom.retainCached(obj);",
        "while (i < len) : (i += 1) slot.bytes[i] = p[i];",
        "slot.obj = obj;",
        "if (old) |o| dom.release(o);" ])
  , ("keyCacheClear",
      [ "fn keyCacheClear() callconv(.c) void {",
        "while (i < key_cache_slots) : (i += 1) {",
        "key_cache_table[i].obj = null;",
        "dom.release(obj);",
        "while (c < key_cache_single.len) : (c += 1) {",
        "key_cache_enabled = false;",
        "key_cache_torn_down = true;",
        "key_cache_misses = 0;" ])
  , ("keyCacheExports",
      [ "comptime {",
        "@export(&keyCacheBegin",
        "zigolean_keycache_begin",
        "@export(&keyCacheLookup",
        "zigolean_keycache_lookup",
        "@export(&keyCacheStore",
        "zigolean_keycache_store",
        "@export(&keyCacheClear",
        "zigolean_keycache_clear" ])
  , ("Parser.run",
      [ "fn run(self: *Parser) ScanError!void {",
        "keyCacheBegin(self.n);" ])
  , ("Parser.parseObject",
      [ "while (true) {",
        "if (key_cache_enabled and key_q + 2 < self.n and",
        "kc >= 0x20 and kc < 0x80 and kc != '\"' and kc != '\\\\'",
        "if (keyCacheLookup(kp, 1)) |key| {",
        "pushCached",
        "rememberKey(kp, 1, key)",
        "self.i = key_q + 3;",
        "parseString(true)" ])
  , ("Parser.parseString",
      [ "if (!special) {",
        "if (cache_keys and !high and len <= key_cache_max_len) {",
        "if (keyCacheLookup(body, len)) |key| {",
        "pushCached",
        "rememberKey",
        "self.i = close + 1;",
        "const built: Fail!*PyObject = dom.newAsciiString(body, len);",
        "try self.snk.pushBuilt(built);",
        "if (cache_keys) {",
        "if (len <= key_cache_max_len)",
        "keyCacheStore(body, len, key);" ])
  ]

#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  let lines := keyCacheFileLines src
  if lines.length != 1749 then
    throw (IO.userError s!"key cache source has {lines.length} lines, expected 1749")
  let mut anchorsOk := true
  for entry in keyCacheSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    if path != "python/src/zigolean_fused_ext.zig" then
      throw (IO.userError s!"unexpected path for {sym}: {path}")
    if startLine = 0 || endLine < startLine || lines.length < endLine then
      throw (IO.userError s!"bad slice range for {sym}: {startLine}-{endLine}")
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length != endLine - startLine + 1 then
      throw (IO.userError s!"short slice for {sym}: {startLine}-{endLine}")
    let actual := keyCacheJoinLinesTerminated seg
    if actual != expected then
      throw (IO.userError s!"slice text mismatch for {sym} ({path}:{startLine}-{endLine})")
    match keyCacheAnchorChecks.find? (fun (p : String × List String) => p.1 == sym) with
    | none => throw (IO.userError s!"no anchor list for {sym}")
    | some (_, needles) =>
        for needle in needles do
          if !keyCacheContainsSubstr actual needle then
            anchorsOk := false
            throw (IO.userError s!"missing anchor in {sym}: {needle}")
  if keyCacheSourceSliceTexts.length != keyCacheSourcePins.length then
    throw (IO.userError "pin and text row counts differ")
  IO.println s!"key cache source pins: {keyCacheSourcePins.length} rows, {lines.length} lines, all slice texts and anchors match"

/-! ## Constants, hash and slot -/

def keyCacheMaxLen : Nat := 64
def keyCacheSlots : Nat := 2048
def keyCacheMissBudget : Nat := 1024
def keyCacheDocLimit : Nat := 128 * 1024
def keyCacheSingleLen : Nat := 128

def keyCacheHash64 (bytes : List UInt8) (len : Nat) : Nat :=
  (bytes.take len).foldl
    (fun h b => ((h ^^^ b.toNat) * 0x100000001b3) % 2 ^ 64)
    0xcbf29ce484222325

def keyCacheHash (bytes : List UInt8) (len : Nat) : Nat :=
  let h := keyCacheHash64 bytes len
  (h ^^^ (h / 2 ^ 32)) % 2 ^ 32

def keyCacheSlotOfHash (h : Nat) : Nat :=
  h &&& (keyCacheSlots - 1)

theorem keyCacheHash64_lt (bytes : List UInt8) (len : Nat) :
    keyCacheHash64 bytes len < 2 ^ 64 := by
  unfold keyCacheHash64
  have hfold : ∀ (l : List UInt8) (h : Nat), h < 2 ^ 64 →
      l.foldl (fun h b => ((h ^^^ b.toNat) * 0x100000001b3) % 2 ^ 64) h < 2 ^ 64 := by
    intro l
    induction l with
    | nil => intro h hh; exact hh
    | cons b rest ih =>
        intro h hh
        simp only [List.foldl_cons]
        exact ih _ (Nat.mod_lt _ (by decide))
  exact hfold (bytes.take len) 0xcbf29ce484222325 (by decide)

theorem keyCacheHash_lt (bytes : List UInt8) (len : Nat) :
    keyCacheHash bytes len < 2 ^ 32 := by
  unfold keyCacheHash
  exact Nat.mod_lt _ (by decide)

theorem keyCacheSlotOfHash_eq_mod (h : Nat) :
    keyCacheSlotOfHash h = h % keyCacheSlots := by
  unfold keyCacheSlotOfHash
  have hpow : keyCacheSlots = 2 ^ 11 := by decide
  have hsub : keyCacheSlots - 1 = 2 ^ 11 - 1 := by decide
  rw [hsub, Nat.and_two_pow_sub_one_eq_mod, hpow]

theorem keyCacheSlotOfHash_lt (h : Nat) :
    keyCacheSlotOfHash h < keyCacheSlots := by
  rw [keyCacheSlotOfHash_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-! ## State model -/

structure KeyCacheSlot where
  obj : Option ObjId
  len : Nat
  hash : Nat
  bytes : List UInt8
deriving Repr, DecidableEq

def emptyKeyCacheSlot : KeyCacheSlot :=
  { obj := none, len := 0, hash := 0,
    bytes := List.replicate keyCacheMaxLen 0 }

structure GlobalKeyCache where
  single : List (Option ObjId)
  table : List KeyCacheSlot
  enabled : Bool
  misses : Nat
  tornDown : Bool
deriving Repr, DecidableEq

def initialKeyCache : GlobalKeyCache :=
  { single := List.replicate keyCacheSingleLen none,
    table := List.replicate keyCacheSlots emptyKeyCacheSlot,
    enabled := true, misses := 0, tornDown := false }

def keyCacheSetAt {α : Type} (xs : List α) (i : Nat) (v : α) : List α :=
  match xs, i with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | a :: rest, i + 1 => a :: keyCacheSetAt rest i v

def keyCacheTableSlot (kc : GlobalKeyCache) (idx : Nat) : KeyCacheSlot :=
  kc.table.getD idx emptyKeyCacheSlot

def keyCacheTableCandidate (kc : GlobalKeyCache)
    (bytes : List UInt8) (len : Nat) : KeyCacheSlot :=
  keyCacheTableSlot kc (keyCacheSlotOfHash (keyCacheHash bytes len))

def KeyCacheSlot.objId (s : KeyCacheSlot) : Option ObjId := s.obj

def GlobalKeyCache.tableIds (kc : GlobalKeyCache) : List ObjId :=
  kc.table.filterMap KeyCacheSlot.objId

def GlobalKeyCache.singleIds (kc : GlobalKeyCache) : List ObjId :=
  kc.single.filterMap id

def GlobalKeyCache.ids (kc : GlobalKeyCache) : List ObjId :=
  kc.tableIds ++ kc.singleIds

def keyCacheSetSingle (kc : GlobalKeyCache) (b : Nat) (obj : ObjId) :
    GlobalKeyCache :=
  { kc with single := keyCacheSetAt kc.single b (some obj) }

def keyCacheSetTableSlot (kc : GlobalKeyCache) (idx : Nat)
    (slot : KeyCacheSlot) : GlobalKeyCache :=
  { kc with table := keyCacheSetAt kc.table idx slot }

def keyCacheStoreTableUpdate (kc : GlobalKeyCache) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) : GlobalKeyCache :=
  let h := keyCacheHash bytes len
  let idx := keyCacheSlotOfHash h
  let slot := keyCacheTableSlot kc idx
  keyCacheSetTableSlot kc idx
    { obj := some obj, len := len, hash := h,
      bytes := bytes.take len ++ slot.bytes.drop len }

def keyCacheStoreOld (kc : GlobalKeyCache) (bytes : List UInt8)
    (len : Nat) : Option ObjId :=
  match len, bytes with
  | 1, b :: _ =>
      if b.toNat < 128 then kc.single.getD b.toNat none
      else (keyCacheTableCandidate kc bytes len).obj
  | _, _ => (keyCacheTableCandidate kc bytes len).obj

/-! ## Basic list-update and filterMap lemmas -/

theorem keyCacheSetAt_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (keyCacheSetAt xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a rest ih =>
      cases i with
      | zero => rfl
      | succ n => simp [keyCacheSetAt, ih]

theorem keyCacheSetAt_getD_self {α : Type} (xs : List α) (i : Nat)
    (v d : α) (h : i < xs.length) :
    (keyCacheSetAt xs i v).getD i d = v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
      cases i with
      | zero => simp [keyCacheSetAt, List.getD]
      | succ n =>
          have hn : n < rest.length := by simpa using h
          simp only [keyCacheSetAt, List.getD]
          simpa [List.getD_eq_getElem?_getD] using ih (i := n) hn

theorem keyCacheSetAt_mem {α : Type} {xs : List α} {i : Nat} {v x : α}
    (h : x ∈ keyCacheSetAt xs i v) : x = v ∨ x ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> simp [keyCacheSetAt] at h
  | cons a rest ih =>
      cases i with
      | zero =>
          simp [keyCacheSetAt] at h
          rcases h with hh | hh
          · exact Or.inl hh
          · exact Or.inr (List.mem_cons.mpr (Or.inr hh))
      | succ n =>
          simp only [keyCacheSetAt, List.mem_cons] at h
          rcases h with hh | hh
          · exact Or.inr (List.mem_cons.mpr (Or.inl hh))
          · rcases ih hh with hv | hmem
            · exact Or.inl hv
            · exact Or.inr (List.mem_cons.mpr (Or.inr hmem))

theorem list_getD_mem {α : Type} {xs : List α} {i : Nat} {d : α}
    (h : i < xs.length) : xs.getD i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ n =>
          have hn : n < rest.length := by simpa using h
          simp only [List.getD]
          exact List.mem_cons_of_mem a (ih hn)

theorem occurs_filterMap_cons {α : Type} (f : α → Option ObjId) (a : α)
    (l : List α) (o : ObjId) :
    ((a :: l).filterMap f).occurs o =
      ((f a).toList).occurs o + (l.filterMap f).occurs o := by
  cases hfa : f a with
  | none =>
      have hf : (a :: l).filterMap f = l.filterMap f := by
        simp [List.filterMap, hfa]
      rw [hf]
      simp [hfa, List.occurs]
  | some x =>
      have hf : (a :: l).filterMap f = x :: l.filterMap f := by
        simp [List.filterMap, hfa]
      rw [hf]
      have hlist : (some x).toList = [x] := rfl
      rw [hlist, List.occurs_cons x (l.filterMap f) o]
      have hsingle : ([x] : List ObjId).occurs o = if x = o then 1 else 0 := by
        rw [List.occurs_cons x [] o, List.occurs]; simp
      rw [hsingle]

theorem toList_occurs_filterMap_getD_le {α : Type} (f : α → Option ObjId)
    (d : α) (xs : List α) (i : Nat) (o : ObjId) (hi : i < xs.length) :
    ((f (xs.getD i d)).toList).occurs o ≤ (xs.filterMap f).occurs o := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero =>
          have hget : (a :: rest).getD 0 d = a := by simp [List.getD]
          rw [hget, occurs_filterMap_cons]
          omega
      | succ n =>
          have hn : n < rest.length := by simpa using hi
          simp only [List.getD] at *
          rw [occurs_filterMap_cons]
          exact Nat.le_trans (ih n hn) (Nat.le_add_left _ _)

theorem occurs_filterMap_setAt {α : Type} (f : α → Option ObjId) (d : α)
    (xs : List α) (i : Nat) (v : α) (o : ObjId) (hi : i < xs.length) :
    ((keyCacheSetAt xs i v).filterMap f).occurs o =
      (xs.filterMap f).occurs o
        - ((f (xs.getD i d)).toList).occurs o
        + ((f v).toList).occurs o := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero =>
          simp only [keyCacheSetAt]
          have hget : (a :: rest).getD 0 d = a := by simp [List.getD]
          rw [hget, occurs_filterMap_cons f v rest o,
              occurs_filterMap_cons f a rest o]
          have hle : ((f a).toList).occurs o ≤
              ((f a).toList).occurs o + (rest.filterMap f).occurs o :=
            Nat.le_add_right _ _
          omega
      | succ n =>
          have hn : n < rest.length := by simpa using hi
          simp only [keyCacheSetAt]
          have hget : (a :: rest).getD (n + 1) d = rest.getD n d := by
            simp [List.getD]
          rw [hget, occurs_filterMap_cons f a (keyCacheSetAt rest n v) o,
              occurs_filterMap_cons f a rest o]
          rw [ih n hn]
          have hle := toList_occurs_filterMap_getD_le f d rest n o hn
          omega

private theorem keyCacheReplicateLength {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem keyCacheReplicateNoneFilterMap (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem keyCacheReplicateNoneSlotFilterMap (n : Nat) :
    (List.replicate n emptyKeyCacheSlot).filterMap KeyCacheSlot.objId = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, KeyCacheSlot.objId, emptyKeyCacheSlot, ih]

private theorem keyCacheTableCandidate_mem {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheTableCandidate kc bytes len ∈ kc.table := by
  unfold keyCacheTableCandidate keyCacheTableSlot
  apply list_getD_mem
  rw [htable]
  exact keyCacheSlotOfHash_lt _

private theorem keyCacheTableCandidate_index_lt {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheSlotOfHash (keyCacheHash bytes len) < kc.table.length := by
  rw [htable]
  exact keyCacheSlotOfHash_lt _

/-! ## Prefix scan -/

def keyCachePrefixScanAux (stored requested : List UInt8)
    (i len : Nat) : Bool :=
  if i < len then
    match stored[i]?, requested[i]? with
    | some a, some b =>
        if a = b then keyCachePrefixScanAux stored requested (i + 1) len
        else false
    | _, _ => false
  else true
termination_by len - i
decreasing_by omega

def keyCachePrefixScan (stored requested : List UInt8) (len : Nat) : Bool :=
  keyCachePrefixScanAux stored requested 0 len

def keyCachePrefixMatches (stored requested : List UInt8) (len : Nat) : Bool :=
  keyCachePrefixScan stored requested len

private theorem keyCacheGetElem?_eq_getElem_of_lt {α : Type} {xs : List α}
    {i : Nat} (h : i < xs.length) : xs[i]? = some xs[i] := by
  simp [List.getElem?_eq_getElem h]

private theorem keyCacheDrop_take_step {α : Type} {xs : List α}
    {i len : Nat} (hi : i < len) (hle : len ≤ xs.length) :
    (xs.drop i).take (len - i) =
      xs[i] :: (xs.drop (i + 1)).take (len - (i + 1)) := by
  have hil : i < xs.length := Nat.lt_of_lt_of_le hi hle
  have hlen : len - i = (len - (i + 1)) + 1 := by omega
  rw [List.drop_eq_getElem_cons hil, hlen, List.take_succ_cons]

private theorem keyCachePrefixScanAux_eq_drop (stored requested : List UInt8)
    (i len : Nat) (hstored : len ≤ stored.length)
    (hrequested : len ≤ requested.length) :
    keyCachePrefixScanAux stored requested i len =
      decide ((stored.drop i).take (len - i) =
        (requested.drop i).take (len - i)) := by
  by_cases hlt : i < len
  · have hsi : i < stored.length := Nat.lt_of_lt_of_le hlt hstored
    have hri : i < requested.length := Nat.lt_of_lt_of_le hlt hrequested
    have hstep : keyCachePrefixScanAux stored requested i len =
        match stored[i]?, requested[i]? with
        | some a, some b =>
            if a = b then keyCachePrefixScanAux stored requested (i + 1) len
            else false
        | _, _ => false := by
      rw [keyCachePrefixScanAux.eq_1, if_pos hlt]
    rw [hstep]
    rw [keyCacheGetElem?_eq_getElem_of_lt hsi,
        keyCacheGetElem?_eq_getElem_of_lt hri]
    simp only
    by_cases heq : stored[i] = requested[i]
    · rw [if_pos heq]
      rw [keyCachePrefixScanAux_eq_drop stored requested (i + 1) len hstored hrequested]
      rw [keyCacheDrop_take_step hlt hstored,
          keyCacheDrop_take_step hlt hrequested]
      simp [heq]
    · rw [if_neg heq]
      rw [keyCacheDrop_take_step hlt hstored,
          keyCacheDrop_take_step hlt hrequested]
      simp [heq]
  · have hge : ¬ i < len := hlt
    have htake : (stored.drop i).take (len - i) = [] := by
      have hsub : len - i = 0 := by omega
      rw [hsub]
      simp
    have htake' : (requested.drop i).take (len - i) = [] := by
      have hsub : len - i = 0 := by omega
      rw [hsub]
      simp
    have hscan : keyCachePrefixScanAux stored requested i len = true := by
      rw [keyCachePrefixScanAux.eq_1, if_neg hge]
    rw [hscan, htake, htake']
    simp
termination_by len - i
decreasing_by omega

theorem keyCachePrefixScan_eq_take (stored requested : List UInt8) (len : Nat)
    (hstored : len ≤ stored.length) (hrequested : len ≤ requested.length) :
    keyCachePrefixScan stored requested len =
      decide (stored.take len = requested.take len) := by
  unfold keyCachePrefixScan
  have h := keyCachePrefixScanAux_eq_drop stored requested 0 len hstored hrequested
  simpa using h

theorem keyCachePrefixMatches_eq_take
    (stored requested : List UInt8) (len : Nat)
    (hstored : len ≤ stored.length) (hrequested : len ≤ requested.length) :
    keyCachePrefixMatches stored requested len =
      decide (stored.take len = requested.take len) := by
  unfold keyCachePrefixMatches
  exact keyCachePrefixScan_eq_take stored requested len hstored hrequested

theorem keyCachePrefixMatches_eq_true_iff
    (stored requested : List UInt8) (len : Nat)
    (hstored : len ≤ stored.length) (hrequested : len ≤ requested.length) :
    (keyCachePrefixMatches stored requested len = true) ↔
      stored.take len = requested.take len := by
  rw [keyCachePrefixMatches_eq_take stored requested len hstored hrequested]
  simp

/-! ## Validity invariant and initial state -/

structure KeyCacheValid (S : Singletons) (kc : GlobalKeyCache)
    (inv : Invocation) : Prop where
  single_len : kc.single.length = keyCacheSingleLen
  table_len : kc.table.length = keyCacheSlots
  slot_len : ∀ s ∈ kc.table, s.len ≤ keyCacheMaxLen
  bytes_len : ∀ s ∈ kc.table, s.bytes.length = keyCacheMaxLen
  hash_bound : ∀ s ∈ kc.table, s.hash < 2 ^ 32
  misses_bound : kc.misses ≤ keyCacheMissBudget
  miss_disable : keyCacheMissBudget ≤ kc.misses → kc.enabled = false
  torn_down_disabled : kc.tornDown = true → kc.enabled = false
  owned_bound : ∀ o, kc.ids.occurs o ≤ inv.owned.occurs o
  err_disjoint : ∀ o ∈ kc.ids, o ∉ inv.errRefs
  live : ∀ o ∈ kc.ids, inv.heap.live o = true
  multi_safe : Invocation.MultiSafe S inv

private theorem initialKeyCache_ids : initialKeyCache.ids = [] := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
    initialKeyCache
  rw [keyCacheReplicateNoneFilterMap, keyCacheReplicateNoneSlotFilterMap]
  simp

theorem initialKeyCache_valid (S : Singletons) {inv : Invocation}
    (hsafe : Invocation.MultiSafe S inv) :
    KeyCacheValid S initialKeyCache inv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsafe⟩
  · show (List.replicate keyCacheSingleLen none).length = keyCacheSingleLen
    exact keyCacheReplicateLength keyCacheSingleLen none
  · show (List.replicate keyCacheSlots emptyKeyCacheSlot).length = keyCacheSlots
    exact keyCacheReplicateLength keyCacheSlots emptyKeyCacheSlot
  · intro s hs
    simp only [initialKeyCache, List.mem_replicate] at hs
    rw [hs.2]
    simp [emptyKeyCacheSlot, keyCacheMaxLen]
  · intro s hs
    simp only [initialKeyCache, List.mem_replicate] at hs
    rw [hs.2]
    simp [emptyKeyCacheSlot, keyCacheMaxLen]
  · intro s hs
    simp only [initialKeyCache, List.mem_replicate] at hs
    rw [hs.2]
    simp [emptyKeyCacheSlot]
  · show (0 : Nat) ≤ keyCacheMissBudget
    decide
  · intro h
    simp [initialKeyCache, keyCacheMissBudget] at h
  · intro h
    simp [initialKeyCache] at h
  · intro o
    rw [initialKeyCache_ids]
    simp [List.occurs]
  · intro o ho
    rw [initialKeyCache_ids] at ho
    cases ho
  · intro o ho
    rw [initialKeyCache_ids] at ho
    cases ho

/-! ## `keyCacheBegin` -/

def keyCacheBegin (kc : GlobalKeyCache) (docLen : Nat) : GlobalKeyCache :=
  if kc.tornDown then
    { kc with enabled := false, misses := 0 }
  else
    { kc with enabled := decide (docLen ≤ keyCacheDocLimit), misses := 0 }

theorem keyCacheBegin_contract {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} (hv : KeyCacheValid S kc inv) (docLen : Nat) :
    let out := keyCacheBegin kc docLen
    KeyCacheValid S out inv ∧
      out.single = kc.single ∧ out.table = kc.table ∧
      out.ids = kc.ids ∧ out.tornDown = kc.tornDown ∧
      out.misses = 0 ∧
      (kc.tornDown = true → out.enabled = false) ∧
      (kc.tornDown = false →
        out.enabled = decide (docLen ≤ keyCacheDocLimit)) := by
  dsimp only
  by_cases htd : kc.tornDown = true
  · have hout : keyCacheBegin kc docLen =
        { kc with enabled := false, misses := 0 } := by
      unfold keyCacheBegin
      rw [if_pos htd]
    rw [hout]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len,
        hv.hash_bound, ?_, ?_, ?_, ?_, ?_, ?_, hv.multi_safe⟩
      · show (0 : Nat) ≤ keyCacheMissBudget
        decide
      · intro _
        rfl
      · intro _
        rfl
      · intro o
        exact hv.owned_bound o
      · intro o ho
        exact hv.err_disjoint o ho
      · intro o ho
        exact hv.live o ho
    · intro _
      rfl
    · intro hfalse
      rw [htd] at hfalse
      cases hfalse
  · have htdf : kc.tornDown = false := by
      cases h : kc.tornDown <;> simp_all
    have hout : keyCacheBegin kc docLen =
        { kc with enabled := decide (docLen ≤ keyCacheDocLimit), misses := 0 } := by
      unfold keyCacheBegin
      rw [if_neg htd]
    rw [hout]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len,
        hv.hash_bound, ?_, ?_, ?_, ?_, ?_, ?_, hv.multi_safe⟩
      · show (0 : Nat) ≤ keyCacheMissBudget
        decide
      · intro h
        change keyCacheMissBudget ≤ 0 at h
        unfold keyCacheMissBudget at h
        omega
      · intro h
        rw [htdf] at h
        cases h
      · intro o
        exact hv.owned_bound o
      · intro o ho
        exact hv.err_disjoint o ho
      · intro o ho
        exact hv.live o ho
    · intro htrue
      rw [htdf] at htrue
      cases htrue
    · intro _
      rfl

/-! ## Miss update and lookup -/

def recordKeyCacheMiss (kc : GlobalKeyCache) : GlobalKeyCache :=
  let m := kc.misses + 1
  { kc with misses := m,
            enabled := if keyCacheMissBudget ≤ m then false else kc.enabled }

theorem recordKeyCacheMiss_misses (kc : GlobalKeyCache) :
    (recordKeyCacheMiss kc).misses = kc.misses + 1 := rfl

theorem recordKeyCacheMiss_disabled {kc : GlobalKeyCache}
    (h : keyCacheMissBudget ≤ kc.misses + 1) :
    (recordKeyCacheMiss kc).enabled = false := by
  unfold recordKeyCacheMiss
  simp [h]

private theorem keyCacheZeroMisses_valid {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} (hv : KeyCacheValid S kc inv) :
    KeyCacheValid S { kc with misses := 0 } inv := by
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len, hv.hash_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, hv.multi_safe⟩
  · show (0 : Nat) ≤ keyCacheMissBudget
    decide
  · intro h
    change keyCacheMissBudget ≤ 0 at h
    unfold keyCacheMissBudget at h
    omega
  · intro h
    exact hv.torn_down_disabled h
  · intro o
    exact hv.owned_bound o
  · intro o ho
    exact hv.err_disjoint o ho
  · intro o ho
    exact hv.live o ho

private theorem recordKeyCacheMiss_valid {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} (hv : KeyCacheValid S kc inv) (hen : kc.enabled = true) :
    KeyCacheValid S (recordKeyCacheMiss kc) inv := by
  have hlt : kc.misses < keyCacheMissBudget := by
    by_cases h : kc.misses < keyCacheMissBudget
    · exact h
    · have hle : keyCacheMissBudget ≤ kc.misses := Nat.le_of_not_lt h
      have hd := hv.miss_disable hle
      rw [hen] at hd
      cases hd
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len, hv.hash_bound,
    ?_, ?_, ?_, hv.owned_bound, hv.err_disjoint, hv.live,
    hv.multi_safe⟩
  · rw [recordKeyCacheMiss_misses]
    omega
  · intro h
    have hb : keyCacheMissBudget ≤ kc.misses + 1 := by
      rw [← recordKeyCacheMiss_misses kc]
      exact h
    exact recordKeyCacheMiss_disabled hb
  · intro h
    have he := hv.torn_down_disabled h
    unfold recordKeyCacheMiss
    simp [he]

def keyCacheLookupTable (kc : GlobalKeyCache) (bytes : List UInt8)
    (len : Nat) : Option ObjId × GlobalKeyCache :=
  let h := keyCacheHash bytes len
  let slot := keyCacheTableCandidate kc bytes len
  match slot.obj with
  | none => (none, recordKeyCacheMiss kc)
  | some obj =>
      if slot.hash = h ∧ slot.len = len ∧
          keyCachePrefixMatches slot.bytes bytes len = true then
        (some obj, { kc with misses := 0 })
      else (none, recordKeyCacheMiss kc)

def keyCacheLookup (kc : GlobalKeyCache) (bytes : List UInt8) (len : Nat) :
    Option ObjId × GlobalKeyCache :=
  if kc.enabled = false ∨ keyCacheMaxLen < len then (none, kc)
  else
    match len, bytes with
    | 1, b :: _ =>
        if b.toNat < 128 then
          match kc.single.getD b.toNat none with
          | some obj => (some obj, { kc with misses := 0 })
          | none => (none, recordKeyCacheMiss kc)
        else keyCacheLookupTable kc bytes len
    | _, _ => keyCacheLookupTable kc bytes len

private theorem single_getD_some_mem_singleIds (xs : List (Option ObjId)) :
    ∀ (b : Nat) (obj : ObjId), xs.getD b none = some obj →
      obj ∈ xs.filterMap id := by
  induction xs with
  | nil =>
      intro b obj h
      simp [List.getD] at h
  | cons x rest ih =>
      intro b obj h
      cases b with
      | zero =>
          simp [List.getD] at h
          have hx : x = some obj := h
          rw [hx]
          simp [List.filterMap]
      | succ n =>
          have h' : rest.getD n none = some obj := by
            simpa [List.getD] using h
          have hmem := ih n obj h'
          cases x with
          | none =>
              have hf : List.filterMap id (none :: rest) = rest.filterMap id := rfl
              rw [hf]
              exact hmem
          | some y =>
              have hf : List.filterMap id (some y :: rest) =
                  y :: rest.filterMap id := rfl
              rw [hf]
              exact List.mem_cons_of_mem y hmem

private theorem single_getD_some_mem_ids {kc : GlobalKeyCache} {b : Nat}
    {obj : ObjId} (h : kc.single.getD b none = some obj) :
    obj ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
  exact List.mem_append.mpr
    (Or.inr (single_getD_some_mem_singleIds kc.single b obj h))

private theorem tableCandidate_obj_some_mem_ids {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (htable : kc.table.length = keyCacheSlots)
    (h : (keyCacheTableCandidate kc bytes len).obj = some obj) :
    obj ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
  apply List.mem_append.mpr
  apply Or.inl
  rw [List.mem_filterMap]
  refine ⟨keyCacheTableCandidate kc bytes len,
    keyCacheTableCandidate_mem htable, ?_⟩
  simp [KeyCacheSlot.objId, h]

private theorem keyCacheLookupTable_none (kc : GlobalKeyCache)
    (bytes : List UInt8) (len : Nat)
    (h : (keyCacheTableCandidate kc bytes len).obj = none) :
    keyCacheLookupTable kc bytes len = (none, recordKeyCacheMiss kc) := by
  unfold keyCacheLookupTable
  dsimp only
  rw [h]

private theorem keyCacheLookupTable_some (kc : GlobalKeyCache)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (h : (keyCacheTableCandidate kc bytes len).obj = some obj) :
    keyCacheLookupTable kc bytes len =
      (if (keyCacheTableCandidate kc bytes len).hash = keyCacheHash bytes len ∧
          (keyCacheTableCandidate kc bytes len).len = len ∧
          keyCachePrefixMatches (keyCacheTableCandidate kc bytes len).bytes
            bytes len = true then
        (some obj, { kc with misses := 0 })
       else (none, recordKeyCacheMiss kc)) := by
  unfold keyCacheLookupTable
  dsimp only
  rw [h]

private theorem keyCacheLookup_eq_table (kc : GlobalKeyCache)
    (bytes : List UInt8) (len : Nat)
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128)) :
    keyCacheLookup kc bytes len = keyCacheLookupTable kc bytes len := by
  unfold keyCacheLookup
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < len) := by
    intro hg
    rcases hg with hg | hg
    · rw [hen] at hg
      cases hg
    · omega
  rw [if_neg hgate]
  cases len with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          cases bytes with
          | nil => rfl
          | cons b rest =>
              have hb : ¬ b.toNat < 128 := by
                intro hb
                exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
              simp [hb]
      | succ m => rfl

theorem keyCacheLookup_single_hit {kc : GlobalKeyCache}
    {bytes : List UInt8} {b : UInt8} {rest : List UInt8} {obj : ObjId}
    (hen : kc.enabled = true) (hbytes : bytes = b :: rest)
    (hb : b.toNat < 128)
    (hslot : kc.single.getD b.toNat none = some obj) :
    keyCacheLookup kc bytes 1 = (some obj, { kc with misses := 0 }) := by
  unfold keyCacheLookup
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < 1) := by
    simp [hen, keyCacheMaxLen]
  rw [if_neg hgate, hbytes]
  have hslot' : kc.single[b.toNat]?.getD none = some obj := by
    simpa [List.getD_eq_getElem?_getD] using hslot
  simp [hb, hslot']

theorem keyCacheLookup_single_miss {kc : GlobalKeyCache}
    {bytes : List UInt8} {b : UInt8} {rest : List UInt8}
    (hen : kc.enabled = true) (hbytes : bytes = b :: rest)
    (hb : b.toNat < 128)
    (hslot : kc.single.getD b.toNat none = none) :
    keyCacheLookup kc bytes 1 = (none, recordKeyCacheMiss kc) := by
  unfold keyCacheLookup
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < 1) := by
    simp [hen, keyCacheMaxLen]
  rw [if_neg hgate, hbytes]
  have hslot' : kc.single[b.toNat]?.getD none = none := by
    simpa [List.getD_eq_getElem?_getD] using hslot
  simp [hb, hslot']

theorem keyCacheLookup_table_hit {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128))
    (hslotObj : (keyCacheTableCandidate kc bytes len).obj = some obj)
    (hslotHash : (keyCacheTableCandidate kc bytes len).hash =
      keyCacheHash bytes len)
    (hslotLen : (keyCacheTableCandidate kc bytes len).len = len)
    (hprefix : keyCachePrefixMatches
        (keyCacheTableCandidate kc bytes len).bytes bytes len = true) :
    keyCacheLookup kc bytes len = (some obj, { kc with misses := 0 }) := by
  rw [keyCacheLookup_eq_table kc bytes len hen hlenMax hnotSingle]
  rw [keyCacheLookupTable_some kc bytes len obj hslotObj]
  rw [if_pos ⟨hslotHash, hslotLen, hprefix⟩]

theorem keyCacheLookup_table_miss {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128))
    (hmiss : (keyCacheTableCandidate kc bytes len).obj = none ∨
      ¬ ((keyCacheTableCandidate kc bytes len).hash =
          keyCacheHash bytes len ∧
        (keyCacheTableCandidate kc bytes len).len = len ∧
        keyCachePrefixMatches
          (keyCacheTableCandidate kc bytes len).bytes bytes len = true)) :
    keyCacheLookup kc bytes len = (none, recordKeyCacheMiss kc) := by
  rw [keyCacheLookup_eq_table kc bytes len hen hlenMax hnotSingle]
  cases hobj : (keyCacheTableCandidate kc bytes len).obj with
  | none =>
      exact keyCacheLookupTable_none kc bytes len hobj
  | some obj =>
      have hcond : ¬ ((keyCacheTableCandidate kc bytes len).hash =
          keyCacheHash bytes len ∧
        (keyCacheTableCandidate kc bytes len).len = len ∧
        keyCachePrefixMatches
          (keyCacheTableCandidate kc bytes len).bytes bytes len = true) := by
        rcases hmiss with hnone | hnot
        · rw [hobj] at hnone
          cases hnone
        · exact hnot
      rw [keyCacheLookupTable_some kc bytes len obj hobj, if_neg hcond]

theorem keyCacheLookup_contract {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length) :
    let out := keyCacheLookup kc bytes len
    KeyCacheValid S out.2 inv ∧ Invocation.MultiSafe S inv ∧
      out.2.single = kc.single ∧ out.2.table = kc.table ∧
      out.2.ids = kc.ids ∧ out.2.tornDown = kc.tornDown ∧
      (kc.enabled = false ∨ keyCacheMaxLen < len → out = (none, kc)) ∧
      (kc.enabled = true → len ≤ keyCacheMaxLen →
        ((∀ obj, out.1 = some obj →
            obj ∈ kc.ids ∧ out.2.misses = 0 ∧
              out.2.enabled = kc.enabled) ∧
         (out.1 = none →
            out.2 = recordKeyCacheMiss kc ∧
            out.2.misses = kc.misses + 1 ∧
            (keyCacheMissBudget ≤ out.2.misses →
              out.2.enabled = false)))) := by
  dsimp only
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · have hout : keyCacheLookup kc bytes len = (none, kc) := by
      unfold keyCacheLookup
      rw [if_pos hgate]
    rw [hout]
    refine ⟨hv, hv.multi_safe, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro _
      rfl
    · intro hen hlenMax
      rcases hgate with hg | hg
      · rw [hen] at hg
        cases hg
      · omega
  · have hen : kc.enabled = true := by
      cases h : kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun h => hgate (Or.inr h)
      omega
    by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128
    · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
      cases hslot : kc.single.getD b.toNat none with
      | some obj =>
          have hout := keyCacheLookup_single_hit (kc := kc)
            (bytes := b :: rest) (b := b) (rest := rest) (obj := obj)
            hen rfl hb hslot
          rw [hout]
          refine ⟨keyCacheZeroMisses_valid hv, hv.multi_safe, rfl, rfl, rfl, rfl,
            ?_, ?_⟩
          · intro hg
            rcases hg with hg | hg
            · rw [hen] at hg
              cases hg
            · omega
          · intro _ _
            refine ⟨?_, ?_⟩
            · intro obj' hsome
              injection hsome with hobj
              subst hobj
              exact ⟨single_getD_some_mem_ids hslot, rfl, rfl⟩
            · intro hnone
              simp at hnone
      | none =>
          have hout := keyCacheLookup_single_miss (kc := kc)
            (bytes := b :: rest) (b := b) (rest := rest)
            hen rfl hb hslot
          rw [hout]
          refine ⟨recordKeyCacheMiss_valid hv hen, hv.multi_safe, rfl, rfl, rfl, rfl,
            ?_, ?_⟩
          · intro hg
            rcases hg with hg | hg
            · rw [hen] at hg
              cases hg
            · omega
          · intro _ _
            refine ⟨?_, ?_⟩
            · intro obj' hsome
              simp at hsome
            · intro _
              refine ⟨rfl, recordKeyCacheMiss_misses kc, ?_⟩
              intro hb
              exact recordKeyCacheMiss_disabled (by
                rw [← recordKeyCacheMiss_misses kc]
                exact hb)
    · cases hobj : (keyCacheTableCandidate kc bytes len).obj with
      | none =>
          have hout : keyCacheLookup kc bytes len =
              (none, recordKeyCacheMiss kc) := by
            rw [keyCacheLookup_eq_table kc bytes len hen hlenMax hsingle,
              keyCacheLookupTable_none kc bytes len hobj]
          rw [hout]
          refine ⟨recordKeyCacheMiss_valid hv hen, hv.multi_safe, rfl, rfl, rfl, rfl,
            ?_, ?_⟩
          · intro hg
            rcases hg with hg | hg
            · rw [hen] at hg
              cases hg
            · omega
          · intro _ _
            refine ⟨?_, ?_⟩
            · intro obj' hsome
              simp at hsome
            · intro _
              refine ⟨rfl, recordKeyCacheMiss_misses kc, ?_⟩
              intro hb
              exact recordKeyCacheMiss_disabled (by
                rw [← recordKeyCacheMiss_misses kc]
                exact hb)
      | some obj =>
          by_cases hcond : (keyCacheTableCandidate kc bytes len).hash =
              keyCacheHash bytes len ∧
              (keyCacheTableCandidate kc bytes len).len = len ∧
              keyCachePrefixMatches
                (keyCacheTableCandidate kc bytes len).bytes bytes len = true
          · have hout : keyCacheLookup kc bytes len =
                (some obj, { kc with misses := 0 }) := by
              rw [keyCacheLookup_eq_table kc bytes len hen hlenMax hsingle,
                keyCacheLookupTable_some kc bytes len obj hobj, if_pos hcond]
            rw [hout]
            refine ⟨keyCacheZeroMisses_valid hv, hv.multi_safe, rfl, rfl, rfl, rfl,
              ?_, ?_⟩
            · intro hg
              rcases hg with hg | hg
              · rw [hen] at hg
                cases hg
              · omega
            · intro _ _
              refine ⟨?_, ?_⟩
              · intro obj' hsome
                injection hsome with hobj'
                subst hobj'
                exact ⟨tableCandidate_obj_some_mem_ids hv.table_len hobj, rfl, rfl⟩
              · intro hnone
                simp at hnone
          · have hout : keyCacheLookup kc bytes len =
                (none, recordKeyCacheMiss kc) := by
              rw [keyCacheLookup_eq_table kc bytes len hen hlenMax hsingle,
                keyCacheLookupTable_some kc bytes len obj hobj, if_neg hcond]
            rw [hout]
            refine ⟨recordKeyCacheMiss_valid hv hen, hv.multi_safe, rfl, rfl, rfl, rfl,
              ?_, ?_⟩
            · intro hg
              rcases hg with hg | hg
              · rw [hen] at hg
                cases hg
              · omega
            · intro _ _
              refine ⟨?_, ?_⟩
              · intro obj' hsome
                simp at hsome
              · intro _
                refine ⟨rfl, recordKeyCacheMiss_misses kc, ?_⟩
                intro hb
                exact recordKeyCacheMiss_disabled (by
                  rw [← recordKeyCacheMiss_misses kc]
                  exact hb)

/-! ## Store helper lemmas -/

private theorem keyCache_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem keyCache_toList_some_occurs (a o : ObjId) :
    ((some a).toList).occurs o = if o = a then 1 else 0 := by
  change ([a] : List ObjId).occurs o = _
  rw [List.occurs_cons a [] o, List.occurs]
  by_cases h : o = a
  · subst h
    simp
  · have h' : ¬ a = o := fun hh => h hh.symm
    simp [if_neg h, if_neg h']

private theorem keyCache_ite_eq_swap (a b : ObjId) :
    (if a = b then (1 : Nat) else 0) = (if b = a then 1 else 0) := by
  by_cases h : a = b
  · subst h
    simp
  · have h' : ¬ b = a := fun hh => h hh.symm
    simp [if_neg h, if_neg h']

private theorem keyCache_mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hmem : o ∈ l
  · exact hmem
  · have hz := List.occurs_eq_zero_of_not_mem hmem
    omega

private theorem keyCache_retainCached_owned_occurs {s : Invocation} {k o : ObjId}
    (hlive : s.heap.live k = true) :
    (s.retainCachedModel k).owned.occurs o =
      s.owned.occurs o + (if o = k then 1 else 0) := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none =>
      have hlive' : s.heap.live k = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hlive'] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega
      · simp only [himm, if_false]
        change (s.acquire k).owned.occurs o = _
        unfold Invocation.acquire
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega

private theorem keyCache_retainCached_err (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true <;> simp [himm, Invocation.acquire]

private theorem keyCache_retainCached_mem_owned {s : Invocation} {o x : ObjId}
    (hx : x ∈ s.owned) : x ∈ (s.retainCachedModel o).owned := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => exact hx
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        exact List.mem_cons_of_mem o hx
      · simp only [himm, if_false]
        unfold Invocation.acquire
        exact List.mem_cons_of_mem o hx

private theorem keyCache_retainCached_live (s : Invocation) (o x : ObjId) :
    (s.retainCachedModel o).heap.live x = s.heap.live x := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp [himm, Invocation.acquire, Heap.live_incRef]

private theorem keyCache_releaseOne_owned_occurs (s : Invocation) (a o : ObjId)
    (ha : a ∈ s.owned) :
    (s.releaseOne a).owned.occurs o =
      s.owned.occurs o - (if a = o then 1 else 0) := by
  change (s.owned.removeFirstOwned a).occurs o = _
  by_cases h : a = o
  · subst h
    simp [List.occurs_removeFirstOwned ha]
  · have hne : o ≠ a := fun hh => h hh.symm
    rw [List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := a) (x := o) hne]
    simp [h]

private theorem keyCache_single_update_ids_occurs {kc : GlobalKeyCache}
    {b : Nat} {obj o : ObjId}
    (hlen : kc.single.length = keyCacheSingleLen) (hb : b < keyCacheSingleLen) :
    (keyCacheSetSingle kc b obj).ids.occurs o =
      kc.ids.occurs o - (kc.single.getD b none).toList.occurs o
        + (if o = obj then 1 else 0) := by
  have hbi : b < kc.single.length := by rw [hlen]; exact hb
  have hset := occurs_filterMap_setAt (f := id) (d := (none : Option ObjId))
    (xs := kc.single) (i := b) (v := some obj) (o := o) hbi
  have hset' : ((keyCacheSetAt kc.single b (some obj)).filterMap id).occurs o =
      (kc.single.filterMap id).occurs o -
        (kc.single.getD b none).toList.occurs o +
        ((some obj).toList).occurs o := hset
  have hnew := keyCache_toList_some_occurs obj o
  simp only [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
    GlobalKeyCache.singleIds, keyCacheSetSingle] at hset' ⊢
  rw [keyCache_occurs_append, keyCache_occurs_append, hset', hnew]
  have hle := toList_occurs_filterMap_getD_le (f := id)
    (d := (none : Option ObjId)) (xs := kc.single) (i := b) (o := o) hbi
  have hle' : (kc.single.getD b none).toList.occurs o ≤
      (kc.single.filterMap id).occurs o := by simpa using hle
  clear hset hle
  omega

private theorem keyCache_mem_filterMap_id_iff {xs : List (Option ObjId)}
    {x : ObjId} : x ∈ xs.filterMap id ↔ some x ∈ xs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hfa⟩
    cases a with
    | none => simp at hfa
    | some y =>
        simp at hfa
        subst hfa
        exact ha
  · intro hx
    exact ⟨some x, hx, rfl⟩

private theorem keyCache_mem_single_update_ids {kc : GlobalKeyCache}
    {b : Nat} {obj x : ObjId}
    (h : x ∈ (keyCacheSetSingle kc b obj).ids) : x = obj ∨ x ∈ kc.ids := by
  unfold GlobalKeyCache.ids at h
  rw [List.mem_append] at h
  rcases h with htable | hsingle
  · exact Or.inr (by
      unfold GlobalKeyCache.ids
      exact List.mem_append.mpr (Or.inl htable))
  · simp only [keyCacheSetSingle, GlobalKeyCache.singleIds] at hsingle
    rw [keyCache_mem_filterMap_id_iff] at hsingle
    rcases keyCacheSetAt_mem hsingle with hsome | hmem
    · left
      exact Option.some.inj hsome
    · right
      unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
      apply List.mem_append.mpr
      apply Or.inr
      rw [keyCache_mem_filterMap_id_iff]
      exact hmem

private theorem keyCache_mem_filterMap_setAt {α : Type} (f : α → Option ObjId)
    {xs : List α} {i : Nat} {v : α} {o : ObjId}
    (h : o ∈ (keyCacheSetAt xs i v).filterMap f) :
    o ∈ (f v).toList ∨ o ∈ xs.filterMap f := by
  rw [List.mem_filterMap] at h
  rcases h with ⟨a, ha, hfa⟩
  rcases keyCacheSetAt_mem ha with rfl | hmem
  · left
    simp [hfa]
  · right
    rw [List.mem_filterMap]
    exact ⟨a, hmem, hfa⟩

private theorem keyCache_table_update_ids_occurs {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj o : ObjId}
    (htable : kc.table.length = keyCacheSlots) :
    (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs o =
      kc.ids.occurs o -
          (keyCacheTableCandidate kc bytes len).obj.toList.occurs o
        + (if o = obj then 1 else 0) := by
  have hidx := keyCacheTableCandidate_index_lt (kc := kc) (bytes := bytes)
    (len := len) htable
  let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
  let slot := keyCacheTableSlot kc idx
  let newSlot : KeyCacheSlot :=
    { obj := some obj, len := len, hash := keyCacheHash bytes len,
      bytes := bytes.take len ++ slot.bytes.drop len }
  have hset := occurs_filterMap_setAt (f := KeyCacheSlot.objId)
    (d := emptyKeyCacheSlot) (xs := kc.table) (i := idx)
    (v := newSlot) (o := o) hidx
  have hnew : ((KeyCacheSlot.objId newSlot).toList).occurs o =
      if o = obj then 1 else 0 := by
    simpa [KeyCacheSlot.objId, newSlot] using keyCache_toList_some_occurs obj o
  have hold : ((KeyCacheSlot.objId
      (kc.table.getD idx emptyKeyCacheSlot)).toList).occurs o =
      (keyCacheTableCandidate kc bytes len).obj.toList.occurs o := rfl
  have hgoal : (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs o =
      ((keyCacheSetAt kc.table idx newSlot).filterMap KeyCacheSlot.objId ++
        kc.single.filterMap id).occurs o := rfl
  have hright : kc.ids.occurs o =
      (kc.table.filterMap KeyCacheSlot.objId ++
        kc.single.filterMap id).occurs o := rfl
  rw [hgoal, hright, keyCache_occurs_append, keyCache_occurs_append,
    hset, hnew, hold]
  have hle := toList_occurs_filterMap_getD_le (f := KeyCacheSlot.objId)
    (d := emptyKeyCacheSlot) (xs := kc.table) (i := idx) (o := o) hidx
  have hle' : ((KeyCacheSlot.objId
      (kc.table.getD idx emptyKeyCacheSlot)).toList).occurs o ≤
      (kc.table.filterMap KeyCacheSlot.objId).occurs o := hle
  clear hset
  omega

private theorem keyCache_mem_table_update_ids {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj x : ObjId}
    (h : x ∈ (keyCacheStoreTableUpdate kc bytes len obj).ids) :
    x = obj ∨ x ∈ kc.ids := by
  unfold GlobalKeyCache.ids at h
  rw [List.mem_append] at h
  rcases h with htable | hsingle
  · unfold keyCacheStoreTableUpdate at htable
    dsimp only at htable
    unfold keyCacheSetTableSlot at htable
    simp only [GlobalKeyCache.tableIds] at htable
    rcases keyCache_mem_filterMap_setAt KeyCacheSlot.objId htable with hv | hold
    · left
      have hsome : (KeyCacheSlot.objId
          { obj := some obj, len := len, hash := keyCacheHash bytes len,
            bytes := bytes.take len ++
              (keyCacheTableSlot kc (keyCacheSlotOfHash (keyCacheHash bytes len))).bytes.drop len }) = some x := by
        -- membership in (some obj).toList
        simpa [List.mem_filterMap] using hv
      simp [KeyCacheSlot.objId] at hsome
      exact hsome.symm
    · right
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
      exact List.mem_append.mpr (Or.inl hold)
  · right
    unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
    exact List.mem_append.mpr (Or.inr hsingle)

private def keyCacheAfterStore (inv : Invocation) (obj : ObjId)
    (old : Option ObjId) : Invocation :=
  match old with
  | some o => (inv.retainCachedModel obj).releaseOne o
  | none => inv.retainCachedModel obj

private def keyCacheOldOccurs (old : Option ObjId) (x : ObjId) : Nat :=
  match old with
  | some o => if x = o then 1 else 0
  | none => 0

private theorem keyCache_option_toList_occurs (old : Option ObjId) (x : ObjId) :
    old.toList.occurs x = keyCacheOldOccurs old x := by
  cases old with
  | none => simp [keyCacheOldOccurs, List.occurs]
  | some o => exact keyCache_toList_some_occurs o x

private theorem keyCache_owned_bound_step {kc : GlobalKeyCache}
    {inv : Invocation} {old : Option ObjId} {obj x : ObjId}
    {lhsNew rhsNew : Nat}
    (hbound : ∀ y, kc.ids.occurs y ≤ inv.owned.occurs y)
    (hnotObj : ∀ o, old = some o → o ≠ obj)
    (hpos : ∀ o, old = some o → 1 ≤ kc.ids.occurs o)
    (hnewL : lhsNew = kc.ids.occurs x - old.toList.occurs x
      + (if x = obj then 1 else 0))
    (hnewR : rhsNew = inv.owned.occurs x + (if x = obj then 1 else 0) -
      keyCacheOldOccurs old x) :
    lhsNew ≤ rhsNew := by
  have hb := hbound x
  rw [keyCache_option_toList_occurs] at hnewL
  cases old with
  | none =>
      simp [keyCacheOldOccurs] at hnewL hnewR
      rw [hnewL, hnewR]
      omega
  | some o =>
      have hoo : o ≠ obj := hnotObj o rfl
      have hp := hpos o rfl
      simp only [keyCacheOldOccurs] at hnewL hnewR
      by_cases hxo : x = o
      · subst x
        have hif : (if o = obj then (1 : Nat) else 0) = 0 := by simp [hoo]
        rw [hif] at hnewL hnewR
        simp at hnewL hnewR
        omega
      · have hif : (if x = o then (1 : Nat) else 0) = 0 := by simp [hxo]
        rw [hif] at hnewL hnewR
        simp at hnewL hnewR
        omega

private theorem keyCache_retain_release_safe {S : Singletons} {inv : Invocation}
    {old : Option ObjId} {obj : ObjId}
    (hsafe : Invocation.MultiSafe S inv) (hlive : inv.heap.live obj = true)
    (hnotObj : old ≠ some obj)
    (hmem : ∀ o, old = some o → o ∈ inv.owned)
    (herr : ∀ o, old = some o → o ∉ inv.errRefs) :
    Invocation.MultiSafe S (keyCacheAfterStore inv obj old) ∧
    ∀ x, (keyCacheAfterStore inv obj old).owned.occurs x =
      inv.owned.occurs x + (if x = obj then 1 else 0) -
        keyCacheOldOccurs old x := by
  have hret := retainCachedModel_multiSafe hsafe hlive
  cases old with
  | none =>
      refine ⟨?_, ?_⟩
      · simpa [keyCacheAfterStore] using hret.1
      · intro x
        simp only [keyCacheAfterStore]
        rw [keyCache_retainCached_owned_occurs hlive]
        simp [keyCacheOldOccurs]
  | some o =>
      have ho_ne : o ≠ obj := by
        intro h
        apply hnotObj
        rw [h]
      have hmemO := hmem o rfl
      have hmem1 := keyCache_retainCached_mem_owned (s := inv) (o := obj) hmemO
      have herrO := herr o rfl
      have herr1 : o ∉ (inv.retainCachedModel obj).errRefs := by
        unfold Invocation.errRefs at herrO ⊢
        rw [keyCache_retainCached_err]
        exact herrO
      have hrel := Invocation.releaseOne_multiSafe hret.1 hmem1 herr1
      refine ⟨?_, ?_⟩
      · simpa [keyCacheAfterStore] using hrel
      · intro x
        have hocc := keyCache_retainCached_owned_occurs
          (s := inv) (k := obj) (o := x) hlive
        have hrelOcc := keyCache_releaseOne_owned_occurs
          (s := inv.retainCachedModel obj) o x hmem1
        simp only [keyCacheAfterStore]
        rw [hrelOcc, hocc, keyCache_ite_eq_swap o x]
        simp [keyCacheOldOccurs]

/-! ## Store definitions -/

def keyCacheStoreTable (kc : GlobalKeyCache) (inv : Invocation)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    GlobalKeyCache × Invocation :=
  let slot := keyCacheTableCandidate kc bytes len
  let old := slot.obj
  if old = some obj then (kc, inv)
  else
    let inv1 := inv.retainCachedModel obj
    let newSlot : KeyCacheSlot :=
      { obj := some obj, len := len, hash := keyCacheHash bytes len,
        bytes := bytes.take len ++ slot.bytes.drop len }
    let kc1 := keyCacheSetTableSlot kc
      (keyCacheSlotOfHash (keyCacheHash bytes len)) newSlot
    let inv2 := match old with
      | some o => inv1.releaseOne o
      | none => inv1
    (kc1, inv2)

def keyCacheStore (kc : GlobalKeyCache) (inv : Invocation)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    GlobalKeyCache × Invocation :=
  if kc.enabled = false ∨ keyCacheMaxLen < len then (kc, inv)
  else
    match len, bytes with
    | 1, b :: _ =>
        if b.toNat < 128 then
          let old := kc.single.getD b.toNat none
          if old = some obj then (kc, inv)
          else
            let inv1 := inv.retainCachedModel obj
            let kc1 := keyCacheSetSingle kc b.toNat obj
            let inv2 := match old with
              | some o => inv1.releaseOne o
              | none => inv1
            (kc1, inv2)
        else keyCacheStoreTable kc inv bytes len obj
    | _, _ => keyCacheStoreTable kc inv bytes len obj

def KeyCacheStorePost (S : Singletons) (kc : GlobalKeyCache)
    (inv : Invocation) (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    Prop :=
  let out := keyCacheStore kc inv bytes len obj
  let old := keyCacheStoreOld kc bytes len
  KeyCacheValid S out.1 out.2 ∧ Invocation.MultiSafe S out.2 ∧
    out.1.enabled = kc.enabled ∧ out.1.misses = kc.misses ∧
    out.1.tornDown = kc.tornDown ∧
    out.1.single.length = keyCacheSingleLen ∧
    out.1.table.length = keyCacheSlots ∧
    (kc.enabled = false ∨ keyCacheMaxLen < len → out = (kc, inv)) ∧
    (kc.enabled = true → len ≤ keyCacheMaxLen →
      out.1.single.length = keyCacheSingleLen ∧
      out.1.table.length = keyCacheSlots ∧
      (old = some obj → out = (kc, inv)) ∧
      (old ≠ some obj →
        (∀ x, out.2.owned.occurs x =
          inv.owned.occurs x + (if x = obj then 1 else 0) -
            (match old with
             | some o => if x = o then 1 else 0
             | none => 0)) ∧
        (match old with
         | none => out.2 = inv.retainCachedModel obj
         | some o => out.2 =
             (inv.retainCachedModel obj).releaseOne o) ∧
        (match len, bytes with
         | 1, b :: _ =>
             if b.toNat < 128 then
               out.1 = keyCacheSetSingle kc b.toNat obj
             else out.1 = keyCacheStoreTableUpdate kc bytes len obj
         | _, _ => out.1 = keyCacheStoreTableUpdate kc bytes len obj)))

theorem keyCacheStore_gate {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv)
    (hgate : kc.enabled = false ∨ keyCacheMaxLen < len) :
    keyCacheStore kc inv bytes len obj = (kc, inv) := by
  unfold keyCacheStore
  rw [if_pos hgate]

theorem keyCacheStore_single_dedup {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {b : UInt8}
    {rest : List UInt8} {obj : ObjId}
    (hen : kc.enabled = true) (hbytes : bytes = b :: rest)
    (hb : b.toNat < 128)
    (hold : kc.single.getD b.toNat none = some obj) :
    keyCacheStore kc inv bytes 1 obj = (kc, inv) := by
  unfold keyCacheStore
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < 1) := by
    simp [hen, keyCacheMaxLen]
  rw [if_neg hgate, hbytes]
  have hold' : kc.single[b.toNat]?.getD none = some obj := by
    simpa [List.getD_eq_getElem?_getD] using hold
  simp [hb, hold']

private theorem keyCacheStoreOld_eq_table {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128)) :
    keyCacheStoreOld kc bytes len =
      (keyCacheTableCandidate kc bytes len).obj := by
  unfold keyCacheStoreOld
  cases len with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          cases bytes with
          | nil => rfl
          | cons b rest =>
              have hb : ¬ b.toNat < 128 := by
                intro hb
                exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
              simp [hb]
      | succ m => rfl

private theorem keyCacheStore_eq_table (kc : GlobalKeyCache) (inv : Invocation)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128)) :
    keyCacheStore kc inv bytes len obj =
      keyCacheStoreTable kc inv bytes len obj := by
  unfold keyCacheStore
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < len) := by
    intro hg
    rcases hg with hg | hg
    · rw [hen] at hg
      cases hg
    · omega
  rw [if_neg hgate]
  cases len with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          cases bytes with
          | nil => rfl
          | cons b rest =>
              have hb : ¬ b.toNat < 128 := by
                intro hb
                exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
              simp [hb]
      | succ m => rfl

theorem keyCacheStore_table_dedup {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128))
    (hold : (keyCacheTableCandidate kc bytes len).obj = some obj) :
    keyCacheStore kc inv bytes len obj = (kc, inv) := by
  rw [keyCacheStore_eq_table kc inv bytes len obj hen hlenMax hnotSingle]
  unfold keyCacheStoreTable
  dsimp only
  rw [hold]
  simp
private theorem keyCacheStore_single_valid {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {b : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hb : b < keyCacheSingleLen)
    (hlive : inv.heap.live obj = true) (herrObj : obj ∉ inv.errRefs)
    (hnotObj : kc.single.getD b none ≠ some obj) :
    KeyCacheValid S (keyCacheSetSingle kc b obj)
      (keyCacheAfterStore inv obj (kc.single.getD b none)) ∧
    Invocation.MultiSafe S
      (keyCacheAfterStore inv obj (kc.single.getD b none)) ∧
    ∀ x, (keyCacheAfterStore inv obj (kc.single.getD b none)).owned.occurs x =
      inv.owned.occurs x + (if x = obj then 1 else 0) -
        keyCacheOldOccurs (kc.single.getD b none) x := by
  let old := kc.single.getD b none
  have holdEq : old = kc.single.getD b none := rfl
  have hmemOld : ∀ o, old = some o → o ∈ inv.owned := by
    intro o ho
    have hget : kc.single.getD b none = some o := by rw [← holdEq]; exact ho
    have hid := single_getD_some_mem_ids (b := b) hget
    have hposId : 0 < kc.ids.occurs o := List.occurs_pos_of_mem hid
    have hbound := hv.owned_bound o
    exact keyCache_mem_of_occurs_pos (by omega)
  have herrOld : ∀ o, old = some o → o ∉ inv.errRefs := by
    intro o ho
    have hget : kc.single.getD b none = some o := by rw [← holdEq]; exact ho
    exact hv.err_disjoint o (single_getD_some_mem_ids (b := b) hget)
  have hnotOld : old ≠ some obj := by simpa [holdEq] using hnotObj
  have htr := keyCache_retain_release_safe (S := S) (inv := inv) (old := old)
    (obj := obj) hv.multi_safe hlive hnotOld hmemOld herrOld
  have hinv2_err : (keyCacheAfterStore inv obj old).err = inv.err := by
    cases hOld : old with
    | none => simp [keyCacheAfterStore, keyCache_retainCached_err]
    | some x => simp [keyCacheAfterStore, Invocation.releaseOne,
        keyCache_retainCached_err]
  have howned : ∀ x, (keyCacheSetSingle kc b obj).ids.occurs x ≤
      (keyCacheAfterStore inv obj old).owned.occurs x := by
    intro x
    have hL : (keyCacheSetSingle kc b obj).ids.occurs x =
        kc.ids.occurs x - old.toList.occurs x
          + (if x = obj then 1 else 0) := by
      have h := keyCache_single_update_ids_occurs (kc := kc) (b := b)
        (obj := obj) (o := x) hv.single_len hb
      simpa [holdEq] using h
    have hR : (keyCacheAfterStore inv obj old).owned.occurs x =
        inv.owned.occurs x + (if x = obj then 1 else 0) -
          keyCacheOldOccurs old x := htr.2 x
    exact keyCache_owned_bound_step (kc := kc) (inv := inv)
      (old := old) (obj := obj) (x := x)
      (lhsNew := (keyCacheSetSingle kc b obj).ids.occurs x)
      (rhsNew := (keyCacheAfterStore inv obj old).owned.occurs x)
      hv.owned_bound
      (by
        intro o ho hEq
        apply hnotOld
        rw [ho, hEq])
      (by
        intro o ho
        have hget : kc.single.getD b none = some o := by rw [← holdEq]; exact ho
        exact List.occurs_pos_of_mem
          (single_getD_some_mem_ids (b := b) hget))
      hL hR
  have hmemIds : ∀ x ∈ (keyCacheSetSingle kc b obj).ids,
      x = obj ∨ x ∈ kc.ids := by
    intro x hx
    exact keyCache_mem_single_update_ids hx
  have herr_disj : ∀ x ∈ (keyCacheSetSingle kc b obj).ids,
      x ∉ (keyCacheAfterStore inv obj old).errRefs := by
    intro x hx
    rcases hmemIds x hx with hxo | hxold
    · subst hxo
      unfold Invocation.errRefs
      rw [hinv2_err]
      unfold Invocation.errRefs at herrObj
      exact herrObj
    · have hxerr := hv.err_disjoint x hxold
      unfold Invocation.errRefs at hxerr ⊢
      rw [hinv2_err]
      exact hxerr
  have hliveNew : ∀ x ∈ (keyCacheSetSingle kc b obj).ids,
      (keyCacheAfterStore inv obj old).heap.live x = true := by
    intro x hx
    have hpos : 0 < (keyCacheSetSingle kc b obj).ids.occurs x :=
      List.occurs_pos_of_mem hx
    have hownpos : 0 < (keyCacheAfterStore inv obj old).owned.occurs x := by
      have := howned x
      omega
    have hmemOwn := keyCache_mem_of_occurs_pos hownpos
    exact List.all_eq_true.mp htr.1.2.2.1 x hmemOwn
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, howned, herr_disj, hliveNew, htr.1⟩,
    htr.1, ?_⟩
  · unfold keyCacheSetSingle
    rw [keyCacheSetAt_length, hv.single_len]
  · exact hv.table_len
  · intro s hs
    exact hv.slot_len s hs
  · intro s hs
    exact hv.bytes_len s hs
  · intro s hs
    exact hv.hash_bound s hs
  · exact hv.misses_bound
  · exact hv.miss_disable
  · exact hv.torn_down_disabled
  · exact htr.2

private theorem keyCacheTableUpdate_bytes_length {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation}
    {bytes : List UInt8} {len : Nat}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length)
    (hlenMax : len ≤ keyCacheMaxLen) :
    (bytes.take len ++ (keyCacheTableCandidate kc bytes len).bytes.drop len).length =
      keyCacheMaxLen := by
  have hmem := keyCacheTableCandidate_mem (bytes := bytes) (len := len) hv.table_len
  have hbytes := hv.bytes_len _ hmem
  have htake : (bytes.take len).length = len := by
    rw [List.length_take, Nat.min_eq_left hlen]
  have hdrop : ((keyCacheTableCandidate kc bytes len).bytes.drop len).length =
      keyCacheMaxLen - len := by
    rw [List.length_drop, hbytes]
  rw [List.length_append, htake, hdrop]
  omega

private theorem keyCacheStore_table_valid {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length)
    (hlenMax : len ≤ keyCacheMaxLen)
    (hlive : inv.heap.live obj = true) (herrObj : obj ∉ inv.errRefs)
    (hnotObj : (keyCacheTableCandidate kc bytes len).obj ≠ some obj) :
    KeyCacheValid S (keyCacheStoreTableUpdate kc bytes len obj)
      (keyCacheAfterStore inv obj (keyCacheTableCandidate kc bytes len).obj) ∧
    Invocation.MultiSafe S
      (keyCacheAfterStore inv obj (keyCacheTableCandidate kc bytes len).obj) ∧
    ∀ x, (keyCacheAfterStore inv obj (keyCacheTableCandidate kc bytes len).obj).owned.occurs x =
      inv.owned.occurs x + (if x = obj then 1 else 0) -
        keyCacheOldOccurs (keyCacheTableCandidate kc bytes len).obj x := by
  let old := (keyCacheTableCandidate kc bytes len).obj
  have holdEq : old = (keyCacheTableCandidate kc bytes len).obj := rfl
  have hmemOld : ∀ o, old = some o → o ∈ inv.owned := by
    intro o ho
    have hobj : (keyCacheTableCandidate kc bytes len).obj = some o := by
      rw [← holdEq]; exact ho
    have hid := tableCandidate_obj_some_mem_ids hv.table_len hobj
    have hposId : 0 < kc.ids.occurs o := List.occurs_pos_of_mem hid
    have hbound := hv.owned_bound o
    exact keyCache_mem_of_occurs_pos (by omega)
  have herrOld : ∀ o, old = some o → o ∉ inv.errRefs := by
    intro o ho
    have hobj : (keyCacheTableCandidate kc bytes len).obj = some o := by
      rw [← holdEq]; exact ho
    exact hv.err_disjoint o (tableCandidate_obj_some_mem_ids hv.table_len hobj)
  have hnotOld : old ≠ some obj := by simpa [holdEq] using hnotObj
  have htr := keyCache_retain_release_safe (S := S) (inv := inv) (old := old)
    (obj := obj) hv.multi_safe hlive hnotOld hmemOld herrOld
  have hinv2_err : (keyCacheAfterStore inv obj old).err = inv.err := by
    cases hOld : old with
    | none => simp [keyCacheAfterStore, keyCache_retainCached_err]
    | some x => simp [keyCacheAfterStore, Invocation.releaseOne,
        keyCache_retainCached_err]
  have howned : ∀ x, (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs x ≤
      (keyCacheAfterStore inv obj old).owned.occurs x := by
    intro x
    have hL : (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs x =
        kc.ids.occurs x - old.toList.occurs x
          + (if x = obj then 1 else 0) := by
      have h := keyCache_table_update_ids_occurs (kc := kc) (bytes := bytes)
        (len := len) (obj := obj) (o := x) hv.table_len
      -- rewrite the candidate object occurrence to old
      have hcand : (keyCacheTableCandidate kc bytes len).obj = old := holdEq.symm
      simpa [hcand] using h
    have hR : (keyCacheAfterStore inv obj old).owned.occurs x =
        inv.owned.occurs x + (if x = obj then 1 else 0) -
          keyCacheOldOccurs old x := htr.2 x
    exact keyCache_owned_bound_step (kc := kc) (inv := inv)
      (old := old) (obj := obj) (x := x)
      (lhsNew := (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs x)
      (rhsNew := (keyCacheAfterStore inv obj old).owned.occurs x)
      hv.owned_bound
      (by
        intro o ho hEq
        apply hnotOld
        rw [ho, hEq])
      (by
        intro o ho
        have hobj : (keyCacheTableCandidate kc bytes len).obj = some o := by
          rw [← holdEq]; exact ho
        exact List.occurs_pos_of_mem
          (tableCandidate_obj_some_mem_ids hv.table_len hobj))
      hL hR
  have herr_disj : ∀ x ∈ (keyCacheStoreTableUpdate kc bytes len obj).ids,
      x ∉ (keyCacheAfterStore inv obj old).errRefs := by
    intro x hx
    rcases keyCache_mem_table_update_ids hx with hxo | hxold
    · subst hxo
      unfold Invocation.errRefs
      rw [hinv2_err]
      unfold Invocation.errRefs at herrObj
      exact herrObj
    · have hxerr := hv.err_disjoint x hxold
      unfold Invocation.errRefs at hxerr ⊢
      rw [hinv2_err]
      exact hxerr
  have hliveNew : ∀ x ∈ (keyCacheStoreTableUpdate kc bytes len obj).ids,
      (keyCacheAfterStore inv obj old).heap.live x = true := by
    intro x hx
    have hpos : 0 < (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs x :=
      List.occurs_pos_of_mem hx
    have hownpos : 0 < (keyCacheAfterStore inv obj old).owned.occurs x := by
      have := howned x
      omega
    have hmemOwn := keyCache_mem_of_occurs_pos hownpos
    exact List.all_eq_true.mp htr.1.2.2.1 x hmemOwn
  have hcandMem := keyCacheTableCandidate_mem (kc := kc) (bytes := bytes)
    (len := len) hv.table_len
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, howned, herr_disj, hliveNew, htr.1⟩,
    htr.1, ?_⟩
  · exact hv.single_len
  · unfold keyCacheStoreTableUpdate keyCacheSetTableSlot
    rw [keyCacheSetAt_length, hv.table_len]
  · intro s hs
    unfold keyCacheStoreTableUpdate keyCacheSetTableSlot at hs
    rcases keyCacheSetAt_mem hs with rfl | hmem
    · exact hlenMax
    · exact hv.slot_len s hmem
  · intro s hs
    unfold keyCacheStoreTableUpdate keyCacheSetTableSlot at hs
    rcases keyCacheSetAt_mem hs with rfl | hmem
    · exact keyCacheTableUpdate_bytes_length hv hlen hlenMax
    · exact hv.bytes_len s hmem
  · intro s hs
    unfold keyCacheStoreTableUpdate keyCacheSetTableSlot at hs
    rcases keyCacheSetAt_mem hs with rfl | hmem
    · exact keyCacheHash_lt bytes len
    · exact hv.hash_bound s hmem
  · exact hv.misses_bound
  · exact hv.miss_disable
  · exact hv.torn_down_disabled
  · exact htr.2
private theorem keyCacheStore_gate_post {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv)
    (hgate : kc.enabled = false ∨ keyCacheMaxLen < len) :
    KeyCacheStorePost S kc inv bytes len obj := by
  unfold KeyCacheStorePost
  dsimp only
  rw [keyCacheStore_gate hv hgate]
  refine ⟨hv, hv.multi_safe, rfl, rfl, rfl, hv.single_len, hv.table_len, ?_, ?_⟩
  · intro _
    rfl
  · intro hen hlenMax
    rcases hgate with hg | hg
    · rw [hen] at hg
      cases hg
    · omega

private theorem keyCacheStore_dedup_post {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hen : kc.enabled = true)
    (hlenMax : len ≤ keyCacheMaxLen)
    (hout : keyCacheStore kc inv bytes len obj = (kc, inv))
    (hold : keyCacheStoreOld kc bytes len = some obj) :
    KeyCacheStorePost S kc inv bytes len obj := by
  unfold KeyCacheStorePost
  dsimp only
  rw [hout, hold]
  refine ⟨hv, hv.multi_safe, rfl, rfl, rfl, hv.single_len, hv.table_len, ?_, ?_⟩
  · intro _
    rfl
  · intro _ _
    refine ⟨hv.single_len, hv.table_len, ?_, ?_⟩
    · intro _
      rfl
    · intro hne
      exact absurd rfl hne

theorem keyCacheStore_contract {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length)
    (hlive : kc.enabled = true → len ≤ keyCacheMaxLen →
      inv.heap.live obj = true)
    (herrObj : kc.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ inv.errRefs) :
    KeyCacheStorePost S kc inv bytes len obj := by
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · exact keyCacheStore_gate_post hv hgate
  · have hen : kc.enabled = true := by
      cases h : kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun h => hgate (Or.inr h)
      omega
    have hlive' : inv.heap.live obj = true := hlive hen hlenMax
    have herrObj' : obj ∉ inv.errRefs := herrObj hen hlenMax
    by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128
    · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
      have holdDef : keyCacheStoreOld kc (b :: rest) 1 =
          kc.single.getD b.toNat none := by
        unfold keyCacheStoreOld
        simp [hb]
      by_cases hold : kc.single.getD b.toNat none = some obj
      · have hout := keyCacheStore_single_dedup (kc := kc) (inv := inv)
          (bytes := b :: rest) (b := b) (rest := rest) (obj := obj)
          hen rfl hb hold
        exact keyCacheStore_dedup_post hv hen hlenMax hout (by rw [holdDef, hold])
      · let old := kc.single.getD b.toNat none
        have hout : keyCacheStore kc inv (b :: rest) 1 obj =
            (keyCacheSetSingle kc b.toNat obj,
              keyCacheAfterStore inv obj (kc.single.getD b.toNat none)) := by
          unfold keyCacheStore keyCacheAfterStore
          have hgate' : ¬ (kc.enabled = false ∨ keyCacheMaxLen < 1) := by
            intro hg
            rcases hg with hg | hg
            · rw [hen] at hg
              cases hg
            · omega
          rw [if_neg hgate']
          have hold' : kc.single[b.toNat]?.getD none ≠ some obj := by
            simpa [List.getD_eq_getElem?_getD] using hold
          simp [hb, hold']
        have hvalid := keyCacheStore_single_valid (S := S) (kc := kc)
          (inv := inv) (b := b.toNat) (obj := obj) hv
          (by simpa [keyCacheSingleLen] using hb) hlive' herrObj'
          (by simpa [old] using hold)
        unfold KeyCacheStorePost
        dsimp only
        rw [hout, holdDef]
        refine ⟨hvalid.1, hvalid.2.1, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · unfold keyCacheSetSingle
          rw [keyCacheSetAt_length, hv.single_len]
        · exact hv.table_len
        · intro hg
          rcases hg with hg | hg
          · rw [hen] at hg
            cases hg
          · omega
        · intro _ _
          refine ⟨?_, ?_, ?_⟩
          · unfold keyCacheSetSingle
            rw [keyCacheSetAt_length, hv.single_len]
          · exact hv.table_len
          · refine ⟨?_, ?_⟩
            · intro hEq
              exact absurd hEq hold
            · intro _
              refine ⟨?_, ?_, ?_⟩
              · intro x
                have hocc := hvalid.2.2 x
                simpa [keyCacheOldOccurs, old, keyCacheAfterStore] using hocc
              · cases hOld : kc.single.getD b.toNat none <;>
                  simp [keyCacheAfterStore, hOld]
              · simp [hb]
    · have holdDef : keyCacheStoreOld kc bytes len =
          (keyCacheTableCandidate kc bytes len).obj :=
        keyCacheStoreOld_eq_table hsingle
      by_cases hold : (keyCacheTableCandidate kc bytes len).obj = some obj
      · have hout := keyCacheStore_table_dedup (kc := kc) (inv := inv)
          hen hlenMax hsingle hold
        exact keyCacheStore_dedup_post hv hen hlenMax hout (by rw [holdDef, hold])
      · let old := (keyCacheTableCandidate kc bytes len).obj
        have hout : keyCacheStore kc inv bytes len obj =
            (keyCacheStoreTableUpdate kc bytes len obj,
              keyCacheAfterStore inv obj
                (keyCacheTableCandidate kc bytes len).obj) := by
          rw [keyCacheStore_eq_table kc inv bytes len obj hen hlenMax hsingle]
          unfold keyCacheStoreTable keyCacheAfterStore
          dsimp only
          rw [if_neg hold]
          rfl
        have hvalid := keyCacheStore_table_valid (S := S) (kc := kc)
          (inv := inv) (bytes := bytes) (len := len) (obj := obj)
          hv hlen hlenMax hlive' herrObj' (by simpa [old] using hold)
        unfold KeyCacheStorePost
        dsimp only
        rw [hout, holdDef]
        refine ⟨hvalid.1, hvalid.2.1, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact hv.single_len
        · unfold keyCacheStoreTableUpdate keyCacheSetTableSlot
          rw [keyCacheSetAt_length, hv.table_len]
        · intro hg
          rcases hg with hg | hg
          · rw [hen] at hg
            cases hg
          · omega
        · intro _ _
          refine ⟨?_, ?_, ?_⟩
          · exact hv.single_len
          · unfold keyCacheStoreTableUpdate keyCacheSetTableSlot
            rw [keyCacheSetAt_length, hv.table_len]
          · refine ⟨?_, ?_⟩
            · intro hEq
              exact absurd hEq hold
            · intro _
              refine ⟨?_, ?_, ?_⟩
              · intro x
                have hocc := hvalid.2.2 x
                simpa [keyCacheOldOccurs, old, keyCacheAfterStore] using hocc
              · cases hOld : (keyCacheTableCandidate kc bytes len).obj <;>
                  simp [keyCacheAfterStore, hOld]
              · cases len with
                | zero => rfl
                | succ n =>
                    cases n with
                    | zero =>
                        cases bytes with
                        | nil => rfl
                        | cons b rest =>
                            have hb : ¬ b.toNat < 128 := fun hb =>
                              hsingle ⟨rfl, b, rest, rfl, hb⟩
                            simp [hb]
                    | succ m => rfl
/-! ## Clear, permanence and call-site contracts -/

def clearedKeyCache (kc : GlobalKeyCache) : GlobalKeyCache :=
  { kc with
      single := List.replicate keyCacheSingleLen none,
      table := kc.table.map (fun s => { s with obj := none }),
      enabled := false, misses := 0, tornDown := true }

def keyCacheClear (kc : GlobalKeyCache) (inv : Invocation) :
    GlobalKeyCache × Invocation :=
  (clearedKeyCache kc, releaseOneAll inv kc.ids)

private theorem keyCache_clearedTableFilterMap (xs : List KeyCacheSlot) :
    (xs.map (fun s => { s with obj := none })).filterMap
      KeyCacheSlot.objId = [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp [List.filterMap, KeyCacheSlot.objId, ih]

private theorem clearedKeyCache_ids (kc : GlobalKeyCache) :
    (clearedKeyCache kc).ids = [] := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
    clearedKeyCache
  rw [keyCache_clearedTableFilterMap, keyCacheReplicateNoneFilterMap]
  simp

theorem keyCacheClear_contract {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} (hv : KeyCacheValid S kc inv) :
    let out := keyCacheClear kc inv
    KeyCacheValid S out.1 out.2 ∧ Invocation.MultiSafe S out.2 ∧
      out.2 = releaseOneAll inv (kc.tableIds ++ kc.singleIds) ∧
      out.1.single = List.replicate keyCacheSingleLen none ∧
      out.1.table.length = keyCacheSlots ∧
      (∀ s ∈ out.1.table, s.obj = none) ∧
      out.1.ids = [] ∧ out.1.enabled = false ∧
      out.1.misses = 0 ∧ out.1.tornDown = true ∧
      (∀ o, out.2.owned.occurs o =
        inv.owned.occurs o - kc.ids.occurs o) ∧
      out.2.err = inv.err := by
  dsimp only
  have hrel := releaseOneAll_multiSafe (S := S) (s := inv) (ids := kc.ids)
    hv.multi_safe (fun o => hv.owned_bound o) hv.err_disjoint
  have hvalidCleared : KeyCacheValid S (clearedKeyCache kc)
      (releaseOneAll inv kc.ids) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.1⟩
    · exact keyCacheReplicateLength keyCacheSingleLen none
    · show (kc.table.map (fun s => { s with obj := none })).length =
        keyCacheSlots
      rw [List.length_map, hv.table_len]
    · intro s hs
      simp only [clearedKeyCache] at hs
      rw [List.mem_map] at hs
      rcases hs with ⟨s0, hmem, rfl⟩
      exact hv.slot_len s0 hmem
    · intro s hs
      simp only [clearedKeyCache] at hs
      rw [List.mem_map] at hs
      rcases hs with ⟨s0, hmem, rfl⟩
      exact hv.bytes_len s0 hmem
    · intro s hs
      simp only [clearedKeyCache] at hs
      rw [List.mem_map] at hs
      rcases hs with ⟨s0, hmem, rfl⟩
      exact hv.hash_bound s0 hmem
    · show (0 : Nat) ≤ keyCacheMissBudget
      decide
    · intro h
      change keyCacheMissBudget ≤ 0 at h
      unfold keyCacheMissBudget at h
      omega
    · intro _
      rfl
    · intro o
      rw [clearedKeyCache_ids]
      simp [List.occurs]
    · intro o ho
      rw [clearedKeyCache_ids] at ho
      cases ho
    · intro o ho
      rw [clearedKeyCache_ids] at ho
      cases ho
  refine ⟨hvalidCleared, hrel.1, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_, hrel.2.2⟩
  · show (kc.table.map (fun s => { s with obj := none })).length =
      keyCacheSlots
    rw [List.length_map, hv.table_len]
  · intro s hs
    simp only [keyCacheClear, clearedKeyCache] at hs
    rw [List.mem_map] at hs
    rcases hs with ⟨s0, hmem, rfl⟩
    rfl
  · exact clearedKeyCache_ids kc
  · exact hrel.2.1

theorem keyCacheClear_permanent {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} (hv : KeyCacheValid S kc inv)
    (docLen : Nat) (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    let out := keyCacheClear kc inv
    let b := keyCacheBegin out.1 docLen
    let l := keyCacheLookup b bytes len
    let s := keyCacheStore b out.2 bytes len obj
    b.tornDown = true ∧ b.enabled = false ∧ b.ids = [] ∧
      l = (none, b) ∧
      s = (b, out.2) ∧
      s.1.tornDown = true ∧ s.1.enabled = false ∧ s.1.ids = [] := by
  dsimp only
  have hclear := keyCacheClear_contract hv
  have hvalidCleared : KeyCacheValid S (clearedKeyCache kc)
      (releaseOneAll inv kc.ids) := hclear.1
  have hbegin := keyCacheBegin_contract hvalidCleared docLen
  have htd : (clearedKeyCache kc).tornDown = true := rfl
  have hen : (clearedKeyCache kc).enabled = false := rfl
  have hids : (clearedKeyCache kc).ids = [] := clearedKeyCache_ids kc
  have hb_td : (keyCacheBegin (clearedKeyCache kc) docLen).tornDown = true := by
    rw [hbegin.2.2.2.2.1, htd]
  have hb_en : (keyCacheBegin (clearedKeyCache kc) docLen).enabled = false := by
    have h := hbegin.2.2.2.2.2.2.1 htd
    exact h
  have hb_ids : (keyCacheBegin (clearedKeyCache kc) docLen).ids = [] := by
    rw [hbegin.2.2.2.1, hids]
  have hb_valid : KeyCacheValid S (keyCacheBegin (clearedKeyCache kc) docLen)
      (releaseOneAll inv kc.ids) := hbegin.1
  have hlookup : keyCacheLookup (keyCacheBegin (clearedKeyCache kc) docLen)
      bytes len = (none, keyCacheBegin (clearedKeyCache kc) docLen) := by
    unfold keyCacheLookup
    rw [if_pos (Or.inl hb_en)]
  have hstore : keyCacheStore (keyCacheBegin (clearedKeyCache kc) docLen)
      (releaseOneAll inv kc.ids) bytes len obj =
      (keyCacheBegin (clearedKeyCache kc) docLen, releaseOneAll inv kc.ids) :=
    keyCacheStore_gate hb_valid (Or.inl hb_en)
  refine ⟨hb_td, hb_en, hb_ids, hlookup, hstore, ?_, ?_, ?_⟩
  · exact hb_td
  · exact hb_en
  · exact hb_ids

theorem parserRun_keyCacheBegin_contract {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation}
    (hv : KeyCacheValid S kc inv) (n : Nat) :
    let out := keyCacheBegin kc n
    KeyCacheValid S out inv ∧ out.single = kc.single ∧
      out.table = kc.table ∧ out.misses = 0 ∧
      (kc.tornDown = true → out.enabled = false) ∧
      (kc.tornDown = false →
        out.enabled = decide (n ≤ keyCacheDocLimit)) := by
  dsimp only
  have h := keyCacheBegin_contract hv n
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem parserObject_singleKey_lookup_contract {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {b : UInt8}
    (hv : KeyCacheValid S kc inv) (hen : kc.enabled = true)
    (hprint : 0x20 ≤ b.toNat ∧ b.toNat < 0x80)
    (hquote : b ≠ 0x22) (hbslash : b ≠ 0x5c) :
    let out := keyCacheLookup kc [b] 1
    KeyCacheValid S out.2 inv ∧
      out.2.single = kc.single ∧ out.2.table = kc.table ∧
      out.2.ids = kc.ids ∧ out.2.tornDown = kc.tornDown ∧
      (∀ obj, out.1 = some obj →
        obj ∈ kc.ids ∧ kc.single.getD b.toNat none = some obj ∧
        out.2.misses = 0 ∧ out.2.enabled = kc.enabled) ∧
      (out.1 = none →
        kc.single.getD b.toNat none = none ∧
        out.2 = recordKeyCacheMiss kc ∧
        out.2.misses = kc.misses + 1 ∧
        (keyCacheMissBudget ≤ out.2.misses → out.2.enabled = false)) := by
  dsimp only
  have hb : b.toNat < 128 := by omega
  cases hslot : kc.single.getD b.toNat none with
  | some obj =>
      have hout := keyCacheLookup_single_hit (kc := kc) (bytes := [b])
        (b := b) (rest := []) (obj := obj) hen rfl hb hslot
      rw [hout]
      refine ⟨keyCacheZeroMisses_valid hv, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro obj' hsome
        cases hsome
        exact ⟨single_getD_some_mem_ids hslot, rfl, rfl, rfl⟩
      · intro hnone
        simp at hnone
  | none =>
      have hout := keyCacheLookup_single_miss (kc := kc) (bytes := [b])
        (b := b) (rest := []) hen rfl hb hslot
      rw [hout]
      refine ⟨recordKeyCacheMiss_valid hv hen, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro obj' hsome
        simp at hsome
      · intro _
        refine ⟨rfl, rfl, recordKeyCacheMiss_misses kc, ?_⟩
        intro h
        exact recordKeyCacheMiss_disabled (by
          rw [← recordKeyCacheMiss_misses kc]
          exact h)

theorem parserString_sharedLookup_contract {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {bytes : List UInt8}
    {len : Nat} {cacheKeys high : Bool}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length)
    (hcache : cacheKeys = true) (hhigh : high = false)
    (hlenMax : len ≤ keyCacheMaxLen) :
    let out := keyCacheLookup kc bytes len
    KeyCacheValid S out.2 inv ∧ out.2.single = kc.single ∧
      out.2.table = kc.table ∧ out.2.ids = kc.ids ∧
      (kc.enabled = false → out = (none, kc)) ∧
      (kc.enabled = true →
        (∀ obj, out.1 = some obj →
          obj ∈ kc.ids ∧ out.2.misses = 0) ∧
        (out.1 = none →
          out.2 = recordKeyCacheMiss kc ∧
          out.2.misses = kc.misses + 1 ∧
          (keyCacheMissBudget ≤ out.2.misses →
            out.2.enabled = false))) := by
  dsimp only
  have h := keyCacheLookup_contract hv hlen
  refine ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, ?_⟩
  · intro hdis
    exact h.2.2.2.2.2.2.1 (Or.inl hdis)
  · intro hen
    have hbranch := h.2.2.2.2.2.2.2 hen hlenMax
    refine ⟨?_, ?_⟩
    · intro obj hsome
      have hh := hbranch.1 obj hsome
      exact ⟨hh.1, hh.2.1⟩
    · intro hnone
      exact hbranch.2 hnone

theorem parserString_store_contract {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {bytes : List UInt8}
    {len : Nat} {obj : ObjId} {cacheKeys high : Bool}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length)
    (hlive : inv.heap.live obj = true)
    (herrObj : obj ∉ inv.errRefs)
    (hcache : cacheKeys = true) (hhigh : high = false)
    (hlenMax : len ≤ keyCacheMaxLen) :
    KeyCacheStorePost S kc inv bytes len obj := by
  exact keyCacheStore_contract hv hlen (fun _ _ => hlive) (fun _ _ => herrObj)
/-! ## Non-vacuity witnesses -/

theorem witness_keyCache_hash_values :
    keyCacheHash [] 0 = 0x4FD0BFC1 ∧
    keyCacheHash [0x61] 1 = 0x296230C0 ∧
    keyCacheHash [0x61,0x62] 2 = 0xBDD9DC6D ∧
    keyCacheSlotOfHash (keyCacheHash [0x61,0x62] 2) = 1133 ∧
    keyCacheHash [0x61,0x62] 2 < 2 ^ 32 := by
  decide

private theorem initial_single_getD (b : Nat) :
    initialKeyCache.single.getD b none = none := by
  unfold initialKeyCache
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : b < keyCacheSingleLen <;> simp [h]

private theorem keyCacheTableUpdate_candidate_self {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheTableCandidate (keyCacheStoreTableUpdate kc bytes len obj)
        bytes len =
      { obj := some obj, len := len, hash := keyCacheHash bytes len,
        bytes := bytes.take len ++
          (keyCacheTableCandidate kc bytes len).bytes.drop len } := by
  unfold keyCacheStoreTableUpdate keyCacheSetTableSlot keyCacheTableCandidate
    keyCacheTableSlot
  dsimp only
  let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
  let slot := keyCacheTableSlot kc idx
  let newSlot : KeyCacheSlot :=
    { obj := some obj, len := len, hash := keyCacheHash bytes len,
      bytes := bytes.take len ++ slot.bytes.drop len }
  have idx_lt : idx = keyCacheSlotOfHash (keyCacheHash bytes len) := rfl
  have hi : idx < kc.table.length := by
    rw [idx_lt, htable]
    exact keyCacheSlotOfHash_lt _
  exact keyCacheSetAt_getD_self kc.table idx newSlot emptyKeyCacheSlot hi

private theorem initial_table_candidate (bytes : List UInt8) (len : Nat) :
    keyCacheTableCandidate initialKeyCache bytes len = emptyKeyCacheSlot := by
  unfold keyCacheTableCandidate keyCacheTableSlot initialKeyCache
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  have h : keyCacheSlotOfHash (keyCacheHash bytes len) < keyCacheSlots :=
    keyCacheSlotOfHash_lt _
  simp [h]

private theorem keyCacheSetSingle_getD_self {kc : GlobalKeyCache} {b : Nat}
    {obj : ObjId} (hb : b < kc.single.length) :
    (keyCacheSetSingle kc b obj).single.getD b none = some obj := by
  unfold keyCacheSetSingle
  dsimp only
  exact keyCacheSetAt_getD_self kc.single b (some obj) none hb

private theorem keyCacheStore_single_eq_of_lt {kc : GlobalKeyCache}
    {inv : Invocation} {b : UInt8} {rest : List UInt8} {obj : ObjId}
    (hen : kc.enabled = true) (hb : b.toNat < 128)
    (hold : kc.single.getD b.toNat none ≠ some obj) :
    keyCacheStore kc inv (b :: rest) 1 obj =
      (keyCacheSetSingle kc b.toNat obj,
       keyCacheAfterStore inv obj (kc.single.getD b.toNat none)) := by
  unfold keyCacheStore keyCacheAfterStore
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < 1) := by
    intro hg
    rcases hg with hg | hg
    · rw [hen] at hg
      cases hg
    · unfold keyCacheMaxLen at hg
      omega
  rw [if_neg hgate]
  have hold' : kc.single[b.toNat]?.getD none ≠ some obj := by
    simpa [List.getD_eq_getElem?_getD] using hold
  simp [hb, hold']

private theorem keyCacheStore_table_eq_of_none {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128))
    (hslotNone : (keyCacheTableCandidate kc bytes len).obj = none) :
    keyCacheStore kc inv bytes len obj =
      (keyCacheStoreTableUpdate kc bytes len obj,
       inv.retainCachedModel obj) := by
  rw [keyCacheStore_eq_table kc inv bytes len obj hen hlenMax hnotSingle]
  unfold keyCacheStoreTable
  dsimp only
  have hnot : ¬ ((keyCacheTableCandidate kc bytes len).obj = some obj) := by
    rw [hslotNone]
    simp
  rw [if_neg hnot]
  unfold keyCacheStoreTableUpdate keyCacheSetTableSlot keyCacheTableCandidate
    keyCacheTableSlot at *
  rw [List.getD_eq_getElem?_getD] at hslotNone
  simp [hslotNone]

private theorem sample_keyCache_multiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation := by
  have h : Invocation.Safe sampleSingletons sampleInvocation := by decide
  exact h.toMultiSafe

private theorem sample_initial_valid :
    KeyCacheValid sampleSingletons initialKeyCache sampleInvocation :=
  initialKeyCache_valid sampleSingletons sample_keyCache_multiSafe

private def sampleSingleCache : GlobalKeyCache :=
  keyCacheSetSingle initialKeyCache 0x61 3

private def sampleSingleInv : Invocation :=
  sampleInvocation.retainCachedModel 3

private theorem sampleSingleCache_valid :
    KeyCacheValid sampleSingletons sampleSingleCache sampleSingleInv := by
  have hnot : initialKeyCache.single.getD 0x61 none ≠ some 3 := by
    rw [initial_single_getD]
    simp
  have h := keyCacheStore_single_valid (S := sampleSingletons)
    (kc := initialKeyCache) (inv := sampleInvocation) (b := 0x61) (obj := 3)
    sample_initial_valid (by decide)
    (by decide : sampleInvocation.heap.live 3 = true)
    (by decide : 3 ∉ sampleInvocation.errRefs) hnot
  rw [initial_single_getD] at h
  simp only [keyCacheAfterStore, keyCacheOldOccurs] at h
  exact h.1

private theorem sampleSingleCache_content :
    sampleSingleCache.single.getD 0x61 none = some 3 := by
  unfold sampleSingleCache
  apply keyCacheSetSingle_getD_self
  unfold initialKeyCache
  show 0x61 < (List.replicate keyCacheSingleLen none).length
  rw [keyCacheReplicateLength]
  decide

private theorem sampleSingleInv_owned3 :
    sampleSingleInv.owned.occurs 3 = sampleInvocation.owned.occurs 3 + 1 := by
  have hnot : initialKeyCache.single.getD 0x61 none ≠ some 3 := by
    rw [initial_single_getD]
    simp
  have h := keyCacheStore_single_valid (S := sampleSingletons)
    (kc := initialKeyCache) (inv := sampleInvocation) (b := 0x61) (obj := 3)
    sample_initial_valid (by decide)
    (by decide : sampleInvocation.heap.live 3 = true)
    (by decide : 3 ∉ sampleInvocation.errRefs) hnot
  have hocc := h.2.2 3
  rw [initial_single_getD] at hocc
  simp only [keyCacheAfterStore, keyCacheOldOccurs] at hocc
  simpa [sampleSingleInv] using hocc

private theorem sampleSingleCache_enabled : sampleSingleCache.enabled = true := by
  unfold sampleSingleCache keyCacheSetSingle initialKeyCache
  rfl

theorem witness_keyCache_initial :
    initialKeyCache.single.length = 128 ∧
    initialKeyCache.table.length = 2048 ∧
    initialKeyCache.enabled = true ∧
    initialKeyCache.misses = 0 ∧
    initialKeyCache.tornDown = false ∧
    initialKeyCache.ids = [] ∧
    KeyCacheValid sampleSingletons initialKeyCache sampleInvocation := by
  exact ⟨keyCacheReplicateLength keyCacheSingleLen none,
    keyCacheReplicateLength keyCacheSlots emptyKeyCacheSlot,
    rfl, rfl, rfl, initialKeyCache_ids, sample_initial_valid⟩

theorem witness_keyCache_begin_doc_within_limit :
    (keyCacheBegin initialKeyCache (128 * 1024)).enabled = true ∧
    (keyCacheBegin initialKeyCache (128 * 1024)).misses = 0 ∧
    (keyCacheBegin { initialKeyCache with misses := 5 } 131072).misses = 0 ∧
    (keyCacheBegin { initialKeyCache with misses := 5 } 131072).enabled = true ∧
    (keyCacheBegin { initialKeyCache with misses := 5 } 131072).single =
      initialKeyCache.single ∧
    (keyCacheBegin { initialKeyCache with misses := 5 } 131072).table =
      initialKeyCache.table ∧
    (keyCacheBegin { initialKeyCache with misses := 5 } 131072).ids =
      initialKeyCache.ids := by
  have htd : initialKeyCache.tornDown = false := rfl
  simp [keyCacheBegin, htd, keyCacheDocLimit]
  rfl

theorem witness_keyCache_begin_doc_over_limit :
    (keyCacheBegin initialKeyCache 131073).enabled = false ∧
    (keyCacheBegin initialKeyCache 131073).misses = 0 ∧
    (keyCacheBegin initialKeyCache 131073).single =
      initialKeyCache.single ∧
    (keyCacheBegin initialKeyCache 131073).table = initialKeyCache.table := by
  have htd : initialKeyCache.tornDown = false := rfl
  simp [keyCacheBegin, htd, keyCacheDocLimit]

private def sampleTornDownCache : GlobalKeyCache :=
  { initialKeyCache with enabled := false, misses := 5, tornDown := true }

private theorem sampleTornDownCache_valid :
    KeyCacheValid sampleSingletons sampleTornDownCache sampleInvocation := by
  have hv := sample_initial_valid
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len, hv.hash_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, hv.multi_safe⟩
  · show (5 : Nat) ≤ keyCacheMissBudget
    decide
  · intro h
    change keyCacheMissBudget ≤ 5 at h
    unfold keyCacheMissBudget at h
    omega
  · intro _
    rfl
  · intro o
    exact hv.owned_bound o
  · intro o ho
    exact hv.err_disjoint o ho
  · intro o ho
    exact hv.live o ho

theorem witness_keyCache_begin_torn_down :
    KeyCacheValid sampleSingletons sampleTornDownCache sampleInvocation ∧
    (keyCacheBegin sampleTornDownCache 0).tornDown = true ∧
    (keyCacheBegin sampleTornDownCache 0).enabled = false ∧
    (keyCacheBegin sampleTornDownCache 0).misses = 0 ∧
    (keyCacheBegin sampleTornDownCache 131073).enabled = false ∧
    (keyCacheBegin sampleTornDownCache 131073).misses = 0 := by
  refine ⟨sampleTornDownCache_valid, ?_⟩
  have htd : sampleTornDownCache.tornDown = true := rfl
  simp [keyCacheBegin, htd]

theorem witness_keyCache_begin_preserves_entry :
    KeyCacheValid sampleSingletons sampleSingleCache sampleSingleInv ∧
    sampleSingleCache.single.getD 0x61 none = some 3 ∧
    (keyCacheBegin sampleSingleCache 131072).single = sampleSingleCache.single ∧
    (keyCacheBegin sampleSingleCache 131072).table = sampleSingleCache.table ∧
    (keyCacheBegin sampleSingleCache 131072).ids = sampleSingleCache.ids := by
  refine ⟨sampleSingleCache_valid, sampleSingleCache_content, ?_⟩
  have htd : sampleSingleCache.tornDown = false := rfl
  simp [keyCacheBegin, htd, sampleSingleCache_enabled, keyCacheDocLimit]
  rfl

private theorem sample_single_store_result :
    keyCacheStore initialKeyCache sampleInvocation [0x61] 1 3 =
      (sampleSingleCache, sampleSingleInv) := by
  have hnot : initialKeyCache.single.getD 0x61 none ≠ some 3 := by
    rw [initial_single_getD]
    simp
  rw [keyCacheStore_single_eq_of_lt (kc := initialKeyCache)
    (inv := sampleInvocation) (b := 0x61) (rest := []) (obj := 3)
    rfl (by decide) hnot]
  have hb97 : (0x61 : UInt8).toNat = 97 := by decide
  simp only [hb97, initial_single_getD, keyCacheAfterStore]
  rfl

theorem witness_keyCache_single_store_lookup_hit :
    keyCacheStore initialKeyCache sampleInvocation [0x61] 1 3 =
      (sampleSingleCache, sampleSingleInv) ∧
    sampleSingleCache.single.getD 0x61 none = some 3 ∧
    sampleSingleInv.owned.occurs 3 = sampleInvocation.owned.occurs 3 + 1 ∧
    keyCacheLookup { sampleSingleCache with misses := 5 } [0x61] 1 =
      (some 3, { sampleSingleCache with misses := 0 }) ∧
    ({ sampleSingleCache with misses := 0 }).single = sampleSingleCache.single ∧
    ({ sampleSingleCache with misses := 0 }).table = sampleSingleCache.table ∧
    ({ sampleSingleCache with misses := 0 }).ids = sampleSingleCache.ids := by
  have hhit := keyCacheLookup_single_hit (kc := { sampleSingleCache with misses := 5 })
    (bytes := [0x61]) (b := 0x61) (rest := []) (obj := 3)
    sampleSingleCache_enabled rfl (by decide) sampleSingleCache_content
  refine ⟨sample_single_store_result, sampleSingleCache_content,
    sampleSingleInv_owned3, hhit, rfl, rfl, rfl⟩

theorem witness_keyCache_single_store_dedup :
    keyCacheStore sampleSingleCache sampleSingleInv [0x61] 1 3 =
      (sampleSingleCache, sampleSingleInv) ∧
    (keyCacheStore sampleSingleCache sampleSingleInv [0x61] 1 3).2.owned.occurs 3 =
      sampleSingleInv.owned.occurs 3 := by
  have hout := keyCacheStore_single_dedup (kc := sampleSingleCache)
    (inv := sampleSingleInv) (bytes := [0x61]) (b := 0x61) (rest := [])
    (obj := 3) sampleSingleCache_enabled rfl (by decide) sampleSingleCache_content
  rw [hout]
  exact ⟨rfl, rfl⟩

private def overwriteCache : GlobalKeyCache :=
  keyCacheSetSingle sampleSingleCache 0x61 4

private def overwriteInv : Invocation :=
  (sampleSingleInv.retainCachedModel 4).releaseOne 3

private theorem overwrite_store_result :
    keyCacheStore sampleSingleCache sampleSingleInv [0x61] 1 4 =
      (overwriteCache, overwriteInv) := by
  have hlive4 : sampleSingleInv.heap.live 4 = true := by
    show (sampleInvocation.retainCachedModel 3).heap.live 4 = true
    rw [keyCache_retainCached_live]
    decide
  have herr4 : 4 ∉ sampleSingleInv.errRefs := by
    have h4 : 4 ∉ sampleInvocation.errRefs := by decide
    simpa [Invocation.errRefs, sampleSingleInv, keyCache_retainCached_err] using h4
  have hold : sampleSingleCache.single.getD 0x61 none ≠ some 4 := by
    rw [sampleSingleCache_content]
    simp
  rw [keyCacheStore_single_eq_of_lt (kc := sampleSingleCache)
    (inv := sampleSingleInv) (b := 0x61) (rest := []) (obj := 4)
    sampleSingleCache_enabled (by decide) hold]
  have hb97 : (0x61 : UInt8).toNat = 97 := by decide
  simp only [hb97]
  rw [sampleSingleCache_content]
  simp only [keyCacheAfterStore, keyCacheOldOccurs]
  rfl

private theorem overwrite_valid :
    KeyCacheValid sampleSingletons overwriteCache overwriteInv ∧
    Invocation.MultiSafe sampleSingletons overwriteInv ∧
    overwriteInv.owned.occurs 4 = sampleSingleInv.owned.occurs 4 + 1 ∧
    overwriteInv.owned.occurs 3 = sampleSingleInv.owned.occurs 3 - 1 := by
  have hlive4 : sampleSingleInv.heap.live 4 = true := by
    show (sampleInvocation.retainCachedModel 3).heap.live 4 = true
    rw [keyCache_retainCached_live]
    decide
  have herr4 : 4 ∉ sampleSingleInv.errRefs := by
    have h4 : 4 ∉ sampleInvocation.errRefs := by decide
    simpa [Invocation.errRefs, sampleSingleInv, keyCache_retainCached_err] using h4
  have hold : sampleSingleCache.single.getD 0x61 none ≠ some 4 := by
    rw [sampleSingleCache_content]
    simp
  have h := keyCacheStore_single_valid (S := sampleSingletons)
    (kc := sampleSingleCache) (inv := sampleSingleInv) (b := 0x61) (obj := 4)
    sampleSingleCache_valid (by decide) hlive4 herr4 hold
  rw [sampleSingleCache_content] at h
  simp only [keyCacheAfterStore, keyCacheOldOccurs] at h
  have hvalid : KeyCacheValid sampleSingletons overwriteCache overwriteInv := h.1
  have hmulti : Invocation.MultiSafe sampleSingletons overwriteInv := h.2.1
  have hocc4 := h.2.2 4
  have hocc3 := h.2.2 3
  have h4eq : overwriteInv.owned.occurs 4 =
      sampleSingleInv.owned.occurs 4 + 1 := by
    simpa [overwriteInv] using hocc4
  have h3eq : overwriteInv.owned.occurs 3 =
      sampleSingleInv.owned.occurs 3 - 1 := by
    simpa [overwriteInv] using hocc3
  exact ⟨hvalid, hmulti, h4eq, h3eq⟩

theorem witness_keyCache_single_store_overwrite :
    keyCacheStore sampleSingleCache sampleSingleInv [0x61] 1 4 =
        (overwriteCache, overwriteInv) ∧
    overwriteCache.single.getD 0x61 none = some 4 ∧
    overwriteInv.owned.occurs 4 = sampleSingleInv.owned.occurs 4 + 1 ∧
    overwriteInv.owned.occurs 3 = sampleSingleInv.owned.occurs 3 - 1 ∧
    overwriteCache.enabled = sampleSingleCache.enabled ∧
    overwriteCache.misses = sampleSingleCache.misses ∧
    overwriteCache.tornDown = sampleSingleCache.tornDown ∧
    overwriteCache.table = sampleSingleCache.table ∧
    KeyCacheValid sampleSingletons overwriteCache overwriteInv ∧
    Invocation.MultiSafe sampleSingletons overwriteInv := by
  have hval := overwrite_valid
  have hcontent : overwriteCache.single.getD 0x61 none = some 4 := by
    unfold overwriteCache
    apply keyCacheSetSingle_getD_self
    unfold sampleSingleCache keyCacheSetSingle
    -- length of setAt preserved
    rw [keyCacheSetAt_length]
    unfold initialKeyCache
    show 0x61 < (List.replicate keyCacheSingleLen none).length
    rw [keyCacheReplicateLength]
    decide
  refine ⟨overwrite_store_result, hcontent, hval.2.2.1, hval.2.2.2, rfl, rfl, rfl, rfl,
    hval.1, hval.2.1⟩

/-! ### Table witnesses -/

private def sampleTableCache : GlobalKeyCache :=
  keyCacheStoreTableUpdate initialKeyCache [0x61, 0x62] 2 3

private def sampleTableInv : Invocation :=
  sampleInvocation.retainCachedModel 3

private theorem sample_table_hash_slot :
    keyCacheSlotOfHash (keyCacheHash [0x61, 0x62] 2) = 1133 := by
  decide

private theorem sample_table_candidate :
    keyCacheTableCandidate initialKeyCache [0x61, 0x62] 2 = emptyKeyCacheSlot :=
  initial_table_candidate _ _

private theorem sample_table_old_none :
    (keyCacheTableCandidate initialKeyCache [0x61, 0x62] 2).obj = none := by
  rw [sample_table_candidate]
  rfl

private theorem keyCache_notSingle_two :
    ¬ (2 = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        [0x61, 0x62] = b :: rest ∧ b.toNat < 128) := by
  intro h
  exact absurd h.1 (by decide)

private theorem sample_table_store_result :
    keyCacheStore initialKeyCache sampleInvocation [0x61, 0x62] 2 3 =
      (sampleTableCache, sampleTableInv) := by
  have hgate : ¬ (initialKeyCache.enabled = false ∨
      keyCacheMaxLen < 2) := by
    simp [initialKeyCache, keyCacheMaxLen]
  have h := keyCacheStore_table_eq_of_none (kc := initialKeyCache)
    (inv := sampleInvocation) (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    rfl (by decide) keyCache_notSingle_two sample_table_old_none
  simpa [sampleTableCache, sampleTableInv] using h

private theorem sampleTableCache_candidate :
    keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2 =
      { obj := some 3, len := 2, hash := keyCacheHash [0x61, 0x62] 2,
        bytes := [0x61, 0x62] ++
          (List.replicate keyCacheMaxLen (0 : UInt8)).drop 2 } := by
  have h := keyCacheTableUpdate_candidate_self
    (kc := initialKeyCache) (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    (by
      show (List.replicate keyCacheSlots emptyKeyCacheSlot).length =
        keyCacheSlots
      exact keyCacheReplicateLength keyCacheSlots emptyKeyCacheSlot)
  have hold : keyCacheTableCandidate initialKeyCache [0x61, 0x62] 2 =
      emptyKeyCacheSlot := initial_table_candidate _ _
  have hbytes : (keyCacheTableCandidate initialKeyCache [0x61, 0x62] 2).bytes =
      List.replicate keyCacheMaxLen (0 : UInt8) := by
    rw [hold]
    rfl
  rw [hbytes] at h
  exact h

private theorem sampleTableCache_slot_content :
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).obj = some 3 ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).len = 2 ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).hash =
      keyCacheHash [0x61, 0x62] 2 ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).bytes =
      [0x61, 0x62] ++
        (List.replicate keyCacheMaxLen (0 : UInt8)).drop 2 := by
  rw [sampleTableCache_candidate]
  simp

private theorem keyCachePrefixMatches_append_tail
    {requested stored : List UInt8} {len : Nat}
    (hreq : requested.length = len) (hlenStored : len ≤ stored.length) :
    keyCachePrefixMatches (requested ++ stored.drop len)
      requested len = true := by
  rw [keyCachePrefixMatches_eq_true_iff]
  · rw [← hreq, List.take_left]
    exact (List.take_of_length_le (by omega : requested.length ≤
      requested.length)).symm
  · rw [List.length_append, hreq]
    omega
  · rw [hreq]
    exact Nat.le_refl _

private theorem sampleTableCache_prefix :
    keyCachePrefixMatches
      (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).bytes
      [0x61, 0x62] 2 = true := by
  have hsim := sampleTableCache_slot_content
  rw [hsim.2.2.2]
  apply keyCachePrefixMatches_append_tail (len := 2)
    (requested := [0x61, 0x62])
    (stored := List.replicate keyCacheMaxLen (0 : UInt8))
  · rfl
  · rw [keyCacheReplicateLength]
    decide

theorem witness_keyCache_table_store_lookup_hit :
    keyCacheStore initialKeyCache sampleInvocation [0x61, 0x62] 2 3 =
        (sampleTableCache, sampleTableInv) ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).obj = some 3 ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).len = 2 ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).hash =
      keyCacheHash [0x61, 0x62] 2 ∧
    (keyCacheTableCandidate sampleTableCache [0x61, 0x62] 2).bytes =
      [0x61, 0x62] ++
        (List.replicate keyCacheMaxLen (0 : UInt8)).drop 2 ∧
    keyCacheSlotOfHash (keyCacheHash [0x61, 0x62] 2) = 1133 ∧
    keyCacheLookup sampleTableCache [0x61, 0x62] 2 =
      (some 3, { sampleTableCache with misses := 0 }) := by
  rcases sampleTableCache_slot_content with ⟨hobj, hlen, hhash, hbytes⟩
  have hen : sampleTableCache.enabled = true := by
    unfold sampleTableCache keyCacheStoreTableUpdate
    rfl
  have hlookup := keyCacheLookup_table_hit (kc := sampleTableCache)
    (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    hen (by decide) keyCache_notSingle_two
    hobj hhash hlen sampleTableCache_prefix
  exact ⟨sample_table_store_result, hobj, hlen, hhash, hbytes,
    sample_table_hash_slot, hlookup⟩

private def trailingSlot : KeyCacheSlot :=
  { obj := none, len := 0, hash := 0,
    bytes := List.replicate keyCacheMaxLen (0xAA : UInt8) }

private def trailingCache : GlobalKeyCache :=
  keyCacheSetTableSlot initialKeyCache 1133 trailingSlot

private theorem trailingCache_candidate :
    keyCacheTableCandidate trailingCache [0x61, 0x62] 2 = trailingSlot := by
  unfold trailingCache keyCacheTableCandidate keyCacheTableSlot
  have hidx : keyCacheSlotOfHash (keyCacheHash [0x61, 0x62] 2) = 1133 :=
    sample_table_hash_slot
  rw [hidx]
  have hlen0 : initialKeyCache.table.length = keyCacheSlots :=
    keyCacheReplicateLength keyCacheSlots emptyKeyCacheSlot
  have hi : 1133 < initialKeyCache.table.length := by
    rw [hlen0]
    decide
  exact keyCacheSetAt_getD_self (xs := initialKeyCache.table) (i := 1133)
    (v := trailingSlot) (d := emptyKeyCacheSlot) hi

private theorem trailingCache_enabled : trailingCache.enabled = true := rfl

private theorem trailing_store_result :
    keyCacheStore trailingCache sampleInvocation [0x61, 0x62] 2 3 =
      (keyCacheStoreTableUpdate trailingCache [0x61, 0x62] 2 3,
       sampleInvocation.retainCachedModel 3) := by
  have hnotSingle := keyCache_notSingle_two
  have hnone : (keyCacheTableCandidate trailingCache [0x61, 0x62] 2).obj = none := by
    rw [trailingCache_candidate]
    rfl
  exact keyCacheStore_table_eq_of_none (kc := trailingCache)
    (inv := sampleInvocation) (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    trailingCache_enabled (by decide) hnotSingle hnone

private theorem trailing_store_slot :
    (keyCacheTableCandidate
      (keyCacheStoreTableUpdate trailingCache [0x61, 0x62] 2 3)
      [0x61, 0x62] 2).bytes =
      [0x61, 0x62] ++
        (List.replicate keyCacheMaxLen (0xAA : UInt8)).drop 2 := by
  have h := keyCacheTableUpdate_candidate_self (kc := trailingCache)
    (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    (by
      unfold trailingCache keyCacheSetTableSlot
      rw [keyCacheSetAt_length]
      exact keyCacheReplicateLength keyCacheSlots emptyKeyCacheSlot)
  rw [h, trailingCache_candidate]
  simp [trailingSlot]

theorem witness_keyCache_store_prefix_trailing :
    keyCacheStore trailingCache sampleInvocation [0x61, 0x62] 2 3 =
        (keyCacheStoreTableUpdate trailingCache [0x61, 0x62] 2 3,
         sampleInvocation.retainCachedModel 3) ∧
    (keyCacheTableCandidate
      (keyCacheStoreTableUpdate trailingCache [0x61, 0x62] 2 3)
      [0x61, 0x62] 2).bytes.take 2 = [0x61, 0x62] ∧
    (keyCacheTableCandidate
      (keyCacheStoreTableUpdate trailingCache [0x61, 0x62] 2 3)
      [0x61, 0x62] 2).bytes.drop 2 =
        (List.replicate keyCacheMaxLen (0xAA : UInt8)).drop 2 := by
  refine ⟨trailing_store_result, ?_, ?_⟩
  · rw [trailing_store_slot]
    simp
  · rw [trailing_store_slot]
    simp

private def mismatchSlot : KeyCacheSlot :=
  { obj := some 3, len := 2, hash := keyCacheHash [0x61, 0x62] 2,
    bytes := [0x61, 0x63] ++
      (List.replicate keyCacheMaxLen (0 : UInt8)).drop 2 }

private def mismatchCache : GlobalKeyCache :=
  keyCacheSetTableSlot initialKeyCache 1133 mismatchSlot

private theorem mismatchCache_candidate :
    keyCacheTableCandidate mismatchCache [0x61, 0x62] 2 = mismatchSlot := by
  unfold mismatchCache keyCacheTableCandidate keyCacheTableSlot
  have hidx : keyCacheSlotOfHash (keyCacheHash [0x61, 0x62] 2) = 1133 :=
    sample_table_hash_slot
  rw [hidx]
  have hlen0 : initialKeyCache.table.length = keyCacheSlots :=
    keyCacheReplicateLength keyCacheSlots emptyKeyCacheSlot
  have hi : 1133 < initialKeyCache.table.length := by
    rw [hlen0]
    decide
  exact keyCacheSetAt_getD_self (xs := initialKeyCache.table) (i := 1133)
    (v := mismatchSlot) (d := emptyKeyCacheSlot) hi

private theorem mismatchCache_enabled : mismatchCache.enabled = true := rfl

private theorem mismatch_prefix_false :
    keyCachePrefixMatches mismatchSlot.bytes [0x61, 0x62] 2 = false := by
  rw [keyCachePrefixMatches_eq_take]
  · have htake1 : mismatchSlot.bytes.take 2 = [0x61, 0x63] := by
      simp [mismatchSlot]
    have htake2 : ([0x61, 0x62] : List UInt8).take 2 = [0x61, 0x62] := by
      simp
    rw [htake1, htake2]
    decide
  · simp [mismatchSlot, keyCacheMaxLen]
  · simp

private theorem mismatch_table_miss :
    keyCacheLookup mismatchCache [0x61, 0x62] 2 =
      (none, recordKeyCacheMiss mismatchCache) := by
  apply keyCacheLookup_table_miss (kc := mismatchCache)
    (bytes := [0x61, 0x62]) (len := 2)
    mismatchCache_enabled (by decide) keyCache_notSingle_two
  right
  intro hcond
  have hpref := hcond.2.2
  have hfalse := mismatch_prefix_false
  rw [mismatchCache_candidate] at hpref
  rw [hpref] at hfalse
  cases hfalse

theorem witness_keyCache_table_mismatch :
    keyCacheLookup mismatchCache [0x61, 0x62] 2 =
        (none, recordKeyCacheMiss mismatchCache) ∧
    (recordKeyCacheMiss mismatchCache).misses = mismatchCache.misses + 1 ∧
    (recordKeyCacheMiss mismatchCache).enabled = true ∧
    (keyCacheLookup mismatchCache [0x61, 0x62] 2).2.single =
      mismatchCache.single ∧
    (keyCacheLookup mismatchCache [0x61, 0x62] 2).2.table =
      mismatchCache.table := by
  have hm := mismatch_table_miss
  have hmiss : (recordKeyCacheMiss mismatchCache).misses = 1 := by
    rw [recordKeyCacheMiss_misses]
    unfold mismatchCache keyCacheSetTableSlot initialKeyCache
    rfl
  have hena : (recordKeyCacheMiss mismatchCache).enabled = true := by
    unfold recordKeyCacheMiss keyCacheMissBudget
    decide
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · exact recordKeyCacheMiss_misses mismatchCache
  · exact hena
  · rw [hm]
    rfl
  · rw [hm]
    rfl

private def sampleMissCache : GlobalKeyCache :=
  { initialKeyCache with misses := 7 }

private theorem sampleMissCache_result :
    keyCacheLookup sampleMissCache [0x61] 1 =
      (none, recordKeyCacheMiss sampleMissCache) := by
  apply keyCacheLookup_single_miss (kc := sampleMissCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
  · rfl
  · rfl
  · decide
  · show initialKeyCache.single.getD 0x61 none = none
    exact initial_single_getD 0x61

private theorem sampleMissCache_valid :
    KeyCacheValid sampleSingletons sampleMissCache sampleInvocation := by
  have hv := sample_initial_valid
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len, hv.hash_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, hv.multi_safe⟩
  · show (7 : Nat) ≤ keyCacheMissBudget
    decide
  · intro h
    change keyCacheMissBudget ≤ 7 at h
    unfold keyCacheMissBudget at h
    omega
  · intro h
    simp [sampleMissCache, initialKeyCache] at h
  · intro o
    exact hv.owned_bound o
  · intro o ho
    exact hv.err_disjoint o ho
  · intro o ho
    exact hv.live o ho

theorem witness_keyCache_miss_increment :
    KeyCacheValid sampleSingletons sampleMissCache sampleInvocation ∧
    keyCacheLookup sampleMissCache [0x61] 1 =
        (none, recordKeyCacheMiss sampleMissCache) ∧
    (recordKeyCacheMiss sampleMissCache).misses = 8 ∧
    (recordKeyCacheMiss sampleMissCache).enabled = true ∧
    (keyCacheLookup sampleMissCache [0x61] 1).2.single =
      sampleMissCache.single ∧
    (keyCacheLookup sampleMissCache [0x61] 1).2.table =
      sampleMissCache.table ∧
    (keyCacheLookup sampleMissCache [0x61] 1).2.ids =
      sampleMissCache.ids := by
  have hout := sampleMissCache_result
  have hmiss : (recordKeyCacheMiss sampleMissCache).misses = 8 := by
    unfold recordKeyCacheMiss sampleMissCache initialKeyCache
    simp
  have hena : (recordKeyCacheMiss sampleMissCache).enabled = true := by
    unfold recordKeyCacheMiss keyCacheMissBudget sampleMissCache
    decide
  refine ⟨sampleMissCache_valid, hout, hmiss, hena, ?_, ?_, ?_⟩
  · rw [hout]; rfl
  · rw [hout]; rfl
  · rw [hout]; rfl

private def sampleBudgetCache : GlobalKeyCache :=
  { initialKeyCache with misses := 1023 }

private theorem sampleBudgetCache_valid :
    KeyCacheValid sampleSingletons sampleBudgetCache sampleInvocation := by
  have hv := sample_initial_valid
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len, hv.hash_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, hv.multi_safe⟩
  · show (1023 : Nat) ≤ keyCacheMissBudget
    decide
  · intro h
    change keyCacheMissBudget ≤ 1023 at h
    unfold keyCacheMissBudget at h
    omega
  · intro h
    simp [sampleBudgetCache, initialKeyCache] at h
  · intro o
    exact hv.owned_bound o
  · intro o ho
    exact hv.err_disjoint o ho
  · intro o ho
    exact hv.live o ho

private theorem sampleBudget_cache_miss :
    keyCacheLookup sampleBudgetCache [0x61] 1 =
      (none, recordKeyCacheMiss sampleBudgetCache) := by
  apply keyCacheLookup_single_miss (kc := sampleBudgetCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
  · rfl
  · rfl
  · decide
  · show initialKeyCache.single.getD 0x61 none = none
    exact initial_single_getD 0x61

private theorem budget_after_enabled_false :
    (recordKeyCacheMiss sampleBudgetCache).enabled = false := by
  apply recordKeyCacheMiss_disabled
  unfold sampleBudgetCache keyCacheMissBudget
  decide

private theorem budget_after_lookup :
    keyCacheLookup (recordKeyCacheMiss sampleBudgetCache) [0x61] 1 =
      (none, recordKeyCacheMiss sampleBudgetCache) := by
  unfold keyCacheLookup
  rw [if_pos (Or.inl budget_after_enabled_false)]

theorem witness_keyCache_miss_budget_disable :
    KeyCacheValid sampleSingletons sampleBudgetCache sampleInvocation ∧
    keyCacheLookup sampleBudgetCache [0x61] 1 =
        (none, recordKeyCacheMiss sampleBudgetCache) ∧
    (recordKeyCacheMiss sampleBudgetCache).misses = 1024 ∧
    (recordKeyCacheMiss sampleBudgetCache).enabled = false ∧
    keyCacheLookup (recordKeyCacheMiss sampleBudgetCache) [0x61] 1 =
      (none, recordKeyCacheMiss sampleBudgetCache) ∧
    (keyCacheLookup (recordKeyCacheMiss sampleBudgetCache) [0x61] 1).2.misses =
      1024 := by
  have hout := sampleBudget_cache_miss
  have hmiss : (recordKeyCacheMiss sampleBudgetCache).misses = 1024 := by
    unfold recordKeyCacheMiss sampleBudgetCache initialKeyCache
    simp
  refine ⟨sampleBudgetCache_valid, hout, hmiss, budget_after_enabled_false,
    budget_after_lookup, ?_⟩
  rw [budget_after_lookup, hmiss]

/-! ### Clear witnesses -/

private theorem sampleSingleInv_live3 : sampleSingleInv.heap.live 3 = true := by
  show (sampleInvocation.retainCachedModel 3).heap.live 3 = true
  rw [keyCache_retainCached_live]
  decide

private theorem sampleSingleInv_err3 : 3 ∉ sampleSingleInv.errRefs := by
  have h3 : 3 ∉ sampleInvocation.errRefs := by decide
  simpa [Invocation.errRefs, sampleSingleInv, keyCache_retainCached_err] using h3

private def doubleStore : GlobalKeyCache × Invocation :=
  keyCacheStore sampleSingleCache sampleSingleInv [0x61, 0x62] 2 3

private theorem sampleSingleCache_table_candidate :
    keyCacheTableCandidate sampleSingleCache [0x61, 0x62] 2 =
      emptyKeyCacheSlot := by
  have htable : sampleSingleCache.table = initialKeyCache.table := rfl
  have h := initial_table_candidate (bytes := [0x61, 0x62]) (len := 2)
  unfold keyCacheTableCandidate keyCacheTableSlot at h ⊢
  rw [htable]
  exact h

private theorem sampleSingleCache_table_candidate_none :
    (keyCacheTableCandidate sampleSingleCache [0x61, 0x62] 2).obj = none := by
  rw [sampleSingleCache_table_candidate]
  rfl

private theorem doubleStore_out :
    doubleStore =
      (keyCacheStoreTableUpdate sampleSingleCache [0x61, 0x62] 2 3,
       sampleSingleInv.retainCachedModel 3) := by
  unfold doubleStore
  exact keyCacheStore_table_eq_of_none (kc := sampleSingleCache)
    (inv := sampleSingleInv) (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    sampleSingleCache_enabled (by decide) keyCache_notSingle_two
    sampleSingleCache_table_candidate_none

private theorem doubleStore_post :
    KeyCacheStorePost sampleSingletons sampleSingleCache sampleSingleInv
      [0x61, 0x62] 2 3 :=
  keyCacheStore_contract (S := sampleSingletons) (kc := sampleSingleCache)
    (inv := sampleSingleInv) (bytes := [0x61, 0x62]) (len := 2) (obj := 3)
    sampleSingleCache_valid (by simp)
    (fun _ _ => sampleSingleInv_live3) (fun _ _ => sampleSingleInv_err3)

private theorem doubleStore_valid :
    KeyCacheValid sampleSingletons doubleStore.1 doubleStore.2 :=
  doubleStore_post.1

private theorem doubleStore_multiSafe :
    Invocation.MultiSafe sampleSingletons doubleStore.2 :=
  doubleStore_post.2.1

private theorem sampleSingleCache_ids_occurs3 :
    sampleSingleCache.ids.occurs 3 = 1 := by
  have h := keyCache_single_update_ids_occurs (kc := initialKeyCache)
    (b := 0x61) (obj := 3) (o := 3)
    (by show (List.replicate keyCacheSingleLen none).length = keyCacheSingleLen
        exact keyCacheReplicateLength keyCacheSingleLen none)
    (by decide)
  rw [initialKeyCache_ids, initial_single_getD] at h
  simpa [sampleSingleCache] using h

private theorem doubleStore_ids_occurs3 :
    doubleStore.1.ids.occurs 3 = 2 := by
  have hout := doubleStore_out
  have hocc := keyCache_table_update_ids_occurs (kc := sampleSingleCache)
    (bytes := [0x61, 0x62]) (len := 2) (obj := 3) (o := 3)
    sampleSingleCache_valid.table_len
  rw [sampleSingleCache_table_candidate] at hocc
  rw [show (emptyKeyCacheSlot.obj.toList).occurs 3 = 0 by
    simp [emptyKeyCacheSlot, List.occurs]] at hocc
  rw [sampleSingleCache_ids_occurs3] at hocc
  rw [hout]
  simpa using hocc

theorem witness_keyCache_clear_releases_all :
    KeyCacheValid sampleSingletons doubleStore.1 doubleStore.2 ∧
    Invocation.MultiSafe sampleSingletons doubleStore.2 ∧
    doubleStore.1.ids.occurs 3 = 2 ∧
    (keyCacheClear doubleStore.1 doubleStore.2).1.ids = [] ∧
    (∀ s ∈ (keyCacheClear doubleStore.1 doubleStore.2).1.table,
      s.obj = none) ∧
    (keyCacheClear doubleStore.1 doubleStore.2).1.enabled = false ∧
    (keyCacheClear doubleStore.1 doubleStore.2).1.misses = 0 ∧
    (keyCacheClear doubleStore.1 doubleStore.2).1.tornDown = true ∧
    (keyCacheClear doubleStore.1 doubleStore.2).2 =
      releaseOneAll doubleStore.2
        (doubleStore.1.tableIds ++ doubleStore.1.singleIds) ∧
    (∀ o, (keyCacheClear doubleStore.1 doubleStore.2).2.owned.occurs o =
      doubleStore.2.owned.occurs o - doubleStore.1.ids.occurs o) ∧
    (keyCacheClear doubleStore.1 doubleStore.2).2.err = doubleStore.2.err := by
  have hclear := keyCacheClear_contract doubleStore_valid
  dsimp only at hclear
  rcases hclear with ⟨hvalid, hmulti, hrelEq, hsingle, htableLen, htableNone,
    hids, hen, hmiss, htd, hocc, herr⟩
  exact ⟨doubleStore_valid, doubleStore_multiSafe, doubleStore_ids_occurs3,
    hids, htableNone, hen, hmiss, htd, hrelEq, hocc, herr⟩

theorem witness_keyCache_clear_permanent :
    let out := keyCacheClear doubleStore.1 doubleStore.2
    let b := keyCacheBegin out.1 0
    let l := keyCacheLookup b [0x61] 1
    let s := keyCacheStore b out.2 [0x61] 1 3
    b.tornDown = true ∧ b.enabled = false ∧ b.ids = [] ∧
      l = (none, b) ∧
      s = (b, out.2) ∧
      s.1.tornDown = true ∧ s.1.enabled = false ∧ s.1.ids = [] := by
  exact keyCacheClear_permanent doubleStore_valid 0 [0x61] 1 3

/-! ## Axiom census -/

#print axioms keyCacheSourcePinShape
#print axioms keyCacheSetAt_length
#print axioms keyCacheSetAt_getD_self
#print axioms keyCacheSetAt_mem
#print axioms list_getD_mem
#print axioms occurs_filterMap_cons
#print axioms toList_occurs_filterMap_getD_le
#print axioms occurs_filterMap_setAt
#print axioms keyCacheHash64_lt
#print axioms keyCacheHash_lt
#print axioms keyCacheSlotOfHash_eq_mod
#print axioms keyCacheSlotOfHash_lt
#print axioms keyCachePrefixScan_eq_take
#print axioms keyCachePrefixMatches_eq_take
#print axioms keyCachePrefixMatches_eq_true_iff
#print axioms initialKeyCache_valid
#print axioms keyCacheBegin_contract
#print axioms recordKeyCacheMiss_misses
#print axioms recordKeyCacheMiss_disabled
#print axioms keyCacheLookup_single_hit
#print axioms keyCacheLookup_single_miss
#print axioms keyCacheLookup_table_hit
#print axioms keyCacheLookup_table_miss
#print axioms keyCacheLookup_contract
#print axioms keyCacheStore_gate
#print axioms keyCacheStore_single_dedup
#print axioms keyCacheStore_table_dedup
#print axioms keyCacheStore_contract
#print axioms keyCacheClear_contract
#print axioms keyCacheClear_permanent
#print axioms parserRun_keyCacheBegin_contract
#print axioms parserObject_singleKey_lookup_contract
#print axioms parserString_sharedLookup_contract
#print axioms parserString_store_contract
#print axioms witness_keyCache_hash_values
#print axioms witness_keyCache_initial
#print axioms witness_keyCache_begin_doc_within_limit
#print axioms witness_keyCache_begin_doc_over_limit
#print axioms witness_keyCache_begin_torn_down
#print axioms witness_keyCache_begin_preserves_entry
#print axioms witness_keyCache_single_store_lookup_hit
#print axioms witness_keyCache_single_store_dedup
#print axioms witness_keyCache_single_store_overwrite
#print axioms witness_keyCache_table_store_lookup_hit
#print axioms witness_keyCache_store_prefix_trailing
#print axioms witness_keyCache_table_mismatch
#print axioms witness_keyCache_miss_increment
#print axioms witness_keyCache_miss_budget_disable
#print axioms witness_keyCache_clear_releases_all
#print axioms witness_keyCache_clear_permanent

end Zjson.ParserProof.FusedRefinement
