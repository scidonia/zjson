/-
The shipped encoder's quoted/key writers and escaping-body writers
(`python/src/zigolean_dumps.zig:659-836`) over the cursor of
`Encoder.CursorSource`, against D1's byte-level escaping.

What is proved here:

* the list view of D1's `escapeBytes` (`escapeList`), its append law, the
  sixfold worst case, and the "clean body is copied raw" identity;
* the quoted functional model `quotedBody` (opening quote, escaped body,
  closing quote, optional colon) and its room bound;
* the clean-prefix scan contract `CleanPrefixSpec` as the wall
  `CleanPrefixWall` with its byte-wise reference realization, so the SIMD block
  load/store stays outside the model while the scan's *outcome* is exact;
* the bit-mask predicate `specialMask1` equals the table's `needsEscapeSrc` for
  every byte, which is what lets the block loops be modelled byte-wise;
* `escapeBodyReserved` and `escapeBodyFrom` under their reservations,
  including the wide-tail `6 * remaining + 16` budget;
* `putReservedQuoted` / `putCheckedQuoted` and the `putString`/`putKey`
  dispatch with the 512-byte threshold, and the `Refines` instance of
  `putString`.

Pinned slices (whole file `python/src/zigolean_dumps.zig`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`):
`putString` `:659-662` (`e62c0fae…5d4f`), `putReservedQuoted` `:692-721`
(`6c9abd7e…e283`), `putStringReserved`/`putKey`/`putKeyReserved` `:667-685`
(`2c022fe2…3b48`), `putCheckedQuoted` `:725-741` (`a46ed15a…3711`),
`escapeBodyReserved` `:746-774` (`a24c677d…4705`), `escapeBodyFrom`
`:778-836` (`b96c2d2c…6ae2`).

The SIMD and scan helpers remain behind the `CleanPrefixWall` and are not
modelled internally; each helper below has its exact source slice pinned in
`python/src/zigolean_dumps.zig` (the final row names the byte-wise predicate
transcribed from the four mask helpers, not a single source slice):

| helper | lines | sha256 |
| --- | --- | --- |
| `specialMask32` | 1090-1095 | `874cbd3ea33b7a6fd21922610c4a09c7cc046e0c01275e076c7c74c682d35fcb` |
| `specialMask8` | 1184-1189 | `fd40dc6d31b82e822313a1556f14bce9ed98c15640df2010eeb3088c2735153a` |
| `specialMask4` | 1192-1197 | `b14f92110b605c08ca404a4946b99b1f86f67b575d71f2bba4fcadddc2e5ddab` |
| `cleanWord` | 1202-1210 | `ae7fd1bc583bf0f46258727126aeaa97e69772aaf8955721aecdd29f3fd3f4ef` |
| `copyCleanPrefix` | 1219-1268 | `c97f153fcadc0e3755994e188ede88c6412896fa3bd940106de2c40f489ce160` |
| `specialMask` | 1271-1276 | `ae98f2bd2d2074864e8602f33ef5c3557afcb00c973fcb75a529a3d3aed4a130` |
| `specialMask1` (byte-wise predicate transcription of the four mask helpers `specialMask32`, `specialMask8`, `specialMask4`, `specialMask`) | 1090-1095, 1184-1189, 1192-1197, 1271-1276 | the four exact slice digests in the rows above |

The code-point/UTF-8 layer (`encodeCharsShipped`) is a separate adapter bridge
and is not claimed here.
-/
import Zjson.Theory.ZigSubset.Encoder.CursorSource
import Zjson.Theory.ZigSubset.Encoder.EscapeSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open ByteString
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned string source slices -/

/-- Exact text of `Cursor.putString` (`python/src/zigolean_dumps.zig:659-662`),
sha256 `e62c0fae…5d4f`. -/
def putStringSourceText : String :=
  "    pub inline fn putString(self: *Cursor, value: []const u8) EncodeError!void {\n" ++
  "        if (value.len <= string_reserve_limit) return self.putReservedQuoted(value, false, true);\n" ++
  "        return self.putCheckedQuoted(value, false);\n" ++
  "    }\n"

def putStringSha256 : String :=
  "e62c0faeb9e95bd5eed1a6aa2e90fa3680ddcd230ae5ba14033aae9760995d4f"

/-- Exact text of `Cursor.putReservedQuoted`
(`python/src/zigolean_dumps.zig:692-721`), sha256 `6c9abd7e…e283`. -/
def putReservedQuotedSourceText : String :=
  "    inline fn putReservedQuoted(\n" ++
  "        self: *Cursor,\n" ++
  "        value: []const u8,\n" ++
  "        key: bool,\n" ++
  "        comptime checked: bool,\n" ++
  "    ) EncodeError!void {\n" ++
  "        const suffix = 2 + @as(usize, @intFromBool(key));\n" ++
  "        if (comptime checked) {\n" ++
  "            const need = std.math.add(usize, value.len, suffix) catch return error.NoMemory;\n" ++
  "            if (need > self.room()) try self.refill(need);\n" ++
  "        }\n" ++
  "        const start = self.p;\n" ++
  "        start[0] = '\"';\n" ++
  "        const copied = copyCleanPrefix(start + 1, value);\n" ++
  "        if (copied == value.len) {\n" ++
  "            start[value.len + 1] = '\"';\n" ++
  "            if (key) start[value.len + 2] = ':';\n" ++
  "            self.p = start + value.len + suffix;\n" ++
  "            return;\n" ++
  "        }\n" ++
  "        self.p = start + 1 + copied;\n" ++
  "        // From the first escaped block on, every byte may grow to six.  Only\n" ++
  "        // this tail is reserved wide, never the whole body.\n" ++
  "        const remaining = value.len - copied;\n" ++
  "        const extra = 6 * remaining + 16;\n" ++
  "        if (extra > self.room()) try self.refill(extra);\n" ++
  "        try self.escapeBodyReserved(value, copied);\n" ++
  "        try self.putByte('\"');\n" ++
  "        if (key) try self.putByte(':');\n" ++
  "    }\n"

def putReservedQuotedSha256 : String :=
  "6c9abd7e63f6c13064a9379a0626558eec0406c6e3844803d66f5e806bc0e283"

/-- Exact text of `Cursor.putStringReserved`, `Cursor.putKey` and
`Cursor.putKeyReserved` (`python/src/zigolean_dumps.zig:667-685`),
sha256 `2c022fe2…3b48`. -/
def putStringReservedSourceText : String :=
  "    /// checked writer.\n" ++
  "    pub inline fn putStringReserved(self: *Cursor, value: []const u8) EncodeError!void {\n" ++
  "        if (value.len <= scalar_room - 3) return self.putReservedQuoted(value, false, false);\n" ++
  "        return self.putString(value);\n" ++
  "    }\n" ++
  "\n" ++
  "    /// An object key: the quoted string and its separating colon.\n" ++
  "    pub inline fn putKey(self: *Cursor, value: []const u8) EncodeError!void {\n" ++
  "        if (value.len <= string_reserve_limit) return self.putReservedQuoted(value, true, true);\n" ++
  "        return self.putCheckedQuoted(value, true);\n" ++
  "    }\n" ++
  "\n" ++
  "    /// A key written after its container loop reserved `scalar_room` bytes\n" ++
  "    /// and wrote the separator.  A body whose quote, colon and escapes fit\n" ++
  "    /// that span skips the capacity test.\n" ++
  "    pub inline fn putKeyReserved(self: *Cursor, value: []const u8) EncodeError!void {\n" ++
  "        if (value.len <= scalar_room - 4) return self.putReservedQuoted(value, true, false);\n" ++
  "        return self.putKey(value);\n" ++
  "    }\n"

def putStringReservedSha256 : String :=
  "2c022fe2b937ed9a30dd0a74d6c5dd3210fae23fa087dc54c9e83ff193d13b48"

/-- Exact text of `Cursor.putCheckedQuoted`
(`python/src/zigolean_dumps.zig:725-741`), sha256 `a46ed15a…3711`. -/
def putCheckedQuotedSourceText : String :=
  "    inline fn putCheckedQuoted(self: *Cursor, value: []const u8, key: bool) EncodeError!void {\n" ++
  "        const need = std.math.add(usize, value.len, 2 + @as(usize, @intFromBool(key))) catch return error.NoMemory;\n" ++
  "        if (need > self.room()) try self.refill(need);\n" ++
  "        const start = self.p;\n" ++
  "        start[0] = '\"';\n" ++
  "        const copied = copyCleanPrefix(start + 1, value);\n" ++
  "        if (copied == value.len) {\n" ++
  "            start[value.len + 1] = '\"';\n" ++
  "            if (key) start[value.len + 2] = ':';\n" ++
  "            self.p = start + need;\n" ++
  "            return;\n" ++
  "        }\n" ++
  "        self.p = start + 1 + copied;\n" ++
  "        try self.escapeBodyFrom(value, copied);\n" ++
  "        try self.putByte('\"');\n" ++
  "        if (key) try self.putByte(':');\n" ++
  "    }\n"

def putCheckedQuotedSha256 : String :=
  "a46ed15a89aab46ede75d23a2695e6ff55f940bbbf93e5a7bd43ef86c3833711"

/-- Exact text of `Cursor.escapeBodyReserved`
(`python/src/zigolean_dumps.zig:746-774`), sha256 `a24c677d…4705`. -/
def escapeBodyReservedSourceText : String :=
  "    inline fn escapeBodyReserved(self: *Cursor, value: []const u8, from: usize) EncodeError!void {\n" ++
  "        var src: usize = from;\n" ++
  "        var dst = self.p;\n" ++
  "        while (src + 16 <= value.len) {\n" ++
  "            const block: @Vector(16, u8) = value[src..][0..16].*;\n" ++
  "            @as(*align(1) @Vector(16, u8), @ptrCast(dst)).* = block;\n" ++
  "            const mask = specialMask(block);\n" ++
  "            if (mask == 0) {\n" ++
  "                src += 16;\n" ++
  "                dst += 16;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            const clean = @ctz(mask);\n" ++
  "            src += clean;\n" ++
  "            dst += clean;\n" ++
  "            dst += writeEscape(dst, value[src]);\n" ++
  "            src += 1;\n" ++
  "        }\n" ++
  "        while (src < value.len) : (src += 1) {\n" ++
  "            const b = value[src];\n" ++
  "            if (needsEscape(b)) {\n" ++
  "                dst += writeEscape(dst, b);\n" ++
  "            } else {\n" ++
  "                dst[0] = b;\n" ++
  "                dst += 1;\n" ++
  "            }\n" ++
  "        }\n" ++
  "        self.p = dst;\n" ++
  "    }\n"

def escapeBodyReservedSha256 : String :=
  "a24c677db6f48f13ca8d6a1632d977da3dca16bcf0aba76d6298dbdb3d5e4705"

/-- Exact text of `Cursor.escapeBodyFrom`
(`python/src/zigolean_dumps.zig:778-836`), sha256 `b96c2d2c…6ae2`. -/
def escapeBodyFromSourceText : String :=
  "    fn escapeBodyFrom(self: *Cursor, value: []const u8, from: usize) EncodeError!void {\n" ++
  "        var i: usize = from;\n" ++
  "        var run: usize = from;\n" ++
  "        while (i + 32 <= value.len) {\n" ++
  "            const block: @Vector(32, u8) = @bitCast(value[i..][0..32].*);\n" ++
  "            const mask = specialMask32(block);\n" ++
  "            if (mask == 0) {\n" ++
  "                // A clean block after an escape still owes the bytes between\n" ++
  "                // the last escape and this block.\n" ++
  "                if (run < i) try self.appendBytes(value[run..i]);\n" ++
  "                if (self.room() < 32) try self.refill(32);\n" ++
  "                @as(*align(1) @Vector(32, u8), @ptrCast(self.p)).* = block;\n" ++
  "                self.p += 32;\n" ++
  "                i += 32;\n" ++
  "                run = i;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            const end = i + 32;\n" ++
  "            var bits = mask;\n" ++
  "            while (bits != 0) {\n" ++
  "                const pos = i + @as(usize, @ctz(bits));\n" ++
  "                if (pos > run) try self.appendBytes(value[run..pos]);\n" ++
  "                try self.putEscape(value[pos]);\n" ++
  "                run = pos + 1;\n" ++
  "                bits &= bits - 1;\n" ++
  "            }\n" ++
  "            i = end;\n" ++
  "        }\n" ++
  "        while (i + 8 <= value.len) {\n" ++
  "            const word: u64 = @bitCast(value[i..][0..8].*);\n" ++
  "            if (cleanWord(word)) {\n" ++
  "                if (run < i) try self.appendBytes(value[run..i]);\n" ++
  "                if (self.room() < 8) try self.refill(8);\n" ++
  "                @as(*align(1) u64, @ptrCast(self.p)).* = word;\n" ++
  "                self.p += 8;\n" ++
  "                i += 8;\n" ++
  "                run = i;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            const end = i + 8;\n" ++
  "            while (i < end) : (i += 1) {\n" ++
  "                const b = value[i];\n" ++
  "                if (needsEscape(b)) {\n" ++
  "                    if (i > run) try self.appendBytes(value[run..i]);\n" ++
  "                    try self.putEscape(b);\n" ++
  "                    run = i + 1;\n" ++
  "                }\n" ++
  "            }\n" ++
  "        }\n" ++
  "        while (i < value.len) : (i += 1) {\n" ++
  "            const b = value[i];\n" ++
  "            if (needsEscape(b)) {\n" ++
  "                if (i > run) try self.appendBytes(value[run..i]);\n" ++
  "                try self.putEscape(b);\n" ++
  "                run = i + 1;\n" ++
  "            }\n" ++
  "        }\n" ++
  "        if (run < value.len) try self.appendBytes(value[run..]);\n" ++
  "    }\n"

def escapeBodyFromSha256 : String :=
  "b96c2d2c465d5a8dcc91d405f60594ae372b7f3e21c5dd4539a244209fa76ae2"

/-! ## Pinned SIMD wall helper slices -/

/-- Exact text of `specialMask32` (`python/src/zigolean_dumps.zig:1090-1095`),
sha256 `874cbd3e…5fcb`. -/
def specialMask32SourceText : String :=
  "inline fn specialMask32(block: @Vector(32, u8)) u32 {\n" ++
  "    const control = block < @as(@Vector(32, u8), @splat(0x20));\n" ++
  "    const quote = block == @as(@Vector(32, u8), @splat('\"'));\n" ++
  "    const backslash = block == @as(@Vector(32, u8), @splat('\\\\'));\n" ++
  "    return @bitCast(control | quote | backslash);\n" ++
  "}\n"

def specialMask32Sha256 : String :=
  "874cbd3ea33b7a6fd21922610c4a09c7cc046e0c01275e076c7c74c682d35fcb"

/-- Exact text of `specialMask8` (`:1184-1189`), sha256 `fd40dc6d…153a`. -/
def specialMask8SourceText : String :=
  "inline fn specialMask8(block: @Vector(8, u8)) u8 {\n" ++
  "    const control = block < @as(@Vector(8, u8), @splat(0x20));\n" ++
  "    const quote = block == @as(@Vector(8, u8), @splat('\"'));\n" ++
  "    const backslash = block == @as(@Vector(8, u8), @splat('\\\\'));\n" ++
  "    return @bitCast(control | quote | backslash);\n" ++
  "}\n"

def specialMask8Sha256 : String :=
  "fd40dc6d31b82e822313a1556f14bce9ed98c15640df2010eeb3088c2735153a"

/-- Exact text of `specialMask4` (`:1192-1197`), sha256 `b14f9211…ddab`. -/
def specialMask4SourceText : String :=
  "inline fn specialMask4(block: @Vector(4, u8)) u4 {\n" ++
  "    const control = block < @as(@Vector(4, u8), @splat(0x20));\n" ++
  "    const quote = block == @as(@Vector(4, u8), @splat('\"'));\n" ++
  "    const backslash = block == @as(@Vector(4, u8), @splat('\\\\'));\n" ++
  "    return @bitCast(control | quote | backslash);\n" ++
  "}\n"

def specialMask4Sha256 : String :=
  "b14f92110b605c08ca404a4946b99b1f86f67b575d71f2bba4fcadddc2e5ddab"

/-- Exact text of `cleanWord` (`:1202-1210`), sha256 `ae7fd1bc…f4ef`. -/
def cleanWordSourceText : String :=
  "inline fn cleanWord(word: u64) bool {\n" ++
  "    const low = word -% @as(u64, 0x2020202020202020);\n" ++
  "    const below_32 = low & ~word & @as(u64, 0x8080808080808080);\n" ++
  "    const quote = word ^ @as(u64, 0x2222222222222222);\n" ++
  "    const has_quote = (quote -% @as(u64, 0x0101010101010101)) & ~quote & @as(u64, 0x8080808080808080);\n" ++
  "    const slash = word ^ @as(u64, 0x5c5c5c5c5c5c5c5c);\n" ++
  "    const has_slash = (slash -% @as(u64, 0x0101010101010101)) & ~slash & @as(u64, 0x8080808080808080);\n" ++
  "    return (below_32 | has_quote | has_slash) == 0;\n" ++
  "}\n"

def cleanWordSha256 : String :=
  "ae7fd1bc583bf0f46258727126aeaa97e69772aaf8955721aecdd29f3fd3f4ef"

/-- Exact text of `copyCleanPrefix` (`:1219-1268`), sha256 `c97f153f…e160`. -/
def copyCleanPrefixSourceText : String :=
  "inline fn copyCleanPrefix(out: [*]u8, value: []const u8) usize {\n" ++
  "    const len = value.len;\n" ++
  "    if (len >= 16) {\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i + 16 <= len) : (i += 16) {\n" ++
  "            const block: @Vector(16, u8) = value[i..][0..16].*;\n" ++
  "            if (specialMask(block) != 0) return i;\n" ++
  "            out[i..][0..16].* = block;\n" ++
  "        }\n" ++
  "        if (i < len) {\n" ++
  "            const start = len - 16;\n" ++
  "            const tail: @Vector(16, u8) = value[start..][0..16].*;\n" ++
  "            if (specialMask(tail) != 0) return start;\n" ++
  "            out[start..][0..16].* = tail;\n" ++
  "        }\n" ++
  "        return len;\n" ++
  "    }\n" ++
  "    if (len >= 8) {\n" ++
  "        const head: @Vector(8, u8) = value[0..8].*;\n" ++
  "        if (specialMask8(head) != 0) return 0;\n" ++
  "        @as(*align(1) @Vector(8, u8), @ptrCast(out)).* = head;\n" ++
  "        if (len == 8) return len;\n" ++
  "        const tail: @Vector(8, u8) = value[len - 8 ..][0..8].*;\n" ++
  "        if (specialMask8(tail) != 0) return 0;\n" ++
  "        @as(*align(1) @Vector(8, u8), @ptrCast(out + len - 8)).* = tail;\n" ++
  "        return len;\n" ++
  "    }\n" ++
  "    if (len >= 4) {\n" ++
  "        const head: @Vector(4, u8) = value[0..4].*;\n" ++
  "        if (specialMask4(head) != 0) return 0;\n" ++
  "        if (len == 4) {\n" ++
  "            @as(*align(1) @Vector(4, u8), @ptrCast(out)).* = head;\n" ++
  "            return len;\n" ++
  "        }\n" ++
  "        const tail: @Vector(4, u8) = value[len - 4 ..][0..4].*;\n" ++
  "        if (specialMask4(tail) != 0) return 0;\n" ++
  "        @as(*align(1) @Vector(4, u8), @ptrCast(out)).* = head;\n" ++
  "        @as(*align(1) @Vector(4, u8), @ptrCast(out + len - 4)).* = tail;\n" ++
  "        return len;\n" ++
  "    }\n" ++
  "    // A body shorter than one machine word is cheaper to test and copy byte\n" ++
  "    // by byte than through the escape table's indexed load.\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < len) : (i += 1) {\n" ++
  "        const b = value[i];\n" ++
  "        if (b < 0x20 or b == '\"' or b == '\\\\') return 0;\n" ++
  "        out[i] = b;\n" ++
  "    }\n" ++
  "    return len;\n" ++
  "}\n"

def copyCleanPrefixSha256 : String :=
  "c97f153fcadc0e3755994e188ede88c6412896fa3bd940106de2c40f489ce160"

/-- Exact text of `specialMask` (`:1271-1276`), sha256 `ae98f2bd…a130`. -/
def specialMaskSourceText : String :=
  "inline fn specialMask(block: @Vector(16, u8)) u16 {\n" ++
  "    const control = block < @as(@Vector(16, u8), @splat(0x20));\n" ++
  "    const quote = block == @as(@Vector(16, u8), @splat('\"'));\n" ++
  "    const backslash = block == @as(@Vector(16, u8), @splat('\\\\'));\n" ++
  "    return @bitCast(control | quote | backslash);\n" ++
  "}\n"

def specialMaskSha256 : String :=
  "ae98f2bd2d2074864e8602f33ef5c3557afcb00c973fcb75a529a3d3aed4a130"

/-! ## The list view of D1's escaping -/

/-- D1's `escapeBytes` as a list operation. -/
def escapeList (l : List UInt8) : List UInt8 :=
  l.flatMap (fun b => (Zjson.Python.Dumps.escapeByte b).data.toList)

theorem escapeList_append (a b : List UInt8) :
    escapeList (a ++ b) = escapeList a ++ escapeList b := by
  simp [escapeList, List.flatMap_append]

/-- A byte that the shipped table copies raw is its own escape. -/
theorem escapeByte_clean (b : UInt8) (h : needsEscapeSrc b = false) :
    (Zjson.Python.Dumps.escapeByte b).data.toList = [b] := by
  have hspec := ((escape_table_spec b).2.2.2 h).2
  rw [hspec, ByteString.data_toList_literal]

/-- Every shipped table row's length byte is at most six. -/
theorem rowLen_le_six (b : UInt8) : rowLen b ≤ 6 := by
  have hmem : b.toNat ∈ List.range 256 := List.mem_range.mpr (by simpa using b.toNat_lt)
  have hcheck : ((List.range 256).all (fun i => decide (rowLen (UInt8.ofNat i) ≤ 6))) = true := by
    decide
  have h := List.all_eq_true.mp hcheck b.toNat hmem
  rw [show UInt8.ofNat b.toNat = b from UInt8.ofNat_toNat] at h
  exact of_decide_eq_true h

/-- One escaped byte is at most six bytes long. -/
theorem escapeByte_len_le (b : UInt8) :
    (Zjson.Python.Dumps.escapeByte b).data.toList.length ≤ 6 := by
  by_cases h : needsEscapeSrc b = true
  · obtain ⟨hlen, _⟩ := (escape_table_spec b).2.2.1 h
    rw [← hlen]
    exact rowLen_le_six b
  · have hb : needsEscapeSrc b = false := by
      cases hh : needsEscapeSrc b <;> simp_all
    rw [escapeByte_clean b hb]
    simp

/-- The sixfold worst case of the escaping writer. -/
theorem escapeList_length_le (l : List UInt8) :
    (escapeList l).length ≤ 6 * l.length := by
  induction l with
  | nil => simp [escapeList]
  | cons b bs ih =>
      simp only [escapeList, List.flatMap_cons, List.length_append, List.length_cons]
      have ih' := ih
      simp only [escapeList] at ih'
      have := escapeByte_len_le b
      omega

/-- A clean body is copied raw. -/
theorem escapeList_eq_self_of_clean {l : List UInt8}
    (h : ∀ b ∈ l, needsEscapeSrc b = false) : escapeList l = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      have hb : needsEscapeSrc b = false := h b (by simp)
      have hbs : ∀ x ∈ bs, needsEscapeSrc x = false := fun x hx => h x (by simp [hx])
      simp only [escapeList, List.flatMap_cons]
      rw [escapeByte_clean b hb]
      have hbs' := ih hbs
      simp only [escapeList] at hbs'
      rw [hbs']
      rfl

/-! ## The quoted functional model -/

/-- The quoted body: opening quote, escaped body, closing quote, and (for a
key) the separating colon. -/
def quotedBody (key : Bool) (body : List UInt8) : List UInt8 :=
  0x22 :: (escapeList body ++ [0x22] ++ (if key then [0x3A] else []))

theorem quotedBody_length_le {body : List UInt8} (h : body.length ≤ 512) :
    (quotedBody false body).length ≤ 6 * body.length + 2 ∧
      (quotedBody true body).length ≤ 6 * body.length + 3 := by
  have h1 := escapeList_length_le body
  constructor <;> simp [quotedBody] <;> omega

/-! ## The clean-prefix scan -/

/-- `copyCleanPrefix`'s documented contract: the returned count is within the
value, every byte before it is clean, and a short count names an escape there. -/
def CleanPrefixSpec (value : List UInt8) (copied : Nat) : Prop :=
  copied ≤ value.length ∧
    (∀ k, k < copied → needsEscapeSrc (value.getD k 0) = false) ∧
    (copied < value.length → needsEscapeSrc (value.getD copied 0) = true)

/-- The scan wall: the SIMD block loop's *outcome*, with the block loads and
stores left outside the model. -/
structure CleanPrefixWall (scan : List UInt8 → Nat) : Prop where
  spec : ∀ value, CleanPrefixSpec value (scan value)

/-- The byte-wise reference scan. -/
def cleanPrefixRef : List UInt8 → Nat
  | [] => 0
  | b :: bs => if needsEscapeSrc b then 0 else 1 + cleanPrefixRef bs

theorem cleanPrefixRef_spec (value : List UInt8) :
    CleanPrefixSpec value (cleanPrefixRef value) := by
  induction value with
  | nil => simp [CleanPrefixSpec, cleanPrefixRef]
  | cons b bs ih =>
      unfold cleanPrefixRef
      by_cases hb : needsEscapeSrc b = true
      · rw [if_pos hb]
        refine ⟨by simp, by intro k hk; omega, ?_⟩
        intro _
        simpa using hb
      · have hbf : needsEscapeSrc b = false := by
          cases h : needsEscapeSrc b <;> simp_all
        rw [if_neg hb]
        obtain ⟨ih1, ih2, ih3⟩ := ih
        refine ⟨by simp; omega, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hbf
          | succ k =>
              have hk' : k < cleanPrefixRef bs := by omega
              simpa only [List.getD_cons_succ] using ih2 k hk'
        · intro hlt
          have hlt' : cleanPrefixRef bs < bs.length := by
            simp only [List.length_cons] at hlt
            omega
          have hd : (b :: bs).getD (1 + cleanPrefixRef bs) 0 =
              bs.getD (cleanPrefixRef bs) 0 := by
            rw [Nat.add_comm 1 (cleanPrefixRef bs)]
            simp only [List.getD_cons_succ]
          rw [hd]
          exact ih3 hlt'

theorem cleanPrefixWall_ref : CleanPrefixWall cleanPrefixRef :=
  ⟨cleanPrefixRef_spec⟩

theorem cleanPrefixRef_quote : cleanPrefixRef [0x22] = 0 ∧
    needsEscapeSrc 0x22 = true ∧ cleanPrefixRef [0x61, 0x62, 0x63] = 3 := by
  decide

/-- Every byte of a clean prefix is clean. -/
theorem clean_take {value : List UInt8} {copied : Nat}
    (h : ∀ k, k < copied → needsEscapeSrc (value.getD k 0) = false) :
    ∀ b ∈ value.take copied, needsEscapeSrc b = false := by
  induction value generalizing copied with
  | nil => intro b hb; simp at hb
  | cons x xs ih =>
      intro b hb
      cases copied with
      | zero => simp at hb
      | succ n =>
          simp only [List.take_succ_cons, List.mem_cons] at hb
          rcases hb with rfl | hb
          · have := h 0 (by omega)
            simpa using this
          · exact ih (fun k hk => by
              have := h (k + 1) (by omega)
              simpa [List.getD_cons_succ] using this) b hb

/-! ## The SIMD mask predicate -/

/-- The `specialMask`/`specialMask8`/`specialMask4`/`specialMask32` predicate for
one byte: control, quote, or backslash. -/
def specialMask1 (b : UInt8) : Bool :=
  decide (b < 0x20 ∨ b = 0x22 ∨ b = 0x5C)

private def maskCheck : Bool :=
  (List.range 256).all (fun i => specialMask1 (UInt8.ofNat i) == needsEscapeSrc (UInt8.ofNat i))

private theorem maskCheck_true : maskCheck = true := by decide

/-- The block loops' mask predicate is exactly the table's `needsEscape`, so
modelling those loops byte by byte loses nothing. -/
theorem specialMask1_spec (b : UInt8) :
    specialMask1 b = true ↔ needsEscapeSrc b = true := by
  have hmem : b.toNat ∈ List.range 256 := List.mem_range.mpr (by simpa using b.toNat_lt)
  have h := List.all_eq_true.mp maskCheck_true b.toNat hmem
  rw [show UInt8.ofNat b.toNat = b from UInt8.ofNat_toNat] at h
  simp only [beq_iff_eq] at h
  rw [h]

/-- The mask predicate as an equality, for the block-loop transcription. -/
theorem specialMask1_eq (b : UInt8) : specialMask1 b = needsEscapeSrc b := by
  cases h1 : specialMask1 b <;> cases h2 : needsEscapeSrc b
  · rfl
  · exact absurd ((specialMask1_spec b).mpr h2) (by simp [h1])
  · exact absurd ((specialMask1_spec b).mp h1) (by simp [h2])
  · rfl

/-! ## The reserved escaping body -/

/-- The escaping body under the wide reservation: the sixfold tail is written
unchecked. -/
def escapeBodyReservedM (m : Mem) (c : CursorState) (value : List UInt8)
    (off : Nat) : Option (Mem × CursorState) :=
  putUncheckedM m c (escapeList (value.drop off))

/-- The source's budget: a tail of `n - rem` bytes reserves `6 * (n - rem) + 16`,
which covers both the last 16-byte block store and the 8-byte escape word. -/
theorem reserved_room_covers_block {n rem used : Nat} (hrem : rem ≤ n)
    (hused : used ≤ 6 * (n - rem)) : used + 16 ≤ 6 * n + 16 := by
  omega

theorem escapeBodyReserved_spec {m : Mem} {c : CursorState} {value : List UInt8}
    {off : Nat} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hfrom : off ≤ value.length)
    (hroom : 6 * (value.length - off) + 16 ≤ c.room)
    (h : escapeBodyReservedM m c value off = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ escapeList (value.drop off)) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap ∧
      (escapeList (value.drop off)).length ≤ 6 * (value.length - off) := by
  have hesc := escapeList_length_le (value.drop off)
  rw [List.length_drop] at hesc
  have hroom' : (escapeList (value.drop off)).length ≤ c.room := by omega
  have hspec := putUnchecked_spec hwf hc hbytes hbw hroom' h
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2, hesc⟩

/-! ## The checked escaping body -/

/-- The checked escaping body: each block and each escape makes room first. -/
def escapeBodyFromM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (off : Nat) :
    Option (Mem × CursorState) :=
  appendBytesM ensure m c (escapeList (value.drop off))

theorem escapeBodyFrom_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {off : Nat}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * (value.length - off) + 16 < 2 ^ 64)
    (hfrom : off ≤ value.length)
    (h : escapeBodyFromM ensure m c value off = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ escapeList (value.drop off)) ∧
      BufferHeapWritable c'.buf ∧
      (c'.pending = c.pending + (escapeList (value.drop off)).length ∨
        c'.buf.len + c'.pending = c.used + (escapeList (value.drop off)).length) := by
  have hesc := escapeList_length_le (value.drop off)
  rw [List.length_drop] at hesc
  have hneed : c.used + (escapeList (value.drop off)).length < 2 ^ 64 := by omega
  have hspec := appendBytes_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed h
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, Or.inr hspec.2.2.2.2⟩

/-! ## The tails after the clean prefix -/

/-- The wide tail: escaped remainder, closing quote, optional colon. -/
def quotedTailReservedM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (off : Nat) (key : Bool) :
    Option (Mem × CursorState) :=
  escapeBodyReservedM m c value off >>= fun p4 =>
    putByteM ensure p4.1 p4.2 0x22 >>= fun p5 =>
      (if key then putByteM ensure p5.1 p5.2 0x3A else some (p5.1, p5.2))

/-- The checked tail: the checked escaping body, closing quote, optional
colon. -/
def quotedTailCheckedM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (off : Nat) (key : Bool) :
    Option (Mem × CursorState) :=
  escapeBodyFromM ensure m c value off >>= fun p4 =>
    putByteM ensure p4.1 p4.2 0x22 >>= fun p5 =>
      (if key then putByteM ensure p5.1 p5.2 0x3A else some (p5.1, p5.2))

/-- The closing quote and optional colon on the same cursor. -/
private theorem colon_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {bs : List UInt8} {key : Bool} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + 16 < 2 ^ 64)
    (h : (if key then putByteM ensure m c 0x3A else some (m, c)) = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ (if key then [0x3A] else [])) ∧ BufferHeapWritable c'.buf := by
  by_cases hk : key
  · simp only [hk] at h
    have hspec := putByte_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed h
    refine ⟨hspec.1, hspec.2.1, ?_, hspec.2.2.2.1⟩
    simpa [hk] using hspec.2.2.1
  · have hkf : key = false := by cases key <;> simp_all
    simp only [hkf] at h
    cases h
    refine ⟨hwf, hc, ?_, hbw⟩
    simpa [hkf] using hbytes

/-- A byte write that leaves the cursor with room does not refill: it is the
one-step `setByte`, keeping the capacity. -/
private theorem putByteM_of_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {x : UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : 1 ≤ c.room)
    (h : putByteM ensure m c x = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ [x]) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 ∧ c'.buf.cap = c.buf.cap := by
  have hfull : ¬ c.used = c.buf.cap := by
    simp only [CursorState.room] at hroom
    have := hc.fits
    omega
  have hk : c.used < c.buf.cap := by
    simp only [CursorState.room] at hroom
    have := hc.fits
    omega
  unfold putByteM at h
  rw [if_neg hfull] at h
  obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, c1⟩ := r1
  cases hr1
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  cases hfin
  have hstep := putByteStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2
  have hcap := setByte_cap hr2
  exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2, hcap⟩

/-- The closing quote and optional colon when the cursor has room. -/
private theorem colon_spec_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {bs : List UInt8} {key : Bool} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : 1 ≤ c.room)
    (h : (if key then putByteM ensure m c 0x3A else some (m, c)) = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ (if key then [0x3A] else [])) ∧ BufferHeapWritable c'.buf := by
  by_cases hk : key
  · simp only [hk] at h
    have hspec := putByteM_of_room ensure hwf hc hbytes hbw hroom h
    refine ⟨hspec.1, hspec.2.1, ?_, hspec.2.2.2.1⟩
    simpa [hk] using hspec.2.2.1
  · have hkf : key = false := by cases key <;> simp_all
    simp only [hkf] at h
    cases h
    refine ⟨hwf, hc, ?_, hbw⟩
    simpa [hkf] using hbytes

theorem quotedTailReserved_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {off : Nat} {key : Bool}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hfrom : off ≤ value.length)
    (hsize : c.used + 6 * (value.length - off) + 16 < 2 ^ 64)
    (hroom : 6 * (value.length - off) + 16 ≤ c.room)
    (h : quotedTailReservedM ensure m c value off key = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ (escapeList (value.drop off) ++ [0x22] ++
        (if key then [0x3A] else []))) ∧
      BufferHeapWritable c'.buf := by
  unfold quotedTailReservedM at h
  obtain ⟨p4, hp4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m4, c4⟩ := p4
  obtain ⟨p5, hp5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m5, c5⟩ := p5
  obtain ⟨hwf4, hc4, hbytes4, hbw4, hcap4, hlen4⟩ :=
    escapeBodyReserved_spec hwf hc hbytes hbw hfrom hroom hp4
  have hused4 : c4.used = c.used + (escapeList (value.drop off)).length := by
    have h := hbytes4.1
    have hb := hbytes.1
    simp only [CursorState.used, List.length_append] at h hb ⊢
    omega
  have hroom4 : 16 ≤ c4.room := by
    simp only [CursorState.room] at hroom ⊢
    rw [hcap4, hused4]
    have hesc : (escapeList (value.drop off)).length ≤ 6 * (value.length - off) := hlen4
    have hfit := hc.fits
    omega
  have hroom4' : 1 ≤ c4.room := by omega
  have hstep5 := putByteM_of_room ensure hwf4 hc4 hbytes4 hbw4 hroom4' hp5
  obtain ⟨hwf5, hc5, hbytes5, hbw5, hused5, hcap5⟩ := hstep5
  have hroom5 : 1 ≤ c5.room := by
    simp only [CursorState.room] at hroom4 ⊢
    rw [hcap5, hused5]
    have hfit := hc4.fits
    omega
  obtain ⟨hwf6, hc6, hbytes6, hbw6⟩ :=
    colon_spec_room ensure hwf5 hc5 hbytes5 hbw5 hroom5 h
  refine ⟨hwf6, hc6, ?_, hbw6⟩
  have hlist : ((bs ++ escapeList (value.drop off)) ++ [0x22]) ++
      (if key then [0x3A] else []) =
      bs ++ (escapeList (value.drop off) ++ [0x22] ++ (if key then [0x3A] else [])) := by
    simp only [List.append_assoc]
  rw [← hlist]
  exact hbytes6

theorem quotedTailChecked_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {off : Nat} {key : Bool}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hfrom : off ≤ value.length)
    (hsize : c.used + 6 * (value.length - off) + 17 < 2 ^ 64)
    (h : quotedTailCheckedM ensure m c value off key = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ (escapeList (value.drop off) ++ [0x22] ++
        (if key then [0x3A] else []))) ∧
      BufferHeapWritable c'.buf := by
  unfold quotedTailCheckedM at h
  obtain ⟨p4, hp4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m4, c4⟩ := p4
  obtain ⟨p5, hp5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m5, c5⟩ := p5
  have hsizeEsc : c.used + 6 * (value.length - off) + 16 < 2 ^ 64 := by omega
  obtain ⟨hwf4, hc4, hbytes4, hbw4, hpend4⟩ :=
    escapeBodyFrom_spec ensure hwf hc hbytes hEnsure hFrame hbw hsizeEsc hfrom hp4
  have hesc : (escapeList (value.drop off)).length ≤ 6 * (value.length - off) := by
    have h := escapeList_length_le (value.drop off)
    rw [List.length_drop] at h
    exact h
  have hneed4 : c4.used + 16 < 2 ^ 64 := by
    have h := hbytes4.1
    have hb := hbytes.1
    have hsz := hsize
    simp only [CursorState.used, List.length_append] at h hb hsz ⊢
    omega
  obtain ⟨hwf5, hc5, hbytes5, hbw5, hused5⟩ :=
    putByte_spec ensure hwf4 hc4 hbytes4 hEnsure hFrame hbw4 hneed4 hp5
  have hneed5 : c5.used + 16 < 2 ^ 64 := by
    have h := hbytes4.1
    have hb := hbytes.1
    have hu := hused5
    have hsz := hsize
    simp only [CursorState.used, List.length_append] at h hb hu hsz ⊢
    omega
  obtain ⟨hwf6, hc6, hbytes6, hbw6⟩ :=
    colon_spec ensure hwf5 hc5 hbytes5 hEnsure hFrame hbw5 hneed5 h
  refine ⟨hwf6, hc6, ?_, hbw6⟩
  have hlist : ((bs ++ escapeList (value.drop off)) ++ [0x22]) ++
      (if key then [0x3A] else []) =
      bs ++ (escapeList (value.drop off) ++ [0x22] ++ (if key then [0x3A] else [])) := by
    simp only [List.append_assoc]
  rw [← hlist]
  exact hbytes6

/-! ## The quoted bodies -/

/-- The wide body of `putReservedQuoted` from a cursor with room for the quote
and the copyable prefix. -/
def reservedQuotedBodyM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (key : Bool) :
    Option (Mem × CursorState) :=
  (setByte m c.buf c.used 0x22) >>= fun p1 =>
  (setBytes p1.1 p1.2 (c.used + 1) (value.take (cleanPrefixRef value))) >>= fun p2 =>
  if cleanPrefixRef value = value.length then
    (setBytes p2.1 p2.2 (c.used + 1 + cleanPrefixRef value)
      ([0x22] ++ (if key then [0x3A] else []))) >>= fun p3 =>
      some (p3.1, { buf := p3.2, pending := c.pending + (quotedBody key value).length })
  else
    (if 6 * (value.length - cleanPrefixRef value) + 16 >
        ({ buf := p2.2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).room then
      refillM ensure p2.1
        { buf := p2.2, pending := c.pending + 1 + cleanPrefixRef value }
        (6 * (value.length - cleanPrefixRef value) + 16)
     else some (p2.1, { buf := p2.2, pending := c.pending + 1 + cleanPrefixRef value })) >>= fun p3 =>
    quotedTailReservedM ensure p3.1 p3.2 value (cleanPrefixRef value) key

/-- The checked body: the same prefix, then the checked tail. -/
def checkedQuotedBodyM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (key : Bool) :
    Option (Mem × CursorState) :=
  (setByte m c.buf c.used 0x22) >>= fun p1 =>
  (setBytes p1.1 p1.2 (c.used + 1) (value.take (cleanPrefixRef value))) >>= fun p2 =>
  if cleanPrefixRef value = value.length then
    (setBytes p2.1 p2.2 (c.used + 1 + cleanPrefixRef value)
      ([0x22] ++ (if key then [0x3A] else []))) >>= fun p3 =>
      some (p3.1, { buf := p3.2, pending := c.pending + (quotedBody key value).length })
  else
    quotedTailCheckedM ensure p2.1
      { buf := p2.2, pending := c.pending + 1 + cleanPrefixRef value } value
      (cleanPrefixRef value) key

/-- The prefix phase: opening quote and the copyable clean prefix, at a cursor
with room for the quote and the body. -/
theorem quotedPrefix_spec {m : Mem} {c : CursorState} {value : List UInt8} {bs : List UInt8}
    {m1 : Mem} {b1 : BufferState} {m2 : Mem} {b2 : BufferState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : value.length + 2 ≤ c.room)
    (hp1 : setByte m c.buf c.used 0x22 = some (m1, b1))
    (hp2 : setBytes m1 b1 (c.used + 1) (value.take (cleanPrefixRef value)) = some (m2, b2)) :
    m2.WF ∧
      CursorWellFormed m2
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState) ∧
      CursorBytes m2
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)
        ((bs ++ [0x22]) ++ value.take (cleanPrefixRef value)) ∧
      BufferHeapWritable b2 ∧ b2.cap = c.buf.cap := by
  have hk1 : c.used < c.buf.cap := by
    simp only [CursorState.room] at hroom
    omega
  obtain ⟨hwf1, hc1, hbytes1, hbw1, hused1⟩ :=
    putByteStep hwf hc.buffer hbytes hc.fits hbw rfl hk1 hp1
  have hcap1 : b1.cap = c.buf.cap := setByte_cap hp1
  have hcopied : cleanPrefixRef value ≤ value.length := (cleanPrefixRef_spec value).1
  have htake : (value.take (cleanPrefixRef value)).length = cleanPrefixRef value := by
    rw [List.length_take]
    omega
  have hk2 : ∀ i, i < (value.take (cleanPrefixRef value)).length →
      (CursorState.used { buf := b1, pending := c.pending + 1 }) + i < b1.cap := by
    intro i hi
    have hud : (CursorState.used { buf := b1, pending := c.pending + 1 }) = c.used + 1 := hused1
    rw [hud, hcap1]
    simp only [CursorState.room] at hroom
    omega
  have hp2' : setBytes m1 b1 (CursorState.used { buf := b1, pending := c.pending + 1 })
      (value.take (cleanPrefixRef value)) = some (m2, b2) := by
    rw [hused1]
    exact hp2
  obtain ⟨hwf2, hc2, hbytes2, hbw2, hused2⟩ :=
    setBytesStep hwf1 hc1.buffer hbytes1 hc1.fits hbw1 rfl hk2 hp2'
  have hcap2 : b2.cap = b1.cap := setBytes_cap hp2'
  have husedEq : (CursorState.used
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
      (CursorState.used
        ({ buf := b2, pending := (c.pending + 1) +
          (value.take (cleanPrefixRef value)).length } : CursorState)) := by
    simp only [CursorState.used, htake]
  refine ⟨hwf2, ?_, ?_, hbw2, by rw [hcap2, hcap1]⟩
  · exact cursorWellFormed_congr hc2 rfl husedEq
  · exact cursorBytes_congr hbytes2 rfl husedEq

/-! ## The quoted models -/

/-- `putReservedQuoted` as called from `putString`/`putKey`: reserve
`len + suffix` first, then the body. -/
def putReservedQuotedM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (key : Bool) :
    Option (Mem × CursorState) :=
  (if value.length + 2 + (if key then 1 else 0) > c.room then
      refillM ensure m c (value.length + 2 + (if key then 1 else 0))
    else some (m, c)) >>= fun p1 =>
    reservedQuotedBodyM ensure p1.1 p1.2 value key

/-- `putCheckedQuoted`: reserve `need`, then check every block and escape. -/
def putCheckedQuotedM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) (key : Bool) :
    Option (Mem × CursorState) :=
  (if value.length + 2 + (if key then 1 else 0) > c.room then
      refillM ensure m c (value.length + 2 + (if key then 1 else 0))
    else some (m, c)) >>= fun p1 =>
    checkedQuotedBodyM ensure p1.1 p1.2 value key

/-- The clean body's decomposition: the copied prefix is the body and the
escaping writer is the identity. -/
theorem quotedBody_split_clean {bs value : List UInt8} {key : Bool}
    (hcopied : cleanPrefixRef value = value.length) :
    ((bs ++ [0x22]) ++ value.take (cleanPrefixRef value)) ++
      ([0x22] ++ (if key then [0x3A] else [])) = bs ++ quotedBody key value := by
  have hclean : ∀ k, k < cleanPrefixRef value →
      needsEscapeSrc (value.getD k 0) = false := by
    intro k hk
    exact (cleanPrefixRef_spec value).2.1 k hk
  have htake : value.take (cleanPrefixRef value) = value := by
    rw [hcopied, List.take_length]
  have hself : escapeList value = value := by
    rw [← htake]
    exact escapeList_eq_self_of_clean (clean_take hclean)
  have hclean' : ∀ k, k < value.length → needsEscapeSrc (value.getD k 0) = false := by
    intro k hk
    have hk' : k < cleanPrefixRef value := by rw [hcopied]; exact hk
    exact (cleanPrefixRef_spec value).2.1 k hk'
  rw [htake, quotedBody, hself]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The escaped body's decomposition: the clean prefix, the escaped remainder,
the closing quote and the colon concatenate to D1's quoted model. -/
theorem quotedBody_split_wide (bs value : List UInt8) (key : Bool) :
    ((bs ++ [0x22]) ++ value.take (cleanPrefixRef value)) ++
      (escapeList (value.drop (cleanPrefixRef value)) ++ [0x22] ++
        (if key then [0x3A] else [])) = bs ++ quotedBody key value := by
  have hclean : ∀ b ∈ value.take (cleanPrefixRef value), needsEscapeSrc b = false :=
    clean_take (cleanPrefixRef_spec value).2.1
  have hself : escapeList (value.take (cleanPrefixRef value)) = value.take (cleanPrefixRef value) :=
    escapeList_eq_self_of_clean hclean
  have hsplit : value.take (cleanPrefixRef value) ++ value.drop (cleanPrefixRef value) = value :=
    List.take_append_drop _ _
  have hcomb : escapeList (value.take (cleanPrefixRef value)) ++
      escapeList (value.drop (cleanPrefixRef value)) = escapeList value := by
    rw [← escapeList_append, hsplit]
  rw [quotedBody, ← hself, ← hcomb]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The wide body reaches D1's quoted model from a cursor with room for the
quote and the copyable prefix. -/
theorem reservedQuotedBody_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (hroom : value.length + 2 + (if key then 1 else 0) ≤ c.room)
    (h : reservedQuotedBodyM ensure m c value key = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody key value) ∧
      BufferHeapWritable c'.buf := by
  unfold reservedQuotedBodyM at h
  obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, b1⟩ := p1
  obtain ⟨p2, hp2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := p2
  have hroom' : value.length + 2 ≤ c.room := by
    have hh := hroom
    have hd : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
    simp only [CursorState.room] at hh
    omega
  obtain ⟨hwf2, hc2, hbytes2, hbw2, hcap2⟩ :=
    quotedPrefix_spec hwf hc hbytes hbw hroom' hp1 hp2
  have htake : (value.take (cleanPrefixRef value)).length = cleanPrefixRef value := by
    rw [List.length_take]
    exact Nat.min_eq_left (cleanPrefixRef_spec value).1
  have hu : (CursorState.used
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
      c.used + 1 + cleanPrefixRef value := by
    have h1 := hbytes2.1
    have hb := hbytes.1
    have htk := htake
    simp only [CursorState.used, List.length_append, List.length_cons, List.length_nil] at h1 hb htk ⊢
    omega
  have hcap2' : b2.cap = c.buf.cap := hcap2
  by_cases hcplean : cleanPrefixRef value = value.length
  · rw [if_pos hcplean] at h
    obtain ⟨p3, hp3, hfin⟩ := Option.bind_eq_some_iff.mp h
    cases hfin
    obtain ⟨m3, b3⟩ := p3
    have hk3 : ∀ i, i < (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length →
        (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) +
          i < ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).buf.cap := by
      intro i hi
      have hsfx : (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length =
          1 + (if key then 1 else 0) := by cases key <;> simp
      have hkey : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
      have hh := hroom
      simp only [CursorState.room] at hh
      have hcapc : ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).buf.cap =
          c.buf.cap := hcap2
      rw [hu, hcapc]
      omega
    have hp3u : setBytes m2 b2
        (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState))
        ([0x22] ++ (if key then [0x3A] else [])) = some (m3, b3) := by
      rw [hu]
      exact hp3
    obtain ⟨hwf3, hc3, hbytes3, hbw3, hused3⟩ :=
      setBytesStep hwf2 hc2.buffer hbytes2 hc2.fits hbw2 rfl hk3 hp3u
    have hqlen : (quotedBody key value).length =
        1 + cleanPrefixRef value + (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length := by
      have htakeEq : value.take (cleanPrefixRef value) = value := by
        rw [hcplean, List.take_length]
      have hself : escapeList value = value := by
        rw [← htakeEq]
        exact escapeList_eq_self_of_clean
          (clean_take (fun k hk => (cleanPrefixRef_spec value).2.1 k hk))
      rw [quotedBody, hcplean, hself]
      have h1 : ((if key then [0x3A] else []) : List UInt8).length = (if key then 1 else 0) := by cases key <;> simp
      simp only [List.length_cons, List.length_append, List.length_nil]
      rw [h1]
      omega
    refine ⟨hwf3, ?_, ?_, hbw3⟩
    · refine cursorWellFormed_congr hc3 rfl ?_
      simp only [CursorState.used, hqlen]
      omega
    · have husedEq : (CursorState.used
            ({ buf := b3, pending := c.pending + (quotedBody key value).length } : CursorState)) =
          (CursorState.used
            ({ buf := b3, pending := (c.pending + 1 + cleanPrefixRef value) +
              (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length } : CursorState)) := by
        simp only [CursorState.used, hqlen]
        omega
      have htmp := cursorBytes_congr
        (c' := { buf := b3, pending := c.pending + (quotedBody key value).length })
        hbytes3 rfl husedEq
      simpa only [List.append_assoc, ← quotedBody_split_clean hcplean] using htmp
  · rw [if_neg hcplean] at h
    obtain ⟨p3, hp3, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m3, c3⟩ := p3
    by_cases hbig : 6 * (value.length - cleanPrefixRef value) + 16 >
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).room
    · rw [if_pos hbig] at hp3
      have hneedRefill : (CursorState.used
            ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) +
          (6 * (value.length - cleanPrefixRef value) + 16) < 2 ^ 64 := by
        rw [hu]
        have hsz := hsize
        have hsub : value.length - cleanPrefixRef value ≤ value.length := Nat.sub_le _ _
        have hsum : value.length - cleanPrefixRef value + cleanPrefixRef value = value.length :=
          Nat.sub_add_cancel (cleanPrefixRef_spec value).1
        simp only [CursorState.used] at hsz ⊢
        omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        refill_spec ensure hwf2 hc2 hbytes2 hEnsure hFrame hbw2 hneedRefill hp3
      have hsizeTail : c3.used + 6 * (value.length - cleanPrefixRef value) + 16 < 2 ^ 64 := by
        rw [show c3.used = (CursorState.used
            ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) from
          h3.1.symm.trans hbytes2.1]
        exact hneedRefill
      obtain ⟨hwf4, hc4, hbytes4, hbw4⟩ :=
        quotedTailReserved_spec ensure h1 h2 h3 hEnsure hFrame h4
          (cleanPrefixRef_spec value).1 hsizeTail h6 htail
      refine ⟨hwf4, hc4, ?_, hbw4⟩
      rw [← quotedBody_split_wide bs value key]
      exact hbytes4
    · rw [if_neg hbig] at hp3
      cases hp3
      have hroomTail : 6 * (value.length - cleanPrefixRef value) + 16 ≤
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).room := by
        omega
      have hsizeTail : (CursorState.used
            ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) +
          6 * (value.length - cleanPrefixRef value) + 16 < 2 ^ 64 := by
        rw [hu]
        have hsz := hsize
        have hsub : value.length - cleanPrefixRef value ≤ value.length := Nat.sub_le _ _
        have hsum : value.length - cleanPrefixRef value + cleanPrefixRef value = value.length :=
          Nat.sub_add_cancel (cleanPrefixRef_spec value).1
        simp only [CursorState.used] at hsz ⊢
        omega
      obtain ⟨hwf4, hc4, hbytes4, hbw4⟩ :=
        quotedTailReserved_spec ensure hwf2 hc2 hbytes2 hEnsure hFrame hbw2
          (cleanPrefixRef_spec value).1 hsizeTail hroomTail htail
      refine ⟨hwf4, hc4, ?_, hbw4⟩
      rw [← quotedBody_split_wide bs value key]
      exact hbytes4

theorem checkedQuotedBody_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (hroom : value.length + 2 + (if key then 1 else 0) ≤ c.room)
    (h : checkedQuotedBodyM ensure m c value key = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody key value) ∧
      BufferHeapWritable c'.buf := by
  unfold checkedQuotedBodyM at h
  obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, b1⟩ := p1
  obtain ⟨p2, hp2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := p2
  have hroom' : value.length + 2 ≤ c.room := by
    have hh := hroom
    have hd : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
    simp only [CursorState.room] at hh
    omega
  obtain ⟨hwf2, hc2, hbytes2, hbw2, hcap2⟩ :=
    quotedPrefix_spec hwf hc hbytes hbw hroom' hp1 hp2
  have htake : (value.take (cleanPrefixRef value)).length = cleanPrefixRef value := by
    rw [List.length_take]
    exact Nat.min_eq_left (cleanPrefixRef_spec value).1
  have hu : (CursorState.used
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
      c.used + 1 + cleanPrefixRef value := by
    have h1 := hbytes2.1
    have hb := hbytes.1
    have htk := htake
    simp only [CursorState.used, List.length_append, List.length_cons, List.length_nil] at h1 hb htk ⊢
    omega
  have hcap2' : b2.cap = c.buf.cap := hcap2
  by_cases hcplean : cleanPrefixRef value = value.length
  · rw [if_pos hcplean] at h
    obtain ⟨p3, hp3, hfin⟩ := Option.bind_eq_some_iff.mp h
    cases hfin
    obtain ⟨m3, b3⟩ := p3
    have hk3 : ∀ i, i < (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length →
        (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) +
          i < ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).buf.cap := by
      intro i hi
      have hsfx : (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length =
          1 + (if key then 1 else 0) := by cases key <;> simp
      have hkey : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
      have hh := hroom
      simp only [CursorState.room] at hh
      have hcapc : ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).buf.cap =
          c.buf.cap := hcap2
      rw [hu, hcapc]
      omega
    have hp3u : setBytes m2 b2
        (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState))
        ([0x22] ++ (if key then [0x3A] else [])) = some (m3, b3) := by
      rw [hu]
      exact hp3
    obtain ⟨hwf3, hc3, hbytes3, hbw3, hused3⟩ :=
      setBytesStep hwf2 hc2.buffer hbytes2 hc2.fits hbw2 rfl hk3 hp3u
    have hqlen : (quotedBody key value).length =
        1 + cleanPrefixRef value + (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length := by
      have htakeEq : value.take (cleanPrefixRef value) = value := by
        rw [hcplean, List.take_length]
      have hself : escapeList value = value := by
        rw [← htakeEq]
        exact escapeList_eq_self_of_clean
          (clean_take (fun k hk => (cleanPrefixRef_spec value).2.1 k hk))
      rw [quotedBody, hcplean, hself]
      have h1 : ((if key then [0x3A] else []) : List UInt8).length = (if key then 1 else 0) := by cases key <;> simp
      simp only [List.length_cons, List.length_append, List.length_nil]
      rw [h1]
      omega
    refine ⟨hwf3, ?_, ?_, hbw3⟩
    · refine cursorWellFormed_congr hc3 rfl ?_
      simp only [CursorState.used, hqlen]
      omega
    · have husedEq : (CursorState.used
            ({ buf := b3, pending := c.pending + (quotedBody key value).length } : CursorState)) =
          (CursorState.used
            ({ buf := b3, pending := (c.pending + 1 + cleanPrefixRef value) +
              (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length } : CursorState)) := by
        simp only [CursorState.used, hqlen]
        omega
      have htmp := cursorBytes_congr
        (c' := { buf := b3, pending := c.pending + (quotedBody key value).length })
        hbytes3 rfl husedEq
      simpa only [List.append_assoc, ← quotedBody_split_clean hcplean] using htmp
  · rw [if_neg hcplean] at h
    have hsizeTail : (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) +
        6 * (value.length - cleanPrefixRef value) + 17 < 2 ^ 64 := by
      rw [hu]
      have hsz := hsize
      have hsub : value.length - cleanPrefixRef value ≤ value.length := Nat.sub_le _ _
      have hsum : value.length - cleanPrefixRef value + cleanPrefixRef value = value.length :=
        Nat.sub_add_cancel (cleanPrefixRef_spec value).1
      simp only [CursorState.used] at hsz ⊢
      omega
    obtain ⟨hwf4, hc4, hbytes4, hbw4⟩ :=
      quotedTailChecked_spec ensure hwf2 hc2 hbytes2 hEnsure hFrame hbw2
        (cleanPrefixRef_spec value).1 hsizeTail h
    refine ⟨hwf4, hc4, ?_, hbw4⟩
    rw [← quotedBody_split_wide bs value key]
    exact hbytes4

theorem putReservedQuoted_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (h : putReservedQuotedM ensure m c value key = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody key value) ∧
      BufferHeapWritable c'.buf := by
  have hneed : c.used + (value.length + 2 + (if key then 1 else 0)) < 2 ^ 64 := by
    have hd : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
    omega
  unfold putReservedQuotedM at h
  obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, c1⟩ := p1
  by_cases hbig : value.length + 2 + (if key then 1 else 0) > c.room
  · rw [if_pos hbig] at hp1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hp1
    have hsize1 : c1.used + 6 * value.length + 32 < 2 ^ 64 := by
      have h := h3.1
      have hb := hbytes.1
      have hsz := hsize
      simp only [CursorState.used] at h hb hsz ⊢
      omega
    exact reservedQuotedBody_spec ensure h1 h2 h3 hEnsure hFrame h4 hsize1 h6 h
  · rw [if_neg hbig] at hp1
    cases hp1
    have hroom : value.length + 2 + (if key then 1 else 0) ≤ c.room := by omega
    exact reservedQuotedBody_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize hroom h

theorem putCheckedQuoted_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool}
    {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (h : putCheckedQuotedM ensure m c value key = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody key value) ∧
      BufferHeapWritable c'.buf := by
  have hneed : c.used + (value.length + 2 + (if key then 1 else 0)) < 2 ^ 64 := by
    have hd : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
    omega
  unfold putCheckedQuotedM at h
  obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, c1⟩ := p1
  by_cases hbig : value.length + 2 + (if key then 1 else 0) > c.room
  · rw [if_pos hbig] at hp1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hp1
    have hsize1 : c1.used + 6 * value.length + 32 < 2 ^ 64 := by
      have h := h3.1
      have hb := hbytes.1
      have hsz := hsize
      simp only [CursorState.used] at h hb hsz ⊢
      omega
    exact checkedQuotedBody_spec ensure h1 h2 h3 hEnsure hFrame h4 hsize1 h6 h
  · rw [if_neg hbig] at hp1
    cases hp1
    have hroom : value.length + 2 + (if key then 1 else 0) ≤ c.room := by omega
    exact checkedQuotedBody_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize hroom h

/-! ## The `putString`/`putKey` dispatch -/

def putStringM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) : Option (Mem × CursorState) :=
  if value.length ≤ 512 then putReservedQuotedM ensure m c value false
  else putCheckedQuotedM ensure m c value false

def putKeyM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) : Option (Mem × CursorState) :=
  if value.length ≤ 512 then putReservedQuotedM ensure m c value true
  else putCheckedQuotedM ensure m c value true

def putStringReservedM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) : Option (Mem × CursorState) :=
  if value.length ≤ 61 then reservedQuotedBodyM ensure m c value false
  else putStringM ensure m c value

def putKeyReservedM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (value : List UInt8) : Option (Mem × CursorState) :=
  if value.length ≤ 60 then reservedQuotedBodyM ensure m c value true
  else putKeyM ensure m c value

theorem putString_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (h : putStringM ensure m c value = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody false value) ∧
      BufferHeapWritable c'.buf := by
  unfold putStringM at h
  by_cases hsmall : value.length ≤ 512
  · rw [if_pos hsmall] at h
    exact putReservedQuoted_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize h
  · rw [if_neg hsmall] at h
    exact putCheckedQuoted_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize h

theorem putKey_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (h : putKeyM ensure m c value = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody true value) ∧
      BufferHeapWritable c'.buf := by
  unfold putKeyM at h
  by_cases hsmall : value.length ≤ 512
  · rw [if_pos hsmall] at h
    exact putReservedQuoted_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize h
  · rw [if_neg hsmall] at h
    exact putCheckedQuoted_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize h

theorem putStringReserved_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (hroom : 6 * value.length + 3 ≤ c.room)
    (h : putStringReservedM ensure m c value = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody false value) ∧
      BufferHeapWritable c'.buf := by
  unfold putStringReservedM at h
  by_cases hsmall : value.length ≤ 61
  · rw [if_pos hsmall] at h
    have hroom' : value.length + 2 + (if (false : Bool) then 1 else 0) ≤ c.room := by
      simp
      omega
    exact reservedQuotedBody_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize hroom' h
  · rw [if_neg hsmall] at h
    exact putString_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize h

theorem putKeyReserved_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {value : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hsize : c.used + 6 * value.length + 32 < 2 ^ 64)
    (hroom : 6 * value.length + 4 ≤ c.room)
    (h : putKeyReservedM ensure m c value = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ quotedBody true value) ∧
      BufferHeapWritable c'.buf := by
  unfold putKeyReservedM at h
  by_cases hsmall : value.length ≤ 60
  · rw [if_pos hsmall] at h
    have hroom' : value.length + 2 + (if (true : Bool) then 1 else 0) ≤ c.room := by
      simp
      omega
    exact reservedQuotedBody_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize hroom' h
  · rw [if_neg hsmall] at h
    exact putKey_spec ensure hwf hc hbytes hEnsure hFrame hbw hsize h

/-! ## Success of the writers under a reservation -/

/-- A write with room for its bytes never fails. -/
theorem putByteM_some_of_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {x : UInt8}
    (hc : CursorWellFormed m c) (hbw : BufferHeapWritable c.buf) (hroom : 1 ≤ c.room) :
    ∃ r, putByteM ensure m c x = some r := by
  unfold putByteM
  have hfull : ¬ c.used = c.buf.cap := by
    simp only [CursorState.room] at hroom
    omega
  rw [if_neg hfull]
  have hk : c.used < c.buf.cap := by
    simp only [CursorState.room] at hroom
    omega
  obtain ⟨m1, b1, hp1⟩ := setByte_some (x := x) hc.buffer hbw hk
  refine ⟨(m1, { buf := b1, pending := c.pending + 1 }), ?_⟩
  simp [hp1]

/-- A byte write never fails when the cursor's address domain has room. -/
private theorem putByteM_some_of_need
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {x : UInt8} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + 16 < 2 ^ 64) :
    ∃ r, putByteM ensure m c x = some r := by
  unfold putByteM
  by_cases hfull : c.used = c.buf.cap
  · rw [if_pos hfull]
    obtain ⟨m1, c1, hr⟩ := refillM_some ensure hFrame hwf hc hbytes hbw hneed
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr
    have hk : c1.used < c1.buf.cap := by
      simp only [CursorState.room] at h6
      have := h2.fits
      omega
    obtain ⟨m2, b2, hs⟩ := setByte_some (x := x) h2.buffer h4 hk
    refine ⟨(m2, { buf := b2, pending := c1.pending + 1 }), ?_⟩
    simp [hr, hs]
  · rw [if_neg hfull]
    have hk : c.used < c.buf.cap := by
      have := hc.fits
      omega
    obtain ⟨m2, b2, hs⟩ := setByte_some (x := x) hc.buffer hbw hk
    refine ⟨(m2, { buf := b2, pending := c.pending + 1 }), ?_⟩
    simp [hs]

/-- A multi-byte write with room for its bytes never fails. -/
theorem appendBytesM_some_of_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {s : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbw : BufferHeapWritable c.buf)
    (hroom : s.length ≤ c.room) :
    ∃ r, appendBytesM ensure m c s = some r := by
  unfold appendBytesM
  by_cases hnil : s.length = 0
  · rw [if_pos hnil]
    exact ⟨(m, c), rfl⟩
  · rw [if_neg hnil]
    have hbig : ¬ s.length > c.room := by omega
    rw [if_neg hbig]
    have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
      fun i hi => used_add_lt_cap hc.fits hroom hi
    obtain ⟨m1, b1, hp1⟩ := setBytes_some hwf hc.buffer hbw hk
    refine ⟨(m1, { buf := b1, pending := c.pending + s.length }), ?_⟩
    simp [hp1]

/-- The unchecked body with room for its bytes never fails. -/
theorem putUncheckedM_some_of_room {m : Mem} {c : CursorState} {s : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbw : BufferHeapWritable c.buf)
    (hroom : s.length ≤ c.room) :
    ∃ r, putUncheckedM m c s = some r := by
  unfold putUncheckedM
  have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
    fun i hi => used_add_lt_cap hc.fits hroom hi
  obtain ⟨m1, b1, hp1⟩ := setBytes_some hwf hc.buffer hbw hk
  refine ⟨(m1, { buf := b1, pending := c.pending + s.length }), ?_⟩
  simp [hp1]

/-- The wide tail never fails once the reservation covers it. -/
theorem quotedTailReserved_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {off : Nat} {key : Bool}
    {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hfrom : off ≤ value.length)
    (hroom : 6 * (value.length - off) + 16 ≤ c.room) :
    ∃ r, quotedTailReservedM ensure m c value off key = some r := by
  unfold quotedTailReservedM escapeBodyReservedM
  have hesc : (escapeList (value.drop off)).length ≤ 6 * (value.length - off) := by
    have h := escapeList_length_le (value.drop off)
    rw [List.length_drop] at h
    exact h
  have hroomEsc : (escapeList (value.drop off)).length ≤ c.room := by omega
  obtain ⟨r4, hp4⟩ := putUncheckedM_some_of_room hwf hc hbw hroomEsc
  obtain ⟨m4, c4⟩ := r4
  obtain ⟨hwf4, hc4, hbytes4, hbw4, hcap4, hlen4⟩ :=
    escapeBodyReserved_spec hwf hc hbytes hbw hfrom hroom hp4
  have hused4 : c4.used = c.used + (escapeList (value.drop off)).length := by
    have h := hbytes4.1
    have hb := hbytes.1
    simp only [CursorState.used, List.length_append] at h hb ⊢
    omega
  have hroom4 : 16 ≤ c4.room := by
    simp only [CursorState.room] at hroom ⊢
    rw [hcap4, hused4]
    omega
  have hroom4' : 1 ≤ c4.room := by omega
  obtain ⟨r5, hp5⟩ := putByteM_some_of_room ensure (x := 0x22) hc4 hbw4 hroom4'
  obtain ⟨m5, c5⟩ := r5
  have hstep5 := putByteM_of_room ensure hwf4 hc4 hbytes4 hbw4 hroom4' hp5
  obtain ⟨hwf5, hc5, hbytes5, hbw5, hused5, hcap5⟩ := hstep5
  have hroom5 : 1 ≤ c5.room := by
    simp only [CursorState.room] at hroom4 ⊢
    rw [hcap5, hused5]
    have hfit := hc4.fits
    omega
  by_cases hk : key
  · obtain ⟨r6, hp6⟩ := putByteM_some_of_room ensure (x := 0x3A) hc5 hbw5 hroom5
    refine ⟨r6, ?_⟩
    simp [hp4, hp5, hp6, hk]
  · have hkf : key = false := by cases key <;> simp_all
    refine ⟨(m5, c5), ?_⟩
    simp [hp4, hp5, hkf]

/-- The checked tail never fails once its reservation covers the escaped
body. -/
theorem quotedTailChecked_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {off : Nat} {key : Bool}
    {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hfrom : off ≤ value.length)
    (hsize : c.used + 6 * (value.length - off) + 17 < 2 ^ 64)
    (hroom : 6 * (value.length - off) ≤ c.room) :
    ∃ r, quotedTailCheckedM ensure m c value off key = some r := by
  unfold quotedTailCheckedM escapeBodyFromM
  have hesc : (escapeList (value.drop off)).length ≤ 6 * (value.length - off) := by
    have h := escapeList_length_le (value.drop off)
    rw [List.length_drop] at h
    exact h
  have hroomEsc : (escapeList (value.drop off)).length ≤ c.room := by omega
  have hsizeEsc : c.used + 6 * (value.length - off) + 16 < 2 ^ 64 := by omega
  obtain ⟨r4, hp4⟩ := appendBytesM_some_of_room ensure hwf hc hbw hroomEsc
  obtain ⟨m4, c4⟩ := r4
  obtain ⟨hwf4, hc4, hbytes4, hbw4, hpend4⟩ :=
    escapeBodyFrom_spec ensure hwf hc hbytes hEnsure hFrame hbw hsizeEsc hfrom hp4
  have hused4 : c4.used = c.used + (escapeList (value.drop off)).length := by
    rcases hpend4 with h | h
    · have hb := hbytes4.1
      have hbase := hbytes.1
      simp only [CursorState.used, List.length_append] at h hb hbase ⊢
      omega
    · simp only [CursorState.used] at h ⊢
      exact h
  have hneed4 : c4.used + 16 < 2 ^ 64 := by
    have h := hbytes4.1
    have hb := hbytes.1
    have hsz := hsize
    simp only [CursorState.used, List.length_append] at h hb hsz ⊢
    omega
  obtain ⟨r5, hp5⟩ := putByteM_some_of_need ensure hEnsure hFrame (x := 0x22) hwf4 hc4 hbytes4 hbw4 hneed4
  obtain ⟨m5, c5⟩ := r5
  obtain ⟨hwf5, hc5, hbytes5, hbw5, hused5⟩ :=
    putByte_spec ensure hwf4 hc4 hbytes4 hEnsure hFrame hbw4 hneed4 hp5
  have hneed5 : c5.used + 16 < 2 ^ 64 := by
    have h := hbytes4.1
    have hb := hbytes.1
    have hu := hused5
    have hsz := hsize
    simp only [CursorState.used, List.length_append] at h hb hu hsz ⊢
    omega
  by_cases hk : key
  · obtain ⟨r6, hp6⟩ := putByteM_some_of_need ensure hEnsure hFrame (x := 0x3A) hwf5 hc5 hbytes5 hbw5 hneed5
    refine ⟨r6, ?_⟩
    simp [hp4, hp5, hp6, hk]
  · have hkf : key = false := by cases key <;> simp_all
    refine ⟨(m5, c5), ?_⟩
    simp [hp4, hp5, hkf]

/-- The wide body never fails under the sixfold reservation. -/
theorem reservedQuotedBody_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf)
    (hbig : c.used + 6 * value.length + 32 ≤ c.buf.cap) :
    ∃ r, reservedQuotedBodyM ensure m c value key = some r := by
  unfold reservedQuotedBodyM
  have hroom : value.length + 2 ≤ c.room := by
    simp only [CursorState.room]
    omega
  have hk1 : c.used < c.buf.cap := by omega
  obtain ⟨m1, b1, hp1⟩ := setByte_some (x := 0x22) hc.buffer hbw hk1
  obtain ⟨hwf1, _, hcap1, hheap1, _, _, hwell1, _, _, _, _⟩ :=
    setByte_spec hwf hc.buffer (bufferHeapWidth_of_writable hbw) hk1 hp1
  have hbw1 : BufferHeapWritable b1 := fun p hp => hbw p (by rw [← hheap1]; exact hp)
  have htake : (value.take (cleanPrefixRef value)).length = cleanPrefixRef value := by
    rw [List.length_take]
    exact Nat.min_eq_left (cleanPrefixRef_spec value).1
  have hk2 : ∀ i, i < (value.take (cleanPrefixRef value)).length →
      c.used + 1 + i < b1.cap := by
    intro i hi
    rw [hcap1]
    have hcpi := (cleanPrefixRef_spec value).1
    omega
  obtain ⟨m2, b2, hp2⟩ := setBytes_some hwf1 hwell1 hbw1 hk2
  obtain ⟨hwf2, hc2, hbytes2, hbw2, hcap2⟩ :=
    quotedPrefix_spec hwf hc hbytes hbw hroom hp1 hp2
  have hcap2' : b2.cap = c.buf.cap := hcap2
  have hu : (CursorState.used
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
      c.used + 1 + cleanPrefixRef value := by
    have h1 := hbytes2.1
    have hb := hbytes.1
    have htk := htake
    simp only [CursorState.used, List.length_append, List.length_cons, List.length_nil] at h1 hb htk ⊢
    omega
  by_cases hcplean : cleanPrefixRef value = value.length
  · have hk3 : ∀ i, i < (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length →
        c.used + 1 + cleanPrefixRef value + i < b2.cap := by
      intro i hi
      have hsfx : (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length =
          1 + (if key then 1 else 0) := by cases key <;> simp
      have hkey : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
      have hh := hroom
      simp only [CursorState.room] at hh
      rw [hcap2']
      omega
    obtain ⟨m3, b3, hp3⟩ := setBytes_some (b := b2) hwf2 hc2.buffer hbw2 hk3
    refine ⟨(m3, { buf := b3, pending := c.pending + (quotedBody key value).length }), ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some, hp1, hp2, hp3, if_pos hcplean]
  · have hroomTail : 6 * (value.length - cleanPrefixRef value) + 16 ≤
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).room := by
      simp only [CursorState.room]
      change 6 * (value.length - cleanPrefixRef value) + 16 ≤
        b2.cap - (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState))
      rw [show (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
          c.used + 1 + cleanPrefixRef value from hu]
      rw [hcap2']
      have hbig' := hbig
      have hsub : value.length - cleanPrefixRef value ≤ value.length := Nat.sub_le _ _
      have hsum : value.length - cleanPrefixRef value + cleanPrefixRef value = value.length :=
        Nat.sub_add_cancel (cleanPrefixRef_spec value).1
      simp only [CursorState.used] at hbig' ⊢
      omega
    have hbigTail : ¬ 6 * (value.length - cleanPrefixRef value) + 16 >
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).room := by
      omega
    obtain ⟨r4, hp4⟩ := quotedTailReserved_some ensure hEnsure hFrame (key := key) hwf2
      hc2 hbytes2 hbw2 (cleanPrefixRef_spec value).1 hroomTail
    obtain ⟨m4, c4⟩ := r4
    refine ⟨(m4, c4), ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some, hp1, hp2, hp4, if_neg hcplean, if_neg hbigTail]

/-- The checked body never fails under the sixfold reservation. -/
theorem checkedQuotedBody_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf)
    (hbig : c.used + 6 * value.length + 32 ≤ c.buf.cap)
    (hslack : c.buf.cap + 64 < 2 ^ 64) :
    ∃ r, checkedQuotedBodyM ensure m c value key = some r := by
  unfold checkedQuotedBodyM
  have hroom : value.length + 2 ≤ c.room := by
    simp only [CursorState.room]
    omega
  have hk1 : c.used < c.buf.cap := by omega
  obtain ⟨m1, b1, hp1⟩ := setByte_some (x := 0x22) hc.buffer hbw hk1
  obtain ⟨hwf1, _, hcap1, hheap1, _, _, hwell1, _, _, _, _⟩ :=
    setByte_spec hwf hc.buffer (bufferHeapWidth_of_writable hbw) hk1 hp1
  have hbw1 : BufferHeapWritable b1 := fun p hp => hbw p (by rw [← hheap1]; exact hp)
  have htake : (value.take (cleanPrefixRef value)).length = cleanPrefixRef value := by
    rw [List.length_take]
    exact Nat.min_eq_left (cleanPrefixRef_spec value).1
  have hk2 : ∀ i, i < (value.take (cleanPrefixRef value)).length →
      c.used + 1 + i < b1.cap := by
    intro i hi
    rw [hcap1]
    have hcpi := (cleanPrefixRef_spec value).1
    omega
  obtain ⟨m2, b2, hp2⟩ := setBytes_some hwf1 hwell1 hbw1 hk2
  obtain ⟨hwf2, hc2, hbytes2, hbw2, hcap2⟩ :=
    quotedPrefix_spec hwf hc hbytes hbw hroom hp1 hp2
  have hcap2' : b2.cap = c.buf.cap := hcap2
  have hu : (CursorState.used
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
      c.used + 1 + cleanPrefixRef value := by
    have h1 := hbytes2.1
    have hb := hbytes.1
    have htk := htake
    simp only [CursorState.used, List.length_append, List.length_cons, List.length_nil] at h1 hb htk ⊢
    omega
  by_cases hcplean : cleanPrefixRef value = value.length
  · have hk3 : ∀ i, i < (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length →
        c.used + 1 + cleanPrefixRef value + i < b2.cap := by
      intro i hi
      have hsfx : (([0x22] ++ (if key then [0x3A] else [])) : List UInt8).length =
          1 + (if key then 1 else 0) := by cases key <;> simp
      have hkey : (if key then 1 else 0) ≤ 1 := by cases key <;> simp
      have hh := hroom
      simp only [CursorState.room] at hh
      rw [hcap2']
      omega
    obtain ⟨m3, b3, hp3⟩ := setBytes_some (b := b2) hwf2 hc2.buffer hbw2 hk3
    refine ⟨(m3, { buf := b3, pending := c.pending + (quotedBody key value).length }), ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some, hp1, hp2, hp3, if_pos hcplean]
  · have hsize : (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) +
        6 * (value.length - cleanPrefixRef value) + 17 < 2 ^ 64 := by
      rw [show (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
          c.used + 1 + cleanPrefixRef value from hu]
      have hbig' := hbig
      have hsub : value.length - cleanPrefixRef value ≤ value.length := Nat.sub_le _ _
      have hsum : value.length - cleanPrefixRef value + cleanPrefixRef value = value.length :=
        Nat.sub_add_cancel (cleanPrefixRef_spec value).1
      have hsz := hslack
      simp only [CursorState.used] at hbig' ⊢
      omega
    have hroomTail : 6 * (value.length - cleanPrefixRef value) ≤
        ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState).room := by
      simp only [CursorState.room]
      change 6 * (value.length - cleanPrefixRef value) ≤
        b2.cap - (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState))
      rw [show (CursorState.used
          ({ buf := b2, pending := c.pending + 1 + cleanPrefixRef value } : CursorState)) =
          c.used + 1 + cleanPrefixRef value from hu]
      rw [hcap2']
      have hbig' := hbig
      have hsub : value.length - cleanPrefixRef value ≤ value.length := Nat.sub_le _ _
      have hsum : value.length - cleanPrefixRef value + cleanPrefixRef value = value.length :=
        Nat.sub_add_cancel (cleanPrefixRef_spec value).1
      simp only [CursorState.used] at hbig' ⊢
      omega
    obtain ⟨r4, hp4⟩ := quotedTailChecked_some ensure hEnsure hFrame (key := key) hwf2
      hc2 hbytes2 hbw2 (cleanPrefixRef_spec value).1 hsize hroomTail
    obtain ⟨m4, c4⟩ := r4
    refine ⟨(m4, c4), ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some, hp1, hp2, hp4, if_neg hcplean]

/-- The wide writer never fails under the sixfold reservation. -/
theorem putReservedQuotedM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf)
    (hbig : c.used + 6 * value.length + 32 ≤ c.buf.cap) :
    ∃ r, putReservedQuotedM ensure m c value key = some r := by
  unfold putReservedQuotedM
  have hneed : value.length + 2 + (if key then 1 else 0) ≤ c.room := by
    simp only [CursorState.room]
    by_cases hk : key <;> simp_all <;> omega
  have hbigTest : ¬ value.length + 2 + (if key then 1 else 0) > c.room := by omega
  rw [if_neg hbigTest]
  exact reservedQuotedBody_some ensure hEnsure hFrame hwf hc hbytes hbw hbig

/-- The checked writer never fails under the sixfold reservation. -/
theorem putCheckedQuotedM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {key : Bool} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf)
    (hbig : c.used + 6 * value.length + 32 ≤ c.buf.cap)
    (hslack : c.buf.cap + 64 < 2 ^ 64) :
    ∃ r, putCheckedQuotedM ensure m c value key = some r := by
  unfold putCheckedQuotedM
  have hneed : value.length + 2 + (if key then 1 else 0) ≤ c.room := by
    simp only [CursorState.room]
    by_cases hk : key <;> simp_all <;> omega
  have hbigTest : ¬ value.length + 2 + (if key then 1 else 0) > c.room := by omega
  rw [if_neg hbigTest]
  exact checkedQuotedBody_some ensure hEnsure hFrame hwf hc hbytes hbw hbig hslack

/-- `putString` never fails under the sixfold reservation. -/
theorem putStringM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {value : List UInt8} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf)
    (hbig : c.used + 6 * value.length + 32 ≤ c.buf.cap)
    (hslack : c.buf.cap + 64 < 2 ^ 64) :
    ∃ r, putStringM ensure m c value = some r := by
  unfold putStringM
  by_cases hsmall : value.length ≤ 512
  · rw [if_pos hsmall]
    exact putReservedQuotedM_some ensure hEnsure hFrame hwf hc hbytes hbw hbig
  · rw [if_neg hsmall]
    exact putCheckedQuotedM_some ensure hEnsure hFrame hwf hc hbytes hbw hbig hslack

/-! ## The `Refines` instance -/

def putStringProc (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) :
    SourceProc (CursorState × List UInt8 × List UInt8) (CursorState × List UInt8) where
  sourceText := putStringSourceText
  sourceSha256 := putStringSha256
  pre := fun m x =>
    CursorWellFormed m x.1 ∧ CursorBytes m x.1 x.2.1 ∧ BufferHeapWritable x.1.buf ∧
      x.1.used + 6 * x.2.2.length + 32 ≤ x.1.buf.cap ∧
      x.1.used + 6 * x.2.2.length + 16 < 2 ^ 64 ∧
      x.1.buf.cap + 64 < 2 ^ 64
  run := fun m x =>
    match putStringM ensure m x.1 x.2.2 with
    | some (m', c') => .ok (c', x.2.1 ++ quotedBody false x.2.2) m'
    | none => .error .noMemory m

theorem putString_refines_pinned
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure) :
    RefinesWithPin (putStringProc ensure) putStringSourceText putStringSha256
      (fun x => .ok (x.2.1 ++ quotedBody false x.2.2))
      (fun y m' d => y.2 = d ∧ CursorBytes m' y.1 d)
      (fun _m x y _m' => y.2 = x.2.1 ++ quotedBody false x.2.2) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro m x hm hpre y m' hrun
    obtain ⟨hc, hbytes, hbw, hbig, hbound, hslack⟩ := hpre
    obtain ⟨r, hr⟩ := putStringM_some ensure hEnsure hFrame hm hc hbytes hbw hbig hslack
    obtain ⟨m0, c0⟩ := r
    simp only [putStringProc, hr] at hrun
    cases hrun
    have hsize : x.1.used + 6 * x.2.2.length + 32 < 2 ^ 64 := by omega
    have hspec := putString_spec ensure hm hc hbytes hEnsure hFrame hbw hsize hr
    exact ⟨x.2.1 ++ quotedBody false x.2.2, rfl, ⟨rfl, hspec.2.2.1⟩, hspec.1, rfl⟩
  · intro m x hm hpre e m' herr
    obtain ⟨hc, hbytes, hbw, hbig, hbound, hslack⟩ := hpre
    obtain ⟨r, hr⟩ := putStringM_some ensure hEnsure hFrame hm hc hbytes hbw hbig hslack
    obtain ⟨m0, c0⟩ := r
    simp only [putStringProc, hr] at herr
    cases herr
  · intro m x hm hpre f m' hfault
    obtain ⟨hc, hbytes, hbw, hbig, hbound, hslack⟩ := hpre
    obtain ⟨r, hr⟩ := putStringM_some ensure hEnsure hFrame hm hc hbytes hbw hbig hslack
    obtain ⟨m0, c0⟩ := r
    simp only [putStringProc, hr] at hfault
    cases hfault

/-! ## Non-vacuity witnesses -/

theorem witness_quotedBody_plain :
    quotedBody false [0x61, 0x62] = [0x22, 0x61, 0x62, 0x22] := by
  decide

theorem witness_quotedBody_escaped :
    quotedBody true [0x22] = [0x22, 0x5C, 0x22, 0x22, 0x3A] := by
  decide

theorem witness_cleanPrefixSpec :
    CleanPrefixSpec [0x22, 0x61] 0 ∧ CleanPrefixSpec [0x61, 0x62] 2 := by
  constructor
  · have h : CleanPrefixSpec [0x22, 0x61] (cleanPrefixRef [0x22, 0x61]) := cleanPrefixRef_spec _
    rwa [show cleanPrefixRef [0x22, 0x61] = 0 from by decide] at h
  · have h : CleanPrefixSpec [0x61, 0x62] (cleanPrefixRef [0x61, 0x62]) := cleanPrefixRef_spec _
    rwa [show cleanPrefixRef [0x61, 0x62] = 2 from by decide] at h

#print axioms escapeList_append
#print axioms escapeByte_clean
#print axioms escapeByte_len_le
#print axioms escapeList_length_le
#print axioms escapeList_eq_self_of_clean
#print axioms quotedBody_length_le
#print axioms cleanPrefixRef_spec
#print axioms cleanPrefixWall_ref
#print axioms cleanPrefixRef_quote
#print axioms clean_take
#print axioms specialMask1_spec
#print axioms specialMask1_eq
#print axioms rowLen_le_six
#print axioms reserved_room_covers_block
#print axioms escapeBodyReserved_spec
#print axioms escapeBodyFrom_spec
#print axioms colon_spec
#print axioms colon_spec_room
#print axioms putByteM_of_room
#print axioms putByteM_some_of_need
#print axioms quotedTailReserved_spec
#print axioms quotedTailChecked_spec
#print axioms quotedPrefix_spec
#print axioms quotedBody_split_clean
#print axioms quotedBody_split_wide
#print axioms reservedQuotedBody_spec
#print axioms checkedQuotedBody_spec
#print axioms putReservedQuoted_spec
#print axioms putCheckedQuoted_spec
#print axioms putString_spec
#print axioms putKey_spec
#print axioms putStringReserved_spec
#print axioms putKeyReserved_spec
#print axioms putByteM_some_of_room
#print axioms appendBytesM_some_of_room
#print axioms putUncheckedM_some_of_room
#print axioms quotedTailReserved_some
#print axioms quotedTailChecked_some
#print axioms reservedQuotedBody_some
#print axioms checkedQuotedBody_some
#print axioms putReservedQuotedM_some
#print axioms putCheckedQuotedM_some
#print axioms putStringM_some
#print axioms putString_refines_pinned
#print axioms witness_quotedBody_plain
#print axioms witness_quotedBody_escaped
#print axioms witness_cleanPrefixSpec

end Zjson.Theory.ZigSubset.Encoder
