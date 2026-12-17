/-
Textual source-anchor checks for the encoder source-refinement slices, in the
pattern of `Zjson.Python.ProofChecks`: `#eval` verifies that every pinned
source expression and every transcribed source slice occurs verbatim in the
working Zig files.  This is a preflight for the by-inspection source relation
and is not a Zig parser or semantics; the whole-file sha256 and slice digests
are verified out of band (`sha256sum`, `git hash-object`) and recorded in the
modules' doc comments.

`python/src/zigolean_dumps.zig` blob `056d95c7…`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`;
`python/src/zigolean_json_ext.zig` blob `ac08be58…`, sha256
`a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11`.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.EscapeSource
import Zjson.Theory.ZigSubset.Encoder.OptionsSource
import Zjson.Theory.ZigSubset.Encoder.Externs
import Zjson.Theory.ZigSubset.Encoder.BufferSource
import Zjson.Theory.ZigSubset.Encoder.CursorSource
import Zjson.Theory.ZigSubset.Encoder.IntSource
import Zjson.Theory.ZigSubset.Encoder.GuardSource
import Zjson.Theory.ZigSubset.Encoder.StringSource
import Zjson.Theory.ZigSubset.Encoder.DecimalTextSource
import Zjson.Theory.ZigSubset.Encoder.EncoderMethodsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderTailSource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSource
import Zjson.Theory.ZigSubset.Encoder.CopySource
import Zjson.CPython.AdapterRefinement
import Zjson.CPython.LayoutSource
import Zjson.CPython.AdapterSource
import Zjson.CPython.ProbeSource
import Zjson.CPython.SinkSource
import Zjson.CPython.DictWalkSource
import Zjson.CPython.KeyBodySource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatKeySource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSearchSource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.CPython.AdapterEntryClosure
import Zjson.CPython.AdapterTraversalSource
import Zjson.CPython.ContainerCapabilitySource
import Zjson.CPython.ShippedEncoderClosure
import Zjson.Theory.ZigSubset.Encoder.EncoderSpacesSource
import Zjson.CPython.EncoderRefcountSource
import Zjson.Theory.ZigSubset.Encoder.EncoderEntrySource
import Zjson.Theory.ZigSubset.Encoder.SliceLessThanSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSchemaSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSlotsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderDictSnapshotSource
import Zjson.Theory.ZigSubset.Encoder.EncoderWriteItemHotSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedUnicodeSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSlotResolverSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedItemsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedPairsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedDictSource

open Zjson.Theory.ZigSubset.Encoder
open Zjson.CPython
open Zjson.Python.Dumps
open LeanLLVM.JSON
open ByteString

/-- Anchors in `python/src/zigolean_dumps.zig` for `Options.fromBits`,
`storeWord`, `escape_table`, `writeEscape` and `needsEscape`. -/
def encoderDumpsAnchors : List String :=
  [ "pub const opt_indent_2: u64 = 1;",
    "pub const opt_non_str_keys: u64 = 4;",
    "pub const opt_sort_keys: u64 = 32;",
    "pub const opt_strict_integer: u64 = 64;",
    "pub const opt_append_newline: u64 = 1024;",
    "pub fn fromBits(bits: u64) Options {",
    ".indent_2 = bits & opt_indent_2 != 0,",
    ".non_str_keys = bits & opt_non_str_keys != 0,",
    ".sort_keys = bits & opt_sort_keys != 0,",
    ".strict_integer = bits & opt_strict_integer != 0,",
    ".append_newline = bits & opt_append_newline != 0,",
    "inline fn storeWord(p: [*]u8, word: u64) void {",
    "@as(*align(1) u64, @ptrCast(p)).* = word;",
    "const hex = \"0123456789abcdef\";",
    "const escape_table: [256][8]u8 = blk: {",
    "for (0..256) |i| table[i] = .{ 0, 0, 0, 0, 0, 0, 0, 0 };",
    "for (0..0x20) |i| {",
    "table[i] = .{ '\\\\', 'u', '0', '0', hex[i >> 4], hex[i & 0xf], 0, 6 };",
    "table['\"'] = .{ '\\\\', '\"', 0, 0, 0, 0, 0, 2 };",
    "table['\\\\'] = .{ '\\\\', '\\\\', 0, 0, 0, 0, 0, 2 };",
    "table[0x08] = .{ '\\\\', 'b', 0, 0, 0, 0, 0, 2 };",
    "table[0x09] = .{ '\\\\', 't', 0, 0, 0, 0, 0, 2 };",
    "table[0x0a] = .{ '\\\\', 'n', 0, 0, 0, 0, 0, 2 };",
    "table[0x0c] = .{ '\\\\', 'f', 0, 0, 0, 0, 0, 2 };",
    "table[0x0d] = .{ '\\\\', 'r', 0, 0, 0, 0, 0, 2 };",
    "inline fn writeEscape(p: [*]u8, b: u8) usize {",
    "const row = &escape_table[b];",
    "storeWord(p, @as(*align(1) const u64, @ptrCast(row)).*);",
    "return row[7];",
    "inline fn needsEscape(b: u8) bool {",
    "return escape_table[b][7] != 0;",
    -- Externs and constants anchored by the encoder slice.
    "extern fn malloc(n: usize) ?*anyopaque;",
    "extern fn free(p: ?*anyopaque) void;",
    "pub const scalar_room = 64;",
    "pub const max_depth: usize = 1024;",
    "pub const key_text_cap = 40;",
    "const max_u32: u64 = 0xFFFF_FFFF;",
    "const max_short_float = 32;",
    -- Buffer, growth, and the single-byte/append writers.
    "pub const Buffer = struct {",
    "const inline_cap = 512;",
    "inline fn ensure(self: *Buffer, extra: usize) EncodeError!void {",
    "const need = std.math.add(usize, self.len, extra) catch return error.NoMemory;",
    "if (need <= self.cap) return;",
    "var new_cap: usize = @max(self.cap, 8192);",
    "while (new_cap < need) new_cap = std.math.mul(usize, new_cap, 4) catch return error.NoMemory;",
    "const raw = owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse",
    "if (self.heap == null) copyBytes(new, self.baseConst()[0..self.len]);",
    "const raw = malloc(new_cap) orelse return error.NoMemory;",
    "if (self.heap) |old| free(old);",
    "pub inline fn appendByte(self: *Buffer, b: u8) EncodeError!void {",
    "if (self.len >= self.cap) try self.ensure(1);",
    "self.base()[self.len] = b;",
    "pub inline fn appendSlice(self: *Buffer, s: []const u8) EncodeError!void {",
    "if (s.len > self.cap - self.len) try self.ensure(s.len);",
    "pub fn reset(self: *Buffer) void {",
    "pub fn deinit(self: *Buffer) void {",
    -- Integer text writers and their digit tables.
    "inline fn writeDigits32(p_in: [*]u8, negative: bool, magnitude: u32) usize {",
    "inline fn writeDigits(p_in: [*]u8, negative: bool, magnitude: u64) usize {",
    "const n = decimalDigitCount(magnitude);",
    "const dec_digits_lut: [200]u8 = blk: {",
    "inline fn writePair(p: [*]u8, index: u32) void {",
    "inline fn write4(p: [*]u8, n: u32) usize {",
    "inline fn write4Pad(p: [*]u8, n: u32) void {",
    "inline fn decimalDigitCount(v: u64) usize {",
    "const log2v: u32 = 63 - @clz(v | 1);",
    "var d: usize = @intCast((log2v * 1233) >> 12);",
    "pub fn writeIntText(out: *[key_text_cap]u8, negative: bool, magnitude: u64) []const u8 {",
    -- Cursor writers.
    "pub const Cursor = struct {",
    "pub fn refill(self: *Cursor, want: usize) EncodeError!void {",
    "if (self.buf.cap - self.buf.len < want) try self.buf.ensure(want);",
    "pub inline fn putByte(self: *Cursor, b: u8) EncodeError!void {",
    "if (self.p == self.end) try self.refill(16);",
    "pub fn appendBytes(self: *Cursor, s: []const u8) EncodeError!void {",
    "if (s.len > self.room()) try self.refill(s.len);",
    "pub inline fn putUnchecked(self: *Cursor, s: []const u8) void {",
    "pub inline fn putIntUnchecked(self: *Cursor, negative: bool, magnitude: u64) void {",
    "pub inline fn putBoolUnchecked(self: *Cursor, value: bool) void {",
    "pub inline fn putNullUnchecked(self: *Cursor) void {",
    -- Cycle and depth guard.
    "pub const Guard = struct {",
    "const bucket_count = 128;",
    "const no_index = std.math.maxInt(u16);",
    "const mixed = (key >> 4) *% @as(usize, 0x9E37_79B9_7F4A_7C15);",
    "return @intCast(mixed >> 57);",
    "if (self.depth >= max_depth) return error.DepthExceeded;",
    "if (self.depth == 0) self.prepareBuckets();",
    "while (@as(usize, j) < self.depth) : (j = @truncate(self.links[j])) {",
    "if (self.ids[j] == key) return error.CircularReference;",
    "self.links[index] = (@as(u32, @intCast(bucket)) << 16) | @as(u32, self.heads[bucket]);",
    "@memset(self.heads[0..], no_index);",
    "pub inline fn pop(self: *Guard) void {",
    -- String and key writers.
    "const string_reserve_limit = 512;",
    "pub inline fn putString(self: *Cursor, value: []const u8) EncodeError!void {",
    "if (value.len <= string_reserve_limit) return self.putReservedQuoted(value, false, true);",
    "inline fn putReservedQuoted(",
    "const extra = 6 * remaining + 16;",
    "inline fn putCheckedQuoted(self: *Cursor, value: []const u8, key: bool) EncodeError!void {",
    "inline fn escapeBodyReserved(self: *Cursor, value: []const u8, from: usize) EncodeError!void {",
    "fn escapeBodyFrom(self: *Cursor, value: []const u8, from: usize) EncodeError!void {",
    "inline fn copyCleanPrefix(out: [*]u8, value: []const u8) usize {",
    "inline fn needsEscape(b: u8) bool {",
    writeEscapeSourceText,
    optionsFromBitsSourceText,
    ensureSourceText,
    appendByteSourceText,
    appendSliceSourceText,
    deinitSourceText,
    refillSourceText,
    putByteSourceText,
    appendBytesSourceText,
    resetSourceText,
    bucketOfSourceText,
    prepareBucketsSourceText,
    guardPushSourceText,
    guardPopSourceText,
    digitCountSourceText,
    writeIntTextSourceText,
    writeDigits32SourceText,
    writeDigitsSourceText,
    decDigitsLutSourceText,
    writePairSourceText,
    write4SourceText,
    write4PadSourceText,
    pow10SourceText,
    decimalDigitCountSourceText,
    decimalWithin53SourceText,
    decimalWithin64SourceText,
    openSourceText,
    "pub const max_strict_integer: u64 = 9007199254740991;",
    intMagnitudeSourceText,
    intDecimalSourceText,
    stringValueSourceText,
    encoderDeinitSourceText,
    encoderTopSourceText,
    encoderCloseSourceText,
    encoderBeginArraySourceText,
    encoderEndArraySourceText,
    encoderBeginObjectSourceText,
    encoderEndObjectSourceText,
    encoderNullSourceText,
    encoderBoolSourceText,
    putStringSourceText,
    putReservedQuotedSourceText,
    putStringReservedSourceText,
    putCheckedQuotedSourceText,
    escapeBodyReservedSourceText,
    escapeBodyFromSourceText,
    copyBytesSourceText,
    pow10F64SourceText,
    encoderDeclSourceText,
    bufferDefaultsSourceText,
    guardDefaultsSourceText,
    appendShortFloatSourceText,
    floatValueSourceText,
    keyFloatTextSourceText,
    roundToIntegerSourceText,
    writeShortFloatSourceText,
    -- Cursor helpers.
    initSourceText, roomSourceText, syncSourceText, reacquireSourceText,
    putNewlineIndentSourceText, putUncheckedSourceText, putIntUncheckedSourceText,
    putBoolUncheckedSourceText, putNullUncheckedSourceText,
    putFloatUncheckedSourceText, putFloatSourceText, putEscapeSourceText,
    -- SIMD wall helpers and exact store words.
    storeWord32SourceText, storeWordSourceText,
    specialMask32SourceText, specialMask8SourceText, specialMask4SourceText,
    cleanWordSourceText, copyCleanPrefixSourceText, specialMaskSourceText,
    writeSpacesSourceText, sliceLessThanSourceText ]

/-- Anchors in `python/src/zigolean_json_ext.zig` for the dumps option adapter
and snapshot/refcount obligations that remain outside this slice. -/
def adapterAnchors : List String :=
  [ "fn optionFromObject(obj: ?*PyObject) ?json_encode.Options {",
    "return json_encode.Options.fromBits(bits);",
    "const RefSnapshot = struct {",
    "fn snapshotRefs(items: [*]*PyObject, count: usize) EncodeFailure!RefSnapshot {",
    "incRefFast(items[i]);",
    "fn releaseRefs(snap: RefSnapshot) void {",
    optionFromObjectSourceText,
    snapshotRefsSourceText,
    releaseRefsSourceText,
    unicodeSpanSourceText,
    longTagSourceText,
    longDigitsSourceText,
    "decRefFast(items[i]);",
    "free(@ptrCast(items));",
    "fn encodeDocument(",
    "error.NeedsSnapshot => {",
    encodeIntSourceText,
    encodeIntSlowSourceText,
    encodeScalarSourceText,
    unicodeSpanUncachedSourceText,
    raiseEncodeErrorSourceText,
    encodeDocumentSourceText,
    "fn fetchAdapterTypes() void {",
    "fn locateUnicodeUnits(text: []const u8) usize {",
    "fn detectUnicodeLayout() void {",
    "fn detectLongLayout() void {",
    "var bytes_sink_ready: bool = false;",
    "fn verifyBytesSink() void {",
    "const BytesSink = struct {",
    "const DictWalker = struct {",
    "fn keyBody(",
    bytesSinkReadyDeclSourceText,
    fetchAdapterTypesSourceText,
    locateUnicodeUnitsSourceText,
    detectUnicodeLayoutSourceText,
    detectLongLayoutSourceText,
    verifyBytesSinkSourceText,
    bytesSinkSourceText,
    dictWalkerSourceText,
    keyBodySourceText,
    "const reserve_per_array_item: usize = 16;",
    "const reserve_per_map_entry: usize = 40;",
    "const reserve_per_int_item: usize = 6;",
    "const local_cursor_min: usize = 32;",
    "const reserve_min_members: usize = 64;",
    dateTimeHasTzSourceText,
    encodeUuidAtSourceText,
    encodeEnumAtSourceText,
    encodeDataclassAtSourceText,
    encodeAdapterSourceText,
    encodeAdapterAtSourceText,
    encodeDataclassMembersAtSourceText,
    valueMayRunPythonSourceText,
    snapshotNeededArraySourceText,
    snapshotNeededDictSourceText,
    encodeArrayAtSourceText,
    encodeDictAtSourceText,
    encodeArrayNestedSourceText,
    encodeDictNestedSourceText,
    writeValueCursorSourceText,
    writeItemCursorSourceText,
    encodeValueSourceText,
    uuidKeyBodySourceText,
    enumKeyBodySourceText,
    typeNameSourceText,
    pyDumpsSourceText,
    incRefFastSourceText,
    decRefFastSourceText,
    encodeEntryTextCompactSourceText,
    encodeEntryTextIndentedSourceText,
    writeIndentedListSourceText,
    encodeDictPairsSourceText,
    typeCacheSchemaValidSourceText,
    typeMroHasAttrSourceText,
    encodeSlotsDataclassAtSourceText,
    DictPairSnapshotSourceText,
    encodeSortedUnicodeOrderedSourceText,
    resolveSlotOffsetSourceText,
    encodeSortedItemsSourceText,
    encodeDictPairsWithOptionsSourceText,
    encodeSortedDictSourceText ]

def anchorsPresent (source : String) (anchors : List String) : Bool :=
  anchors.all (fun (a : String) => a.length > 0 && (source.splitOn a).length > 1)

/-- The pinned slice digests declared by the encoder modules.  Their values are
verified against the working Zig slices out of band with `sha256sum`; this
check consumes every one of them and confirms the shape of a hex digest, so a
pin cannot be dropped or silently malformed. -/
def encoderSliceDigests : List String :=
  [ ensureSha256, appendByteSha256, appendSliceSha256, deinitSha256,
    copyBytesSha256,
    refillSha256, putByteSha256, appendBytesSha256,
    resetSha256, bucketOfSha256, prepareBucketsSha256,
    guardPushSha256, guardPopSha256,
    digitCountSha256, writeIntTextSha256, writeDigits32Sha256,
    writeDigitsSha256, decDigitsLutSha256, writePairSha256,
    write4Sha256, write4PadSha256,
    pow10Sha256, decimalDigitCountSha256,
    putStringSha256, putReservedQuotedSha256,
    putStringReservedSha256, putCheckedQuotedSha256,
    escapeBodyReservedSha256, escapeBodyFromSha256,
    initSha256, roomSha256, syncSha256, reacquireSha256,
    putNewlineIndentSha256, putUncheckedSha256, putIntUncheckedSha256,
    putBoolUncheckedSha256, putNullUncheckedSha256,
    putFloatUncheckedSha256, putFloatSha256, putEscapeSha256,
    storeWord32Sha256, storeWordSha256,
    specialMask32Sha256, specialMask8Sha256, specialMask4Sha256,
    cleanWordSha256, copyCleanPrefixSha256, specialMaskSha256,
    decimalWithin53Sha256, decimalWithin64Sha256,
    openSha256, intMagnitudeSha256, intDecimalSha256, stringValueSha256,
    encoderDeinitSha256, encoderTopSha256, encoderCloseSha256,
    encoderBeginArraySha256, encoderEndArraySha256,
    encoderBeginObjectSha256, encoderEndObjectSha256,
    encoderNullSha256, encoderBoolSha256, pow10F64Sha256, encoderDeclSha256,
    bufferDefaultsSha256, guardDefaultsSha256,
    appendShortFloatSha256, floatValueSha256,
    optionFromObjectSha256, snapshotRefsSha256, releaseRefsSha256,
    unicodeSpanSha256, longTagSha256, longDigitsSha256,
    encodeIntSha256, encodeIntSlowSha256, encodeScalarSha256,
    unicodeSpanUncachedSha256, raiseEncodeErrorSha256,
    encodeDocumentSha256,
    fetchAdapterTypesSha256, locateUnicodeUnitsSha256,
    detectUnicodeLayoutSha256, detectLongLayoutSha256,
    bytesSinkReadyDeclSha256, verifyBytesSinkSha256, bytesSinkSha256,
    dictWalkerSha256, keyBodySha256,
    keyFloatTextSha256, roundToIntegerSha256, writeShortFloatSha256,
    typeNameSha256, pyDumpsSha256,
    dateTimeHasTzSha256, encodeUuidAtSha256, encodeEnumAtSha256,
    encodeDataclassAtSha256, encodeAdapterSha256, encodeAdapterAtSha256,
    encodeDataclassMembersAtSha256, valueMayRunPythonSha256,
    snapshotNeededArraySha256, snapshotNeededDictSha256,
    encodeArrayAtSha256, encodeDictAtSha256, encodeArrayNestedSha256,
    encodeDictNestedSha256, writeValueCursorSha256, writeItemCursorSha256,
    encodeValueSha256, uuidKeyBodySha256, enumKeyBodySha256,
    zigFloatSourceSha256, formatScientificSha256,
    writeSpacesSha256, incRefFastSha256, decRefFastSha256,
    encodeEntryTextCompactSha256, encodeEntryTextIndentedSha256,
    writeIndentedListSha256, encodeDictPairsSha256, sliceLessThanSha256,
    typeCacheSchemaValidSha256, typeMroHasAttrSha256,
    encodeSlotsDataclassAtSha256, DictPairSnapshotSha256,
    encodeSortedUnicodeOrderedSha256,
    resolveSlotOffsetSha256, encodeSortedItemsSha256,
    encodeDictPairsWithOptionsSha256, encodeSortedDictSha256 ]

def digestShapeOk (s : String) : Bool :=
  s.length == 64 && s.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  if anchorsPresent dumps encoderDumpsAnchors then
    IO.println s!"N3 source anchors: all {encoderDumpsAnchors.length} occur in python/src/zigolean_dumps.zig"
  else
    let missing := encoderDumpsAnchors.filter
      (fun (a : String) => a.length == 0 || (dumps.splitOn a).length == 1)
    throw (IO.userError s!"N3 dumps source anchors missing: {missing}")
  if encoderSliceDigests.all digestShapeOk then
    IO.println s!"N3 slice digests: all {encoderSliceDigests.length} are 64 lowercase hex characters"
  else
    throw (IO.userError s!"N3 slice digests malformed: {encoderSliceDigests.filter (fun s => !digestShapeOk s)}")
  let ext ← IO.FS.readFile "python/src/zigolean_json_ext.zig"
  if anchorsPresent ext adapterAnchors then
    IO.println s!"N3 adapter anchors: all {adapterAnchors.length} occur in python/src/zigolean_json_ext.zig"
  else
    let missing := adapterAnchors.filter
      (fun (a : String) => a.length == 0 || (ext.splitOn a).length == 1)
    throw (IO.userError s!"N3 adapter anchors missing: {missing}")

/-! ## Statement-wall witnesses -/

/-- A too-strong statement "`writeEscape`'s store footprint is its escape
length" is false: the quote row has escape length 2, and the implementation
stores and initializes 8 bytes. -/
theorem wall_escape_footprint_gt_length :
    rowLen 0x22 = 2 ∧ rowLen 0x22 < 8 ∧
      sourceEscapeRow 0x22 = [0x5C, 0x22, 0, 0, 0, 0, 0, 2] := by
  decide

/-- A too-strong statement "every byte goes through `writeEscape`" is false:
clean `A` (`0x41`) has row length 0 and D1 copies it raw. -/
theorem wall_clean_byte_is_not_writeEscape :
    rowLen 0x41 = 0 ∧ needsEscapeSrc 0x41 = false ∧
      Zjson.Python.Dumps.escapeByte 0x41 = ByteString.literal [0x41] := by
  exact ⟨witness_escape_table_values.2.2.2.2.2.1,
    by decide, witness_escape_clean_literal⟩

/-- The depth boundary is `1024` open containers, not `1024` refused or
`1025` allowed: the D1 walk refuses an empty container at budget `0` and
accepts it at budget `1`; the abstract `GuardView` contract in
`Obligations.lean` states the corresponding source push boundary. -/
theorem wall_depth_budget_boundary :
    encodeRef testRenderers Options.compact ⟨[.list []]⟩ 0 [] 0 =
        .error .depthExceeded ∧
    encodeRef testRenderers Options.compact ⟨[.list []]⟩ 1 [] 0 =
        .ok (literal [0x5B, 0x5D]) := by
  decide

#print axioms wall_escape_footprint_gt_length
#print axioms wall_clean_byte_is_not_writeEscape
#print axioms wall_depth_budget_boundary
