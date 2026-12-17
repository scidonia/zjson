/-
Source-level denotation of the shipped container-capability and walk-dispatch
slices in `python/src/zigolean_json_ext.zig`.

The slices are pinned by exact text and SHA-256 digest.  The models follow the
source branch order: the capability classifier `valueMayRunPython`, the array
and dictionary snapshot scans, the `encodeArrayAt`/`encodeDictAt` capable
snapshot/copy/release selection and ordering, the dataclass-members snapshot,
the walk dispatch `writeValueCursor`/`writeItemCursor`/`encodeValue`, the
`uuidKeyBody`/`enumKeyBody` gates, the six capability-gated `NeedsSnapshot`
sites of the adapter and the `encodeDocument` two-pass retry linkage.

All CPython container/attribute/copy calls, allocator behavior and the Zig
compiler lowering remain external observations (X3/X4/X5); the capability
predicate is assumed to satisfy `NoNeedsSnapshotContinuation` when stating
that the direct capability gates are the only sources of `NeedsSnapshot`.
For `PyDict_Copy`, `Py_DECREF` on the copy is an external CPython operation;
mutation isolation is not proved here.
-/
import Zjson.CPython.AdapterTraversalSource
import Zjson.CPython.AdapterSource
import Zjson.CPython.AdapterRefinement
import Zjson.CPython.KeyBodySource
import Zjson.CPython.DictWalkSource
import Zjson.CPython.Refcount
import Zjson.CPython.Options
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.OptionsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source text -/

/-- Exact text of `encodeDataclassMembersAt`
(`python/src/zigolean_json_ext.zig:2590-2627`),
sha256 `caf0922e2d460df8a669981d3a3dbcfa9cf5b1d5451a50f07753990d0d5372f0`. -/
def encodeDataclassMembersAtSourceText : String :=
  "fn encodeDataclassMembersAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  "    source_in: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    var snap: ?*PyObject = null;\n" ++
  "    if (ctx.python_capable and snapshotNeededDict(source_in)) {\n" ++
  "        snap = PyDict_Copy(source_in) orelse return error.PyFailure;\n" ++
  "    }\n" ++
  "    defer if (snap) |copy| Py_DecRef(copy);\n" ++
  "    const source = snap orelse source_in;\n" ++
  "    const head: *const PyDictPrefix = @ptrCast(source);\n" ++
  "    const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;\n" ++
  "    try reserveItems(ctx, c, used, reserve_per_map_entry);\n" ++
  "    const pretty = mode == .options;\n" ++
  "    try ctx.enc.beginObjectAt(c, obj, pretty);\n" ++
  "    var walker = DictWalker.init(source);\n" ++
  "    var first = true;\n" ++
  "    if (comptime mode == .options) {\n" ++
  "        if (ctx.enc.opts.indent_2) {\n" ++
  "            while (try walker.next()) |pair| {\n" ++
  "                if (!isType(pair.key, @ptrCast(&PyUnicode_Type))) {\n" ++
  "                    setOffender(ctx, pair.key);\n" ++
  "                    return error.NonStringKey;\n" ++
  "                }\n" ++
  "                const span = unicodeSpan(pair.key) orelse return error.PyFailure;\n" ++
  "                try encodeEntryTextIndented(ctx, c, &first, span, pair.value);\n" ++
  "            }\n" ++
  "            return ctx.enc.endObjectAt(c, pretty);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    while (try walker.next()) |pair| {\n" ++
  "        try encodeEntryPlain(mode, ctx, c, &first, pair.key, pair.value);\n" ++
  "    }\n" ++
  "    return ctx.enc.endObjectAt(c, pretty);\n" ++
  "}\n"

def encodeDataclassMembersAtSha256 : String :=
  "caf0922e2d460df8a669981d3a3dbcfa9cf5b1d5451a50f07753990d0d5372f0"

/-- Exact text of `valueMayRunPython`
(`python/src/zigolean_json_ext.zig:3058-3091`),
sha256 `070083de220ff9dd133bc77c05ddf643bb52c57d8174de2cf5e9492f43a39c16`. -/
def valueMayRunPythonSourceText : String :=
  "inline fn valueMayRunPython(obj: *PyObject) bool {\n" ++
  "    const t = obj.ob_type;\n" ++
  "    if (typeIs(t, @ptrCast(&PyUnicode_Type)) or typeIs(t, @ptrCast(&PyLong_Type))) return false;\n" ++
  "    if (obj == &_Py_NoneStruct or typeIs(t, @ptrCast(&PyBool_Type)) or\n" ++
  "        typeIs(t, @ptrCast(&PyFloat_Type)))\n" ++
  "    {\n" ++
  "        return false;\n" ++
  "    }\n" ++
  "    if (datetime_types[0]) |dt| {\n" ++
  "        if (typeIs(t, dt)) return false;\n" ++
  "    }\n" ++
  "    if (datetime_types[1]) |dt| {\n" ++
  "        if (typeIs(t, dt)) return dateTimeHasTz(obj);\n" ++
  "    }\n" ++
  "    if (datetime_types[2]) |dt| {\n" ++
  "        if (typeIs(t, dt)) return false;\n" ++
  "    }\n" ++
  "    if (uuid_type) |u| {\n" ++
  "        if (typeIs(t, u)) return uuidFastValue(obj) == null;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyList_Type))) {\n" ++
  "        const head: *const PyListPrefix = @ptrCast(obj);\n" ++
  "        return head.ob_base.ob_size != 0;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyTuple_Type))) {\n" ++
  "        const head: *const PyTuplePrefix = @ptrCast(obj);\n" ++
  "        return head.ob_base.ob_size != 0;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyDict_Type))) {\n" ++
  "        const head: *const PyDictPrefix = @ptrCast(obj);\n" ++
  "        return head.ma_used != 0;\n" ++
  "    }\n" ++
  "    return true;\n" ++
  "}\n"

def valueMayRunPythonSha256 : String :=
  "070083de220ff9dd133bc77c05ddf643bb52c57d8174de2cf5e9492f43a39c16"

/-- Exact text of `snapshotNeededArray`
(`python/src/zigolean_json_ext.zig:3093-3099`),
sha256 `a9c13bd765ddeab24e717be446302dcb82b9bd5ceb5c645526206b92e0217786`. -/
def snapshotNeededArraySourceText : String :=
  "fn snapshotNeededArray(items: [*]*PyObject, count: usize) bool {\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 1) {\n" ++
  "        if (valueMayRunPython(items[i])) return true;\n" ++
  "    }\n" ++
  "    return false;\n" ++
  "}\n"

def snapshotNeededArraySha256 : String :=
  "a9c13bd765ddeab24e717be446302dcb82b9bd5ceb5c645526206b92e0217786"

/-- Exact text of `snapshotNeededDict`
(`python/src/zigolean_json_ext.zig:3101-3160`),
sha256 `aa12609acfe45a0e8df6330e6afa7d7c5d59ef71d29dd06bea1ba506d4f5aed3`. -/
def snapshotNeededDictSourceText : String :=
  "fn snapshotNeededDict(source: *PyObject) bool {\n" ++
  "    const head: *const PyDictPrefix = @ptrCast(source);\n" ++
  "    if (head.ma_values) |values| {\n" ++
  "        if (head.ma_keys) |keys| {\n" ++
  "            if (keys.dk_kind == dict_keys_split and keys.dk_log2_index_bytes >= 3 and\n" ++
  "                keys.dk_nentries >= 0)\n" ++
  "            {\n" ++
  "                const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "                const start: [*]u8 = indices +\n" ++
  "                    (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "                const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(start));\n" ++
  "                const count: usize = @intCast(keys.dk_nentries);\n" ++
  "                var i: usize = 0;\n" ++
  "                while (i < count) : (i += 1) {\n" ++
  "                    _ = entries[i].me_key orelse continue;\n" ++
  "                    const value = values[i] orelse continue;\n" ++
  "                    if (valueMayRunPython(value)) return true;\n" ++
  "                }\n" ++
  "                return false;\n" ++
  "            }\n" ++
  "        }\n" ++
  "    } else if (head.ma_keys) |keys| {\n" ++
  "        if (keys.dk_kind != dict_keys_split and keys.dk_log2_index_bytes >= 3 and\n" ++
  "            keys.dk_nentries >= 0)\n" ++
  "        {\n" ++
  "            const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "            const start: [*]u8 = indices +\n" ++
  "                (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "            const count: usize = @intCast(keys.dk_nentries);\n" ++
  "            var i: usize = 0;\n" ++
  "            if (keys.dk_kind == dict_keys_unicode) {\n" ++
  "                const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(start));\n" ++
  "                while (i < count) : (i += 1) {\n" ++
  "                    const value = entries[i].me_value orelse continue;\n" ++
  "                    _ = entries[i].me_key orelse continue;\n" ++
  "                    if (valueMayRunPython(value)) return true;\n" ++
  "                }\n" ++
  "                return false;\n" ++
  "            }\n" ++
  "            if (keys.dk_kind == dict_keys_general) {\n" ++
  "                const entries: [*]PyDictKeyEntry = @ptrCast(@alignCast(start));\n" ++
  "                while (i < count) : (i += 1) {\n" ++
  "                    const value = entries[i].me_value orelse continue;\n" ++
  "                    const key = entries[i].me_key orelse continue;\n" ++
  "                    if (valueMayRunPython(key) or valueMayRunPython(value)) return true;\n" ++
  "                }\n" ++
  "                return false;\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    var pos: isize = 0;\n" ++
  "    var key_obj: ?*PyObject = null;\n" ++
  "    var value_obj: ?*PyObject = null;\n" ++
  "    while (PyDict_Next(source, &pos, &key_obj, &value_obj) != 0) {\n" ++
  "        const key = key_obj orelse continue;\n" ++
  "        const value = value_obj orelse continue;\n" ++
  "        if (valueMayRunPython(key) or valueMayRunPython(value)) return true;\n" ++
  "    }\n" ++
  "    return false;\n" ++
  "}\n"

def snapshotNeededDictSha256 : String :=
  "aa12609acfe45a0e8df6330e6afa7d7c5d59ef71d29dd06bea1ba506d4f5aed3"

/-- Exact text of `encodeArrayAt`
(`python/src/zigolean_json_ext.zig:3217-3272`),
sha256 `cc34c0a8a5874ada0d77e4a9a6fd25a087cf6f1475a14960a54377da025860b4`. -/
def encodeArrayAtSourceText : String :=
  "fn encodeArrayAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    comptime capable: bool,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  "    items: [*]*PyObject,\n" ++
  "    count: usize,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const per_item = if (count >= reserve_min_members and\n" ++
  "        typeIs(items[0].ob_type, @ptrCast(&PyLong_Type)))\n" ++
  "        reserve_per_int_item\n" ++
  "    else\n" ++
  "        reserve_per_array_item;\n" ++
  "    try reserveItems(ctx, c, count, per_item);\n" ++
  "    try ctx.enc.beginArrayAt(c, obj, mode == .options);\n" ++
  "    var snap = RefSnapshot{};\n" ++
  "    if (capable and snapshotNeededArray(items, count)) {\n" ++
  "        snap = try snapshotRefs(items, count);\n" ++
  "    }\n" ++
  "    defer if (capable) releaseRefs(snap);\n" ++
  "    const source = if (capable) (snap.items orelse items) else items;\n" ++
  "    if (comptime mode == .options) {\n" ++
  "        if (ctx.enc.opts.indent_2) {\n" ++
  "            try writeIndentedList(ctx, c, source, count);\n" ++
  "            return ctx.enc.endArrayAt(c, mode == .options);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    // A long array keeps one write head in this frame's registers; a short\n" ++
  "    // container is cheaper to write through the caller's cursor, which a\n" ++
  "    // deep chain of small containers would otherwise copy twice per level.\n" ++
  "    if (count >= local_cursor_min) {\n" ++
  "        var cur = c.*;\n" ++
  "        defer c.* = cur;\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            if (cur.room() < json_encode.scalar_room) try cur.refill(512);\n" ++
  "            if (i != 0) {\n" ++
  "                cur.p[0] = ',';\n" ++
  "                cur.p += 1;\n" ++
  "            }\n" ++
  "            try writeItemCursor(mode, ctx, &cur, source[i]);\n" ++
  "        }\n" ++
  "        return ctx.enc.endArrayAt(&cur, mode == .options);\n" ++
  "    }\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 1) {\n" ++
  "        if (c.room() < json_encode.scalar_room) try c.refill(512);\n" ++
  "        if (i != 0) {\n" ++
  "            c.p[0] = ',';\n" ++
  "            c.p += 1;\n" ++
  "        }\n" ++
  "        try writeItemCursor(mode, ctx, c, source[i]);\n" ++
  "    }\n" ++
  "    return ctx.enc.endArrayAt(c, mode == .options);\n" ++
  "}\n"

def encodeArrayAtSha256 : String :=
  "cc34c0a8a5874ada0d77e4a9a6fd25a087cf6f1475a14960a54377da025860b4"

/-- Exact text of `encodeDictAt`
(`python/src/zigolean_json_ext.zig:3499-3547`),
sha256 `88d92932889d2fc4f4e5760e6728c60e18752cead0f3dbc993ae42c2dd83b47d`. -/
def encodeDictAtSourceText : String :=
  "fn encodeDictAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    comptime capable: bool,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  "    used: usize,\n" ++
  ") EncodeFailure!void {\n" ++
  "    var pair_snap: DictPairSnapshot = undefined;\n" ++
  "    var pair_active = false;\n" ++
  "    defer if (pair_active) pair_snap.deinit();\n" ++
  "    var snap: ?*PyObject = null;\n" ++
  "    if (capable and snapshotNeededDict(obj)) {\n" ++
  "        pair_snap = .{};\n" ++
  "        if (pair_snap.collect(obj)) {\n" ++
  "            pair_active = true;\n" ++
  "        } else {\n" ++
  "            snap = PyDict_Copy(obj) orelse return error.PyFailure;\n" ++
  "        }\n" ++
  "    }\n" ++
  "    defer if (capable) {\n" ++
  "        if (snap) |copy| Py_DecRef(copy);\n" ++
  "    };\n" ++
  "    if (pair_active) {\n" ++
  "        if (pair_snap.pairs) |pairs| {\n" ++
  "            try reserveItems(ctx, c, used, reserve_per_map_entry);\n" ++
  "            if (comptime mode == .options) {\n" ++
  "                if (ctx.enc.opts.sort_keys or ctx.enc.opts.non_str_keys or ctx.enc.opts.indent_2) {\n" ++
  "                    return encodeDictPairsWithOptions(\n" ++
  "                        ctx, c, obj, pairs, pair_snap.count, pair_snap.unicode_keys,\n" ++
  "                    );\n" ++
  "                }\n" ++
  "            }\n" ++
  "            return encodeDictPairs(mode, ctx, c, obj, pairs, pair_snap.count);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    const source = snap orelse obj;\n" ++
  "    try reserveItems(ctx, c, used, reserve_per_map_entry);\n" ++
  "    if (comptime mode == .options) {\n" ++
  "        if (ctx.enc.opts.sort_keys or ctx.enc.opts.non_str_keys or ctx.enc.opts.indent_2) {\n" ++
  "            if (ctx.enc.opts.indent_2 and !ctx.enc.opts.sort_keys and !ctx.enc.opts.non_str_keys) {\n" ++
  "                try ctx.enc.beginObjectAt(c, obj, true);\n" ++
  "                return encodeIndentedDict(ctx, source, c);\n" ++
  "            }\n" ++
  "            return encodeDictWithOptions(ctx, source, obj, c);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return encodeDict(mode, ctx, source, obj, c);\n" ++
  "}\n"

def encodeDictAtSha256 : String :=
  "88d92932889d2fc4f4e5760e6728c60e18752cead0f3dbc993ae42c2dd83b47d"

/-- Exact text of `encodeArrayNested`
(`python/src/zigolean_json_ext.zig:3552-3562`),
sha256 `4408b9db5bd964becac48f428ab774dfcf966579dd24a2993084c59aaa494bd0`. -/
def encodeArrayNestedSourceText : String :=
  "inline fn encodeArrayNested(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  "    items: [*]*PyObject,\n" ++
  "    count: usize,\n" ++
  ") EncodeFailure!void {\n" ++
  "    if (!ctx.python_capable) return encodeArrayAt(mode, false, ctx, c, obj, items, count);\n" ++
  "    return encodeArrayAt(mode, true, ctx, c, obj, items, count);\n" ++
  "}\n"

def encodeArrayNestedSha256 : String :=
  "4408b9db5bd964becac48f428ab774dfcf966579dd24a2993084c59aaa494bd0"

/-- Exact text of `encodeDictNested`
(`python/src/zigolean_json_ext.zig:3564-3573`),
sha256 `218a28246bb1e4cfa1fadb08e115325f545878a3b25a66ae57e79410c4f0dd96`. -/
def encodeDictNestedSourceText : String :=
  "inline fn encodeDictNested(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  "    used: usize,\n" ++
  ") EncodeFailure!void {\n" ++
  "    if (!ctx.python_capable) return encodeDictAt(mode, false, ctx, c, obj, used);\n" ++
  "    return encodeDictAt(mode, true, ctx, c, obj, used);\n" ++
  "}\n"

def encodeDictNestedSha256 : String :=
  "218a28246bb1e4cfa1fadb08e115325f545878a3b25a66ae57e79410c4f0dd96"

/-- Exact text of `writeValueCursor`
(`python/src/zigolean_json_ext.zig:3575-3583`),
sha256 `647aa6e8588dfba0225e8a86b353eb87de9ccd0cfe0998372cf484743136b128`. -/
def writeValueCursorSourceText : String :=
  "inline fn writeValueCursor(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    if (c.room() < json_encode.scalar_room) try c.refill(512);\n" ++
  "    return writeItemCursor(mode, ctx, c, obj);\n" ++
  "}\n"

def writeValueCursorSha256 : String :=
  "647aa6e8588dfba0225e8a86b353eb87de9ccd0cfe0998372cf484743136b128"

/-- Exact text of `writeItemCursor`
(`python/src/zigolean_json_ext.zig:3590-3682`),
sha256 `289a8a69e03bf8f3ca6d5aa1f85ecedf553bdb9283ac5bddafce1d41ad385c82`. -/
def writeItemCursorSourceText : String :=
  "inline fn writeItemCursor(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const t = obj.ob_type;\n" ++
  "    if (typeIs(t, @ptrCast(&PyLong_Type))) return writeIntCursor(ctx, c, obj);\n" ++
  "    if (ctx.hot_ty_addr != 0) {\n" ++
  "        const t_addr = if (t) |p| @intFromPtr(p) else 0;\n" ++
  "        if (t_addr == ctx.hot_ty_addr and t != null) {\n" ++
  "            var hot_ok = true;\n" ++
  "            if (ctx.hot_kind == .enum_member or ctx.hot_kind == .dataclass) {\n" ++
  "                const ty: *PyTypeObject = @ptrCast(@alignCast(t.?));\n" ++
  "                if (!typeCacheSchemaValid(&ctx.type_cache, ty)) {\n" ++
  "                    ctx.hot_ty_addr = 0;\n" ++
  "                    ctx.epoch +%= 1;\n" ++
  "                    hot_ok = false;\n" ++
  "                }\n" ++
  "            }\n" ++
  "            if (hot_ok) {\n" ++
  "                if (ctx.hot_kind == .enum_member) {\n" ++
  "                    return writeFastEnumCursor(mode, ctx, c, obj);\n" ++
  "                }\n" ++
  "                if (ctx.hot_kind == .dataclass) {\n" ++
  "                    if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "                    const fields = ctx.type_cache.fields orelse return error.PyFailure;\n" ++
  "                    return encodeDataclassAt(mode, ctx, c, obj, fields);\n" ++
  "                }\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {\n" ++
  "        const span = unicodeSpan(obj) orelse return error.PyFailure;\n" ++
  "        return c.putStringReserved(span);\n" ++
  "    }\n" ++
  "    // Containers come next: a deep document alternates them with scalars,\n" ++
  "    // while the scalar tests that remain rarely match an item in a large\n" ++
  "    // array.  An empty container needs no guard entry — no cycle passes\n" ++
  "    // through it — only the depth test, and its two bytes go through this\n" ++
  "    // cursor.\n" ++
  "    if (typeIs(t, @ptrCast(&PyList_Type)) or typeIs(t, @ptrCast(&PyTuple_Type))) {\n" ++
  "        const head: *const PyVarObject = @ptrCast(obj);\n" ++
  "        const size = head.ob_size;\n" ++
  "        if (size < 0) return error.PyFailure;\n" ++
  "        if (size == 0) {\n" ++
  "            if (ctx.enc.guard.depth >= json_encode.max_depth) return error.DepthExceeded;\n" ++
  "            c.p[0] = '[';\n" ++
  "            c.p[1] = ']';\n" ++
  "            c.p += 2;\n" ++
  "            return;\n" ++
  "        }\n" ++
  "        if (typeIs(t, @ptrCast(&PyList_Type))) {\n" ++
  "            const list_head: *const PyListPrefix = @ptrCast(obj);\n" ++
  "            const items = list_head.items orelse {\n" ++
  "                try ctx.enc.beginArrayAt(c, obj, mode == .options);\n" ++
  "                return ctx.enc.endArrayAt(c, mode == .options);\n" ++
  "            };\n" ++
  "            return encodeArrayNested(mode, ctx, c, obj, items, @intCast(size));\n" ++
  "        }\n" ++
  "        const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "        const items: [*]*PyObject = @ptrCast(@alignCast(@constCast(raw) + @sizeOf(PyVarObject)));\n" ++
  "        return encodeArrayNested(mode, ctx, c, obj, items, @intCast(size));\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyDict_Type))) {\n" ++
  "        const head: *const PyDictPrefix = @ptrCast(obj);\n" ++
  "        const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;\n" ++
  "        if (used == 0) {\n" ++
  "            if (ctx.enc.guard.depth >= json_encode.max_depth) return error.DepthExceeded;\n" ++
  "            c.p[0] = '{';\n" ++
  "            c.p[1] = '}';\n" ++
  "            c.p += 2;\n" ++
  "            return;\n" ++
  "        }\n" ++
  "        return encodeDictNested(mode, ctx, c, obj, used);\n" ++
  "    }\n" ++
  "    if (obj == &_Py_NoneStruct) {\n" ++
  "        c.putNullUnchecked();\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyBool_Type))) {\n" ++
  "        c.putBoolUnchecked(obj == &_Py_TrueStruct);\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyFloat_Type))) {\n" ++
  "        const head: *const PyFloatPrefix = @ptrCast(obj);\n" ++
  "        return c.putFloatUnchecked(head.ob_fval);\n" ++
  "    }\n" ++
  "    // Adapters write their fixed text straight into the reserved cursor span;\n" ++
  "    // an adapter that can run Python snapshots the open containers on its\n" ++
  "    // own path before the call.\n" ++
  "    return encodeAdapterAt(mode, ctx, c, obj);\n" ++
  "}\n"

def writeItemCursorSha256 : String :=
  "289a8a69e03bf8f3ca6d5aa1f85ecedf553bdb9283ac5bddafce1d41ad385c82"

/-- Exact text of `encodeValue`
(`python/src/zigolean_json_ext.zig:4517-4530`),
sha256 `ee30b1fcadf54ae52cb6741755f79e6de6ff6c1edf8df866b5b0f5ac21646de1`. -/
def encodeValueSourceText : String :=
  "fn encodeValue(comptime mode: Walk, ctx: *EncodeCtx, obj_in: ?*PyObject) EncodeFailure!void {\n" ++
  "    const value = obj_in orelse return error.UnsupportedType;\n" ++
  "    if (try encodeScalar(ctx, value)) return;\n" ++
  "    const t = value.ob_type;\n" ++
  "    if (typeIs(t, @ptrCast(&PyList_Type)) or typeIs(t, @ptrCast(&PyTuple_Type)) or\n" ++
  "        typeIs(t, @ptrCast(&PyDict_Type)))\n" ++
  "    {\n" ++
  "        var c = json_encode.Cursor.init(&ctx.enc.buf);\n" ++
  "        try writeValueCursor(mode, ctx, &c, value);\n" ++
  "        c.sync();\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    return encodeAdapter(mode, ctx, value);\n" ++
  "}\n"

def encodeValueSha256 : String :=
  "ee30b1fcadf54ae52cb6741755f79e6de6ff6c1edf8df866b5b0f5ac21646de1"

/-- Exact text of `uuidKeyBody`
(`python/src/zigolean_json_ext.zig:4200-4225`),
sha256 `bf80abbcaca6990dbb260c827bbc0110c600dfda307942e8cccd551701af0c36`. -/
def uuidKeyBodySourceText : String :=
  "fn uuidKeyBody(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    scratch: *[json_encode.key_text_cap]u8,\n" ++
  "    key: *PyObject,\n" ++
  ") EncodeFailure![]const u8 {\n" ++
  "    if (uuidFastValue(key)) |value| {\n" ++
  "        const len = formatUuid(scratch[0..].ptr, value);\n" ++
  "        return scratch[0..len];\n" ++
  "    }\n" ++
  "    if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "    notePython(ctx);\n" ++
  "    if (try uuidAttrValue(key)) |value| {\n" ++
  "        const len = formatUuid(scratch[0..].ptr, value);\n" ++
  "        return scratch[0..len];\n" ++
  "    }\n" ++
  "    notePython(ctx);\n" ++
  "    const text_obj = PyObject_Str(key) orelse return error.PyFailure;\n" ++
  "    defer Py_DecRef(text_obj);\n" ++
  "    var len: isize = 0;\n" ++
  "    const p = PyUnicode_AsUTF8AndSize(text_obj, &len) orelse return error.PyFailure;\n" ++
  "    if (len < 0) return error.PyFailure;\n" ++
  "    const text = p[0..@intCast(len)];\n" ++
  "    if (text.len > scratch.len) return error.NonStringKeyType;\n" ++
  "    @memcpy(scratch[0..text.len], text);\n" ++
  "    return scratch[0..text.len];\n" ++
  "}\n"

def uuidKeyBodySha256 : String :=
  "bf80abbcaca6990dbb260c827bbc0110c600dfda307942e8cccd551701af0c36"

/-- Exact text of `enumKeyBody`
(`python/src/zigolean_json_ext.zig:4229-4256`),
sha256 `b522cd31e49eb4fad43cf8590bbcb455b171c873fbf73513bf11cda8ae9c7936`. -/
def enumKeyBodySourceText : String :=
  "fn enumKeyBody(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    key: *PyObject,\n" ++
  "    scratch: *[json_encode.key_text_cap]u8,\n" ++
  ") EncodeFailure!KeyBody {\n" ++
  "    // A member whose value reaches back to itself (or to an enclosing member)\n" ++
  "    // is a cycle, just as it is on the value route; the key route therefore\n" ++
  "    // takes the same guard.  Without it the recursion has no bound.\n" ++
  "    _ = try ctx.enc.guard.push(key);\n" ++
  "    defer ctx.enc.guard.pop();\n" ++
  "    var value: ?*PyObject = null;\n" ++
  "    if (ctx.type_cache.enum_fast) value = try enumFastValue(key);\n" ++
  "    if (value == null) {\n" ++
  "        if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "        notePython(ctx);\n" ++
  "        value = getAttrNamed(key, name_value, \"value\") orelse return error.PyFailure;\n" ++
  "    }\n" ++
  "    const member_value = value.?;\n" ++
  "    const body = keyBody(ctx, member_value, scratch) catch |err| {\n" ++
  "        Py_DecRef(member_value);\n" ++
  "        return err;\n" ++
  "    };\n" ++
  "    if (body.owned) |inner| {\n" ++
  "        Py_DecRef(member_value);\n" ++
  "        return .{ .text = body.text, .owned = inner };\n" ++
  "    }\n" ++
  "    return .{ .text = body.text, .owned = member_value };\n" ++
  "}\n"

def enumKeyBodySha256 : String :=
  "b522cd31e49eb4fad43cf8590bbcb455b171c873fbf73513bf11cda8ae9c7936"

theorem containerCapabilitySource_pin_shape :
    encodeDataclassMembersAtSourceText.length > 0 ∧
    encodeDataclassMembersAtSha256.length = 64 ∧
    valueMayRunPythonSourceText.length > 0 ∧
    valueMayRunPythonSha256.length = 64 ∧
    snapshotNeededArraySourceText.length > 0 ∧
    snapshotNeededArraySha256.length = 64 ∧
    snapshotNeededDictSourceText.length > 0 ∧
    snapshotNeededDictSha256.length = 64 ∧
    encodeArrayAtSourceText.length > 0 ∧
    encodeArrayAtSha256.length = 64 ∧
    encodeDictAtSourceText.length > 0 ∧
    encodeDictAtSha256.length = 64 ∧
    encodeArrayNestedSourceText.length > 0 ∧
    encodeArrayNestedSha256.length = 64 ∧
    encodeDictNestedSourceText.length > 0 ∧
    encodeDictNestedSha256.length = 64 ∧
    writeValueCursorSourceText.length > 0 ∧
    writeValueCursorSha256.length = 64 ∧
    writeItemCursorSourceText.length > 0 ∧
    writeItemCursorSha256.length = 64 ∧
    encodeValueSourceText.length > 0 ∧
    encodeValueSha256.length = 64 ∧
    uuidKeyBodySourceText.length > 0 ∧
    uuidKeyBodySha256.length = 64 ∧
    enumKeyBodySourceText.length > 0 ∧
    enumKeyBodySha256.length = 64 := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide,
    ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide,
    ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · simp only [encodeDataclassMembersAtSourceText, String.length_append]
    have h : ("fn encodeDataclassMembersAt(\n").length > 0 := by decide
    omega
  · simp only [valueMayRunPythonSourceText, String.length_append]
    have h : ("inline fn valueMayRunPython(obj: *PyObject) bool {\n").length > 0 := by decide
    omega
  · simp only [snapshotNeededArraySourceText, String.length_append]
    have h : ("fn snapshotNeededArray(items: [*]*PyObject, count: usize) bool {\n").length > 0 := by decide
    omega
  · simp only [snapshotNeededDictSourceText, String.length_append]
    have h : ("fn snapshotNeededDict(source: *PyObject) bool {\n").length > 0 := by decide
    omega
  · simp only [encodeArrayAtSourceText, String.length_append]
    have h : ("fn encodeArrayAt(\n").length > 0 := by decide
    omega
  · simp only [encodeDictAtSourceText, String.length_append]
    have h : ("fn encodeDictAt(\n").length > 0 := by decide
    omega
  · simp only [encodeArrayNestedSourceText, String.length_append]
    have h : ("inline fn encodeArrayNested(\n").length > 0 := by decide
    omega
  · simp only [encodeDictNestedSourceText, String.length_append]
    have h : ("inline fn encodeDictNested(\n").length > 0 := by decide
    omega
  · simp only [writeValueCursorSourceText, String.length_append]
    have h : ("inline fn writeValueCursor(\n").length > 0 := by decide
    omega
  · simp only [writeItemCursorSourceText, String.length_append]
    have h : ("inline fn writeItemCursor(\n").length > 0 := by decide
    omega
  · simp only [encodeValueSourceText, String.length_append]
    have h : ("fn encodeValue(comptime mode: Walk, ctx: *EncodeCtx, obj_in: ?*PyObject) EncodeFailure!void {\n").length > 0 := by decide
    omega
  · simp only [uuidKeyBodySourceText, String.length_append]
    have h : ("fn uuidKeyBody(\n").length > 0 := by decide
    omega
  · simp only [enumKeyBodySourceText, String.length_append]
    have h : ("fn enumKeyBody(\n").length > 0 := by decide
    omega

def encoderMaxDepth : Nat := 1024
def keyTextCap : Nat := 40
def reservePerArrayItem : Nat := 16
def reservePerMapEntry : Nat := 40
def reservePerIntItem : Nat := 6
def localCursorMin : Nat := 32
def reserveMinMembers : Nat := 64

/-! ## Capability classification and snapshot scans -/

structure ValueRunObs where
  isUnicode : Bool
  isLong : Bool
  isNone : Bool
  isBool : Bool
  isFloat : Bool
  datePresent : Bool
  dateMatch : Bool
  datetimePresent : Bool
  datetimeMatch : Bool
  datetimeTz : Bool
  timePresent : Bool
  timeMatch : Bool
  uuidPresent : Bool
  uuidMatch : Bool
  uuidFast : Option Nat
  isList : Bool
  listSize : Int
  isTuple : Bool
  tupleSize : Int
  isDict : Bool
  dictUsed : Int
deriving Repr, DecidableEq

def valueMayRunPythonSource (o : ValueRunObs) : Bool :=
  if o.isUnicode || o.isLong then false
  else if o.isNone || o.isBool || o.isFloat then false
  else if o.datePresent && o.dateMatch then false
  else if o.datetimePresent && o.datetimeMatch then o.datetimeTz
  else if o.timePresent && o.timeMatch then false
  else if o.uuidPresent && o.uuidMatch then o.uuidFast.isNone
  else if o.isList then o.listSize ≠ 0
  else if o.isTuple then o.tupleSize ≠ 0
  else if o.isDict then o.dictUsed ≠ 0
  else true

def anyRange (f : Nat → Bool) (count : Nat) : Bool :=
  (List.range count).any f

theorem anyRange_spec (f : Nat → Bool) (count : Nat) :
    anyRange f count = true ↔ ∃ i, i < count ∧ f i = true := by
  unfold anyRange
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hf⟩
    exact ⟨i, List.mem_range.mp hi, hf⟩
  · rintro ⟨i, hi, hf⟩
    exact ⟨i, List.mem_range.mpr hi, hf⟩

def snapshotNeededArraySource (f : Nat → Bool) (count : Nat) : Bool :=
  anyRange f count

structure DictSnapshotEntry where
  key : Option Nat
  value : Option Nat
deriving Repr, DecidableEq

structure DictSnapshotObs where
  valuesPresent : Bool
  keysPresent : Bool
  kind : Nat
  log2IndexBytes : Nat
  nentries : Int
  mayRun : Nat → Bool
  splitEntries : Nat → DictSnapshotEntry
  unicodeEntries : Nat → DictSnapshotEntry
  generalEntries : Nat → DictSnapshotEntry
  fallbackEntries : List DictSnapshotEntry

def dictSnapshotSplitScan (o : DictSnapshotObs) : Bool :=
  anyRange (fun i => match (o.splitEntries i).key, (o.splitEntries i).value with
    | some _, some v => o.mayRun v
    | _, _ => false) o.nentries.toNat

def dictSnapshotUnicodeScan (o : DictSnapshotObs) : Bool :=
  anyRange (fun i => match (o.unicodeEntries i).key, (o.unicodeEntries i).value with
    | some _, some v => o.mayRun v
    | _, _ => false) o.nentries.toNat

def dictSnapshotGeneralScan (o : DictSnapshotObs) : Bool :=
  anyRange (fun i => match (o.generalEntries i).key, (o.generalEntries i).value with
    | some k, some v => o.mayRun k || o.mayRun v
    | _, _ => false) o.nentries.toNat

def dictSnapshotFallbackScan (o : DictSnapshotObs) : Bool :=
  o.fallbackEntries.any (fun e =>
    match e.key, e.value with
    | some k, some v => o.mayRun k || o.mayRun v
    | _, _ => false)

def snapshotNeededDictSource (o : DictSnapshotObs) : Bool :=
  if o.valuesPresent then
    if o.keysPresent && o.kind = dictKeysSplit &&
       3 ≤ o.log2IndexBytes && 0 ≤ o.nentries then
      dictSnapshotSplitScan o
    else dictSnapshotFallbackScan o
  else if o.keysPresent && o.kind ≠ dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries then
    if o.kind = dictKeysUnicode then dictSnapshotUnicodeScan o
    else if o.kind = dictKeysGeneral then dictSnapshotGeneralScan o
    else dictSnapshotFallbackScan o
  else dictSnapshotFallbackScan o

/-! ## Capability branch, snapshot and release models -/

def encodeArrayNestedSource (capable : Bool)
    (runFalse runTrue : Except SourceError Unit) : Except SourceError Unit :=
  if capable = false then runFalse else runTrue

def encodeDictNestedSource (capable : Bool)
    (runFalse runTrue : Except SourceError Unit) : Except SourceError Unit :=
  if capable = false then runFalse else runTrue

inductive BodySelection | original | snapshot
deriving Repr, DecidableEq

structure ArrayAtObs where
  modeOptions : Bool
  indent2 : Bool
  count : Nat
  firstIsLong : Bool
  reserveResult : Except SourceError Unit
  beginResult : Except SourceError Unit
  snapshotNeeded : Bool
  snapshotResult : Except SourceError Nat
  writeIndented : BodySelection → Except SourceError Unit
  localLoop : BodySelection → Except SourceError Unit
  shortLoop : BodySelection → Except SourceError Unit
  endArray : Bool → Except SourceError Unit

structure ArrayAtOutcome where
  result : Except SourceError Unit
  bodyCalled : Bool
  bodySelection : BodySelection
  snapshotAttempted : Bool
  snapshotTaken : Bool
  releaseInvoked : Bool
deriving Repr

def arrayBodySource (o : ArrayAtObs) (sel : BodySelection) :
    Except SourceError Unit :=
  if o.modeOptions && o.indent2 then
    match o.writeIndented sel with
    | .error e => .error e
    | .ok () => o.endArray true
  else if localCursorMin ≤ o.count then
    match o.localLoop sel with
    | .error e => .error e
    | .ok () => o.endArray o.modeOptions
  else
    match o.shortLoop sel with
    | .error e => .error e
    | .ok () => o.endArray o.modeOptions

def encodeArrayAtSource (capable : Bool) (o : ArrayAtObs) : ArrayAtOutcome :=
  match o.reserveResult with
  | .error e => { result := .error e, bodyCalled := false, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := false }
  | .ok () => match o.beginResult with
    | .error e => { result := .error e, bodyCalled := false, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := false }
    | .ok () =>
        if capable = false then
          { result := arrayBodySource o .original, bodyCalled := true, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := false }
        else if o.snapshotNeeded = false then
          { result := arrayBodySource o .original, bodyCalled := true, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := true }
        else
          match o.snapshotResult with
          | .error e => { result := .error e, bodyCalled := false, bodySelection := .original, snapshotAttempted := true, snapshotTaken := false, releaseInvoked := false }
          | .ok _ => { result := arrayBodySource o .snapshot, bodyCalled := true, bodySelection := .snapshot, snapshotAttempted := true, snapshotTaken := true, releaseInvoked := true }

/-- The `DictPairSnapshot` capture/fallback path and the indent-only fast path
in `encodeDictAt` are exact R8 walls in `Encoder.RefinementWalls`, outside this
`PyDict_Copy` observation record. -/
structure DictAtObs where
  modeOptions : Bool
  sortKeys : Bool
  nonStrKeys : Bool
  indent2 : Bool
  used : Nat
  snapshotNeeded : Bool
  copyResult : Option Nat
  reserveResult : Except SourceError Unit
  optionsBody : BodySelection → Except SourceError Unit
  plainBody : BodySelection → Except SourceError Unit

structure DictAtOutcome where
  result : Except SourceError Unit
  snapshotAttempted : Bool
  snapshotTaken : Bool
  bodyCalled : Bool
  decrefInvoked : Bool
  bodySelection : BodySelection
deriving Repr

def dictAtBody (o : DictAtObs) (sel : BodySelection) :
    Except SourceError Unit :=
  if o.modeOptions && (o.sortKeys || o.nonStrKeys || o.indent2) then
    o.optionsBody sel
  else o.plainBody sel

def encodeDictAtSource (capable : Bool) (o : DictAtObs) : DictAtOutcome :=
  if capable && o.snapshotNeeded then
    match o.copyResult with
    | none => { result := .error .pyFailure, snapshotAttempted := true, snapshotTaken := false, bodyCalled := false, decrefInvoked := false, bodySelection := .original }
    | some _ =>
        match o.reserveResult with
        | .error e => { result := .error e, snapshotAttempted := true, snapshotTaken := true, bodyCalled := false, decrefInvoked := true, bodySelection := .original }
        | .ok () => { result := dictAtBody o .snapshot, snapshotAttempted := true, snapshotTaken := true, bodyCalled := true, decrefInvoked := true, bodySelection := .snapshot }
  else
    match o.reserveResult with
    | .error e => { result := .error e, snapshotAttempted := false, snapshotTaken := false, bodyCalled := false, decrefInvoked := false, bodySelection := .original }
    | .ok () => { result := dictAtBody o .original, snapshotAttempted := false, snapshotTaken := false, bodyCalled := true, decrefInvoked := false, bodySelection := .original }

structure DataclassMembersObs where
  pythonCapable : Bool
  snapshotNeeded : Bool
  copyResult : Option Nat
  modeOptions : Bool
  indent2 : Bool
  reserveResult : Except SourceError Unit
  beginResult : Except SourceError Unit
  indentWalk : BodySelection → Except SourceError Unit
  plainWalk : BodySelection → Except SourceError Unit
  endResult : Bool → Except SourceError Unit

structure DataclassMembersOutcome where
  result : Except SourceError Unit
  snapshotAttempted : Bool
  snapshotTaken : Bool
  sourceCopied : Bool
  decrefInvoked : Bool
deriving Repr

def dataclassMembersBody (o : DataclassMembersObs) (sel : BodySelection) :
    Except SourceError Unit :=
  match o.reserveResult with
  | .error e => .error e
  | .ok () => match o.beginResult with
    | .error e => .error e
    | .ok () =>
        if o.modeOptions && o.indent2 then
          match o.indentWalk sel with
          | .error e => .error e
          | .ok () => o.endResult true
        else
          match o.plainWalk sel with
          | .error e => .error e
          | .ok () => o.endResult o.modeOptions

def encodeDataclassMembersAtSource (o : DataclassMembersObs) :
    DataclassMembersOutcome :=
  if o.pythonCapable && o.snapshotNeeded then
    match o.copyResult with
    | none => { result := .error .pyFailure, snapshotAttempted := true, snapshotTaken := false, sourceCopied := false, decrefInvoked := false }
    | some _ => { result := dataclassMembersBody o .snapshot, snapshotAttempted := true, snapshotTaken := true, sourceCopied := true, decrefInvoked := true }
  else
    { result := dataclassMembersBody o .original, snapshotAttempted := false, snapshotTaken := false, sourceCopied := false, decrefInvoked := false }

structure WriteValueObs where
  room : Nat
  refill : Except SourceError Unit
  body : Except SourceError Unit
deriving Repr

def writeValueCursorSource (o : WriteValueObs) : Except SourceError Unit :=
  if o.room < scalarRoom then
    match o.refill with
    | .error e => .error e
    | .ok () => o.body
  else o.body

/-- The hot-type schema-validation fast path in `writeItemCursor` is an exact
R8 wall in `Encoder.RefinementWalls`, outside this observation record. -/
structure WriteItemObs where
  isLong : Bool
  writeIntOutcome : Except SourceError Unit
  isUnicode : Bool
  unicodeSpan : Option Nat
  putStringOutcome : Except SourceError Unit
  isList : Bool
  isTuple : Bool
  itemSize : Int
  guardDepth : Nat
  listItemsPresent : Bool
  beginArrayOutcome : Except SourceError Unit
  endArrayOutcome : Except SourceError Unit
  arrayNestedOutcome : Except SourceError Unit
  isDict : Bool
  dictUsed : Int
  dictNestedOutcome : Except SourceError Unit
  isNone : Bool
  isBool : Bool
  isFloat : Bool
  floatOutcome : Except SourceError Unit
  adapterOutcome : Except SourceError Unit
deriving Repr

def writeItemCursorSource (o : WriteItemObs) : Except SourceError Unit :=
  if o.isLong then o.writeIntOutcome
  else if o.isUnicode then
    match o.unicodeSpan with
    | none => .error .pyFailure
    | some _ => o.putStringOutcome
  else if o.isList || o.isTuple then
    if o.itemSize < 0 then .error .pyFailure
    else if o.itemSize = 0 then
      if encoderMaxDepth ≤ o.guardDepth then .error .depthExceeded else .ok ()
    else if o.isList then
      if o.listItemsPresent then o.arrayNestedOutcome
      else match o.beginArrayOutcome with
        | .error e => .error e
        | .ok () => o.endArrayOutcome
    else o.arrayNestedOutcome
  else if o.isDict then
    let used := if 0 < o.dictUsed then o.dictUsed.toNat else 0
    if used = 0 then
      if encoderMaxDepth ≤ o.guardDepth then .error .depthExceeded else .ok ()
    else o.dictNestedOutcome
  else if o.isNone then .ok ()
  else if o.isBool then .ok ()
  else if o.isFloat then o.floatOutcome
  else o.adapterOutcome

structure EncodeValueObs where
  objPresent : Bool
  scalarOutcome : Except SourceError Bool
  isContainer : Bool
  writeValueOutcome : Except SourceError Unit
  adapterOutcome : Except SourceError Unit
deriving Repr

def encodeValueSource (o : EncodeValueObs) : Except SourceError Unit :=
  if o.objPresent = false then .error (.unsupportedType "object")
  else match o.scalarOutcome with
    | .error e => .error e
    | .ok true => .ok ()
    | .ok false =>
        if o.isContainer then o.writeValueOutcome else o.adapterOutcome

structure UuidKeyBodyObs where
  uuidFast : Option Nat
  fastWrite : Nat → Except SourceError Unit
  pythonCapable : Bool
  uuidAttr : Except SourceError (Option Nat)
  attrWrite : Nat → Except SourceError Unit
  strResult : Option Nat
  utf8Result : Option (Nat × Int)
  textBufOutcome : Nat → Except SourceError Unit

def UuidKeyBodyObs.NoNeedsSnapshotContinuation (o : UuidKeyBodyObs) : Prop :=
  (∀ v, _root_.Zjson.CPython.NoNeedsSnapshotContinuation (o.fastWrite v)) ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.uuidAttr ∧
  (∀ v, _root_.Zjson.CPython.NoNeedsSnapshotContinuation (o.attrWrite v)) ∧
  (∀ n, _root_.Zjson.CPython.NoNeedsSnapshotContinuation (o.textBufOutcome n))

def uuidKeyBodySource (o : UuidKeyBodyObs) : Except SourceError Unit :=
  match o.uuidFast with
  | some v => o.fastWrite v
  | none =>
      if o.pythonCapable = false then .error .needsSnapshot
      else match o.uuidAttr with
        | .error e => .error e
        | .ok (some v) => o.attrWrite v
        | .ok none =>
            match o.strResult with
            | none => .error .pyFailure
            | some _ => match o.utf8Result with
              | none => .error .pyFailure
              | some (_, len) =>
                  if len < 0 then .error .pyFailure
                  else if keyTextCap < len.toNat then
                    .error .nonStringKeyType
                  else o.textBufOutcome len.toNat

structure EnumKeyBodyObs where
  guardPush : Except SourceError Unit
  enumFast : Bool
  fastValue : Except SourceError (Option Nat)
  pythonCapable : Bool
  attrValue : Option Nat
  keyBodyCall : Except SourceError KeyBodyResult
deriving Repr

def EnumKeyBodyObs.NoNeedsSnapshotContinuation (o : EnumKeyBodyObs) : Prop :=
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.guardPush ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.fastValue ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.keyBodyCall

def enumKeyBodySource (o : EnumKeyBodyObs) :
    Except SourceError KeyBodyResult :=
  match o.guardPush with
  | .error e => .error e
  | .ok () =>
      let initial : Except SourceError (Option Nat) :=
        if o.enumFast then o.fastValue else .ok none
      match initial with
      | .error e => .error e
      | .ok (some _) =>
          match o.keyBodyCall with
          | .error e => .error e
          | .ok body => .ok { body with owned := true }
      | .ok none =>
          if o.pythonCapable = false then .error .needsSnapshot
          else match o.attrValue with
            | none => .error .pyFailure
            | some _ =>
                match o.keyBodyCall with
                | .error e => .error e
                | .ok body => .ok { body with owned := true }

def KeyBodyObs.NoNeedsSnapshotContinuation (o : KeyBodyObs) : Prop :=
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.adapterKind ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.intKey ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.floatKey ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.dateKey ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.datetimeKey ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.timeKey ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.uuidKey ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.enumKey


/-! ## Capability and scan theorems -/

theorem valueMayRunPython_source_denotation (o : ValueRunObs) :
    valueMayRunPythonSource o =
      if o.isUnicode || o.isLong then false
      else if o.isNone || o.isBool || o.isFloat then false
      else if o.datePresent && o.dateMatch then false
      else if o.datetimePresent && o.datetimeMatch then o.datetimeTz
      else if o.timePresent && o.timeMatch then false
      else if o.uuidPresent && o.uuidMatch then o.uuidFast.isNone
      else if o.isList then o.listSize ≠ 0
      else if o.isTuple then o.tupleSize ≠ 0
      else if o.isDict then o.dictUsed ≠ 0
      else true := rfl

theorem valueMayRunPython_source_native_false (o : ValueRunObs)
    (h : o.isUnicode = true ∨ o.isLong = true ∨ o.isNone = true ∨
      o.isBool = true ∨ o.isFloat = true) :
    valueMayRunPythonSource o = false := by
  rcases h with h | h | h | h | h
  · have h1 : (o.isUnicode || o.isLong) = true := by simp [h]
    simp [valueMayRunPythonSource, h1]
  · have h1 : (o.isUnicode || o.isLong) = true := by simp [h]
    simp [valueMayRunPythonSource, h1]
  · have h2 : (o.isNone || o.isBool || o.isFloat) = true := by simp [h]
    by_cases h1 : (o.isUnicode || o.isLong) = true
    · simp [valueMayRunPythonSource, h1]
    · simp [valueMayRunPythonSource, h1, h2]
  · have h2 : (o.isNone || o.isBool || o.isFloat) = true := by simp [h]
    by_cases h1 : (o.isUnicode || o.isLong) = true
    · simp [valueMayRunPythonSource, h1]
    · simp [valueMayRunPythonSource, h1, h2]
  · have h2 : (o.isNone || o.isBool || o.isFloat) = true := by simp [h]
    by_cases h1 : (o.isUnicode || o.isLong) = true
    · simp [valueMayRunPythonSource, h1]
    · simp [valueMayRunPythonSource, h1, h2]

theorem valueMayRunPython_source_date_false (o : ValueRunObs)
    (h : o.datePresent = true ∧ o.dateMatch = true) :
    valueMayRunPythonSource o = false := by
  have hdate : (o.datePresent && o.dateMatch) = true := by simp [h.1, h.2]
  by_cases hnat : (o.isUnicode || o.isLong) = true
  · simp [valueMayRunPythonSource, hnat]
  · by_cases hsc : (o.isNone || o.isBool || o.isFloat) = true
    · simp [valueMayRunPythonSource, hnat, hsc]
    · simp [valueMayRunPythonSource, hnat, hsc, hdate]

theorem valueMayRunPython_source_datetime_tz (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = true) :
    valueMayRunPythonSource o = o.datetimeTz := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4]

theorem valueMayRunPython_source_time_false (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : o.timePresent = true ∧ o.timeMatch = true) :
    valueMayRunPythonSource o = false := by
  have ht : (o.timePresent && o.timeMatch) = true := by simp [h5.1, h5.2]
  simp [valueMayRunPythonSource, h1, h2, h3, h4, ht]

theorem valueMayRunPython_source_uuid_fast_false (o : ValueRunObs) (v : Nat)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : (o.timePresent && o.timeMatch) = false)
    (h6 : o.uuidPresent = true ∧ o.uuidMatch = true)
    (hfast : o.uuidFast = some v) :
    valueMayRunPythonSource o = false := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4, h5, h6.1, h6.2, hfast]

theorem valueMayRunPython_source_uuid_slow_true (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : (o.timePresent && o.timeMatch) = false)
    (h6 : o.uuidPresent = true ∧ o.uuidMatch = true)
    (hfast : o.uuidFast = none) :
    valueMayRunPythonSource o = true := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4, h5, h6.1, h6.2, hfast]

theorem valueMayRunPython_source_list_nonempty (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : (o.timePresent && o.timeMatch) = false)
    (h6 : (o.uuidPresent && o.uuidMatch) = false)
    (hlist : o.isList = true) (hsize : o.listSize ≠ 0) :
    valueMayRunPythonSource o = true := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4, h5, h6, hlist, hsize]

theorem valueMayRunPython_source_tuple_nonempty (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : (o.timePresent && o.timeMatch) = false)
    (h6 : (o.uuidPresent && o.uuidMatch) = false)
    (hlist : o.isList = false) (htuple : o.isTuple = true)
    (hsize : o.tupleSize ≠ 0) :
    valueMayRunPythonSource o = true := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4, h5, h6, hlist, htuple, hsize]

theorem valueMayRunPython_source_dict_nonempty (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : (o.timePresent && o.timeMatch) = false)
    (h6 : (o.uuidPresent && o.uuidMatch) = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = true) (hsize : o.dictUsed ≠ 0) :
    valueMayRunPythonSource o = true := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4, h5, h6, hlist, htuple, hdict, hsize]

theorem valueMayRunPython_source_fallback_true (o : ValueRunObs)
    (h1 : (o.isUnicode || o.isLong) = false)
    (h2 : (o.isNone || o.isBool || o.isFloat) = false)
    (h3 : (o.datePresent && o.dateMatch) = false)
    (h4 : (o.datetimePresent && o.datetimeMatch) = false)
    (h5 : (o.timePresent && o.timeMatch) = false)
    (h6 : (o.uuidPresent && o.uuidMatch) = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = false) :
    valueMayRunPythonSource o = true := by
  unfold valueMayRunPythonSource
  simp [h1, h2, h3, h4, h5, h6, hlist, htuple, hdict]

theorem snapshotNeededArray_source_denotation (f : Nat → Bool) (count : Nat) :
    snapshotNeededArraySource f count = anyRange f count := rfl

theorem snapshotNeededArray_source_zero (f : Nat → Bool) :
    snapshotNeededArraySource f 0 = false := by
  simp [snapshotNeededArraySource, anyRange]

theorem snapshotNeededArray_source_first (f : Nat → Bool) (count : Nat)
    (hcount : 0 < count) (hf : f 0 = true) :
    snapshotNeededArraySource f count = true := by
  rw [snapshotNeededArray_source_denotation, anyRange_spec]
  exact ⟨0, hcount, hf⟩

theorem snapshotNeededArray_source_none (f : Nat → Bool) (count : Nat)
    (hnone : ∀ i, i < count → f i ≠ true) :
    snapshotNeededArraySource f count = false := by
  cases h : anyRange f count with
  | false => exact snapshotNeededArray_source_denotation f count ▸ h
  | true =>
      rw [anyRange_spec] at h
      rcases h with ⟨i, hi, hfi⟩
      exact absurd hfi (hnone i hi)

theorem snapshotNeededDict_source_denotation (o : DictSnapshotObs) :
    snapshotNeededDictSource o =
      if o.valuesPresent then
        if o.keysPresent && o.kind = dictKeysSplit &&
           3 ≤ o.log2IndexBytes && 0 ≤ o.nentries then
          dictSnapshotSplitScan o
        else dictSnapshotFallbackScan o
      else if o.keysPresent && o.kind ≠ dictKeysSplit &&
          3 ≤ o.log2IndexBytes && 0 ≤ o.nentries then
        if o.kind = dictKeysUnicode then dictSnapshotUnicodeScan o
        else if o.kind = dictKeysGeneral then dictSnapshotGeneralScan o
        else dictSnapshotFallbackScan o
      else dictSnapshotFallbackScan o := rfl

theorem snapshotNeededDict_source_split_gate (o : DictSnapshotObs)
    (hv : o.valuesPresent = true)
    (hgate : (o.keysPresent && o.kind = dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = true) :
    snapshotNeededDictSource o = dictSnapshotSplitScan o := by
  simp [snapshotNeededDictSource, hv, hgate]

theorem snapshotNeededDict_source_unicode_gate (o : DictSnapshotObs)
    (hv : o.valuesPresent = false)
    (hgate : (o.keysPresent && o.kind ≠ dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = true)
    (hkind : o.kind = dictKeysUnicode) :
    snapshotNeededDictSource o = dictSnapshotUnicodeScan o := by
  unfold snapshotNeededDictSource
  rw [hkind] at hgate ⊢
  rw [hv, hgate]
  simp [dictKeysSplit, dictKeysUnicode]

theorem snapshotNeededDict_source_general_gate (o : DictSnapshotObs)
    (hv : o.valuesPresent = false)
    (hgate : (o.keysPresent && o.kind ≠ dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = true)
    (hkind : o.kind = dictKeysGeneral) :
    snapshotNeededDictSource o = dictSnapshotGeneralScan o := by
  unfold snapshotNeededDictSource
  rw [hkind] at hgate ⊢
  rw [hv, hgate]
  simp [dictKeysSplit, dictKeysUnicode, dictKeysGeneral]

theorem snapshotNeededDict_source_values_gate_failure (o : DictSnapshotObs)
    (hv : o.valuesPresent = true)
    (hfail : (o.keysPresent && o.kind = dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = false) :
    snapshotNeededDictSource o = dictSnapshotFallbackScan o := by
  simp [snapshotNeededDictSource, hv, hfail]

theorem snapshotNeededDict_source_combined_gate_failure (o : DictSnapshotObs)
    (hv : o.valuesPresent = false)
    (hfail : (o.keysPresent && o.kind ≠ dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = false) :
    snapshotNeededDictSource o = dictSnapshotFallbackScan o := by
  by_cases hc : (o.keysPresent && o.kind ≠ dictKeysSplit &&
      3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = true
  · rw [hc] at hfail
    cases hfail
  · have hfalse : (o.keysPresent && o.kind ≠ dictKeysSplit &&
        3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) = false := by
      cases h : (o.keysPresent && o.kind ≠ dictKeysSplit &&
          3 ≤ o.log2IndexBytes && 0 ≤ o.nentries) with
      | false => rfl
      | true => exact absurd h hc
    unfold snapshotNeededDictSource
    rw [hv, hfalse]
    simp

theorem snapshotNeededDict_source_fallback (o : DictSnapshotObs)
    (hv : o.valuesPresent = false) (hk : o.keysPresent = false) :
    snapshotNeededDictSource o = dictSnapshotFallbackScan o := by
  simp [snapshotNeededDictSource, hv, hk]

theorem snapshotNeededDict_composes_valueMayRunPython
    (o : DictSnapshotObs) (v : Nat → ValueRunObs)
    (hmay : ∀ i, o.mayRun i = valueMayRunPythonSource (v i)) :
    snapshotNeededDictSource o =
      snapshotNeededDictSource { o with mayRun := fun i => valueMayRunPythonSource (v i) } := by
  simp [snapshotNeededDictSource, dictSnapshotSplitScan, dictSnapshotUnicodeScan,
    dictSnapshotGeneralScan, dictSnapshotFallbackScan, hmay]

theorem encodeArrayNested_source_denotation (capable : Bool)
    (runFalse runTrue : Except SourceError Unit) :
    encodeArrayNestedSource capable runFalse runTrue =
      if capable = false then runFalse else runTrue := rfl

theorem encodeArrayNested_source_false (runFalse runTrue : Except SourceError Unit) :
    encodeArrayNestedSource false runFalse runTrue = runFalse := rfl

theorem encodeArrayNested_source_true (runFalse runTrue : Except SourceError Unit) :
    encodeArrayNestedSource true runFalse runTrue = runTrue := rfl

theorem encodeDictNested_source_denotation (capable : Bool)
    (runFalse runTrue : Except SourceError Unit) :
    encodeDictNestedSource capable runFalse runTrue =
      if capable = false then runFalse else runTrue := rfl

theorem encodeDictNested_source_false (runFalse runTrue : Except SourceError Unit) :
    encodeDictNestedSource false runFalse runTrue = runFalse := rfl

theorem encodeDictNested_source_true (runFalse runTrue : Except SourceError Unit) :
    encodeDictNestedSource true runFalse runTrue = runTrue := rfl

theorem arrayBodySource_denotation (o : ArrayAtObs) (sel : BodySelection) :
    arrayBodySource o sel =
      if o.modeOptions && o.indent2 then
        match o.writeIndented sel with
        | .error e => .error e
        | .ok () => o.endArray true
      else if localCursorMin ≤ o.count then
        match o.localLoop sel with
        | .error e => .error e
        | .ok () => o.endArray o.modeOptions
      else
        match o.shortLoop sel with
        | .error e => .error e
        | .ok () => o.endArray o.modeOptions := rfl

theorem encodeArrayAt_source_denotation (capable : Bool) (o : ArrayAtObs) :
    encodeArrayAtSource capable o =
      match o.reserveResult with
      | .error e => { result := .error e, bodyCalled := false, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := false }
      | .ok () => match o.beginResult with
        | .error e => { result := .error e, bodyCalled := false, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := false }
        | .ok () =>
            if capable = false then
              { result := arrayBodySource o .original, bodyCalled := true, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := false }
            else if o.snapshotNeeded = false then
              { result := arrayBodySource o .original, bodyCalled := true, bodySelection := .original, snapshotAttempted := false, snapshotTaken := false, releaseInvoked := true }
            else
              match o.snapshotResult with
              | .error e => { result := .error e, bodyCalled := false, bodySelection := .original, snapshotAttempted := true, snapshotTaken := false, releaseInvoked := false }
              | .ok _ => { result := arrayBodySource o .snapshot, bodyCalled := true, bodySelection := .snapshot, snapshotAttempted := true, snapshotTaken := true, releaseInvoked := true } := rfl

theorem encodeArrayAt_capable_false_no_snapshot (o : ArrayAtObs) :
    (encodeArrayAtSource false o).snapshotAttempted = false ∧
    (encodeArrayAtSource false o).snapshotTaken = false ∧
    (encodeArrayAtSource false o).releaseInvoked = false ∧
    (encodeArrayAtSource false o).bodySelection = .original := by
  cases hr : o.reserveResult with
  | error e => simp [encodeArrayAtSource, hr]
  | ok u =>
      cases u
      cases hb : o.beginResult with
      | error e => simp [encodeArrayAtSource, hr, hb]
      | ok u =>
          cases u
          simp [encodeArrayAtSource, hr, hb]

theorem encodeArrayAt_no_snapshot_release_empty (o : ArrayAtObs)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .ok ())
    (hneeded : o.snapshotNeeded = false) :
    (encodeArrayAtSource true o).bodySelection = .original ∧
    (encodeArrayAtSource true o).snapshotTaken = false ∧
    (encodeArrayAtSource true o).releaseInvoked = true := by
  simp [encodeArrayAtSource, hres, hbegin, hneeded]

theorem encodeArrayAt_snapshot_failure_no_body (o : ArrayAtObs) (e : SourceError)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .ok ())
    (hneeded : o.snapshotNeeded = true) (hsnap : o.snapshotResult = .error e) :
    (encodeArrayAtSource true o).result = .error e ∧
    (encodeArrayAtSource true o).bodyCalled = false ∧
    (encodeArrayAtSource true o).releaseInvoked = false ∧
    (encodeArrayAtSource true o).snapshotAttempted = true ∧
    (encodeArrayAtSource true o).snapshotTaken = false ∧
    (encodeArrayAtSource true o).bodySelection = .original := by
  simp [encodeArrayAtSource, hres, hbegin, hneeded, hsnap]

theorem encodeArrayAt_snapshot_body_copied (o : ArrayAtObs) (n : Nat)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .ok ())
    (hneeded : o.snapshotNeeded = true) (hsnap : o.snapshotResult = .ok n) :
    (encodeArrayAtSource true o).bodySelection = .snapshot ∧
    (encodeArrayAtSource true o).bodyCalled = true ∧
    (encodeArrayAtSource true o).releaseInvoked = true ∧
    (encodeArrayAtSource true o).snapshotAttempted = true ∧
    (encodeArrayAtSource true o).snapshotTaken = true ∧
    (encodeArrayAtSource true o).result = arrayBodySource o .snapshot := by
  simp [encodeArrayAtSource, hres, hbegin, hneeded, hsnap]

theorem encodeArrayAt_body_error_still_releases (o : ArrayAtObs) (e : SourceError)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .ok ())
    (hcase : o.snapshotNeeded = false ∨ ∃ n, o.snapshotResult = .ok n)
    (hbody : arrayBodySource o
      (if o.snapshotNeeded = false then .original else .snapshot) = .error e) :
    (encodeArrayAtSource true o).result = .error e ∧
    (encodeArrayAtSource true o).releaseInvoked = true := by
  rcases hcase with hneeded | ⟨n, hsnap⟩
  · have hbody' : arrayBodySource o .original = .error e := by
      simpa [hneeded] using hbody
    simp [encodeArrayAtSource, hres, hbegin, hneeded, hbody']
  · by_cases hneed : o.snapshotNeeded = false
    · have hbody' : arrayBodySource o .original = .error e := by
        simpa [hneed] using hbody
      simp [encodeArrayAtSource, hres, hbegin, hneed, hbody']
    · have hneedT : o.snapshotNeeded = true := by
        cases h : o.snapshotNeeded with
        | false => exact absurd h hneed
        | true => rfl
      have hbody' : arrayBodySource o .snapshot = .error e := by
        simpa [hneedT] using hbody
      simp [encodeArrayAtSource, hres, hbegin, hneedT, hsnap, hbody']

theorem encodeArrayAt_reserve_before_snapshot (o : ArrayAtObs) (e : SourceError)
    (hres : o.reserveResult = .error e) :
    (encodeArrayAtSource true o).result = .error e ∧
    (encodeArrayAtSource true o).snapshotAttempted = false ∧
    (encodeArrayAtSource true o).snapshotTaken = false ∧
    (encodeArrayAtSource true o).bodyCalled = false ∧
    (encodeArrayAtSource true o).releaseInvoked = false := by
  simp [encodeArrayAtSource, hres]

theorem encodeArrayAt_begin_before_snapshot (o : ArrayAtObs) (e : SourceError)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .error e) :
    (encodeArrayAtSource true o).result = .error e ∧
    (encodeArrayAtSource true o).snapshotAttempted = false ∧
    (encodeArrayAtSource true o).snapshotTaken = false ∧
    (encodeArrayAtSource true o).bodyCalled = false ∧
    (encodeArrayAtSource true o).releaseInvoked = false := by
  simp [encodeArrayAtSource, hres, hbegin]

def arrayReservePerItem (o : ArrayAtObs) : Nat :=
  if reserveMinMembers ≤ o.count ∧ o.firstIsLong = true then reservePerIntItem
  else reservePerArrayItem

theorem encodeArrayAt_per_item (o : ArrayAtObs) :
    (o.count < 64 ∨ o.firstIsLong = false → arrayReservePerItem o = 16) ∧
    (64 ≤ o.count ∧ o.firstIsLong = true → arrayReservePerItem o = 6) := by
  constructor
  · intro h
    rcases h with h | h
    · have hnot : ¬ (reserveMinMembers ≤ o.count ∧ o.firstIsLong = true) := by
        simp [reserveMinMembers]
        omega
      simp [arrayReservePerItem, reservePerArrayItem, hnot]
    · have hnot : ¬ (reserveMinMembers ≤ o.count ∧ o.firstIsLong = true) := by
        intro hc; simp [h] at hc
      simp [arrayReservePerItem, reservePerArrayItem, hnot]
  · rintro ⟨hc, hl⟩
    have hc' : reserveMinMembers ≤ o.count := by simpa [reserveMinMembers] using hc
    simp [arrayReservePerItem, reservePerIntItem, hc', hl]

theorem encodeArrayAt_indent_branch (o : ArrayAtObs) (sel : BodySelection)
    (hmode : o.modeOptions = true) (hindent : o.indent2 = true) :
    arrayBodySource o sel =
      match o.writeIndented sel with
      | .error e => .error e
      | .ok () => o.endArray true := by
  unfold arrayBodySource
  simp [hmode, hindent]

theorem encodeArrayAt_local_cursor_branch (o : ArrayAtObs) (sel : BodySelection)
    (hnotindent : ¬ (o.modeOptions = true ∧ o.indent2 = true))
    (hcount : localCursorMin ≤ o.count) :
    arrayBodySource o sel =
      match o.localLoop sel with
      | .error e => .error e
      | .ok () => o.endArray o.modeOptions := by
  unfold arrayBodySource
  have hcond : (o.modeOptions && o.indent2) = false := by
    cases hm : o.modeOptions <;> cases hi : o.indent2 <;> simp_all
  simp [hcond, hcount]

theorem encodeArrayAt_short_branch (o : ArrayAtObs) (sel : BodySelection)
    (hnotindent : ¬ (o.modeOptions = true ∧ o.indent2 = true))
    (hcount : ¬ localCursorMin ≤ o.count) :
    arrayBodySource o sel =
      match o.shortLoop sel with
      | .error e => .error e
      | .ok () => o.endArray o.modeOptions := by
  unfold arrayBodySource
  have hcond : (o.modeOptions && o.indent2) = false := by
    cases hm : o.modeOptions <;> cases hi : o.indent2 <;> simp_all
  simp [hcond, hcount]

theorem encodeDictAt_source_denotation (capable : Bool) (o : DictAtObs) :
    encodeDictAtSource capable o =
      if capable && o.snapshotNeeded then
        match o.copyResult with
        | none => { result := .error .pyFailure, snapshotAttempted := true, snapshotTaken := false, bodyCalled := false, decrefInvoked := false, bodySelection := .original }
        | some _ =>
            match o.reserveResult with
            | .error e => { result := .error e, snapshotAttempted := true, snapshotTaken := true, bodyCalled := false, decrefInvoked := true, bodySelection := .original }
            | .ok () => { result := dictAtBody o .snapshot, snapshotAttempted := true, snapshotTaken := true, bodyCalled := true, decrefInvoked := true, bodySelection := .snapshot }
      else
        match o.reserveResult with
        | .error e => { result := .error e, snapshotAttempted := false, snapshotTaken := false, bodyCalled := false, decrefInvoked := false, bodySelection := .original }
        | .ok () => { result := dictAtBody o .original, snapshotAttempted := false, snapshotTaken := false, bodyCalled := true, decrefInvoked := false, bodySelection := .original } := rfl

theorem encodeDictAt_capable_false_no_copy (o : DictAtObs) :
    (encodeDictAtSource false o).snapshotTaken = false ∧
    (encodeDictAtSource false o).decrefInvoked = false ∧
    (encodeDictAtSource false o).bodySelection = .original := by
  cases hr : o.reserveResult with
  | error e => simp [encodeDictAtSource, hr]
  | ok u => cases u; simp [encodeDictAtSource, hr]

theorem encodeDictAt_copy_failure_pyfailure (o : DictAtObs)
    (hcap : o.snapshotNeeded = true) (hcopy : o.copyResult = none) :
    (encodeDictAtSource true o).result = .error .pyFailure ∧
    (encodeDictAtSource true o).bodyCalled = false ∧
    (encodeDictAtSource true o).decrefInvoked = false ∧
    (encodeDictAtSource true o).snapshotAttempted = true ∧
    (encodeDictAtSource true o).snapshotTaken = false ∧
    (encodeDictAtSource true o).bodySelection = .original := by
  simp [encodeDictAtSource, hcap, hcopy]

theorem encodeDictAt_copy_reserve_failure_still_decrefs (o : DictAtObs)
    (n : Nat) (e : SourceError)
    (hcap : o.snapshotNeeded = true) (hcopy : o.copyResult = some n)
    (hres : o.reserveResult = .error e) :
    (encodeDictAtSource true o).result = .error e ∧
    (encodeDictAtSource true o).snapshotTaken = true ∧
    (encodeDictAtSource true o).decrefInvoked = true ∧
    (encodeDictAtSource true o).bodyCalled = false := by
  simp [encodeDictAtSource, hcap, hcopy, hres]

theorem encodeDictAt_copy_body_copied_decref (o : DictAtObs)
    (n : Nat)
    (hcap : o.snapshotNeeded = true) (hcopy : o.copyResult = some n)
    (hres : o.reserveResult = .ok ()) :
    (encodeDictAtSource true o).bodySelection = .snapshot ∧
    (encodeDictAtSource true o).bodyCalled = true ∧
    (encodeDictAtSource true o).decrefInvoked = true ∧
    (encodeDictAtSource true o).snapshotTaken = true ∧
    (encodeDictAtSource true o).snapshotAttempted = true ∧
    (encodeDictAtSource true o).result = dictAtBody o .snapshot := by
  simp [encodeDictAtSource, hcap, hcopy, hres]

theorem encodeDictAt_body_error_still_decrefs (o : DictAtObs) (e : SourceError)
    (hcap : o.snapshotNeeded = true) (hcopy : ∃ n, o.copyResult = some n)
    (hres : o.reserveResult = .ok ())
    (hbody : dictAtBody o .snapshot = .error e) :
    (encodeDictAtSource true o).result = .error e ∧
    (encodeDictAtSource true o).decrefInvoked = true := by
  rcases hcopy with ⟨n, hcopy⟩
  simp [encodeDictAtSource, hcap, hcopy, hres, hbody]

theorem encodeDictAt_no_copy_body (o : DictAtObs) (capable : Bool)
    (h : (capable = true ∧ o.snapshotNeeded = false) ∨ capable = false) :
    (encodeDictAtSource capable o).snapshotAttempted = false ∧
    (encodeDictAtSource capable o).snapshotTaken = false ∧
    (encodeDictAtSource capable o).decrefInvoked = false ∧
    (encodeDictAtSource capable o).bodySelection = .original := by
  have hcond : (capable && o.snapshotNeeded) = false := by
    rcases h with ⟨hc, hn⟩ | hc
    · subst hc; simp [hn]
    · subst hc; simp
  cases hr : o.reserveResult with
  | error e => simp [encodeDictAtSource, hcond, hr]
  | ok u => cases u; simp [encodeDictAtSource, hcond, hr]

theorem encodeDictAt_options_branch (o : DictAtObs) (sel : BodySelection)
    (hmode : o.modeOptions = true)
    (hopt : o.sortKeys = true ∨ o.nonStrKeys = true ∨ o.indent2 = true) :
    dictAtBody o sel = o.optionsBody sel := by
  unfold dictAtBody
  rcases hopt with h | h | h <;> simp [hmode, h]

theorem encodeDictAt_plain_branch (o : DictAtObs) (sel : BodySelection)
    (hnot : ¬ (o.modeOptions = true ∧
      (o.sortKeys = true ∨ o.nonStrKeys = true ∨ o.indent2 = true))) :
    dictAtBody o sel = o.plainBody sel := by
  unfold dictAtBody
  have hcond : (o.modeOptions && (o.sortKeys || o.nonStrKeys || o.indent2)) = false := by
    cases hm : o.modeOptions <;> cases hs : o.sortKeys <;>
      cases hn : o.nonStrKeys <;> cases hi : o.indent2 <;> simp_all
  simp [hcond]

theorem encodeDataclassMembersAt_source_denotation (o : DataclassMembersObs) :
    encodeDataclassMembersAtSource o =
      if o.pythonCapable && o.snapshotNeeded then
        match o.copyResult with
        | none => { result := .error .pyFailure, snapshotAttempted := true, snapshotTaken := false, sourceCopied := false, decrefInvoked := false }
        | some _ => { result := dataclassMembersBody o .snapshot, snapshotAttempted := true, snapshotTaken := true, sourceCopied := true, decrefInvoked := true }
      else
        { result := dataclassMembersBody o .original, snapshotAttempted := false, snapshotTaken := false, sourceCopied := false, decrefInvoked := false } := rfl

theorem encodeDataclassMembersAt_capable_false_no_copy (o : DataclassMembersObs)
    (h : o.pythonCapable = false ∨ o.snapshotNeeded = false) :
    (encodeDataclassMembersAtSource o).snapshotAttempted = false ∧
    (encodeDataclassMembersAtSource o).snapshotTaken = false ∧
    (encodeDataclassMembersAtSource o).sourceCopied = false ∧
    (encodeDataclassMembersAtSource o).decrefInvoked = false ∧
    (encodeDataclassMembersAtSource o).result = dataclassMembersBody o .original := by
  have hcond : (o.pythonCapable && o.snapshotNeeded) = false := by
    rcases h with h | h <;> simp [h]
  simp [encodeDataclassMembersAtSource, hcond]

theorem encodeDataclassMembersAt_copy_failure (o : DataclassMembersObs)
    (hcap : o.pythonCapable = true) (hneeded : o.snapshotNeeded = true)
    (hcopy : o.copyResult = none) :
    (encodeDataclassMembersAtSource o).result = .error .pyFailure ∧
    (encodeDataclassMembersAtSource o).snapshotAttempted = true ∧
    (encodeDataclassMembersAtSource o).snapshotTaken = false ∧
    (encodeDataclassMembersAtSource o).sourceCopied = false ∧
    (encodeDataclassMembersAtSource o).decrefInvoked = false := by
  simp [encodeDataclassMembersAtSource, hcap, hneeded, hcopy]

theorem encodeDataclassMembersAt_copy_reserve_failure_decrefs (o : DataclassMembersObs)
    (n : Nat) (e : SourceError)
    (hcap : o.pythonCapable = true) (hneeded : o.snapshotNeeded = true)
    (hcopy : o.copyResult = some n) (hres : o.reserveResult = .error e) :
    (encodeDataclassMembersAtSource o).result = .error e ∧
    (encodeDataclassMembersAtSource o).snapshotAttempted = true ∧
    (encodeDataclassMembersAtSource o).snapshotTaken = true ∧
    (encodeDataclassMembersAtSource o).sourceCopied = true ∧
    (encodeDataclassMembersAtSource o).decrefInvoked = true := by
  simp [encodeDataclassMembersAtSource, hcap, hneeded, hcopy, dataclassMembersBody, hres]

theorem encodeDataclassMembersAt_copy_body_copied_decrefs (o : DataclassMembersObs)
    (n : Nat)
    (hcap : o.pythonCapable = true) (hneeded : o.snapshotNeeded = true)
    (hcopy : o.copyResult = some n) :
    (encodeDataclassMembersAtSource o).result = dataclassMembersBody o .snapshot ∧
    (encodeDataclassMembersAtSource o).snapshotAttempted = true ∧
    (encodeDataclassMembersAtSource o).snapshotTaken = true ∧
    (encodeDataclassMembersAtSource o).sourceCopied = true ∧
    (encodeDataclassMembersAtSource o).decrefInvoked = true := by
  simp [encodeDataclassMembersAtSource, hcap, hneeded, hcopy]

theorem encodeDataclassMembersAt_body_error_still_decrefs (o : DataclassMembersObs)
    (n : Nat) (e : SourceError)
    (hcap : o.pythonCapable = true) (hneeded : o.snapshotNeeded = true)
    (hcopy : o.copyResult = some n)
    (hbody : dataclassMembersBody o .snapshot = .error e) :
    (encodeDataclassMembersAtSource o).result = .error e ∧
    (encodeDataclassMembersAtSource o).decrefInvoked = true := by
  simp [encodeDataclassMembersAtSource, hcap, hneeded, hcopy, hbody]

theorem encodeDataclassMembersAt_indent_branch (o : DataclassMembersObs) (sel : BodySelection)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .ok ())
    (hmode : o.modeOptions = true) (hindent : o.indent2 = true) :
    dataclassMembersBody o sel =
      match o.indentWalk sel with
      | .error e => .error e
      | .ok () => o.endResult true := by
  unfold dataclassMembersBody
  simp [hres, hbegin, hmode, hindent]

theorem encodeDataclassMembersAt_plain_branch (o : DataclassMembersObs) (sel : BodySelection)
    (hres : o.reserveResult = .ok ()) (hbegin : o.beginResult = .ok ())
    (hnot : ¬ (o.modeOptions = true ∧ o.indent2 = true)) :
    dataclassMembersBody o sel =
      match o.plainWalk sel with
      | .error e => .error e
      | .ok () => o.endResult o.modeOptions := by
  unfold dataclassMembersBody
  have hcond : (o.modeOptions && o.indent2) = false := by
    cases hm : o.modeOptions <;> cases hi : o.indent2 <;> simp_all
  simp [hres, hbegin, hcond]


theorem writeValueCursor_source_denotation (o : WriteValueObs) :
    writeValueCursorSource o =
      if o.room < scalarRoom then
        match o.refill with
        | .error e => .error e
        | .ok () => o.body
      else o.body := rfl

theorem writeValueCursor_source_refill_failure (o : WriteValueObs)
    (e : SourceError) (hroom : o.room < scalarRoom)
    (hrefill : o.refill = .error e) :
    writeValueCursorSource o = .error e := by
  simp [writeValueCursorSource, hroom, hrefill]

theorem writeValueCursor_source_body (o : WriteValueObs)
    (hroom : scalarRoom ≤ o.room) :
    writeValueCursorSource o = o.body := by
  simp [writeValueCursorSource, Nat.not_lt.mpr hroom]

theorem writeItemCursor_source_denotation (o : WriteItemObs) :
    writeItemCursorSource o =
      if o.isLong then o.writeIntOutcome
      else if o.isUnicode then
        match o.unicodeSpan with
        | none => .error .pyFailure
        | some _ => o.putStringOutcome
      else if o.isList || o.isTuple then
        if o.itemSize < 0 then .error .pyFailure
        else if o.itemSize = 0 then
          if encoderMaxDepth ≤ o.guardDepth then .error .depthExceeded else .ok ()
        else if o.isList then
          if o.listItemsPresent then o.arrayNestedOutcome
          else match o.beginArrayOutcome with
            | .error e => .error e
            | .ok () => o.endArrayOutcome
        else o.arrayNestedOutcome
      else if o.isDict then
        let used := if 0 < o.dictUsed then o.dictUsed.toNat else 0
        if used = 0 then
          if encoderMaxDepth ≤ o.guardDepth then .error .depthExceeded else .ok ()
        else o.dictNestedOutcome
      else if o.isNone then .ok ()
      else if o.isBool then .ok ()
      else if o.isFloat then o.floatOutcome
      else o.adapterOutcome := rfl

theorem writeItemCursor_source_long (o : WriteItemObs)
    (h : o.isLong = true) :
    writeItemCursorSource o = o.writeIntOutcome := by
  simp [writeItemCursorSource, h]

theorem writeItemCursor_source_unicode_missing_span (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = true)
    (hspan : o.unicodeSpan = none) :
    writeItemCursorSource o = .error .pyFailure := by
  simp [writeItemCursorSource, hlong, huni, hspan]

theorem writeItemCursor_source_unicode_ok (o : WriteItemObs) (p : Nat)
    (hlong : o.isLong = false) (huni : o.isUnicode = true)
    (hspan : o.unicodeSpan = some p) :
    writeItemCursorSource o = o.putStringOutcome := by
  simp [writeItemCursorSource, hlong, huni, hspan]

theorem writeItemCursor_source_container_negative_size (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hcont : o.isList = true ∨ o.isTuple = true) (hneg : o.itemSize < 0) :
    writeItemCursorSource o = .error .pyFailure := by
  rcases hcont with h | h <;>
    simp [writeItemCursorSource, hlong, huni, h, hneg]

theorem writeItemCursor_source_empty_depth_exceeded (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hcont : o.isList = true ∨ o.isTuple = true)
    (hempty : o.itemSize = 0) (hdepth : encoderMaxDepth ≤ o.guardDepth) :
    writeItemCursorSource o = .error .depthExceeded := by
  rcases hcont with h | h <;>
    simp [writeItemCursorSource, hlong, huni, h, hempty, hdepth]

theorem writeItemCursor_source_empty_ok (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hcont : o.isList = true ∨ o.isTuple = true)
    (hempty : o.itemSize = 0) (hdepth : ¬ encoderMaxDepth ≤ o.guardDepth) :
    writeItemCursorSource o = .ok () := by
  rcases hcont with h | h <;>
    simp [writeItemCursorSource, hlong, huni, h, hempty, hdepth]

theorem writeItemCursor_source_list_missing_items_empty (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = true) (hpos : 0 < o.itemSize)
    (hmissing : o.listItemsPresent = false)
    (hbegin : o.beginArrayOutcome = .ok ()) :
    writeItemCursorSource o = o.endArrayOutcome := by
  have hnotneg : ¬ o.itemSize < 0 := by omega
  have hnotzero : o.itemSize ≠ 0 := by omega
  simp [writeItemCursorSource, hlong, huni, hlist, hnotneg, hnotzero, hmissing, hbegin]

theorem writeItemCursor_source_list_nested (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = true) (hpos : 0 < o.itemSize)
    (hpresent : o.listItemsPresent = true) :
    writeItemCursorSource o = o.arrayNestedOutcome := by
  have hnotneg : ¬ o.itemSize < 0 := by omega
  have hnotzero : o.itemSize ≠ 0 := by omega
  simp [writeItemCursorSource, hlong, huni, hlist, hnotneg, hnotzero, hpresent]

theorem writeItemCursor_source_tuple_nested (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = true)
    (hpos : 0 < o.itemSize) :
    writeItemCursorSource o = o.arrayNestedOutcome := by
  have hnotneg : ¬ o.itemSize < 0 := by omega
  have hnotzero : o.itemSize ≠ 0 := by omega
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hnotneg, hnotzero]

theorem writeItemCursor_source_dict_empty_depth (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = true)
    (hused : (if 0 < o.dictUsed then o.dictUsed.toNat else 0) = 0)
    (hdepth : encoderMaxDepth ≤ o.guardDepth) :
    writeItemCursorSource o = .error .depthExceeded := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hused, hdepth]

theorem writeItemCursor_source_dict_empty_ok (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = true)
    (hused : (if 0 < o.dictUsed then o.dictUsed.toNat else 0) = 0)
    (hdepth : ¬ encoderMaxDepth ≤ o.guardDepth) :
    writeItemCursorSource o = .ok () := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hused, hdepth]

theorem writeItemCursor_source_dict_nested (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = true)
    (hused : ¬ (if 0 < o.dictUsed then o.dictUsed.toNat else 0) = 0) :
    writeItemCursorSource o = o.dictNestedOutcome := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hused]

theorem writeItemCursor_source_none (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = false) (hnone : o.isNone = true) :
    writeItemCursorSource o = .ok () := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hnone]

theorem writeItemCursor_source_bool (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = false) (hnone : o.isNone = false)
    (hbool : o.isBool = true) :
    writeItemCursorSource o = .ok () := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hnone, hbool]

theorem writeItemCursor_source_float (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = false) (hnone : o.isNone = false)
    (hbool : o.isBool = false) (hfloat : o.isFloat = true) :
    writeItemCursorSource o = o.floatOutcome := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hnone, hbool, hfloat]

theorem writeItemCursor_source_adapter (o : WriteItemObs)
    (hlong : o.isLong = false) (huni : o.isUnicode = false)
    (hlist : o.isList = false) (htuple : o.isTuple = false)
    (hdict : o.isDict = false) (hnone : o.isNone = false)
    (hbool : o.isBool = false) (hfloat : o.isFloat = false) :
    writeItemCursorSource o = o.adapterOutcome := by
  simp [writeItemCursorSource, hlong, huni, hlist, htuple, hdict, hnone, hbool, hfloat]

theorem encodeValue_source_denotation (o : EncodeValueObs) :
    encodeValueSource o =
      if o.objPresent = false then .error (.unsupportedType "object")
      else match o.scalarOutcome with
        | .error e => .error e
        | .ok true => .ok ()
        | .ok false =>
            if o.isContainer then o.writeValueOutcome else o.adapterOutcome := rfl

theorem encodeValue_source_absent_obj (o : EncodeValueObs)
    (h : o.objPresent = false) :
    encodeValueSource o = .error (.unsupportedType "object") := by
  simp [encodeValueSource, h]

theorem encodeValue_source_scalar_error (o : EncodeValueObs) (e : SourceError)
    (hp : o.objPresent = true) (hs : o.scalarOutcome = .error e) :
    encodeValueSource o = .error e := by
  simp [encodeValueSource, hp, hs]

theorem encodeValue_source_scalar_handled (o : EncodeValueObs)
    (hp : o.objPresent = true) (hs : o.scalarOutcome = .ok true) :
    encodeValueSource o = .ok () := by
  simp [encodeValueSource, hp, hs]

theorem encodeValue_source_container_walk (o : EncodeValueObs)
    (hp : o.objPresent = true) (hs : o.scalarOutcome = .ok false)
    (hc : o.isContainer = true) :
    encodeValueSource o = o.writeValueOutcome := by
  simp [encodeValueSource, hp, hs, hc]

theorem encodeValue_source_adapter (o : EncodeValueObs)
    (hp : o.objPresent = true) (hs : o.scalarOutcome = .ok false)
    (hc : o.isContainer = false) :
    encodeValueSource o = o.adapterOutcome := by
  simp [encodeValueSource, hp, hs, hc]

theorem uuidKeyBody_source_denotation (o : UuidKeyBodyObs) :
    uuidKeyBodySource o =
      match o.uuidFast with
      | some v => o.fastWrite v
      | none =>
          if o.pythonCapable = false then .error .needsSnapshot
          else match o.uuidAttr with
            | .error e => .error e
            | .ok (some v) => o.attrWrite v
            | .ok none =>
                match o.strResult with
                | none => .error .pyFailure
                | some _ => match o.utf8Result with
                  | none => .error .pyFailure
                  | some (_, len) =>
                      if len < 0 then .error .pyFailure
                      else if keyTextCap < len.toNat then
                        .error .nonStringKeyType
                      else o.textBufOutcome len.toNat := rfl

theorem uuidKeyBody_source_fast (o : UuidKeyBodyObs) (v : Nat)
    (hfast : o.uuidFast = some v) :
    uuidKeyBodySource o = o.fastWrite v := by
  simp [uuidKeyBodySource, hfast]

theorem uuidKeyBody_source_needs_snapshot (o : UuidKeyBodyObs)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = false) :
    uuidKeyBodySource o = .error .needsSnapshot := by
  simp [uuidKeyBodySource, hfast, hcap]

theorem uuidKeyBody_source_attr_error (o : UuidKeyBodyObs) (e : SourceError)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .error e) :
    uuidKeyBodySource o = .error e := by
  simp [uuidKeyBodySource, hfast, hcap, hattr]

theorem uuidKeyBody_source_attr_some (o : UuidKeyBodyObs) (v : Nat)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok (some v)) :
    uuidKeyBodySource o = o.attrWrite v := by
  simp [uuidKeyBodySource, hfast, hcap, hattr]

theorem uuidKeyBody_source_str_failure (o : UuidKeyBodyObs)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok none)
    (hfail : o.strResult = none ∨ o.utf8Result = none ∨
      ∃ p len, o.utf8Result = some (p, len) ∧ len < 0) :
    uuidKeyBodySource o = .error .pyFailure := by
  rcases hfail with h | h | ⟨p, len, h, hneg⟩
  · simp [uuidKeyBodySource, hfast, hcap, hattr, h]
  · cases hs : o.strResult <;> simp [uuidKeyBodySource, hfast, hcap, hattr, hs, h]
  · cases hs : o.strResult <;>
      simp [uuidKeyBodySource, hfast, hcap, hattr, hs, h, hneg]

theorem uuidKeyBody_source_too_long (o : UuidKeyBodyObs)
    (s p n : Nat) (len : Int)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok none) (hstr : o.strResult = some s)
    (hutf8 : o.utf8Result = some (p, len)) (hlen : ¬ len < 0)
    (htoo : keyTextCap < len.toNat) :
    uuidKeyBodySource o = .error .nonStringKeyType := by
  simp [uuidKeyBodySource, hfast, hcap, hattr, hstr, hutf8, hlen, htoo]

theorem uuidKeyBody_source_ok (o : UuidKeyBodyObs)
    (s p n : Nat) (len : Int)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok none) (hstr : o.strResult = some s)
    (hutf8 : o.utf8Result = some (p, len)) (hlen : ¬ len < 0)
    (hfit : ¬ keyTextCap < len.toNat) :
    uuidKeyBodySource o = o.textBufOutcome len.toNat := by
  simp [uuidKeyBodySource, hfast, hcap, hattr, hstr, hutf8, hlen, hfit]

theorem enumKeyBody_source_denotation (o : EnumKeyBodyObs) :
    enumKeyBodySource o =
      match o.guardPush with
      | .error e => .error e
      | .ok () =>
          let initial : Except SourceError (Option Nat) :=
            if o.enumFast then o.fastValue else .ok none
          match initial with
          | .error e => .error e
          | .ok (some _) =>
              match o.keyBodyCall with
              | .error e => .error e
              | .ok body => .ok { body with owned := true }
          | .ok none =>
              if o.pythonCapable = false then .error .needsSnapshot
              else match o.attrValue with
                | none => .error .pyFailure
                | some _ =>
                    match o.keyBodyCall with
                    | .error e => .error e
                    | .ok body => .ok { body with owned := true } := rfl

theorem enumKeyBody_source_guard_error (o : EnumKeyBodyObs) (e : SourceError)
    (hguard : o.guardPush = .error e) :
    enumKeyBodySource o = .error e := by
  simp [enumKeyBodySource, hguard]

theorem enumKeyBody_source_fast_error (o : EnumKeyBodyObs) (e : SourceError)
    (hguard : o.guardPush = .ok ()) (hfast : o.enumFast = true)
    (hval : o.fastValue = .error e) :
    enumKeyBodySource o = .error e := by
  simp [enumKeyBodySource, hguard, hfast, hval]

theorem enumKeyBody_source_needs_snapshot (o : EnumKeyBodyObs)
    (hguard : o.guardPush = .ok ())
    (hinit : o.enumFast = false ∨ o.fastValue = .ok none)
    (hcap : o.pythonCapable = false) :
    enumKeyBodySource o = .error .needsSnapshot := by
  cases hf : o.enumFast with
  | true =>
      rcases hinit with h | h
      · simp [hf] at h
      · simp [enumKeyBodySource, hguard, hf, h, hcap]
  | false =>
      simp [enumKeyBodySource, hguard, hf, hcap]

theorem enumKeyBody_source_attr_missing (o : EnumKeyBodyObs)
    (hguard : o.guardPush = .ok ())
    (hinit : o.enumFast = false ∨ o.fastValue = .ok none)
    (hcap : o.pythonCapable = true) (hattr : o.attrValue = none) :
    enumKeyBodySource o = .error .pyFailure := by
  cases hf : o.enumFast with
  | true =>
      rcases hinit with h | h
      · simp [hf] at h
      · simp [enumKeyBodySource, hguard, hf, h, hcap, hattr]
  | false =>
      simp [enumKeyBodySource, hguard, hf, hcap, hattr]

theorem enumKeyBody_source_keybody_error (o : EnumKeyBodyObs) (v : Nat)
    (e : SourceError)
    (hguard : o.guardPush = .ok ())
    (hval :
      (if o.enumFast then o.fastValue else .ok none) = .ok (some v) ∨
      ((if o.enumFast then o.fastValue else .ok none) = .ok none ∧
        o.pythonCapable = true ∧ o.attrValue = some v))
    (hcall : o.keyBodyCall = .error e) :
    enumKeyBodySource o = .error e := by
  unfold enumKeyBodySource
  rcases hval with h | ⟨h, hcap, hattr⟩
  · simp [hguard, h, hcall]
  · simp [hguard, h, hcap, hattr, hcall]

theorem enumKeyBody_source_success_owned (o : EnumKeyBodyObs) (v : Nat)
    (body : KeyBodyResult)
    (hguard : o.guardPush = .ok ())
    (hval :
      (if o.enumFast then o.fastValue else .ok none) = .ok (some v) ∨
      ((if o.enumFast then o.fastValue else .ok none) = .ok none ∧
        o.pythonCapable = true ∧ o.attrValue = some v))
    (hcall : o.keyBodyCall = .ok body) :
    enumKeyBodySource o = .ok { body with owned := true } := by
  unfold enumKeyBodySource
  rcases hval with h | ⟨h, hcap, hattr⟩
  · simp [hguard, h, hcall]
  · simp [hguard, h, hcap, hattr, hcall]

theorem keyBodySource_needsSnapshot_imp_not_capable (o : KeyBodyObs)
    (hcont : o.NoNeedsSnapshotContinuation)
    (hns : keyBodySource o = .error .needsSnapshot) :
    o.pythonCapable = false := by
  unfold KeyBodyObs.NoNeedsSnapshotContinuation at hcont
  rcases hcont with ⟨hadapter, hint, hfloat, hdate, hdatetime, htime, huuid, henum⟩
  unfold keyBodySource at hns
  have htext : ∀ (r : Except SourceError String),
      NoNeedsSnapshotContinuation r → textResult r = .error .needsSnapshot → False := by
    intro r hr h
    cases r with
    | ok s => simp [textResult] at h
    | error e =>
        simp [textResult] at h
        exact (hr e rfl) h
  cases hu : o.unicodeType with
  | true =>
      cases hsp : o.unicodeSpan with
      | some s => simp [hu, hsp] at hns
      | none => simp [hu, hsp] at hns
  | false =>
    cases hnon : o.nonStrKeys with
    | false => simp [hu, hnon] at hns
    | true =>
      cases hbool : o.boolType with
      | true => simp [hu, hnon, hbool] at hns
      | false =>
        cases hnone : o.noneAddrMatch with
        | true => simp [hu, hnon, hbool, hnone] at hns
        | false =>
          cases hlong : o.longType with
          | true =>
              simp [hu, hnon, hbool, hnone, hlong] at hns
              exact False.elim (htext o.intKey hint hns)
          | false =>
            cases hfloatType : o.floatType with
            | true =>
                simp [hu, hnon, hbool, hnone, hlong, hfloatType] at hns
                exact False.elim (htext o.floatKey hfloat hns)
            | false =>
              cases ha : o.adapterKind with
              | error e =>
                  simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns
                  exact False.elim ((hadapter e ha) hns)
              | ok k =>
                cases k with
                | date =>
                    simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns
                    exact False.elim (htext o.dateKey hdate hns)
                | time =>
                    simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns
                    exact False.elim (htext o.timeKey htime hns)
                | uuid =>
                    simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns
                    exact False.elim (htext o.uuidKey huuid hns)
                | enumMember =>
                    simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns
                    cases he : o.enumKey with
                    | ok body => simp [he] at hns
                    | error e =>
                        simp [he] at hns
                        exact False.elim ((henum e he) hns)
                | datetime =>
                    by_cases hgate : o.datetimeTz = true ∧ o.pythonCapable = false
                    · exact hgate.2
                    · simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha, hgate] at hns
                      exact False.elim (htext o.datetimeKey hdatetime hns)
                | dataclass =>
                    simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns
                | other =>
                    simp [hu, hnon, hbool, hnone, hlong, hfloatType, ha] at hns

theorem allCapabilityGatesGuardNeedsSnapshot :
    (∀ o : UuidAtObs, o.NoNeedsSnapshotContinuation →
      encodeUuidAtSource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : EnumAtObs, o.NoNeedsSnapshotContinuation →
      encodeEnumAtSource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : AdapterAtObs, o.NoNeedsSnapshotContinuation →
      encodeAdapterAtSource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : UuidKeyBodyObs, o.NoNeedsSnapshotContinuation →
      uuidKeyBodySource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : EnumKeyBodyObs, o.NoNeedsSnapshotContinuation →
      enumKeyBodySource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : KeyBodyObs, o.NoNeedsSnapshotContinuation →
      keyBodySource o = .error .needsSnapshot → o.pythonCapable = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o hcont hns
    unfold UuidAtObs.NoNeedsSnapshotContinuation at hcont
    rcases hcont with ⟨hfastW, hattr, hattrW, hput⟩
    cases hf : o.uuidFast with
    | some v =>
        simp [encodeUuidAtSource, hf] at hns
        exact False.elim ((hfastW v .needsSnapshot hns) rfl)
    | none =>
        by_cases hcap : o.pythonCapable = false
        · exact hcap
        · simp [encodeUuidAtSource, hf, hcap] at hns
          cases ha : o.uuidAttr with
          | error e =>
              simp [ha] at hns
              exact False.elim ((hattr e ha) hns)
          | ok val =>
              cases val with
              | some v =>
                  simp [ha] at hns
                  exact False.elim ((hattrW v .needsSnapshot hns) rfl)
              | none =>
                  simp [ha] at hns
                  cases hs : o.strResult with
                  | none => simp [hs] at hns
                  | some s =>
                      simp [hs] at hns
                      cases hu8 : o.utf8Result with
                      | none => simp [hu8] at hns
                      | some p =>
                          rcases p with ⟨p, len⟩
                          simp [hu8] at hns
                          by_cases hlen : len < 0
                          · simp [hlen] at hns
                          · simp [hlen] at hns
                            exact False.elim ((hput len.toNat .needsSnapshot hns) rfl)
  · intro o hcont hns
    unfold EnumAtObs.NoNeedsSnapshotContinuation at hcont
    rcases hcont with ⟨hfastVal, hguard, hwrite⟩
    unfold encodeEnumAtSource at hns
    cases hi : (if o.enumFast then o.fastValue else .ok none) with
    | error e =>
        simp [hi] at hns
        cases hf : o.enumFast with
        | true =>
            simp [hf] at hi
            exact False.elim ((hfastVal e hi) hns)
        | false => simp [hf] at hi
    | ok val =>
        cases val with
        | some v =>
            cases hg : o.guardPush with
            | error e =>
                simp [hi, hg] at hns
                exact False.elim ((hguard e hg) hns)
            | ok u =>
                cases u
                simp [hi, hg] at hns
                exact False.elim ((hwrite .needsSnapshot hns) rfl)
        | none =>
            by_cases hcap : o.pythonCapable = false
            · exact hcap
            · simp [hi, hcap] at hns
              cases ha : o.attrValue with
              | none => simp [ha] at hns
              | some v =>
                  cases hg : o.guardPush with
                  | error e =>
                      simp [ha, hg] at hns
                      exact False.elim ((hguard e hg) hns)
                  | ok u =>
                      cases u
                      simp [ha, hg] at hns
                      exact False.elim ((hwrite .needsSnapshot hns) rfl)
  · exact adapterAtNeedsSnapshot_imp_not_capable
  · intro o hcont hns
    unfold UuidKeyBodyObs.NoNeedsSnapshotContinuation at hcont
    rcases hcont with ⟨hfastW, hattr, hattrW, hbuf⟩
    cases hf : o.uuidFast with
    | some v =>
        simp [uuidKeyBodySource, hf] at hns
        exact False.elim ((hfastW v .needsSnapshot hns) rfl)
    | none =>
        by_cases hcap : o.pythonCapable = false
        · exact hcap
        · simp [uuidKeyBodySource, hf, hcap] at hns
          cases ha : o.uuidAttr with
          | error e =>
              simp [ha] at hns
              exact False.elim ((hattr e ha) hns)
          | ok val =>
              cases val with
              | some v =>
                  simp [ha] at hns
                  exact False.elim ((hattrW v .needsSnapshot hns) rfl)
              | none =>
                  simp [ha] at hns
                  cases hs : o.strResult with
                  | none => simp [hs] at hns
                  | some s =>
                      simp [hs] at hns
                      cases hu8 : o.utf8Result with
                      | none => simp [hu8] at hns
                      | some p =>
                          rcases p with ⟨p, len⟩
                          simp [hu8] at hns
                          by_cases hlen : len < 0
                          · simp [hlen] at hns
                          · by_cases htoo : (↑keyTextCap : Int) < len
                            · simp [hlen, htoo] at hns
                            · simp [hlen, htoo] at hns
                              exact False.elim ((hbuf len.toNat .needsSnapshot hns) rfl)
  · intro o hcont hns
    unfold EnumKeyBodyObs.NoNeedsSnapshotContinuation at hcont
    rcases hcont with ⟨hguard, hfastVal, hcall⟩
    cases hg : o.guardPush with
    | error e =>
        simp [enumKeyBodySource, hg] at hns
        exact False.elim ((hguard e hg) hns)
    | ok u =>
        cases u
        unfold enumKeyBodySource at hns
        cases hi : (if o.enumFast then o.fastValue else .ok none) with
        | error e =>
            simp [hg, hi] at hns
            cases hf : o.enumFast with
            | true =>
                simp [hf] at hi
                exact False.elim ((hfastVal e hi) hns)
            | false => simp [hf] at hi
        | ok val =>
            cases val with
            | some v =>
                cases hc : o.keyBodyCall with
                | error e =>
                    simp [hg, hi, hc] at hns
                    exact False.elim ((hcall e hc) hns)
                | ok body => simp [hg, hi, hc] at hns
            | none =>
                by_cases hcap : o.pythonCapable = false
                · exact hcap
                · simp [hg, hi, hcap] at hns
                  cases ha : o.attrValue with
                  | none => simp [ha] at hns
                  | some v =>
                      cases hc : o.keyBodyCall with
                      | error e =>
                          simp [ha, hc] at hns
                          exact False.elim ((hcall e hc) hns)
                      | ok body => simp [ha, hc] at hns
  · exact keyBodySource_needsSnapshot_imp_not_capable

def NoNeedsSnapshotWhenCapable
    (run : DocCtxSource → Bool → Except SourceError Unit) : Prop :=
  ∀ ctx opts, ctx.pythonCapable = true → run ctx opts ≠ .error .needsSnapshot

theorem encodeDocument_retry_linkage
    (optsFlags ownerPresent : Bool) (ctx : DocCtxSource)
    (run : DocCtxSource → Bool → Except SourceError Unit)
    (hno : NoNeedsSnapshotWhenCapable run)
    (h1 : run ctx optsFlags = .error .needsSnapshot)
    (hcap : ctx.pythonCapable = false) :
    encodeDocumentSource optsFlags ownerPresent ctx run =
      let ctx1 := docRetryReset ownerPresent ctx
      match run ctx1 optsFlags with
      | .ok () => .ok ctx1
      | .error err2 => .error err2 ctx1 :=
  encodeDocument_retry_capability optsFlags ownerPresent ctx run h1 hcap

theorem encodeDocument_retry_second_final
    (optsFlags ownerPresent : Bool) (ctx : DocCtxSource)
    (run : DocCtxSource → Bool → Except SourceError Unit)
    (hno : NoNeedsSnapshotWhenCapable run)
    (h1 : run ctx optsFlags = .error .needsSnapshot)
    (hcap : ctx.pythonCapable = false)
    (err2 : SourceError)
    (h2 : run (docRetryReset ownerPresent ctx) optsFlags = .error err2) :
    err2 ≠ .needsSnapshot ∧
      encodeDocumentSource optsFlags ownerPresent ctx run =
        .error err2 (docRetryReset ownerPresent ctx) := by
  have hrun : run (docRetryReset ownerPresent ctx) optsFlags ≠ .error .needsSnapshot :=
    hno (docRetryReset ownerPresent ctx) optsFlags rfl
  constructor
  · intro he
    apply hrun
    rw [h2, he]
  · rw [encodeDocument_retry_linkage optsFlags ownerPresent ctx run hno h1 hcap]
    simp [h2]

theorem encodeDocument_retry_reset_shape (ownerPresent : Bool) (ctx : DocCtxSource) :
    let ctx1 := docRetryReset ownerPresent ctx
    ctx1.pythonCapable = true ∧
    ctx1.defaultDepth = 0 ∧
    ctx1.offenderOwned = false ∧
    ctx1.offender = (if ctx.offenderOwned = true then none else ctx.offender) ∧
    ctx1.releasedRefs =
      ctx.releasedRefs ++ (if ctx.offenderOwned = true then ctx.offender.toList else []) ∧
    ctx1.deinitCount = ctx.deinitCount + 1 ∧
    ctx1.guardResetCount = ctx.guardResetCount + 1 ∧
    ctx1.ownerSetCount = ctx.ownerSetCount + (if ownerPresent then 1 else 0) := by
  simp [docRetryReset]

theorem snapshotRefs_success_release_lookup
    (h : Heap) (items : List ObjId) (mallocOk : Bool)
    (snap : RefSnapshotSource) (h' : Heap)
    (hcap : snapshotRefsSource h items mallocOk = .ok (snap, h'))
    (x : ObjId) :
    (releaseRefsSource h' snap).lookup x = h.lookup x := by
  have hd := snapshotRefs_source_denotation h items mallocOk
  rw [hcap] at hd
  rcases hd with ⟨hitems, hsnap, hcount, hh⟩ | ⟨hne, hsnap, hcount, hh⟩
  · subst hh
    simp [releaseRefsSource, hsnap]
  · rw [hh]
    have hsnap' : snap = { items := some items, count := items.length } := by
      cases snap with
      | mk sits scount => simp_all
    rw [hsnap']
    exact (releaseRefs_source_denotation h items x).1


/-! ## Non-vacuity witnesses -/

def vrBase : ValueRunObs :=
  { isUnicode := false, isLong := false, isNone := false, isBool := false,
    isFloat := false, datePresent := false, dateMatch := false,
    datetimePresent := false, datetimeMatch := false, datetimeTz := false,
    timePresent := false, timeMatch := false, uuidPresent := false,
    uuidMatch := false, uuidFast := none, isList := false, listSize := 0,
    isTuple := false, tupleSize := 0, isDict := false, dictUsed := 0 }

theorem witness_valueMayRunPython :
    valueMayRunPythonSource { vrBase with isUnicode := true } = false ∧
    valueMayRunPythonSource { vrBase with isLong := true } = false ∧
    valueMayRunPythonSource { vrBase with isNone := true } = false ∧
    valueMayRunPythonSource { vrBase with isBool := true } = false ∧
    valueMayRunPythonSource { vrBase with isFloat := true } = false ∧
    valueMayRunPythonSource { vrBase with datePresent := true, dateMatch := true } = false ∧
    valueMayRunPythonSource { vrBase with datetimePresent := true, datetimeMatch := true, datetimeTz := true } = true ∧
    valueMayRunPythonSource { vrBase with timePresent := true, timeMatch := true } = false ∧
    valueMayRunPythonSource { vrBase with uuidPresent := true, uuidMatch := true, uuidFast := some 3 } = false ∧
    valueMayRunPythonSource { vrBase with uuidPresent := true, uuidMatch := true } = true ∧
    valueMayRunPythonSource { vrBase with isList := true, listSize := 0 } = false ∧
    valueMayRunPythonSource { vrBase with isList := true, listSize := 2 } = true ∧
    valueMayRunPythonSource { vrBase with isTuple := true, tupleSize := 0 } = false ∧
    valueMayRunPythonSource { vrBase with isTuple := true, tupleSize := 2 } = true ∧
    valueMayRunPythonSource { vrBase with isDict := true, dictUsed := 0 } = false ∧
    valueMayRunPythonSource { vrBase with isDict := true, dictUsed := 2 } = true ∧
    valueMayRunPythonSource vrBase = true := by
  decide

theorem witness_snapshotNeededArray :
    snapshotNeededArraySource (fun i => decide (i = 2)) 0 = false ∧
    snapshotNeededArraySource (fun _ => false) 4 = false ∧
    snapshotNeededArraySource (fun i => decide (i = 2)) 5 = true := by
  decide

def dsBase : DictSnapshotObs :=
  { valuesPresent := false, keysPresent := true, kind := dictKeysGeneral,
    log2IndexBytes := 3, nentries := 2, mayRun := fun i => decide (i = 5),
    splitEntries := fun i => if i = 0 then { key := none, value := some 5 }
      else { key := some 1, value := some 5 },
    unicodeEntries := fun i => { key := some i, value := some 5 },
    generalEntries := fun i => if i = 0 then { key := some 5, value := some 1 }
      else { key := some 1, value := some 5 },
    fallbackEntries := [{ key := some 5, value := some 1 }] }

theorem witness_snapshotNeededDict :
    snapshotNeededDictSource dsBase = true ∧
    snapshotNeededDictSource
      { dsBase with valuesPresent := true, kind := dictKeysSplit } = true ∧
    snapshotNeededDictSource
      { dsBase with kind := dictKeysUnicode } = true ∧
    snapshotNeededDictSource { dsBase with kind := dictKeysUnicode, unicodeEntries := fun _ => { key := none, value := some 5 } } = false ∧
    snapshotNeededDictSource
      { dsBase with kind := dictKeysSlow } = true := by
  decide

def witnessVrComp : Nat → ValueRunObs := fun _ => vrBase

def witnessDictComp : DictSnapshotObs :=
  { dsBase with valuesPresent := true, kind := dictKeysSplit, mayRun := fun i => valueMayRunPythonSource (witnessVrComp i) }

theorem witness_snapshotNeededDict_composition :
    snapshotNeededDictSource witnessDictComp =
      snapshotNeededDictSource { witnessDictComp with mayRun := fun i => valueMayRunPythonSource (witnessVrComp i) } ∧
    snapshotNeededDictSource witnessDictComp = true := by
  constructor
  · exact snapshotNeededDict_composes_valueMayRunPython witnessDictComp
      witnessVrComp (fun i => by simp [witnessDictComp])
  · decide

def arrayObsBase : ArrayAtObs :=
  { modeOptions := false, indent2 := false, count := 0, firstIsLong := false,
    reserveResult := .ok (), beginResult := .ok (), snapshotNeeded := false,
    snapshotResult := .error .noMemory,
    writeIndented := fun _ => .error .pyFailure,
    localLoop := fun _ => .error .pyFailure,
    shortLoop := fun _ => .error .pyFailure,
    endArray := fun _ => .ok () }

theorem witness_encodeArrayAt_capability :
    (encodeArrayAtSource false { arrayObsBase with snapshotNeeded := true }).snapshotAttempted = false ∧
    (encodeArrayAtSource true arrayObsBase).releaseInvoked = true ∧
    (encodeArrayAtSource true arrayObsBase).bodySelection = .original ∧
    (encodeArrayAtSource true { arrayObsBase with snapshotNeeded := true }).bodyCalled = false ∧
    (encodeArrayAtSource true { arrayObsBase with snapshotNeeded := true, snapshotResult := .ok 4 }).bodySelection = .snapshot ∧
    (encodeArrayAtSource true { arrayObsBase with snapshotNeeded := true, snapshotResult := .ok 4 }).releaseInvoked = true ∧
    (encodeArrayAtSource true { arrayObsBase with snapshotNeeded := true, snapshotResult := .ok 4, shortLoop := fun _ => .error .pyFailure }).releaseInvoked = true ∧
    (encodeArrayAtSource true { arrayObsBase with reserveResult := .error .noMemory }).releaseInvoked = false ∧
    (encodeArrayAtSource true { arrayObsBase with beginResult := .error .noMemory }).releaseInvoked = false ∧
    arrayBodySource { arrayObsBase with modeOptions := true, indent2 := true, writeIndented := fun _ => .ok () } .original = .ok () ∧
    arrayBodySource { arrayObsBase with count := 32, localLoop := fun _ => .ok () } .original = .ok () ∧
    arrayBodySource { arrayObsBase with count := 31, shortLoop := fun _ => .ok () } .original = .ok () := by
  simp [encodeArrayAtSource, arrayObsBase, arrayBodySource, localCursorMin]

def dictObsBase : DictAtObs :=
  { modeOptions := false, sortKeys := false, nonStrKeys := false, indent2 := false,
    used := 0, snapshotNeeded := false, copyResult := none,
    reserveResult := .ok (), optionsBody := fun _ => .ok (),
    plainBody := fun _ => .ok () }

theorem witness_encodeDictAt_capability :
    (encodeDictAtSource false { dictObsBase with snapshotNeeded := true }).snapshotTaken = false ∧
    (encodeDictAtSource true { dictObsBase with snapshotNeeded := true, copyResult := none }).result = .error .pyFailure ∧
    (encodeDictAtSource true { dictObsBase with snapshotNeeded := true, copyResult := some 1, reserveResult := .error .noMemory }).decrefInvoked = true ∧
    (encodeDictAtSource true { dictObsBase with snapshotNeeded := true, copyResult := some 1 }).bodySelection = .snapshot ∧
    (encodeDictAtSource true { dictObsBase with snapshotNeeded := true, copyResult := some 1 }).decrefInvoked = true ∧
    (encodeDictAtSource true dictObsBase).bodySelection = .original ∧
    dictAtBody { dictObsBase with modeOptions := true, sortKeys := true } .original = .ok () ∧
    dictAtBody dictObsBase .original = .ok () := by
  simp [encodeDictAtSource, dictAtBody, dictObsBase]

def dmObsBase : DataclassMembersObs :=
  { pythonCapable := false, snapshotNeeded := true, copyResult := none,
    modeOptions := false, indent2 := false, reserveResult := .ok (),
    beginResult := .ok (), indentWalk := fun _ => .error .pyFailure,
    plainWalk := fun _ => .ok (), endResult := fun _ => .ok () }

theorem witness_encodeDataclassMembersAt_capability :
    (encodeDataclassMembersAtSource dmObsBase).snapshotAttempted = false ∧
    (encodeDataclassMembersAtSource { dmObsBase with pythonCapable := true }).result = .error .pyFailure ∧
    (encodeDataclassMembersAtSource { dmObsBase with pythonCapable := true, copyResult := some 1 }).decrefInvoked = true ∧
    (encodeDataclassMembersAtSource { dmObsBase with pythonCapable := true, copyResult := some 1, reserveResult := .error .noMemory }).decrefInvoked = true ∧
    (encodeDataclassMembersAtSource { dmObsBase with pythonCapable := true, copyResult := some 1 }).snapshotTaken = true ∧
    dataclassMembersBody { dmObsBase with modeOptions := true, indent2 := true, indentWalk := fun _ => .ok () } .original = .ok () ∧
    dataclassMembersBody dmObsBase .original = .ok () := by
  simp [encodeDataclassMembersAtSource, dataclassMembersBody, dmObsBase]

def wvObsBase : WriteValueObs :=
  { room := 0, refill := .error .pyFailure, body := .ok () }

theorem witness_writeValueCursor :
    writeValueCursorSource wvObsBase = .error .pyFailure ∧
    writeValueCursorSource { wvObsBase with room := 64 } = .ok () := by
  simp [writeValueCursorSource, wvObsBase, scalarRoom]

def wiObsBase : WriteItemObs :=
  { isLong := false, writeIntOutcome := .ok (), isUnicode := false,
    unicodeSpan := none, putStringOutcome := .ok (), isList := false,
    isTuple := false, itemSize := 0, guardDepth := 0,
    listItemsPresent := false, beginArrayOutcome := .ok (),
    endArrayOutcome := .ok (), arrayNestedOutcome := .ok (), isDict := false,
    dictUsed := 0, dictNestedOutcome := .ok (), isNone := false,
    isBool := false, isFloat := false, floatOutcome := .ok (),
    adapterOutcome := .ok () }

theorem witness_writeItemCursor :
    writeItemCursorSource { wiObsBase with isLong := true } = .ok () ∧
    writeItemCursorSource { wiObsBase with isUnicode := true } = .error .pyFailure ∧
    writeItemCursorSource { wiObsBase with isList := true, itemSize := -1 } = .error .pyFailure ∧
    writeItemCursorSource { wiObsBase with isList := true, guardDepth := 1024 } = .error .depthExceeded ∧
    writeItemCursorSource { wiObsBase with isList := true, guardDepth := 1023 } = .ok () ∧
    writeItemCursorSource { wiObsBase with isList := true, itemSize := 2 } = .ok () ∧
    writeItemCursorSource { wiObsBase with isTuple := true, itemSize := 2 } = .ok () ∧
    writeItemCursorSource { wiObsBase with isDict := true, guardDepth := 1024 } = .error .depthExceeded ∧
    writeItemCursorSource { wiObsBase with isDict := true, guardDepth := 1023 } = .ok () ∧
    writeItemCursorSource { wiObsBase with isDict := true, dictUsed := 2 } = .ok () ∧
    writeItemCursorSource { wiObsBase with isNone := true } = .ok () ∧
    writeItemCursorSource { wiObsBase with isBool := true } = .ok () ∧
    writeItemCursorSource { wiObsBase with isFloat := true } = .ok () := by
  simp [writeItemCursorSource, wiObsBase, encoderMaxDepth]

theorem witness_encodeValue :
    encodeValueSource { objPresent := false, scalarOutcome := .ok false, isContainer := false, writeValueOutcome := .ok (), adapterOutcome := .ok () } = .error (.unsupportedType "object") ∧
    encodeValueSource { objPresent := true, scalarOutcome := .error .pyFailure, isContainer := false, writeValueOutcome := .ok (), adapterOutcome := .ok () } = .error .pyFailure ∧
    encodeValueSource { objPresent := true, scalarOutcome := .ok true, isContainer := false, writeValueOutcome := .ok (), adapterOutcome := .ok () } = .ok () ∧
    encodeValueSource { objPresent := true, scalarOutcome := .ok false, isContainer := true, writeValueOutcome := .ok (), adapterOutcome := .error .noMemory } = .ok () ∧
    encodeValueSource { objPresent := true, scalarOutcome := .ok false, isContainer := false, writeValueOutcome := .error .noMemory, adapterOutcome := .ok () } = .ok () := by
  simp [encodeValueSource]

def ukbObsBase : UuidKeyBodyObs :=
  { uuidFast := none, fastWrite := fun _ => .ok (), pythonCapable := false,
    uuidAttr := .ok none, attrWrite := fun _ => .ok (), strResult := none,
    utf8Result := none, textBufOutcome := fun _ => .ok () }

theorem witness_uuidKeyBody_gate :
    uuidKeyBodySource ukbObsBase = .error .needsSnapshot ∧
    uuidKeyBodySource { ukbObsBase with uuidFast := some 1 } = .ok () ∧
    uuidKeyBodySource { ukbObsBase with pythonCapable := true } = .error .pyFailure ∧
    uuidKeyBodySource { ukbObsBase with pythonCapable := true, uuidAttr := .ok (some 1) } = .ok () ∧
    uuidKeyBodySource { ukbObsBase with pythonCapable := true, strResult := some 0, utf8Result := some (0, 41) } = .error .nonStringKeyType ∧
    uuidKeyBodySource { ukbObsBase with pythonCapable := true, strResult := some 0, utf8Result := some (0, 4) } = .ok () := by
  simp [uuidKeyBodySource, ukbObsBase, keyTextCap]

def ekbObsBase : EnumKeyBodyObs :=
  { guardPush := .ok (), enumFast := false, fastValue := .ok none,
    pythonCapable := false, attrValue := none, keyBodyCall := .ok { text := "x" } }

theorem witness_enumKeyBody_gate :
    enumKeyBodySource { ekbObsBase with guardPush := .error .depthExceeded } =
      .error .depthExceeded ∧
    enumKeyBodySource { ekbObsBase with enumFast := true, fastValue := .ok (some 1), keyBodyCall := .ok { text := "x", owned := false } } =
      .ok { text := "x", owned := true } ∧
    enumKeyBodySource ekbObsBase = .error .needsSnapshot ∧
    enumKeyBodySource { ekbObsBase with pythonCapable := true } =
      .error .pyFailure ∧
    enumKeyBodySource { ekbObsBase with pythonCapable := true, attrValue := some 1 } = .ok { text := "x", owned := true } ∧
    enumKeyBodySource { ekbObsBase with pythonCapable := true, attrValue := some 1, keyBodyCall := .error .pyFailure } =
      .error .pyFailure := by
  simp [enumKeyBodySource, ekbObsBase]

def uuidAtGateObs : UuidAtObs :=
  { uuidFast := none, fastWrite := fun _ => .ok (), pythonCapable := false,
    uuidAttr := .ok none, attrWrite := fun _ => .ok (), strResult := none,
    utf8Result := none, putString := fun _ => .ok () }

def enumAtGateObs : EnumAtObs :=
  { enumFast := false, fastValue := .ok none, pythonCapable := false,
    attrValue := none, guardPush := .ok (), writeValue := .ok () }

def adapterAtGateObs : AdapterAtObs :=
  { adapterKind := .ok .datetime, dateTimeTz := true, pythonCapable := false,
    offenderName := "x", dateOutcome := .ok (), datetimeOutcome := .ok (),
    timeOutcome := .ok (), uuidOutcome := .ok (), enumOutcome := .ok (),
    dataclassFieldsPresent := true, dataclassOutcome := .ok (),
    defaultPresent := false, defaultDepth := 0, defaultCallResult := none,
    defaultResultOutcome := .ok () }

theorem witness_allCapabilityGates :
    uuidAtGateObs.NoNeedsSnapshotContinuation ∧
    encodeUuidAtSource uuidAtGateObs = .error .needsSnapshot ∧
    enumAtGateObs.NoNeedsSnapshotContinuation ∧
    encodeEnumAtSource enumAtGateObs = .error .needsSnapshot ∧
    adapterAtGateObs.NoNeedsSnapshotContinuation ∧
    encodeAdapterAtSource adapterAtGateObs = .error .needsSnapshot ∧
    ukbObsBase.NoNeedsSnapshotContinuation ∧
    uuidKeyBodySource ukbObsBase = .error .needsSnapshot ∧
    ekbObsBase.NoNeedsSnapshotContinuation ∧
    enumKeyBodySource ekbObsBase = .error .needsSnapshot ∧
    (keyObsWithAdapter (.ok .datetime) true false).NoNeedsSnapshotContinuation ∧
    keyBodySource (keyObsWithAdapter (.ok .datetime) true false) =
      .error .needsSnapshot ∧
    encodeUuidAtSource { uuidAtGateObs with pythonCapable := true, uuidAttr := .ok (some 1) } = .ok () ∧
    encodeAdapterAtSource { adapterAtGateObs with pythonCapable := true } = .ok () := by
  simp [NoNeedsSnapshotContinuation, UuidAtObs.NoNeedsSnapshotContinuation,
    EnumAtObs.NoNeedsSnapshotContinuation,
    AdapterAtObs.NoNeedsSnapshotContinuation,
    UuidKeyBodyObs.NoNeedsSnapshotContinuation,
    EnumKeyBodyObs.NoNeedsSnapshotContinuation,
    KeyBodyObs.NoNeedsSnapshotContinuation, encodeUuidAtSource,
    encodeEnumAtSource, encodeAdapterAtSource, uuidKeyBodySource,
    enumKeyBodySource, keyBodySource, keyObsWithAdapter, textResult,
    uuidAtGateObs, enumAtGateObs, adapterAtGateObs, ukbObsBase, ekbObsBase]

theorem witness_container_encodeDocument_retry :
    let ctx : DocCtxSource :=
      { pythonCapable := false, offenderOwned := true, offender := some 7,
        defaultDepth := 4, releasedRefs := [], deinitCount := 0,
        guardResetCount := 0, ownerSetCount := 0 }
    let run1 : DocCtxSource → Bool → Except SourceError Unit :=
      fun c _ => if c.pythonCapable then .ok () else .error .needsSnapshot
    let run2 : DocCtxSource → Bool → Except SourceError Unit :=
      fun _ _ => .error .pyFailure
    let run3 : DocCtxSource → Bool → Except SourceError Unit :=
      fun c _ => if c.pythonCapable then .error .noMemory else .error .needsSnapshot
    encodeDocumentSource true true ctx run1 =
      .ok { pythonCapable := true, offenderOwned := false, offender := none,
            defaultDepth := 0, releasedRefs := [7], deinitCount := 1,
            guardResetCount := 1, ownerSetCount := 1 } ∧
    encodeDocumentSource true true ctx run2 = .error .pyFailure ctx ∧
    encodeDocumentSource true true { ctx with pythonCapable := true }
        (fun _ _ => .ok ()) = .ok { ctx with pythonCapable := true } ∧
    encodeDocumentSource true true ctx run3 =
      .error .noMemory { pythonCapable := true, offenderOwned := false, offender := none, defaultDepth := 0, releasedRefs := [7], deinitCount := 1, guardResetCount := 1, ownerSetCount := 1 } := by
  simp [encodeDocumentSource, docRetryReset]

#print axioms containerCapabilitySource_pin_shape
#print axioms anyRange_spec
#print axioms valueMayRunPython_source_denotation
#print axioms valueMayRunPython_source_native_false
#print axioms valueMayRunPython_source_date_false
#print axioms valueMayRunPython_source_datetime_tz
#print axioms valueMayRunPython_source_time_false
#print axioms valueMayRunPython_source_uuid_fast_false
#print axioms valueMayRunPython_source_uuid_slow_true
#print axioms valueMayRunPython_source_list_nonempty
#print axioms valueMayRunPython_source_tuple_nonempty
#print axioms valueMayRunPython_source_dict_nonempty
#print axioms valueMayRunPython_source_fallback_true
#print axioms snapshotNeededArray_source_denotation
#print axioms snapshotNeededArray_source_zero
#print axioms snapshotNeededArray_source_first
#print axioms snapshotNeededArray_source_none
#print axioms snapshotNeededDict_source_denotation
#print axioms snapshotNeededDict_source_split_gate
#print axioms snapshotNeededDict_source_unicode_gate
#print axioms snapshotNeededDict_source_general_gate
#print axioms snapshotNeededDict_source_values_gate_failure
#print axioms snapshotNeededDict_source_combined_gate_failure
#print axioms snapshotNeededDict_source_fallback
#print axioms snapshotNeededDict_composes_valueMayRunPython
#print axioms encodeArrayNested_source_denotation
#print axioms encodeArrayNested_source_false
#print axioms encodeArrayNested_source_true
#print axioms encodeDictNested_source_denotation
#print axioms encodeDictNested_source_false
#print axioms encodeDictNested_source_true
#print axioms arrayBodySource_denotation
#print axioms encodeArrayAt_source_denotation
#print axioms encodeArrayAt_capable_false_no_snapshot
#print axioms encodeArrayAt_no_snapshot_release_empty
#print axioms encodeArrayAt_snapshot_failure_no_body
#print axioms encodeArrayAt_snapshot_body_copied
#print axioms encodeArrayAt_body_error_still_releases
#print axioms encodeArrayAt_reserve_before_snapshot
#print axioms encodeArrayAt_begin_before_snapshot
#print axioms encodeArrayAt_per_item
#print axioms encodeArrayAt_indent_branch
#print axioms encodeArrayAt_local_cursor_branch
#print axioms encodeArrayAt_short_branch
#print axioms encodeDictAt_source_denotation
#print axioms encodeDictAt_capable_false_no_copy
#print axioms encodeDictAt_copy_failure_pyfailure
#print axioms encodeDictAt_copy_reserve_failure_still_decrefs
#print axioms encodeDictAt_copy_body_copied_decref
#print axioms encodeDictAt_body_error_still_decrefs
#print axioms encodeDictAt_no_copy_body
#print axioms encodeDictAt_options_branch
#print axioms encodeDictAt_plain_branch
#print axioms encodeDataclassMembersAt_source_denotation
#print axioms encodeDataclassMembersAt_capable_false_no_copy
#print axioms encodeDataclassMembersAt_copy_failure
#print axioms encodeDataclassMembersAt_copy_reserve_failure_decrefs
#print axioms encodeDataclassMembersAt_copy_body_copied_decrefs
#print axioms encodeDataclassMembersAt_body_error_still_decrefs
#print axioms encodeDataclassMembersAt_indent_branch
#print axioms encodeDataclassMembersAt_plain_branch
#print axioms writeValueCursor_source_denotation
#print axioms writeValueCursor_source_refill_failure
#print axioms writeValueCursor_source_body
#print axioms writeItemCursor_source_denotation
#print axioms writeItemCursor_source_long
#print axioms writeItemCursor_source_unicode_missing_span
#print axioms writeItemCursor_source_unicode_ok
#print axioms writeItemCursor_source_container_negative_size
#print axioms writeItemCursor_source_empty_depth_exceeded
#print axioms writeItemCursor_source_empty_ok
#print axioms writeItemCursor_source_list_missing_items_empty
#print axioms writeItemCursor_source_list_nested
#print axioms writeItemCursor_source_tuple_nested
#print axioms writeItemCursor_source_dict_empty_depth
#print axioms writeItemCursor_source_dict_empty_ok
#print axioms writeItemCursor_source_dict_nested
#print axioms writeItemCursor_source_none
#print axioms writeItemCursor_source_bool
#print axioms writeItemCursor_source_float
#print axioms writeItemCursor_source_adapter
#print axioms encodeValue_source_denotation
#print axioms encodeValue_source_absent_obj
#print axioms encodeValue_source_scalar_error
#print axioms encodeValue_source_scalar_handled
#print axioms encodeValue_source_container_walk
#print axioms encodeValue_source_adapter
#print axioms uuidKeyBody_source_denotation
#print axioms uuidKeyBody_source_fast
#print axioms uuidKeyBody_source_needs_snapshot
#print axioms uuidKeyBody_source_attr_error
#print axioms uuidKeyBody_source_attr_some
#print axioms uuidKeyBody_source_str_failure
#print axioms uuidKeyBody_source_too_long
#print axioms uuidKeyBody_source_ok
#print axioms enumKeyBody_source_denotation
#print axioms enumKeyBody_source_guard_error
#print axioms enumKeyBody_source_fast_error
#print axioms enumKeyBody_source_needs_snapshot
#print axioms enumKeyBody_source_attr_missing
#print axioms enumKeyBody_source_keybody_error
#print axioms enumKeyBody_source_success_owned
#print axioms keyBodySource_needsSnapshot_imp_not_capable
#print axioms allCapabilityGatesGuardNeedsSnapshot
#print axioms encodeDocument_retry_linkage
#print axioms encodeDocument_retry_second_final
#print axioms encodeDocument_retry_reset_shape
#print axioms snapshotRefs_success_release_lookup
#print axioms witness_valueMayRunPython
#print axioms witness_snapshotNeededArray
#print axioms witness_snapshotNeededDict
#print axioms witness_snapshotNeededDict_composition
#print axioms witness_encodeArrayAt_capability
#print axioms witness_encodeDictAt_capability
#print axioms witness_encodeDataclassMembersAt_capability
#print axioms witness_writeValueCursor
#print axioms witness_writeItemCursor
#print axioms witness_encodeValue
#print axioms witness_uuidKeyBody_gate
#print axioms witness_enumKeyBody_gate
#print axioms witness_allCapabilityGates
#print axioms witness_container_encodeDocument_retry

end Zjson.CPython
