/-
Source-level denotations and memory-safety contracts for the shipped builder
constructors, the `DocView` buffer deinit, and the `utf8Step` byte scan.

The module states the generic multiplicity-safe raise and allocation helpers,
pins the thirty-six exact source-slice texts at elaboration time, and proves each
constructor denotation preserves `Invocation.MultiSafe` (with an explicit
freshness premise where the C3 post omits freshness).  The list includes the
twelve original builder pins: seven rows (`newUnsigned`, `newSigned`, `newFloat`,
`newEmptyList`, `newEmptyDict`, `utf8Step`, `DocView.deinit`) closed by
`BuilderSourceContracts`, four (`retainCached`, `newNone`, `newTrue`, `newFalse`)
closed by `RefcountLane`, and `newUtf8String` closed by
`BuilderByteSourceContracts`, all removed from
`BuilderSourceWalls.builderInputWalls`; plus eight pins for `utf8StepStrict`,
`scanUtf8Body`, `newListFromRefs`, `newDictFromRefs`, `release`,
`Fused.releaseRange`, `Fused.finishValue` and `objectHashCached`, whose source
contracts live in `Utf8Strict`, `ListOwnership`, `DictOwnership`,
`ReleaseInline` and `FusedSourceContracts`.  `RefcountLane` closes
`retainCached`, `newNone`, `newTrue` and `newFalse` by relating the pinned
low-32-bit lane add/alias/wrap store to `Invocation.retainCachedModel` and
`Invocation.MultiSafe`.  `BuilderByteSourceContracts` closes `newBigInt`,
`newFloatLexeme` and `newUtf8String` by connecting the byte models to the M1
`Mem`/`Ptr` image with oracle slice provenance.  The additional
pins include the Unicode writer slices and the Fused control slices closed by
`UnicodeSourceContracts` and `FusedControlContracts`.  `FusedCacheContracts`
closes `Fused.findKey`, `Fused.rememberKey` and `Fused.keyCache` over
`KeyCacheState` and the local allocator.  `JsonExtSourceContracts` closes the
`zigolean_json_ext.zig` rows; `FusedExtSourceContracts` records the extern
declaration pin, ABI match and call-site guard for `zigolean_tiny_materialize`
plus the guarded-call contract over `TinyMaterializeOps.Admissible`.  The
`zigolean_tiny_materialize` builder/input wall row is closed and removed by the
complete tiny-builder source semantics, ownership/lifetime obligations and
non-vacuity witnesses in
`BuilderSourceWalls/TinyRunClosure.lean` (`TinyCoreClient` and
`FusedExtSourceContracts` remain as supporting history for the earlier
ABI/call, key-cache begin entry guard, non-empty-frame store invariant, and
keyed ASCII lookup/retain/store contracts).  The builder/input residual feature
census is empty (`BuilderSourceWalls.builderInputWallZ0Features = []`).
-/
import Zjson.MemoryBridge.DictMultiplicity
import Zjson.MemoryBridge.RawPayloadBridge
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.InputBuffer
import Zjson.CPython.Api
import Zjson.CPython.Allocator
import Zjson.CPython.Multiplicity
import Zjson.MemoryBridge.SourceSlices
import Zjson.MemoryBridge.BuilderSourceWalls

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Generic multiplicity-safe helpers -/

/-- Raising an exception whose references are live preserves multiplicity
safety. -/
theorem Invocation.raise_multiSafe {S : Singletons} {s : Invocation} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList → s.heap.live o = true) :
    Invocation.MultiSafe S (s.raise e) := by
  rcases hs with ⟨hwf, _, hown, hbor, hbound⟩
  refine ⟨hwf, ?_, hown, hbor, hbound⟩
  unfold Invocation.raise Invocation.exceptionRefsLive
  cases hv : e.value with
  | none =>
      simp only [Option.toList, List.nil_append] at hlive
      cases ht : e.traceback with
      | none => simp [hv, ht]
      | some t =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨trivial, hlive t (by simp [hv, ht])⟩
  | some v =>
      cases ht : e.traceback with
      | none =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨hlive v (by simp [hv, ht]), trivial⟩
      | some t =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨hlive v (by simp [hv, ht]), hlive t (by simp [hv, ht])⟩

/-- A fresh, childless, dict-empty, non-singleton allocation preserves
multiplicity safety. -/
theorem allocPost_multiSafe {S : Singletons} {s t : Invocation} {k : PyObject}
    {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hpost : AllocPost s k r t)
    (hobj : k.wellFormed) (hch : k.children = []) (hde : k.dictEntries = [])
    (hne : k ≠ .none) (htrue : k ≠ .bool true) (hfalse : k ≠ .bool false) :
    Invocation.MultiSafe S t := by
  obtain ⟨o, hr, hfresh, hown, hborFresh, ht⟩ := hpost
  subst ht
  rcases hs with ⟨hheapWF, herrLive, hownLive, hborInv, hbound⟩
  have hheap : Heap.WellFormed S (s.alloc o k).heap :=
    alloc_wellFormed hheapWF hfresh hown hborFresh hobj hch hde hne htrue hfalse
  have hedge0 : s.heap.edgeCount o = 0 := by
    cases hzero : s.heap.edgeCount o with
    | zero => rfl
    | succ n =>
        exfalso
        have hpos : 0 < s.heap.edgeCount o := by omega
        have hlive := Heap.live_of_edgeCount_pos hheapWF hpos
        unfold Heap.live at hlive
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
        simp at hlive
  refine ⟨hheap, ?_, ?_, ?_, ?_⟩
  · -- exception references remain live
    unfold Invocation.exceptionRefsLive at herrLive ⊢
    rw [show (s.alloc o k).err = s.err from rfl]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at herrLive
        simp only at herrLive
        constructor
        · cases hv : e.value with
          | none => trivial
          | some x =>
              simp only [hv] at herrLive ⊢
              have hxo : x ≠ o := by
                intro h
                have hfalse : s.heap.live x = false := by
                  rw [h]
                  unfold Heap.live
                  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
                  rfl
                rw [hfalse] at herrLive
                simp at herrLive
              rw [Invocation.alloc_live_of_ne hxo]
              exact herrLive.1
        · cases ht' : e.traceback with
          | none => trivial
          | some x =>
              simp only [ht'] at herrLive ⊢
              have hxo : x ≠ o := by
                intro h
                have hfalse : s.heap.live x = false := by
                  rw [h]
                  unfold Heap.live
                  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
                  rfl
                rw [hfalse] at herrLive
                simp at herrLive
              rw [Invocation.alloc_live_of_ne hxo]
              exact herrLive.2
  · -- owned references are live
    unfold Invocation.alloc
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Invocation.alloc_live_self hfresh
    · change (s.alloc o k).heap.live x = true
      rw [Invocation.alloc_live_of_ne (by intro h; rw [h] at hx; exact hown hx)]
      exact List.all_eq_true.mp hownLive x hx
  · -- borrow invariant
    refine ⟨hborInv.1, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro x hx
      have hxo : x ≠ o := by intro h; rw [h] at hx; exact hborFresh hx
      change (s.alloc o k).heap.live x = true
      rw [Invocation.alloc_live_of_ne hxo]
      exact List.all_eq_true.mp hborInv.2.1 x hx
    · unfold Invocation.alloc
      rw [List.all_eq_true]
      intro x hx
      rw [decide_eq_true_eq]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hborFresh
      · exact BorrowInvariant.not_mem_borrowed_of_mem_owned hborInv hx
  · -- multiplicity-aware lower bound
    rw [Invocation.alloc, List.all_append]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      rw [decide_eq_true_eq]
      have hpre := List.all_eq_true.mp hbound e he
      rw [decide_eq_true_eq] at hpre
      have hne' : e.1 ≠ o := by
        intro h
        exact hfresh (h ▸ List.mem_map_of_mem (f := fun c => c.1) he)
      have hmultF : ((o :: s.owned).filter (fun x => decide (x = e.1))).length =
          (s.owned.filter (fun x => decide (x = e.1))).length := by
        have hocc : (o :: s.owned).occurs e.1 = s.owned.occurs e.1 := by
          rw [List.occurs_cons]
          have hne2 : ¬ o = e.1 := fun h => hne' h.symm
          rw [if_neg hne2]
          simp
        simpa [List.occurs] using hocc
      have hrc : (s.alloc o k).referenceCountMulti e.1 = s.referenceCountMulti e.1 := by
        unfold Invocation.referenceCountMulti
        change (s.heap ++
              [(o, ({ obj := k, refcnt := 1, immortal := false } : HeapObject))]).edgeCount e.1 +
            Invocation.multiplicity (s.alloc o k) e.1 =
          s.heap.edgeCount e.1 + Invocation.multiplicity s e.1
        rw [Heap.edgeCount_append_of_children_nil hch e.1]
        have hm : Invocation.multiplicity (s.alloc o k) e.1 =
            Invocation.multiplicity s e.1 := by
          unfold Invocation.multiplicity Invocation.alloc
          exact hmultF
        rw [hm]
      change (s.alloc o k).referenceCountMulti e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true
      rw [hrc]
      exact hpre
    · rw [List.all_eq_true]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      rw [decide_eq_true_eq]
      left
      simp only [Invocation.referenceCountMulti, Invocation.alloc,
        Invocation.multiplicity]
      have hoccF : ((o :: s.owned).filter (fun x => decide (x = o))).length = 1 := by
        have hocc : (o :: s.owned).occurs o = 1 := by
          rw [List.occurs_cons, if_pos rfl]
          have hz : s.owned.occurs o = 0 := List.occurs_eq_zero_of_not_mem hown
          omega
        simpa [List.occurs] using hocc
      rw [Heap.edgeCount_append_of_children_nil hch, hedge0, hoccF]
      omega

/-! ## Exact source-slice text pins -/

/-- The thirty-six pinned source slices, with their exact inclusive line
texts. The `#eval` below reads the working files and fails elaboration on any
mismatch. -/
def builderSourceSliceTexts : List (String × String × Nat × Nat × String) :=
  [ ("retainCached", "python/src/zigolean_dom.zig", 92, 96,
      "pub inline fn retainCached(obj: *PyObject) void {\n    const split: *[2]u32 = @ptrCast(&obj.ob_refcnt);\n    const next = split[0] +% 1;\n    if (next != 0) split[0] = next;\n}")
  , ("newNone", "python/src/zigolean_dom.zig", 970, 973,
      "pub inline fn newNone() Fail!*PyObject {\n    Py_IncRef(&_Py_NoneStruct);\n    return &_Py_NoneStruct;\n}")
  , ("newTrue", "python/src/zigolean_dom.zig", 975, 978,
      "pub inline fn newTrue() Fail!*PyObject {\n    Py_IncRef(&_Py_TrueStruct);\n    return &_Py_TrueStruct;\n}")
  , ("newFalse", "python/src/zigolean_dom.zig", 980, 983,
      "pub inline fn newFalse() Fail!*PyObject {\n    Py_IncRef(&_Py_FalseStruct);\n    return &_Py_FalseStruct;\n}")
  , ("newUnsigned", "python/src/zigolean_dom.zig", 985, 987,
      "pub inline fn newUnsigned(v: u64) Fail!*PyObject {\n    return PyLong_FromUnsignedLongLong(v) orelse error.PyError;\n}")
  , ("newSigned", "python/src/zigolean_dom.zig", 989, 991,
      "pub inline fn newSigned(v: i64) Fail!*PyObject {\n    return PyLong_FromLongLong(v) orelse error.PyError;\n}")
  , ("newFloat", "python/src/zigolean_dom.zig", 993, 995,
      "pub inline fn newFloat(d: f64) Fail!*PyObject {\n    return PyFloat_FromDouble(d) orelse error.PyError;\n}")
  , ("newUtf8String", "python/src/zigolean_dom.zig", 1033, 1035,
      "pub fn newUtf8String(p: [*]const u8, len: usize) Fail!*PyObject {\n    return PyUnicode_FromStringAndSize(p, @intCast(len)) orelse error.PyError;\n}")
  , ("newEmptyList", "python/src/zigolean_dom.zig", 1106, 1108,
      "pub inline fn newEmptyList() Fail!*PyObject {\n    return PyList_New(0) orelse error.PyError;\n}")
  , ("newEmptyDict", "python/src/zigolean_dom.zig", 1110, 1112,
      "pub inline fn newEmptyDict() Fail!*PyObject {\n    return PyDict_New() orelse error.PyError;\n}")
  , ("utf8Step", "python/src/zigolean_dom.zig", 1153, 1157,
      "inline fn utf8Step(p: [*]const u8, i: usize, len: usize) Utf8Step {\n    const sl = utf8SeqLen(p[i]);\n    if (i + sl > len) return .{ .cp = 0, .len = 1 };\n    return .{ .cp = utf8SeqCp(p + i), .len = sl };\n}")
  , ("DocView.deinit", "python/src/zigolean_json_ext.zig", 929, 931,
      "    fn deinit(self: *DocView) void {\n        if (self.buffer) |*b| PyBuffer_Release(b);\n    }")
  , ("utf8StepStrict", "python/src/zigolean_dom.zig", 1162, 1200,
      "pub inline fn utf8StepStrict(p: [*]const u8, i: usize, end: usize) ?Utf8Step {\n    if (i >= end) return null;\n    const c = p[i];\n    if (c < 0x80) return .{ .cp = c, .len = 1 };\n    var need: usize = 0;\n    var lo: u8 = 0x80;\n    var hi: u8 = 0xBF;\n    switch (c) {\n        0xC2...0xDF => need = 2,\n        0xE0 => {\n            need = 3;\n            lo = 0xA0;\n        },\n        0xE1...0xEC => need = 3,\n        0xED => {\n            need = 3;\n            hi = 0x9F;\n        },\n        0xEE...0xEF => need = 3,\n        0xF0 => {\n            need = 4;\n            lo = 0x90;\n        },\n        0xF1...0xF3 => need = 4,\n        0xF4 => {\n            need = 4;\n            hi = 0x8F;\n        },\n        else => return null,\n    }\n    if (i + need > end) return null;\n    const second = p[i + 1];\n    if (second < lo or second > hi) return null;\n    var k: usize = 2;\n    while (k < need) : (k += 1) {\n        if ((p[i + k] & 0xC0) != 0x80) return null;\n    }\n    return .{ .cp = utf8SeqCp(p + i), .len = need };\n}")
  , ("scanUtf8Body", "python/src/zigolean_dom.zig", 1210, 1222,
      "pub inline fn scanUtf8Body(p: [*]const u8, len: usize) Utf8Body {\n    var nchars: usize = 0;\n    var maxchar: u32 = 0;\n    var i: usize = 0;\n    while (i < len) {\n        const step = utf8StepStrict(p, i, len) orelse\n            return .{ .nchars = 0, .maxchar = 0, .ok = false };\n        i += step.len;\n        nchars += 1;\n        if (step.cp > maxchar) maxchar = step.cp;\n    }\n    return .{ .nchars = nchars, .maxchar = maxchar, .ok = true };\n}")
  , ("newListFromRefs", "python/src/zigolean_dom.zig", 1383, 1397,
      "pub inline fn newListFromRefs(items: []const ?*PyObject) Fail!*PyObject {\n    const list = PyList_New(@intCast(items.len)) orelse return error.PyError;\n    if (items.len != 0) {\n        const lp: *PyListObject = @ptrCast(@alignCast(list));\n        if (items.len == 1) {\n            lp.ob_item.?[0] = items[0];\n        } else if (items.len <= 8) {\n            var j: usize = 0;\n            while (j < items.len) : (j += 1) lp.ob_item.?[j] = items[j];\n        } else {\n            @memcpy(lp.ob_item.?[0..items.len], items);\n        }\n    }\n    return list;\n}")
  , ("newDictFromRefs", "python/src/zigolean_dom.zig", 1402, 1430,
      "pub inline fn newDictFromRefs(items: []?*PyObject) Fail!*PyObject {\n    const pairs = items.len / 2;\n    const dict = if (pairs == 0)\n        (PyDict_New() orelse return error.PyError)\n    else\n        (_PyDict_NewPresized(@intCast(pairs)) orelse return error.PyError);\n\n    var p: usize = 0;\n    while (p < pairs) : (p += 1) {\n        const ki = 2 * p;\n        const vi = ki + 1;\n        const kobj = items[ki].?;\n        const vobj = items[vi].?;\n        const hash = objectHashCached(kobj);\n        if (hash == -1) {\n            Py_DecRef(dict);\n            return error.PyError;\n        }\n        if (_PyDict_SetItem_KnownHash(dict, kobj, vobj, hash) != 0) {\n            Py_DecRef(dict);\n            return error.PyError;\n        }\n        release(kobj);\n        items[ki] = null;\n        release(vobj);\n        items[vi] = null;\n    }\n    return dict;\n}")
  , ("release", "python/src/zigolean_dom.zig", 1370, 1374,
      "pub inline fn release(o: *PyObject) void {\n    if (@as(i32, @truncate(o.ob_refcnt)) < 0) return;\n    o.ob_refcnt -= 1;\n    if (o.ob_refcnt == 0) _Py_Dealloc(o);\n}")
  , ("Fused.releaseRange", "python/src/zigolean_dom.zig", 1632, 1640,
      "    fn releaseRange(self: *Fused, start: usize, len: usize) void {\n        var i = start;\n        while (i < start + len) : (i += 1) {\n            if (self.stack[i]) |o| {\n                release(o);\n                self.stack[i] = null;\n            }\n        }\n    }")
  , ("Fused.finishValue", "python/src/zigolean_dom.zig", 1794, 1804,
      "    pub fn finishValue(self: *Fused) Fail!*PyObject {\n        if (self.depth != 0) return error.BadTape;\n        if (self.pending) |e| {\n            self.releaseRange(0, self.stack_len);\n            self.stack_len = 0;\n            return e;\n        }\n        const root = self.root orelse return error.BadTape;\n        self.root = null;\n        return root;\n    }")
  , ("objectHashCached", "python/src/zigolean_dom.zig", 1808, 1812,
      "pub inline fn objectHashCached(o: *PyObject) isize {\n    const s: *const PyASCIIObject = @ptrCast(@alignCast(o));\n    if (s.hash != -1) return s.hash;\n    return PyObject_Hash(o);\n}")
  , ("max_frames", "python/src/zigolean_dom.zig", 109, 109,
      "pub const max_frames = 1024;")
  , ("FusedFrame", "python/src/zigolean_dom.zig", 1448, 1452,
      "const FusedFrame = struct {\n    is_object: bool,\n    start: usize,\n    failed: bool,\n};")
   , ("key_cache_slots", "python/src/zigolean_dom.zig", 1467, 1467,
       "const key_cache_slots = 512;")
   , ("key_cache_max_load", "python/src/zigolean_dom.zig", 1468, 1468,
       "const key_cache_max_load = 384;")
   , ("KeyEntry", "python/src/zigolean_dom.zig", 1482, 1488,
       "const KeyEntry = struct {\n    /// The member name's bytes in the caller's document, which outlives the\n    /// cache.\n    ptr: [*]const u8,\n    len: u32,\n    obj: *PyObject,\n};")
  , ("key_cache_min_document", "python/src/zigolean_dom.zig", 1475, 1475,
      "pub const key_cache_min_document: u64 = 128 * 1024;")
  , ("KeyCache", "python/src/zigolean_dom.zig", 1490, 1497,
      "const KeyCache = struct {\n    slots: [key_cache_slots]?KeyEntry,\n    used: u32 = 0,\n    /// Consecutive misses since the last hit, counted only once the table is\n    /// full.\n    miss_streak: u32 = 0,\n    disabled: bool = false,\n};")
  , ("Fused.init", "python/src/zigolean_dom.zig", 1528, 1533,
      "    pub fn init(doc_len: u64) Fused {\n        return .{\n            .stack = @constCast(&[_]?*PyObject{}),\n            .cache_enabled = doc_len >= key_cache_min_document,\n        };\n    }")
  , ("Fused.cacheUsable", "python/src/zigolean_dom.zig", 1626, 1630,
      "    pub inline fn cacheUsable(self: *const Fused) bool {\n        if (!self.cache_enabled) return false;\n        const cache = self.key_cache orelse return true;\n        return !cache.disabled;\n    }")
  , ("Fused.begin", "python/src/zigolean_dom.zig", 1738, 1746,
      "    inline fn begin(self: *Fused, is_object: bool) Fail!void {\n        if (self.depth == max_frames) return error.BadTape;\n        self.frames[self.depth] = .{\n            .is_object = is_object,\n            .start = self.stack_len,\n            .failed = false,\n        };\n        self.depth += 1;\n    }")
  , ("Fused.beginArray", "python/src/zigolean_dom.zig", 1748, 1750,
      "    pub inline fn beginArray(self: *Fused) Fail!void {\n        return self.begin(false);\n    }")
  , ("Fused.buildList", "python/src/zigolean_dom.zig", 1756, 1758,
      "    inline fn buildList(self: *Fused, start: usize, len: usize) Fail!*PyObject {\n        return newListFromRefs(self.stack[start .. start + len]);\n    }")
  , ("Fused.buildDict", "python/src/zigolean_dom.zig", 1760, 1762,
      "    inline fn buildDict(self: *Fused, start: usize, pairs: usize) Fail!*PyObject {\n        return newDictFromRefs(self.stack[start .. start + 2 * pairs]);\n    }")
  , ("newAsciiString", "python/src/zigolean_dom.zig", 1016, 1031,
      "pub inline fn newAsciiString(p: [*]const u8, len: usize) Fail!*PyObject {\n    const u = PyUnicode_New(@intCast(len), 0x7F) orelse return error.PyError;\n    if (len != 0) {\n        const base: [*]u8 = @ptrCast(u);\n        const data = base + @sizeOf(PyASCIIObject);\n        if (len <= 16) {\n            // A variable-length `@memcpy` is a compiler-rt call even for one\n            // byte; a short copy is cheaper as stores.\n            var k: usize = 0;\n            while (k < len) : (k += 1) data[k] = p[k];\n        } else {\n            @memcpy(data[0..len], p[0..len]);\n        }\n    }\n    return u;\n}")
  , ("newUnicodeKnown", "python/src/zigolean_dom.zig", 1065, 1101,
      "pub fn newUnicodeKnown(p: [*]const u8, byte_len: usize, nchars: usize, maxchar: u32) Fail!*PyObject {\n    const width = unicodeWidth(maxchar);\n    if (width <= 0x7F) return newAsciiString(p, byte_len);\n    const u = PyUnicode_New(@intCast(nchars), width) orelse return error.PyError;\n    if (nchars == 0) return u;\n    const base: [*]u8 = @ptrCast(u);\n    const data = base + @sizeOf(PyCompactUnicodeObject);\n    var i: usize = 0;\n    if (width < 0x100) {\n        var o: usize = 0;\n        while (i < byte_len) {\n            const step = utf8Step(p, i, byte_len);\n            i += step.len;\n            data[o] = @intCast(step.cp & 0xFF);\n            o += 1;\n        }\n    } else if (width < 0x10000) {\n        const units: [*]u16 = @ptrCast(@alignCast(data));\n        var o: usize = 0;\n        while (i < byte_len) {\n            const step = utf8Step(p, i, byte_len);\n            i += step.len;\n            units[o] = @intCast(step.cp & 0xFFFF);\n            o += 1;\n        }\n    } else {\n        const units: [*]u32 = @ptrCast(@alignCast(data));\n        var o: usize = 0;\n        while (i < byte_len) {\n            const step = utf8Step(p, i, byte_len);\n            i += step.len;\n            units[o] = step.cp;\n            o += 1;\n        }\n    }\n    return u;\n}")
  , ("newUnicodeFromCodes", "python/src/zigolean_dom.zig", 1114, 1145,
      "pub inline fn newUnicodeFromCodes(codes: [*]const u32, nchars: usize, maxchar: u32) Fail!*PyObject {\n    const width = unicodeWidth(maxchar);\n    const u = PyUnicode_New(@intCast(nchars), if (width == 0) 0x7F else width) orelse\n        return error.PyError;\n    if (nchars == 0) return u;\n    const base: [*]u8 = @ptrCast(u);\n    if (width <= 0x7F) {\n        const data = base + @sizeOf(PyASCIIObject);\n        var o: usize = 0;\n        while (o < nchars) : (o += 1) data[o] = @intCast(codes[o] & 0x7F);\n    } else if (width < 0x100) {\n        // `PyUnicode_New`'s one-byte kind also covers Latin-1, whose data\n        // begins after the compact header.\n        const data = base + @sizeOf(PyCompactUnicodeObject);\n        var o: usize = 0;\n        while (o < nchars) : (o += 1) data[o] = @intCast(codes[o] & 0xFF);\n    } else if (width < 0x10000) {\n        const units: [*]u16 = @ptrCast(@alignCast(base + @sizeOf(PyCompactUnicodeObject)));\n        var o: usize = 0;\n        while (o < nchars) : (o += 1) units[o] = @intCast(codes[o] & 0xFFFF);\n    } else {\n        const units: [*]u32 = @ptrCast(@alignCast(base + @sizeOf(PyCompactUnicodeObject)));\n        // The decoded code points already have the target width.\n        if (nchars <= 16) {\n            var o: usize = 0;\n            while (o < nchars) : (o += 1) units[o] = codes[o];\n        } else {\n            @memcpy(units[0..nchars], codes[0..nchars]);\n        }\n    }\n    return u;\n}")
  ]

private def joinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ joinLines xs

private def sliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (joinLines seg) else none

#eval do
  for entry in builderSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match sliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Builder source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Builder source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Builder source slice texts: {builderSourceSliceTexts.length} rows, all exact inclusive line texts match"

/-! ## Source-level denotations and memory-safety contracts -/

/-- The `retainCached` model on an invocation and object id. -/
def retainCachedDenotes (s : Invocation) (o : ObjId) : Invocation :=
  s.retainCachedModel o

theorem retainCached_denotation_multiSafe {S : Singletons} {s : Invocation} {o : ObjId}
    (hs : Invocation.MultiSafe S s) (hlive : s.heap.live o = true) :
    Invocation.MultiSafe S (retainCachedDenotes s o) ∧
      (retainCachedDenotes s o).owned.occurs o = s.owned.occurs o + 1 :=
  retainCachedModel_multiSafe hs hlive

/-- The `newNone` denotation: the pinned `None` singleton and the retained
invocation. -/
def newNoneDenotes (S : Singletons) (s : Invocation) : ObjId × Invocation :=
  (S.none, s.retainCachedModel S.none)

theorem newNone_denotation_multiSafe {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) (hlive : s.heap.live S.none = true) :
    Invocation.MultiSafe S (newNoneDenotes S s).2 ∧
      (newNoneDenotes S s).1 = S.none ∧
      (newNoneDenotes S s).2.owned.occurs S.none =
        s.owned.occurs S.none + 1 := by
  have h := retainCachedModel_multiSafe hs hlive
  exact ⟨h.1, rfl, h.2⟩

/-- The `newTrue` denotation: the pinned `True` singleton and the retained
invocation. -/
def newTrueDenotes (S : Singletons) (s : Invocation) : ObjId × Invocation :=
  (S.true, s.retainCachedModel S.true)

theorem newTrue_denotation_multiSafe {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) (hlive : s.heap.live S.true = true) :
    Invocation.MultiSafe S (newTrueDenotes S s).2 ∧
      (newTrueDenotes S s).1 = S.true ∧
      (newTrueDenotes S s).2.owned.occurs S.true =
        s.owned.occurs S.true + 1 := by
  have h := retainCachedModel_multiSafe hs hlive
  exact ⟨h.1, rfl, h.2⟩

/-- The `newFalse` denotation: the pinned `False` singleton and the retained
invocation. -/
def newFalseDenotes (S : Singletons) (s : Invocation) : ObjId × Invocation :=
  (S.false, s.retainCachedModel S.false)

theorem newFalse_denotation_multiSafe {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) (hlive : s.heap.live S.false = true) :
    Invocation.MultiSafe S (newFalseDenotes S s).2 ∧
      (newFalseDenotes S s).1 = S.false ∧
      (newFalseDenotes S s).2.owned.occurs S.false =
        s.owned.occurs S.false + 1 := by
  have h := retainCachedModel_multiSafe hs hlive
  exact ⟨h.1, rfl, h.2⟩

theorem allocPost_multiSafe_shape {S : Singletons} {s t : Invocation}
    {k : PyObject} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hpost : AllocPost s k r t)
    (hobj : k.wellFormed) (hch : k.children = []) (hde : k.dictEntries = [])
    (hne : k ≠ .none) (htrue : k ≠ .bool true) (hfalse : k ≠ .bool false) :
    Invocation.MultiSafe S t ∧
      ∃ o, r = .newRef o ∧ CellIs t o k ∧ t.owned = o :: s.owned := by
  obtain ⟨o, hr, hfresh, hown, hbor, ht⟩ := hpost
  have hmulti := allocPost_multiSafe hs
    (⟨o, hr, hfresh, hown, hbor, ht⟩ : AllocPost s k r t)
    hobj hch hde hne htrue hfalse
  refine ⟨hmulti, o, hr, ?_, ?_⟩
  · refine ⟨{ obj := k, refcnt := 1, immortal := false }, ?_, rfl⟩
    rw [ht]
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp
  · rw [ht]
    rfl

theorem raise_multiSafe_error_contract {S : Singletons} {s t : Invocation}
    {r : ApiResult} {e : PyErr} {cls : PyExcClass} {name : String}
    (hs : Invocation.MultiSafe S s)
    (hr : r = .null) (he : e = ⟨cls, name, none, none⟩)
    (ht : t = s.raise e) :
    Invocation.MultiSafe S t ∧
      (r = .null ∧ ∃ e', e' = ⟨cls, name, none, none⟩ ∧ t = s.raise e') := by
  have hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList →
      s.heap.live o = true := by
    intro o ho
    rw [he] at ho
    simp at ho
  refine ⟨?_, hr, e, he, ht⟩
  rw [ht]
  exact Invocation.raise_multiSafe hs hlive

/-- The `newEmptyList` denotation: success allocates `.list []`; failure raises
the `MemoryError` named `PyList_New`. -/
def newEmptyListDenotes (E : Env) (s : Invocation) (r : ApiResult)
    (t : Invocation) : Prop :=
  (∃ out, (listNew E).postOk s [.num 0] r out t) ∨
    ∃ out e, (listNew E).postErr s [.num 0] r out e t

theorem newEmptyList_denotation_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hden : newEmptyListDenotes E s r t) :
    Invocation.MultiSafe S t ∧
      ((∃ o, r = .newRef o ∧ CellIs t o (.list []) ∧ t.owned = o :: s.owned) ∨
        (r = .null ∧ ∃ e, e = ⟨.memory, "PyList_New", none, none⟩ ∧
          t = s.raise e)) := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold listNew at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨hm, o, hr, hcell, hown⟩ := allocPost_multiSafe_shape hs hpost
      (by decide) rfl rfl (by decide) (by decide) (by decide)
    exact ⟨hm, Or.inl ⟨o, hr, hcell, hown⟩⟩
  · unfold listNew at herr
    obtain ⟨hr, -, he, ht⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact ht
    obtain ⟨hm, hshape⟩ :=
      raise_multiSafe_error_contract (cls := .memory) (name := "PyList_New")
        hs hr he ht'
    exact ⟨hm, Or.inr hshape⟩

/-- The `newEmptyDict` denotation: success allocates `.dict []`; failure raises
the `MemoryError` named `PyDict_New`. -/
def newEmptyDictDenotes (E : Env) (s : Invocation) (r : ApiResult)
    (t : Invocation) : Prop :=
  (∃ out, (dictNew E).postOk s [] r out t) ∨
    ∃ out e, (dictNew E).postErr s [] r out e t

theorem newEmptyDict_denotation_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hden : newEmptyDictDenotes E s r t) :
    Invocation.MultiSafe S t ∧
      ((∃ o, r = .newRef o ∧ CellIs t o (.dict []) ∧ t.owned = o :: s.owned) ∨
        (r = .null ∧ ∃ e, e = ⟨.memory, "PyDict_New", none, none⟩ ∧
          t = s.raise e)) := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold dictNew at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨hm, o, hr, hcell, hown⟩ := allocPost_multiSafe_shape hs hpost
      (by decide) rfl rfl (by decide) (by decide) (by decide)
    exact ⟨hm, Or.inl ⟨o, hr, hcell, hown⟩⟩
  · unfold dictNew at herr
    obtain ⟨hr, -, he, ht⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact ht
    obtain ⟨hm, hshape⟩ :=
      raise_multiSafe_error_contract (cls := .memory) (name := "PyDict_New")
        hs hr he ht'
    exact ⟨hm, Or.inr hshape⟩

/-- The `newUnsigned` denotation over the `PyLong_FromUnsignedLongLong` call. -/
def newUnsignedDenotes (E : Env) (s : Invocation) (v : Int) (r : ApiResult)
    (t : Invocation) : Prop :=
  (∃ out, (longFromUnsigned E).postOk s [.num v] r out t) ∨
    ∃ out e, (longFromUnsigned E).postErr s [.num v] r out e t

theorem newUnsigned_denotation_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {v : Int} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hden : newUnsignedDenotes E s v r t) :
    Invocation.MultiSafe S t ∧
      ((∃ o, r = .newRef o ∧ CellIs t o (.int (PyLong.ofNat v.toNat)) ∧
          t.owned = o :: s.owned) ∨
        (r = .null ∧ ∃ e, e = ⟨.memory, "long", none, none⟩ ∧
          t = s.raise e)) := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold longFromUnsigned at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨hm, o, hr, hcell, hown⟩ := allocPost_multiSafe_shape hs hpost
      (PyLong.ofNat_wellFormed v.toNat) rfl rfl
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    exact ⟨hm, Or.inl ⟨o, hr, hcell, hown⟩⟩
  · unfold longFromUnsigned at herr
    obtain ⟨hr, -, he, ht⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact ht
    obtain ⟨hm, hshape⟩ :=
      raise_multiSafe_error_contract (cls := .memory) (name := "long")
        hs hr he ht'
    exact ⟨hm, Or.inr hshape⟩

/-- The `newSigned` denotation over the `PyLong_FromLongLong` call. -/
def newSignedDenotes (E : Env) (s : Invocation) (v : Int) (r : ApiResult)
    (t : Invocation) : Prop :=
  (∃ out, (longFromLongLong E).postOk s [.num v] r out t) ∨
    ∃ out e, (longFromLongLong E).postErr s [.num v] r out e t

theorem newSigned_denotation_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {v : Int} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hden : newSignedDenotes E s v r t) :
    Invocation.MultiSafe S t ∧
      ((∃ o, r = .newRef o ∧ CellIs t o (.int (PyLong.ofInt v)) ∧
          t.owned = o :: s.owned) ∨
        (r = .null ∧ ∃ e, e = ⟨.memory, "long", none, none⟩ ∧
          t = s.raise e)) := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold longFromLongLong at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨hm, o, hr, hcell, hown⟩ := allocPost_multiSafe_shape hs hpost
      (PyLong.ofInt_wellFormed v) rfl rfl
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    exact ⟨hm, Or.inl ⟨o, hr, hcell, hown⟩⟩
  · unfold longFromLongLong at herr
    obtain ⟨hr, -, he, ht⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact ht
    obtain ⟨hm, hshape⟩ :=
      raise_multiSafe_error_contract (cls := .memory) (name := "long")
        hs hr he ht'
    exact ⟨hm, Or.inr hshape⟩

/-- The `newFloat` denotation over the `PyFloat_FromDouble` call. -/
def newFloatDenotes (E : Env) (s : Invocation) (v : Int) (r : ApiResult)
    (t : Invocation) : Prop :=
  (∃ out, (floatFromDouble E).postOk s [.num v] r out t) ∨
    ∃ out e, (floatFromDouble E).postErr s [.num v] r out e t

theorem newFloat_denotation_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {v : Int} {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hden : newFloatDenotes E s v r t) :
    Invocation.MultiSafe S t ∧
      ((∃ o, r = .newRef o ∧
          CellIs t o (.float (Float.ofBits (UInt64.ofNat v.toNat))) ∧
          t.owned = o :: s.owned) ∨
        (r = .null ∧ ∃ e, e = ⟨.memory, "float", none, none⟩ ∧
          t = s.raise e)) := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold floatFromDouble at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨hm, o, hr, hcell, hown⟩ := allocPost_multiSafe_shape hs hpost
      rfl rfl rfl
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    exact ⟨hm, Or.inl ⟨o, hr, hcell, hown⟩⟩
  · unfold floatFromDouble at herr
    obtain ⟨hr, -, he, ht⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact ht
    obtain ⟨hm, hshape⟩ :=
      raise_multiSafe_error_contract (cls := .memory) (name := "float")
        hs hr he ht'
    exact ⟨hm, Or.inr hshape⟩

/-- The `newUtf8String` denotation over `PyUnicode_FromStringAndSize`. -/
def newUtf8StringDenotes (E : Env) (s : Invocation) (p n : Int)
    (r : ApiResult) (t : Invocation) : Prop :=
  (∃ out, (unicodeFromStringAndSize E).postOk s [.num p, .num n] r out t) ∨
    ∃ out e, (unicodeFromStringAndSize E).postErr s [.num p, .num n] r out e t

theorem newUtf8String_denotation_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {p n : Int} {r : ApiResult}
    (hs : Invocation.MultiSafe S s)
    (hden : newUtf8StringDenotes E s p n r t)
    (hfresh : ∀ o, r = .newRef o → o ∉ s.heap.objects ∧ o ∉ s.owned ∧ o ∉ s.borrowed) :
    Invocation.MultiSafe S t ∧
      ((∃ o st, r = .newRef o ∧ st.wellFormed ∧ st.scalarOnly ∧
          t = s.alloc o (.str st)) ∨
        (r = .null ∧ ∃ e, e = ⟨.value, "decode", none, none⟩ ∧
          t = s.raise e)) := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold unicodeFromStringAndSize at hok
    obtain ⟨o, st, hr, hlen, hwf, hscalar, ht⟩ := hok
    obtain ⟨hf1, hf2, hf3⟩ := hfresh o hr
    have hpost : AllocPost s (.str st) r t :=
      ⟨o, hr, hf1, hf2, hf3, ht⟩
    have hm := allocPost_multiSafe hs hpost hwf rfl rfl
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    exact ⟨hm, Or.inl ⟨o, st, hr, hwf, hscalar, ht⟩⟩
  · unfold unicodeFromStringAndSize at herr
    obtain ⟨hr, -, he, ht⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact ht
    obtain ⟨hm, hshape⟩ :=
      raise_multiSafe_error_contract (cls := .value) (name := "decode")
        hs hr he ht'
    exact ⟨hm, Or.inr hshape⟩

/-- The `DocView.deinit` contract: a buffer-free view leaves memory unchanged;
a buffered view discharges exactly one borrow on the token's live cell. -/
theorem docViewDeinit_contract {ops : InputOps} (hops : ops.Admissible)
    (view : DocView) (m : Mem)
    (htok : ∀ tok, view.buffer = some tok →
      ∃ c : Cell, m.cells tok.prov.id = some c ∧ c.gen = tok.prov.gen ∧
        c.borrows ≠ 0) :
    match view.buffer with
    | none => docViewDeinit ops view m = some m
    | some tok =>
        ∃ m' : Mem, docViewDeinit ops view m = some m' ∧
          ∃ c : Cell, m.cells tok.prov.id = some c ∧ c.gen = tok.prov.gen ∧
            c.borrows ≠ 0 ∧ m' = m.setCell tok.prov.id (subBorrow c) := by
  cases hb : view.buffer with
  | none =>
      simp [docViewDeinit, hb]
  | some tok =>
      obtain ⟨c, hcell, hgen, hbor⟩ := htok tok hb
      obtain ⟨m', hrel⟩ := hops.2.2.2.2.2.2 m tok c hcell hgen hbor
      obtain ⟨cr, hcr, hgenr, hbrr, hm'⟩ :=
        hops.2.2.2.2.2.1 m tok m' hrel
      rw [hcell] at hcr
      have hcr_eq : cr = c := (Option.some.inj hcr).symm
      rw [hcr_eq] at hm'
      refine ⟨m', ?_, c, hcell, hgen, hbor, hm'⟩
      simp only [docViewDeinit, hb]
      exact hrel

/-! ## `utf8Step`: pure denotation and span read safety -/

/-- The source `utf8SeqLen` on a lead byte. -/
def utf8SeqLenStepNat (c : UInt8) : Nat :=
  if c < 0x80 then 1
  else if c < 0xE0 then 2
  else if c < 0xF0 then 3
  else 4

/-- The source `utf8SeqCp` on a byte getter, reading byte `k` relative to the
sequence start only in the branch that needs it. -/
def utf8SeqCpStepNat (get : Nat → UInt8) : Nat :=
  if get 0 < 0x80 then (get 0).toNat
  else if get 0 < 0xE0 then
    Nat.lor (Nat.shiftLeft (Nat.land (get 0).toNat 0x1F) 6)
      (Nat.land (get 1).toNat 0x3F)
  else if get 0 < 0xF0 then
    Nat.lor
      (Nat.lor
        (Nat.shiftLeft (Nat.land (get 0).toNat 0x0F) 12)
        (Nat.shiftLeft (Nat.land (get 1).toNat 0x3F) 6))
      (Nat.land (get 2).toNat 0x3F)
  else
    Nat.lor
      (Nat.lor
        (Nat.lor
          (Nat.shiftLeft (Nat.land (get 0).toNat 0x07) 18)
          (Nat.shiftLeft (Nat.land (get 1).toNat 0x3F) 12))
        (Nat.shiftLeft (Nat.land (get 2).toNat 0x3F) 6))
      (Nat.land (get 3).toNat 0x3F)

/-- The pure `utf8Step` denotation: compute the sequence length from byte `i`,
reject a sequence crossing `len`, otherwise decode the code point.  The
returned pair is `(cp, len)`. -/
def utf8StepDenote (get : Nat → UInt8) (i len : Nat) : Nat × Nat :=
  let sl := utf8SeqLenStepNat (get i)
  if i + sl > len then (0, 1)
  else (utf8SeqCpStepNat (fun k => get (i + k)), sl)

/-- Byte `k` of the span named by `p` in `m`. -/
def utf8MemByte (p : Ptr) (m : Mem) (k : Nat) : UInt8 :=
  match m.cells p.prov.id with
  | none => 0
  | some c => c.bytes (p.offset + k * p.width)

/-- Memory-safety contract for `utf8Step`: with `i < len` and every byte up to
`len` readable, once `sl` is computed from byte `i` and `i + sl ≤ len`, the
only byte positions inspected are `i + k` for `k < sl`, and each stays within
`len` and is readable; the in-bounds branch returns the decoded code point and
`sl`. -/
theorem utf8Step_contract {p : Ptr} {m : Mem} {i len : Nat}
    (hi : i < len)
    (hread : ∀ k, k < len → p.Readable m k)
    (hsl : i + utf8SeqLenStepNat (utf8MemByte p m i) ≤ len) :
    (∀ k, k < utf8SeqLenStepNat (utf8MemByte p m i) →
      i + k < len ∧ p.Readable m (i + k)) ∧
    utf8StepDenote (utf8MemByte p m) i len =
      (utf8SeqCpStepNat (fun k => utf8MemByte p m (i + k)),
       utf8SeqLenStepNat (utf8MemByte p m i)) := by
  have hsl' : i + utf8SeqLenStepNat (utf8MemByte p m i) ≤ len := hsl
  refine ⟨?_, ?_⟩
  · intro k hk
    have hlt : i + k < len := by omega
    exact ⟨hlt, hread (i + k) hlt⟩
  · have hbound : ¬ i + utf8SeqLenStepNat (utf8MemByte p m i) > len := by omega
    simp only [utf8StepDenote]
    rw [if_neg hbound]

/-- The crossing branch of `utf8Step`: with `i < len` only the lead byte
`p[i]` is read, and the result is the source placeholder `{cp = 0, len = 1}`. -/
theorem utf8Step_crossing_no_tail {p : Ptr} {m : Mem} {i len : Nat}
    (hi : i < len)
    (hread : ∀ k, k < len → p.Readable m k)
    (hcross : i + utf8SeqLenStepNat (utf8MemByte p m i) > len) :
    p.Readable m i ∧ utf8StepDenote (utf8MemByte p m) i len = (0, 1) := by
  refine ⟨hread i hi, ?_⟩
  unfold utf8StepDenote
  simp [hcross]

theorem witness_utf8Step_ascii :
    let get : Nat → UInt8 := fun _ => 0x41
    utf8SeqLenStepNat (get 0) = 1 ∧ utf8SeqCpStepNat get = 0x41 := by
  decide

/-! ## Non-vacuity witnesses -/

theorem witness_newNone_denotation :
    Invocation.MultiSafe sampleSingletons (newNoneDenotes sampleSingletons sampleInvocation).2 ∧
      (newNoneDenotes sampleSingletons sampleInvocation).1 = sampleSingletons.none ∧
      (newNoneDenotes sampleSingletons sampleInvocation).2.owned.occurs
        sampleSingletons.none =
        sampleInvocation.owned.occurs sampleSingletons.none + 1 := by
  have hsafe : Invocation.Safe sampleSingletons sampleInvocation := by decide
  have hlive : sampleInvocation.heap.live sampleSingletons.none = true := by decide
  exact newNone_denotation_multiSafe hsafe.toMultiSafe hlive

theorem witness_newEmptyList_post (E : Env) :
    newEmptyListDenotes E sampleInvocation (.newRef 9)
      (sampleInvocation.alloc 9 (.list [])) := by
  left
  refine ⟨[], ?_⟩
  unfold listNew
  exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩

theorem witness_newEmptyList_denotation {S : Singletons} {E : Env}
    (hs : Invocation.MultiSafe S sampleInvocation) :
    Invocation.MultiSafe S (sampleInvocation.alloc 9 (.list [])) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.list [])) o (.list []) ∧
        (sampleInvocation.alloc 9 (.list [])).owned = o :: sampleInvocation.owned := by
  have h := newEmptyList_denotation_multiSafe hs (witness_newEmptyList_post E)
  rcases h.2 with hok | hfail
  · exact ⟨h.1, hok⟩
  · rcases hfail with ⟨hr, e, he, _⟩
    cases hr

theorem witness_newEmptyDict_post (E : Env) :
    newEmptyDictDenotes E sampleInvocation (.newRef 9)
      (sampleInvocation.alloc 9 (.dict [])) := by
  left
  refine ⟨[], ?_⟩
  unfold dictNew
  exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩

theorem witness_newUnsigned_denotation {S : Singletons} {E : Env}
    (hs : Invocation.MultiSafe S sampleInvocation) :
    Invocation.MultiSafe S (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) o
          (.int (PyLong.ofNat 0)) ∧
        (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))).owned =
          o :: sampleInvocation.owned := by
  have hden : newUnsignedDenotes E sampleInvocation 0 (.newRef 9)
      (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) := by
    left
    refine ⟨[], ?_⟩
    unfold longFromUnsigned
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have h := newUnsigned_denotation_multiSafe hs hden
  rcases h.2 with hok | hfail
  · exact ⟨h.1, hok⟩
  · rcases hfail with ⟨hr, e, he, _⟩
    cases hr

theorem witness_newSigned_denotation {S : Singletons} {E : Env}
    (hs : Invocation.MultiSafe S sampleInvocation) :
    Invocation.MultiSafe S (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))) o
          (.int (PyLong.ofInt 0)) ∧
        (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))).owned =
          o :: sampleInvocation.owned := by
  have hden : newSignedDenotes E sampleInvocation 0 (.newRef 9)
      (sampleInvocation.alloc 9 (.int (PyLong.ofInt 0))) := by
    left
    refine ⟨[], ?_⟩
    unfold longFromLongLong
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have h := newSigned_denotation_multiSafe hs hden
  rcases h.2 with hok | hfail
  · exact ⟨h.1, hok⟩
  · rcases hfail with ⟨hr, e, he, _⟩
    cases hr

theorem witness_newFloat_denotation {S : Singletons} {E : Env}
    (hs : Invocation.MultiSafe S sampleInvocation) :
    Invocation.MultiSafe S
        (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))) ∧
      ∃ o, (ApiResult.newRef 9) = .newRef o ∧
        CellIs (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))) o
          (.float (Float.ofBits (UInt64.ofNat 0))) ∧
        (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))).owned =
          o :: sampleInvocation.owned := by
  have hden : newFloatDenotes E sampleInvocation 0 (.newRef 9)
      (sampleInvocation.alloc 9 (.float (Float.ofBits (UInt64.ofNat 0)))) := by
    left
    refine ⟨[], ?_⟩
    unfold floatFromDouble
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have h := newFloat_denotation_multiSafe hs hden
  rcases h.2 with hok | hfail
  · exact ⟨h.1, hok⟩
  · rcases hfail with ⟨hr, e, he, _⟩
    cases hr

theorem witness_newUtf8String_denotation {S : Singletons} {E : Env}
    (hs : Invocation.MultiSafe S sampleInvocation) :
    Invocation.MultiSafe S
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) ∧
      ∃ o st, (ApiResult.newRef 9) = .newRef o ∧ st.wellFormed ∧
        st.scalarOnly ∧
        sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩) =
          sampleInvocation.alloc o (.str st) := by
  have hden : newUtf8StringDenotes E sampleInvocation 1 0 (.newRef 9)
      (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) := by
    left
    refine ⟨[], ?_⟩
    unfold unicodeFromStringAndSize
    refine ⟨9, ⟨.ascii, []⟩, rfl, ?_, ?_, ?_, rfl⟩
    · decide
    · decide
    · decide
  have hfresh : ∀ o, (ApiResult.newRef 9) = .newRef o →
      o ∉ sampleInvocation.heap.objects ∧ o ∉ sampleInvocation.owned ∧
        o ∉ sampleInvocation.borrowed := by
    intro o hro
    injection hro with h
    subst h
    exact ⟨by decide, by decide, by decide⟩
  have h := newUtf8String_denotation_multiSafe hs hden hfresh
  rcases h.2 with hok | hfail
  · rcases hok with ⟨o, st, hr, hwf, hscalar, ht⟩
    exact ⟨h.1, o, st, hr, hwf, hscalar, ht⟩
  · rcases hfail with ⟨hr, e, he, _⟩
    cases hr

/-! ## Residual Z0 feature walls

The `zigolean_tiny_materialize` builder/input wall row is closed and removed by
the complete tiny-builder source semantics, ownership/lifetime obligations and
non-vacuity witnesses in `BuilderSourceWalls/TinyRunClosure.lean`.  The
builder/input residual feature census is empty
(`BuilderSourceWalls.builderInputWallZ0Features = []`).  The earlier ABI/call
contracts (`FusedExtSourceContracts`) and key-cache begin, non-empty-frame
store, and keyed ASCII lookup/retain/store contracts (`TinyCoreClient`) remain
as supporting history.  This module keeps only the source-level semantic
contracts above, while `RefcountLane` carries the refcount-lane closures,
`FusedCacheContracts` and `KeyCacheClosure` carry the key-cache closures,
`JsonExtSourceContracts` carries the JSON-extension closures, and
`FusedExtSourceContracts` carries the tiny-materialize extern pin, ABI match,
call guard, and guarded-call contract.
-/

/-! ## Axiom census -/

#print axioms Invocation.raise_multiSafe
#print axioms allocPost_multiSafe
#print axioms builderSourceSliceTexts
#print axioms Zjson.MemoryBridge.closedBuilderSourceWalls_count
#print axioms Zjson.MemoryBridge.closedBuilderCacheWalls_count
#print axioms retainCachedDenotes
#print axioms retainCached_denotation_multiSafe
#print axioms newNoneDenotes
#print axioms newNone_denotation_multiSafe
#print axioms newTrueDenotes
#print axioms newTrue_denotation_multiSafe
#print axioms newFalseDenotes
#print axioms newFalse_denotation_multiSafe
#print axioms allocPost_multiSafe_shape
#print axioms raise_multiSafe_error_contract
#print axioms newEmptyListDenotes
#print axioms newEmptyList_denotation_multiSafe
#print axioms newEmptyDictDenotes
#print axioms newEmptyDict_denotation_multiSafe
#print axioms newUnsignedDenotes
#print axioms newUnsigned_denotation_multiSafe
#print axioms newSignedDenotes
#print axioms newSigned_denotation_multiSafe
#print axioms newFloatDenotes
#print axioms newFloat_denotation_multiSafe
#print axioms newUtf8StringDenotes
#print axioms newUtf8String_denotation_multiSafe
#print axioms docViewDeinit_contract
#print axioms utf8SeqLenStepNat
#print axioms utf8SeqCpStepNat
#print axioms utf8StepDenote
#print axioms utf8MemByte
#print axioms utf8Step_contract
#print axioms utf8Step_crossing_no_tail
#print axioms witness_utf8Step_ascii
#print axioms witness_newNone_denotation
#print axioms witness_newEmptyList_post
#print axioms witness_newEmptyList_denotation
#print axioms witness_newEmptyDict_post
#print axioms witness_newUnsigned_denotation
#print axioms witness_newSigned_denotation
#print axioms witness_newFloat_denotation
#print axioms witness_newUtf8String_denotation

end Zjson.MemoryBridge
