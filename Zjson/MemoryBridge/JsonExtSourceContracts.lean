/-
Source-level denotations and memory/reference/ownership contracts for the
`python/src/zigolean_json_ext.zig` builder/input wall rows:

* `Py_buffer` (`zigolean_json_ext.zig:60-76`),
* `raiseFusedFailure` (`904-911`), with `reasonName`/`raiseNamed`/`raiseParseFailure`
  (`367-404`, `389-393`) and the `sink.Outcome` fields/constants
  (`zigolean_sink.zig:250-254`, `749-751`),
* `isSubtype` (`938-941`),
* `docView` (`945-1020`, already hash-pinned in `SourceSlices`),
* `fusedLoads` (`1028-1052`, already hash-pinned in `SourceSlices`), and
* the `zigolean_fused_materialize` extern declaration (`1227-1231`), with its
  hidden export in `python/src/zigolean_fused_ext.zig:1577-1598`.

The module pins the exact source slices at elaboration time, derives the
`Py_buffer` C ABI aggregate layout from the field types and alignment, models
the `raiseFusedFailure` status switch and `PyErr_*` effects, models `isSubtype`'s
optional field read, alignment cast, exact-match short circuit and extern
fallback, and gives the `docView`/`fusedLoads` source branch denotations their
memory, borrow/release and ownership obligations over `InputBuffer` and
`ShippedFaultFreedom`.
-/
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.ShippedFaultFreedom
import Zjson.MemoryBridge.SourceSlices
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source-slice pins -/

/-- Exact inclusive line texts for the `zigolean_json_ext.zig` / `zigolean_sink.zig`
slices closed by this module. -/
def jsonExtSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("Py_buffer", "python/src/zigolean_json_ext.zig", 60, 72,
      "const Py_buffer = extern struct {\n    buf: ?*anyopaque,\n    obj: ?*PyObject,\n    len: isize,\n    itemsize: isize,\n    readonly: c_int,\n    ndim: c_int,\n    format: ?[*:0]u8,\n    shape: ?[*]isize,\n    strides: ?[*]isize,\n    suboffsets: ?[*]isize,\n    internal: ?*anyopaque,\n};")
  , ("Py_buffer_size_check", "python/src/zigolean_json_ext.zig", 74, 76,
      "comptime {\n    if (@sizeOf(Py_buffer) != 80) @compileError(\"Py_buffer layout\");\n}")
  , ("reasonName", "python/src/zigolean_json_ext.zig", 367, 387,
      "fn reasonName(reason: u64) [*:0]const u8 {\n    return switch (reason) {\n        1 => \"unexpected_end\",\n        2 => \"unexpected_byte\",\n        3 => \"bad_literal\",\n        4 => \"bad_number\",\n        5 => \"unterminated_string\",\n        6 => \"bad_escape\",\n        7 => \"bad_utf8\",\n        8 => \"unpaired_surrogate\",\n        9 => \"noncharacter\",\n        10 => \"control_character\",\n        11 => \"expected_colon\",\n        12 => \"expected_comma\",\n        13 => \"expected_close_bracket\",\n        14 => \"expected_close_brace\",\n        15 => \"trailing_data\",\n        16 => \"byte_order_mark\",\n        else => \"invalid_json\",\n    };\n}")
  , ("raiseNamed", "python/src/zigolean_json_ext.zig", 389, 393,
      "fn raiseNamed(name: [*:0]const u8, offset: u64) void {\n    var buf: [96]u8 = undefined;\n    const msg = std.fmt.bufPrintSentinel(&buf, \"{s} at byte {d}\", .{ name, offset }, 0) catch \"invalid json\";\n    PyErr_SetString(decode_error, msg.ptr);\n}")
  , ("raiseParseFailure", "python/src/zigolean_json_ext.zig", 395, 404,
      "fn raiseParseFailure(out: ParseResult) void {\n    switch (out.status) {\n        status_invalid => raiseNamed(reasonName(out.reason), out.offset),\n        status_input_too_long => raiseNamed(\"input_too_long\", out.offset),\n        status_depth_exceeded => raiseNamed(\"depth_exceeded\", out.offset),\n        status_out_of_capacity => raiseNamed(\"out_of_capacity\", out.offset),\n        status_no_memory => _ = PyErr_NoMemory(),\n        else => raiseNamed(\"internal_status\", out.offset),\n    }\n}")
  , ("raiseFusedFailure", "python/src/zigolean_json_ext.zig", 904, 911,
      "fn raiseFusedFailure(out: *sink.Outcome) void {\n    switch (out.status) {\n        sink.fail_py_error => {},\n        sink.fail_no_memory => _ = PyErr_NoMemory(),\n        sink.fail_bad_tape => PyErr_SetString(PyExc_ValueError, \"invalid tape\"),\n        else => raiseParseFailure(.{ .status = out.status, .reason = out.reason, .offset = out.offset, .count = 0, .recs = null }),\n    }\n}")
  , ("isSubtype", "python/src/zigolean_json_ext.zig", 938, 941,
      "fn isSubtype(obj: *PyObject, t: *PyTypeObject) bool {\n    const ty: *PyTypeObject = @ptrCast(@alignCast(obj.ob_type orelse return false));\n    return ty == t or PyType_IsSubtype(ty, t) != 0;\n}")
  , ("zigolean_fused_materialize", "python/src/zigolean_json_ext.zig", 1227, 1231,
      "extern fn zigolean_fused_materialize(\n    doc: [*]const u8,\n    n: u64,\n    out: *sink.Outcome,\n) ?*PyObject;")
  , ("sink.Outcome", "python/src/zigolean_sink.zig", 250, 254,
      "pub const Outcome = extern struct {\n    status: u64,\n    reason: u64,\n    offset: u64,\n};")
  , ("sink.fail_constants", "python/src/zigolean_sink.zig", 749, 751,
      "pub const fail_no_memory: u64 = 100;\npub const fail_bad_tape: u64 = 101;\npub const fail_py_error: u64 = 102;")
  , ("json_ext.status_constants", "python/src/zigolean_json_ext.zig", 310, 315,
      "const status_ok: u64 = 0;\nconst status_invalid: u64 = 1;\nconst status_input_too_long: u64 = 2;\nconst status_depth_exceeded: u64 = 3;\nconst status_out_of_capacity: u64 = 4;\nconst status_no_memory: u64 = 5;")
  , ("materialize_and_export", "python/src/zigolean_fused_ext.zig", 1577, 1598,
      "fn materialize(doc: [*]const u8, n: u64, out: *sink.Outcome) callconv(.c) ?*PyObject {\n    return materializeInner(doc, n, out) catch |e| {\n        out.status = switch (e) {\n            error.NoMemory => sink.fail_no_memory,\n            error.BadTape => sink.fail_bad_tape,\n            error.PyError => sink.fail_py_error,\n        };\n        out.reason = 0;\n        out.offset = 0;\n        return null;\n    };\n}\n\ncomptime {\n    // Hidden: the extension links the call statically, and the symbol stays out\n    // of the dynamic table so the retained module's PLT layout is unchanged.\n    @export(&materialize, .{\n        .name = \"zigolean_fused_materialize\",\n        .linkage = .strong,\n        .visibility = .hidden,\n    });\n}")
  ]

private def jsonExtJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ jsonExtJoinLines xs

private def jsonExtSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (jsonExtJoinLines seg) else none

#eval do
  for entry in jsonExtSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match jsonExtSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Json ext source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Json ext source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Json ext source slice texts: {jsonExtSourceSliceTexts.length} rows, all exact inclusive line texts match"

-- `docView` and `fusedLoads` keep their exact SHA-256 pins in `SourceSlices`
-- (945-1020 `563f...`, 1028-1052 `c0c2...`).  Verify those manifest rows and
-- their working-file anchors here so this module's closure depends on the same
-- pinned bytes.
#eval do
  let docOk := sourceSlices.any (fun s =>
    s.path == "python/src/zigolean_json_ext.zig" && s.symbol == "docView" &&
      s.startLine == 945 && s.endLine == 1020 &&
      s.sliceSha256 == "563fcca5f74df4debc6a521a2bc8cbcb6a632ba3710d4dc08ff6ee84f6b8b575")
  let fusedOk := sourceSlices.any (fun s =>
    s.path == "python/src/zigolean_json_ext.zig" && s.symbol == "fusedLoads" &&
      s.startLine == 1028 && s.endLine == 1052 &&
      s.sliceSha256 == "c0c2bc9696969b2e890bd7bfa24b4f0f94da4b7767fb5dd1105eedeac20fe2d7")
  if !docOk || !fusedOk then
    throw (IO.userError "Json ext docView/fusedLoads SourceSlices pin missing or changed")
  let src ← IO.FS.readFile "python/src/zigolean_json_ext.zig"
  let lines := src.splitOn "\n"
  let docAnchor := lines[945 - 1]?.getD ""
  let fusedAnchor := lines[1028 - 1]?.getD ""
  if (docAnchor.splitOn "inline fn docView(").length ≤ 1 then
    throw (IO.userError "docView anchor shifted")
  if (fusedAnchor.splitOn "inline fn fusedLoads(").length ≤ 1 then
    throw (IO.userError "fusedLoads anchor shifted")
  IO.println "Json ext SourceSlices docView/fusedLoads pins and anchors: exact"

/-! ## `Py_buffer`: derived aggregate layout and field reads -/

/-- The eleven fields of the source `extern struct Py_buffer`, in declaration
order. -/
inductive PyBufferField where
  | buf
  | obj
  | len
  | itemsize
  | readonly
  | ndim
  | format
  | shape
  | strides
  | suboffsets
  | internal
deriving DecidableEq, Repr

/-- Byte width of a `Py_buffer` field under the pinned x86-64 C ABI. -/
def PyBufferField.size : PyBufferField → Nat
  | .readonly => 4
  | .ndim => 4
  | _ => 8

/-- Alignment of a `Py_buffer` field under the pinned x86-64 C ABI. -/
def PyBufferField.align : PyBufferField → Nat
  | .readonly => 4
  | .ndim => 4
  | _ => 8

/-- Round `n` up to a multiple of `a`. -/
def alignUpNat (n a : Nat) : Nat := ((n + a - 1) / a) * a

/-- Lay out a field sequence in declaration order, giving each field's byte
offset and the final struct size. -/
def layoutPyBufferAux : List PyBufferField → Nat →
    List (PyBufferField × Nat) × Nat
  | [], cur => ([], cur)
  | f :: rest, cur =>
      let off := alignUpNat cur f.align
      let out := layoutPyBufferAux rest (off + f.size)
      ((f, off) :: out.1, out.2)

/-- The source declaration's field sequence. -/
def pyBufferFields : List PyBufferField :=
  [.buf, .obj, .len, .itemsize, .readonly, .ndim, .format, .shape,
    .strides, .suboffsets, .internal]

/-- The explicit `Py_buffer` layout record used by the extension's reads. -/
structure PyBufferLayout where
  bufOffset : Nat := 0
  objOffset : Nat := 8
  lenOffset : Nat := 16
  itemsizeOffset : Nat := 24
  readonlyOffset : Nat := 32
  ndimOffset : Nat := 36
  formatOffset : Nat := 40
  shapeOffset : Nat := 48
  stridesOffset : Nat := 56
  suboffsetsOffset : Nat := 64
  internalOffset : Nat := 72
  structSize : Nat := 80
  maxAlign : Nat := 8
deriving Repr, DecidableEq

@[reducible] def PyBufferLayout.Assumptions (L : PyBufferLayout) : Prop :=
  L.bufOffset = 0 ∧ L.objOffset = 8 ∧ L.lenOffset = 16 ∧
  L.itemsizeOffset = 24 ∧ L.readonlyOffset = 32 ∧ L.ndimOffset = 36 ∧
  L.formatOffset = 40 ∧ L.shapeOffset = 48 ∧ L.stridesOffset = 56 ∧
  L.suboffsetsOffset = 64 ∧ L.internalOffset = 72 ∧
  L.structSize = 80 ∧ L.maxAlign = 8

/-- The pinned CPython 3.12 x86-64 `Py_buffer` layout. -/
def PyBufferLayout.pinned : PyBufferLayout := {}

theorem PyBufferLayout.pinned_assumptions :
    PyBufferLayout.pinned.Assumptions := by decide

/-- The layout derived from the source field declaration under the pinned
x86-64 C ABI (`?*anyopaque`/`?*PyObject`/`?[*]…` and `isize` are 8 bytes at
alignment 8; `c_int` is 4 bytes at alignment 4) equals the pinned layout, and
the comptime `@sizeOf(Py_buffer) == 80` guard matches. -/
theorem py_buffer_layout_contract :
    (layoutPyBufferAux pyBufferFields 0).1 =
      [ (.buf, 0), (.obj, 8), (.len, 16), (.itemsize, 24),
        (.readonly, 32), (.ndim, 36), (.format, 40), (.shape, 48),
        (.strides, 56), (.suboffsets, 64), (.internal, 72) ] ∧
    (layoutPyBufferAux pyBufferFields 0).2 = 80 ∧
    (layoutPyBufferAux pyBufferFields 0).2 =
      PyBufferLayout.pinned.structSize ∧
    PyBufferLayout.pinned.Assumptions ∧
    PyBufferLayout.pinned.bufOffset = 0 ∧
    PyBufferLayout.pinned.lenOffset = 16 ∧
    PyBufferLayout.pinned.objOffset = 8 ∧
    PyBufferLayout.pinned.internalOffset + 8 = PyBufferLayout.pinned.structSize := by
  decide

/-- A `Py_buffer` value's fields as the extension reads or supplies them. -/
structure PyBuffer where
  buf : Option Ptr
  obj : Option Ptr
  len : Int
  itemsize : Int
  readonly : Int
  ndim : Int
  format : Option Ptr
  shape : Option Ptr
  strides : Option Ptr
  suboffsets : Option Ptr
  internal : Option Ptr
deriving Repr, DecidableEq

/-- `std.mem.zeroes(Py_buffer)` before `PyObject_GetBuffer`: every pointer field
is null and every integer field is zero. -/
def PyBuffer.zero : PyBuffer :=
  { buf := none, obj := none, len := 0, itemsize := 0, readonly := 0,
    ndim := 0, format := none, shape := none, strides := none,
    suboffsets := none, internal := none }

/-- A successful buffer acquisition populates the two fields the extension
reads (`buf` at offset 0, `len` at offset 16). -/
def PyBuffer.ofAcquire (o : Ptr) (acq : BufferAcquire) : PyBuffer :=
  { PyBuffer.zero with buf := some acq.ptr, obj := some o, len := acq.len }

theorem PyBuffer.zero_fields :
    PyBuffer.zero.buf = none ∧ PyBuffer.zero.obj = none ∧
    PyBuffer.zero.len = 0 ∧ PyBuffer.zero.itemsize = 0 ∧
    PyBuffer.zero.readonly = 0 ∧ PyBuffer.zero.ndim = 0 ∧
    PyBuffer.zero.format = none ∧ PyBuffer.zero.shape = none ∧
    PyBuffer.zero.strides = none ∧ PyBuffer.zero.suboffsets = none ∧
    PyBuffer.zero.internal = none := by decide

theorem PyBuffer.ofAcquire_fields (o : Ptr) (acq : BufferAcquire) :
    (PyBuffer.ofAcquire o acq).buf = some acq.ptr ∧
    (PyBuffer.ofAcquire o acq).obj = some o ∧
    (PyBuffer.ofAcquire o acq).len = acq.len := by
  simp [PyBuffer.ofAcquire]

/-- The source `if (len < 0)` refusal and `@intCast(len)` conversion: on a
non-negative `isize`, the `usize` cast keeps the length; zero length selects the
static empty byte, and positive length unwraps the acquired `buf` pointer. -/
theorem py_buffer_length_read {o : Ptr} {acq : BufferAcquire}
    (hlen : 0 ≤ acq.len) :
    (PyBuffer.ofAcquire o acq).len.toNat = acq.len.toNat ∧
    (acq.len = 0 → (PyBuffer.ofAcquire o acq).len = 0) ∧
    (0 < acq.len → ((PyBuffer.ofAcquire o acq).buf).getD acq.ptr = acq.ptr) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(PyBuffer.ofAcquire_fields o acq).2.2]
  · intro h
    rw [(PyBuffer.ofAcquire_fields o acq).2.2, h]
  · intro _
    simp [PyBuffer.ofAcquire]

/-- The extension's `buf` and `len` reads lie inside the derived `Py_buffer`
layout, and a successful `PyObject_GetBuffer` post supplies the buffer fields
without consuming ownership (the borrow is the separate `InputOps` clause). -/
theorem Py_buffer_contract {ops : InputOps} (hops : ops.Admissible)
    (m : Mem) (o : Ptr) (acq : BufferAcquire)
    (hk : ops.kind o = .memoryView)
    (hget : ops.getBuffer m o = .ok acq) :
    PyBufferLayout.pinned.bufOffset = 0 ∧
    PyBufferLayout.pinned.lenOffset = 16 ∧
    PyBufferLayout.pinned.structSize = 80 ∧
    (PyBuffer.ofAcquire o acq).buf = some acq.ptr ∧
    (PyBuffer.ofAcquire o acq).len = acq.len ∧
    (∀ i, 0 ≤ acq.len → i < acq.len.toNat →
      acq.ptr.Readable acq.after i) ∧
    (∃ c : Cell, m.cells o.prov.id = some c ∧ c.gen = o.prov.gen ∧
      acq.after = m.setCell o.prov.id (addBorrow c)) := by
  rcases hops with ⟨_, _, _, hBufSpan, hBufAfter, _, _⟩
  refine ⟨rfl, rfl, rfl, (PyBuffer.ofAcquire_fields o acq).1,
    (PyBuffer.ofAcquire_fields o acq).2.2, ?_, ?_⟩
  · intro i hnonneg hi
    have hspan := hBufSpan m o acq hk hget hnonneg
    exact hspan.2.2.2 i hi
  · exact hBufAfter m o acq hk hget

/-! ## `sink.Outcome` and `raiseFusedFailure` -/

def sinkStatusOk : Nat := 0
def sinkStatusInvalid : Nat := 1
def sinkStatusInputTooLong : Nat := 2
def sinkStatusDepthExceeded : Nat := 3
def sinkStatusOutOfCapacity : Nat := 4
def sinkStatusNoMemory : Nat := 5
def sinkFailNoMemory : Nat := 100
def sinkFailBadTape : Nat := 101
def sinkFailPyError : Nat := 102

/-- The three `u64` fields of `sink.Outcome`. -/
structure SinkOutcome where
  status : Nat
  reason : Nat
  offset : Nat
deriving Repr, DecidableEq

def SinkOutcome.zero : SinkOutcome := ⟨0, 0, 0⟩

theorem SinkOutcome.zero_fields :
    SinkOutcome.zero.status = 0 ∧
    SinkOutcome.zero.reason = 0 ∧
    SinkOutcome.zero.offset = 0 := by decide

/-- The three `u64` fields of `sink.Outcome` in source declaration order. -/
inductive SinkOutcomeField where
  | status
  | reason
  | offset
deriving DecidableEq, Repr

def sinkOutcomeFieldSize : SinkOutcomeField → Nat := fun _ => 8
def sinkOutcomeFieldAlign : SinkOutcomeField → Nat := fun _ => 8

/-- Lay out the `sink.Outcome` fields with `u64` size/alignment 8. -/
def layoutSinkOutcomeAux : List SinkOutcomeField → Nat →
    List (SinkOutcomeField × Nat) × Nat
  | [], cur => ([], cur)
  | f :: rest, cur =>
      let off := alignUpNat cur (sinkOutcomeFieldAlign f)
      let out := layoutSinkOutcomeAux rest (off + sinkOutcomeFieldSize f)
      ((f, off) :: out.1, out.2)

def sinkOutcomeSourceFields : List SinkOutcomeField :=
  [.status, .reason, .offset]

/-- The `sink.Outcome` extern-struct layout: the source field order
(`status`, `reason`, `offset`) laid out as three 8-byte `u64`s gives offsets
0, 8 and 16 and total size 24; the status constants and zero initializer match
the pinned source values. -/
theorem sink_outcome_layout :
    (layoutSinkOutcomeAux sinkOutcomeSourceFields 0).1 =
      [(.status, 0), (.reason, 8), (.offset, 16)] ∧
    (layoutSinkOutcomeAux sinkOutcomeSourceFields 0).2 = 24 ∧
    SinkOutcome.zero = ⟨0, 0, 0⟩ ∧
    sinkStatusOk = 0 ∧ sinkStatusInvalid = 1 ∧
    sinkStatusInputTooLong = 2 ∧ sinkStatusDepthExceeded = 3 ∧
    sinkStatusOutOfCapacity = 4 ∧ sinkStatusNoMemory = 5 ∧
    sinkFailNoMemory = 100 ∧ sinkFailBadTape = 101 ∧
    sinkFailPyError = 102 := by decide

/-- The source `reasonName` switch. -/
def reasonNameModel (reason : Nat) : String :=
  match reason with
  | 1 => "unexpected_end"
  | 2 => "unexpected_byte"
  | 3 => "bad_literal"
  | 4 => "bad_number"
  | 5 => "unterminated_string"
  | 6 => "bad_escape"
  | 7 => "bad_utf8"
  | 8 => "unpaired_surrogate"
  | 9 => "noncharacter"
  | 10 => "control_character"
  | 11 => "expected_colon"
  | 12 => "expected_comma"
  | 13 => "expected_close_bracket"
  | 14 => "expected_close_brace"
  | 15 => "trailing_data"
  | 16 => "byte_order_mark"
  | _ => "invalid_json"

/-- The `PyErr` raised by `raiseNamed`/`PyErr_SetString` for the decoder class. -/
def raiseNamedModel (name : String) (offset : Nat) : PyErr :=
  ⟨.jsonDecode, s!"{name} at byte {offset}", none, none⟩

/-- The `raiseParseFailure` switch over `ParseResult.status`, with the
`count = 0`, `recs = null` record fields constructed by the caller. -/
def raiseParseFailureModel (out : SinkOutcome) : PyErr :=
  match out.status with
  | 1 => raiseNamedModel (reasonNameModel out.reason) out.offset
  | 2 => raiseNamedModel "input_too_long" out.offset
  | 3 => raiseNamedModel "depth_exceeded" out.offset
  | 4 => raiseNamedModel "out_of_capacity" out.offset
  | 5 => ⟨.memory, "No memory", none, none⟩
  | _ => raiseNamedModel "internal_status" out.offset

/-- The error action of `raiseFusedFailure`: `fail_py_error` keeps the already
set error; `fail_no_memory` sets `MemoryError`; `fail_bad_tape` sets
`ValueError("invalid tape")`; every other status goes through
`raiseParseFailure`. -/
inductive FusedFailureAction where
  | keepError
  | raise (e : PyErr)
deriving Repr, DecidableEq

def raiseFusedFailureAction (out : SinkOutcome) : FusedFailureAction :=
  if out.status = sinkFailPyError then .keepError
  else if out.status = sinkFailNoMemory then .raise ⟨.memory, "No memory", none, none⟩
  else if out.status = sinkFailBadTape then .raise ⟨.value, "invalid tape", none, none⟩
  else .raise (raiseParseFailureModel out)

/-- Apply a source failure action to an invocation. -/
def applyFusedFailure (s : Invocation) (out : SinkOutcome) : Invocation :=
  match raiseFusedFailureAction out with
  | .keepError => s
  | .raise e => s.raise e

private theorem raise_error_multiSafe {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) (e : PyErr)
    (hr : e.value = none ∧ e.traceback = none) :
    Invocation.MultiSafe S (s.raise e) := by
  refine Invocation.raise_multiSafe (S := S) (s := s) (e := e) hs ?_
  intro o ho
  obtain ⟨hv, ht⟩ := hr
  simp [hv, ht] at ho

private theorem raiseParseFailureModel_none (out : SinkOutcome) :
    (raiseParseFailureModel out).value = none ∧
      (raiseParseFailureModel out).traceback = none := by
  unfold raiseParseFailureModel
  split <;> simp [raiseNamedModel]

private theorem applyFusedFailure_fields (s : Invocation) (out : SinkOutcome) :
    (applyFusedFailure s out).heap = s.heap ∧
    (applyFusedFailure s out).owned = s.owned ∧
    (applyFusedFailure s out).borrowed = s.borrowed := by
  unfold applyFusedFailure
  cases raiseFusedFailureAction out <;> simp [Invocation.raise]

/-- `raiseFusedFailure`'s switch and `PyErr_*` effects.  Every branch preserves
`Invocation.MultiSafe`; the `fail_py_error` branch is the identity, every error
raising branch changes only the error slot (heap, owned and borrowed are
unchanged), and all raised model errors have no `value`/`traceback` reference
so their liveness obligation is trivial. -/
theorem raiseFusedFailure_contract {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) (out : SinkOutcome) :
    (out.status = sinkFailPyError → applyFusedFailure s out = s) ∧
    (out.status = sinkFailNoMemory →
      applyFusedFailure s out =
        s.raise ⟨.memory, "No memory", none, none⟩) ∧
    (out.status = sinkFailBadTape →
      applyFusedFailure s out =
        s.raise ⟨.value, "invalid tape", none, none⟩) ∧
    (out.status ≠ sinkFailPyError → out.status ≠ sinkFailNoMemory →
      out.status ≠ sinkFailBadTape →
      applyFusedFailure s out = s.raise (raiseParseFailureModel out)) ∧
    Invocation.MultiSafe S (applyFusedFailure s out) ∧
    (applyFusedFailure s out).heap = s.heap ∧
    (applyFusedFailure s out).owned = s.owned ∧
    (applyFusedFailure s out).borrowed = s.borrowed ∧
    (raiseFusedFailureAction out = .keepError →
      applyFusedFailure s out = s) ∧
    (∀ e, raiseFusedFailureAction out = .raise e →
      (applyFusedFailure s out).err = some e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold applyFusedFailure raiseFusedFailureAction
    rw [if_pos h]
  · intro h
    have hne : out.status ≠ sinkFailPyError := by
      rw [h]; decide
    unfold applyFusedFailure raiseFusedFailureAction
    rw [if_neg hne, if_pos h]
  · intro h
    have hne : out.status ≠ sinkFailPyError := by
      rw [h]; decide
    have hneMem : out.status ≠ sinkFailNoMemory := by
      rw [h]; decide
    unfold applyFusedFailure raiseFusedFailureAction
    rw [if_neg hne, if_neg hneMem, if_pos h]
  · intro hne hneMem hneBad
    unfold applyFusedFailure raiseFusedFailureAction
    rw [if_neg hne, if_neg hneMem, if_neg hneBad]
  · unfold applyFusedFailure raiseFusedFailureAction
    by_cases hpy : out.status = sinkFailPyError
    · rw [if_pos hpy]
      exact hs
    · by_cases hmem : out.status = sinkFailNoMemory
      · rw [if_neg hpy, if_pos hmem]
        exact raise_error_multiSafe hs _ ⟨rfl, rfl⟩
      · by_cases hbad : out.status = sinkFailBadTape
        · rw [if_neg hpy, if_neg hmem, if_pos hbad]
          exact raise_error_multiSafe hs _ ⟨rfl, rfl⟩
        · rw [if_neg hpy, if_neg hmem, if_neg hbad]
          exact raise_error_multiSafe hs _ (raiseParseFailureModel_none out)
  · exact (applyFusedFailure_fields s out).1
  · exact (applyFusedFailure_fields s out).2.1
  · exact (applyFusedFailure_fields s out).2.2
  · intro h
    unfold applyFusedFailure
    rw [h]
  · intro e he
    unfold applyFusedFailure
    rw [he]
    rfl

/-! ## `isSubtype`: optional field read, alignment cast and extern call -/

/-- The observations of one `isSubtype(obj, t)` call: the optional `ob_type`
field read from the object, whether `@alignCast` succeeds, and the equality and
`PyType_IsSubtype` oracle results. -/
structure TypeRead where
  obType : Option Ptr
  aligned : Bool
deriving Repr, DecidableEq

/-- The source `isSubtype` denotation, counting the `PyType_IsSubtype` calls:
a null `ob_type` returns `false` without an extern call; an unaligned
`ob_type` traps (`none`); an exact type match returns `true` without an extern
call; otherwise one `PyType_IsSubtype` call decides the result. -/
def isSubtypeDenote (read : TypeRead) (typeEq : Ptr → Ptr → Bool)
    (subtype : Ptr → Ptr → Nat) (t : Ptr) : Option Bool × Nat :=
  match read.obType with
  | none => (some false, 0)
  | some ty =>
      if read.aligned then
        if typeEq ty t then (some true, 0)
        else (some (decide (subtype ty t ≠ 0)), 1)
      else (none, 0)

/-- The object-type field offset from the pinned `PyObject` layout. -/
theorem isSubtype_layout (L : CpythonLayout) (hL : L.Assumptions) :
    L.object.typeOffset = 8 ∧
    L.object.typeSize = 8 ∧
    L.object.objectSize = 16 ∧
    L.pointerSize = 8 := by
  obtain ⟨hObj, -, -, -, -, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, hTypeOff, hTypeSize, hObjSize⟩ := hObj
  exact ⟨hTypeOff, hTypeSize, hObjSize, hPtr⟩

/-- The `@alignCast` succeeds exactly when the raw pointer address is a multiple
of the pointer width. -/
def TypeRead.alignedTo (addr : Ptr → Nat) (L : CpythonLayout) (raw : Ptr) : Bool :=
  decide (addr raw % L.pointerSize = 0)

theorem isSubtype_contract (read : TypeRead) (typeEq : Ptr → Ptr → Bool)
    (subtype : Ptr → Ptr → Nat) (t : Ptr) :
    (read.obType = none → isSubtypeDenote read typeEq subtype t = (some false, 0)) ∧
    (∀ ty, read.obType = some ty → read.aligned = false →
      isSubtypeDenote read typeEq subtype t = (none, 0)) ∧
    (∀ ty, read.obType = some ty → read.aligned = true →
      typeEq ty t = true →
        isSubtypeDenote read typeEq subtype t = (some true, 0)) ∧
    (∀ ty, read.obType = some ty → read.aligned = true →
      typeEq ty t = false →
        isSubtypeDenote read typeEq subtype t =
          (some (decide (subtype ty t ≠ 0)), 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [isSubtypeDenote, h]
  · intro ty hty hal; simp [isSubtypeDenote, hty, hal]
  · intro ty hty hal heq; simp [isSubtypeDenote, hty, hal, heq]
  · intro ty hty hal hne; simp [isSubtypeDenote, hty, hal, hne]

/-- The `ob_type`/alignment observation built from the pinned `PyObject` layout
and a pointer-address view: an absent `ob_type` has no alignment obligation;
a present raw type must satisfy `TypeRead.alignedTo`, i.e. its address is a
multiple of `L.pointerSize`. -/
def TypeRead.fromLayout (L : CpythonLayout) (addr : Ptr → Nat)
    (obType : Option Ptr) : TypeRead :=
  { obType := obType
    aligned := match obType with
      | none => true
      | some raw => TypeRead.alignedTo addr L raw }

/-- The `@alignCast` check in `isSubtype` is tied to the pinned pointer width:
under `CpythonLayout.Assumptions`, `alignedTo` accepts exactly the 8-byte
aligned type pointers, an absent `ob_type` short-circuits before alignment, and
the read carries the same optional pointer. -/
theorem isSubtype_alignment (L : CpythonLayout) (hL : L.Assumptions)
    (addr : Ptr → Nat) (obType : Option Ptr) :
    (TypeRead.fromLayout L addr obType).obType = obType ∧
    (obType = none → (TypeRead.fromLayout L addr obType).aligned = true) ∧
    (∀ raw, obType = some raw →
      ((TypeRead.fromLayout L addr obType).aligned = true ↔
        addr raw % 8 = 0)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hPtr, -⟩ := hL
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    simp [TypeRead.fromLayout, h]
  · intro raw h
    simp [TypeRead.fromLayout, TypeRead.alignedTo, h, hPtr]

/-! ## `docView`: branch denotation, layout reads and boundary obligations -/

/-- The source dispatch result for `docView`'s type check: a classified input
kind, a missing/null type pointer, or a failed `@alignCast` (source trap). -/
inductive TypeDispatchResult where
  | kind (k : InputKind)
  | absent
  | unaligned
deriving DecidableEq, Repr

/-- The source `docView` type-dispatch observations: the object's optional
`ob_type`, the alignment check on the cast type pointer, exact type equality,
and the `PyType_IsSubtype` oracle results for the four accepted types. -/
structure TypeDispatch where
  unicodeType : Ptr
  bytesType : Ptr
  byteArrayType : Ptr
  memoryViewType : Ptr
  typeOf : Ptr → Option Ptr
  aligned : Ptr → Bool
  typeEq : Ptr → Ptr → Bool
  subtypeResult : Ptr → Ptr → Nat

/-- The source exact-type-then-subtype dispatch chain in source branch order:
Unicode (1), bytes (2), bytearray (3), memoryview (4), then `other` (0). -/
def TypeDispatch.kindOf (td : TypeDispatch) (o : Ptr) : TypeDispatchResult :=
  match td.typeOf o with
  | none => .absent
  | some ty =>
      if td.aligned ty then
        let eq := td.typeEq ty
        let sub := td.subtypeResult ty
        .kind (if eq td.unicodeType then .unicode
          else if eq td.bytesType then .bytes
          else if eq td.byteArrayType then .byteArray
          else if eq td.memoryViewType then .memoryView
          else if sub td.unicodeType ≠ 0 then .unicode
          else if sub td.bytesType ≠ 0 then .bytes
          else if sub td.byteArrayType ≠ 0 then .byteArray
          else if sub td.memoryViewType ≠ 0 then .memoryView
          else .other)
      else .unaligned

/-- The source's `PyErr_*` effects on a `docView` failure path. -/
inductive SourceErrorAction where
  | keep
  | set (cls : PyExcClass) (msg : String)
  | clearThenSet (cls : PyExcClass) (msg : String)
deriving Repr, DecidableEq

def inputTypeMessage : String :=
  "Input must be bytes, bytearray, memoryview, or str"

def nonContiguousMessage : String :=
  "memoryview: underlying buffer is not C-contiguous"

def negativeBufferMessage : String :=
  "negative buffer length"

/-- The source `docView` branch tree over the `TypeDispatch` and the CPython
calls.  `none` is the source `@alignCast` trap on an unaligned type pointer;
`absent` is the null `ob_type` `orelse` refusal, and every other result carries
the exact source error action.  The buffer branch starts from
`std.mem.zeroes(Py_buffer)`, reads the acquired `len`, releases before the
negative-length refusal, and unwraps `buffer.buf.?` only for positive length. -/
def docViewSource? (td : TypeDispatch) (ops : InputOps)
    (bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int))
    (empty : Ptr) (m : Mem) (obj? : Option Ptr) :
    Option (DocResult × SourceErrorAction) :=
  match obj? with
  | none => some (.fail .unsupported m, .set .type inputTypeMessage)
  | some o =>
      match td.kindOf o with
      | .absent => some (.fail .unsupported m, .set .type inputTypeMessage)
      | .unaligned => none
      | .kind kind =>
          match kind with
          | .unicode =>
              match ops.unicodeUtf8 m o with
              | none => some (.fail .unicodeApi m, .keep)
              | some (p, len) =>
                  if len < 0 then
                    some (.fail .unicodeNegativeLen m, .keep)
                  else
                    some (.ok
                      { span := { ptr := if len = 0 then empty else p,
                                  len := len.toNat }, buffer := none } m, .keep)
          | .bytes =>
              match bytesDirect m o with
              | none => some (.fail .bytesApi m, .keep)
              | some (p, len) =>
                  if len < 0 then
                    some (.fail .bytesApi m, .keep)
                  else
                    some (.ok
                      { span := { ptr := if len = 0 then empty else p,
                                  len := len.toNat }, buffer := none } m, .keep)
          | .byteArray =>
              match byteArrayPair m o with
              | none => some (.fail .byteArrayApi m, .keep)
              | some (p, len) =>
                  if len < 0 then
                    some (.fail .byteArrayNegativeLen m, .keep)
                  else
                    some (.ok
                      { span := { ptr := if len = 0 then empty else p,
                                  len := len.toNat }, buffer := none } m, .keep)
          | .memoryView =>
              match ops.getBuffer m o with
              | .error .nonContiguous =>
                  some (.fail .bufferNotContiguous m,
                    .clearThenSet .type nonContiguousMessage)
              | .error .other =>
                  some (.fail .bufferApi m, .keep)
              | .ok acq =>
                  if acq.len < 0 then
                    match ops.releaseBuffer acq.after o with
                    | some m' => some (.fail .negativeBufferLen m',
                        .set .value negativeBufferMessage)
                    | none => some (.fail .releaseFailed acq.after, .keep)
                  else
                    let buf := PyBuffer.ofAcquire o acq
                    some (.ok
                      { span := { ptr := if acq.len = 0 then empty else buf.buf.getD acq.ptr,
                                  len := acq.len.toNat }, buffer := some o } acq.after, .keep)
          | .other =>
              some (.fail .unsupported m, .set .type inputTypeMessage)

/-- The error action attached to a `docView` branch result. -/
def docViewSourceAction : DocResult → SourceErrorAction
  | .ok _ _ => .keep
  | .fail why _ =>
      match why with
      | .unsupported => .set .type inputTypeMessage
      | .bufferNotContiguous => .clearThenSet .type nonContiguousMessage
      | .negativeBufferLen => .set .value negativeBufferMessage
      | _ => .keep

/-- A null argument's `orelse` path raises the fixed TypeError and returns null
without touching memory. -/
theorem docView_source_null_arg
    (td : TypeDispatch) (ops : InputOps)
    (bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int))
    (empty : Ptr) (m : Mem) :
    docViewSource? td ops bytesDirect byteArrayPair empty m none =
      some (.fail .unsupported m, .set .type inputTypeMessage) ∧
    docViewSourceAction (.fail .unsupported m) = .set .type inputTypeMessage := by
  simp [docViewSource?, docViewSourceAction]

/-- A null `ob_type` takes the same fixed TypeError refusal, and an unaligned
type pointer is the source `@alignCast` trap. -/
theorem docView_source_dispatch_refusals
    (td : TypeDispatch) (ops : InputOps)
    (bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int))
    (empty : Ptr) (m : Mem) (o : Ptr) :
    (td.kindOf o = .absent →
      docViewSource? td ops bytesDirect byteArrayPair empty m (some o) =
        some (.fail .unsupported m, .set .type inputTypeMessage)) ∧
    (td.kindOf o = .unaligned →
      docViewSource? td ops bytesDirect byteArrayPair empty m (some o) = none) := by
  constructor <;> intro h
  · simp [docViewSource?, h]
  · simp [docViewSource?, h]

/-- The source direct bytes read's bridge to the `InputOps` bytes oracle: if
`bytesDirect` is the source `PyVarObject.ob_size`/data-pointer read and
`hbytes` equates it with `ops.bytesAsStringAndSize`, an admissible boundary
supplies the non-negative length and readable span for the source read. -/
theorem docView_bytes_direct_read_from_oracle {ops : InputOps} (hops : ops.Admissible)
    {bytesDirect : Mem → Ptr → Option (Ptr × Int)}
    (hbytes : ∀ (m : Mem) (o : Ptr),
      bytesDirect m o = ops.bytesAsStringAndSize m o)
    {m : Mem} {o p : Ptr} {len : Int}
    (hk : ops.kind o = .bytes)
    (hread : bytesDirect m o = some (p, len)) :
    0 ≤ len ∧ SpanGood m o p len.toNat := by
  rw [hbytes m o] at hread
  exact hops.2.1 m o p len hk hread

/-- The source bytearray two-call pair's bridge to the combined `InputOps`
bytearray oracle: `PyByteArray_AsString` failure short-circuits before the
size call, and an admissible boundary supplies the non-negative length and
readable span for the pair. -/
theorem docView_bytearray_pair_from_oracle {ops : InputOps} (hops : ops.Admissible)
    {byteArrayPair : Mem → Ptr → Option (Ptr × Int)}
    (hpair : ∀ (m : Mem) (o : Ptr),
      byteArrayPair m o = ops.byteArrayAsStringAndSize m o)
    {m : Mem} {o p : Ptr} {len : Int}
    (hk : ops.kind o = .byteArray)
    (hread : byteArrayPair m o = some (p, len)) :
    0 ≤ len → SpanGood m o p len.toNat := by
  intro hnonneg
  rw [hpair m o] at hread
  exact hops.2.2.1 m o p len hk hread hnonneg

/-- Under the admissible input boundary and the source dispatch equivalence, the
`docView` branch tree returns exactly `InputBuffer.docView`'s result and error
action.  `hbytes` and `hpair` are the explicit source-read bridge hypotheses:
the bytes branch's direct `PyVarObject.ob_size`/data-pointer read is represented
by `bytesAsStringAndSize`, and the bytearray branch's two-call
`AsString`/`Size` pair by `byteArrayAsStringAndSize`.  The source's
negative-length checks and the buffer-protocol failure split agree
branch-for-branch. -/
theorem docView_source_denotation
    {td : TypeDispatch} {ops : InputOps}
    {bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int)}
    {empty : Ptr} {m : Mem} {o : Ptr}
    (hops : ops.Admissible)
    (hkind : td.kindOf o = .kind (ops.kind o))
    (hbytes : ∀ (m : Mem) (o : Ptr),
      bytesDirect m o = ops.bytesAsStringAndSize m o)
    (hpair : ∀ (m : Mem) (o : Ptr),
      byteArrayPair m o = ops.byteArrayAsStringAndSize m o) :
    docViewSource? td ops bytesDirect byteArrayPair empty m (some o) =
      some (docView ops empty m o,
        docViewSourceAction (docView ops empty m o)) := by
  unfold docViewSource? docView
  simp only [hkind]
  rcases hops with ⟨_, hBytes, hBA, hBufSpan, hBufAfter, hRelShape, hRelEx⟩
  cases hk : ops.kind o with
  | unicode =>
      cases hg : ops.unicodeUtf8 m o with
      | none => simp [docViewSourceAction]
      | some pl =>
          obtain ⟨p, len⟩ := pl
          simp only [hg]
          by_cases hneg : len < 0
          · simp [hneg, docViewSourceAction]
          · simp [hneg, docViewSourceAction]
  | bytes =>
      rw [hbytes m o]
      cases hg : ops.bytesAsStringAndSize m o with
      | none => simp [docViewSourceAction]
      | some pl =>
          obtain ⟨p, len⟩ := pl
          have hnonneg : 0 ≤ len := (hBytes m o p len hk hg).1
          have hnotneg : ¬ len < 0 := by omega
          simp [hg, hnotneg, docViewSourceAction]
  | byteArray =>
      rw [hpair m o]
      cases hg : ops.byteArrayAsStringAndSize m o with
      | none => simp [docViewSourceAction]
      | some pl =>
          obtain ⟨p, len⟩ := pl
          simp only [hg]
          by_cases hneg : len < 0
          · simp [hneg, docViewSourceAction]
          · simp [hneg, docViewSourceAction]
  | memoryView =>
      cases hg : ops.getBuffer m o with
      | error f =>
          cases f <;> simp [hg, docViewSourceAction]
      | ok acq =>
          simp only [hg]
          by_cases hneg : acq.len < 0
          · simp only [if_pos hneg]
            cases hr : ops.releaseBuffer acq.after o with
            | none => simp [hr, docViewSourceAction]
            | some m' => simp [hr, docViewSourceAction]
          · have hnotneg : ¬ acq.len < 0 := hneg
            simp only [if_neg hnotneg]
            simp [docViewSourceAction, PyBuffer.ofAcquire]
  | other =>
      simp [docViewSourceAction]

/-- The direct bytes branch reads `ob_size` at the pinned `PyVarObject` size
offset (16) and computes the data pointer as `base + @sizeOf(PyVarObject) +
@sizeOf(isize)` (24 + 8 = 32), matching the extension's source arithmetic. -/
theorem docView_bytes_direct_layout (L : CpythonLayout) (hL : L.Assumptions) :
    L.varObject.sizeOffset = 16 ∧
    L.varObject.varObjectSize = 24 ∧
    L.pointerSize = 8 ∧
    L.varObject.varObjectSize + L.pointerSize = 32 := by
  obtain ⟨_, hVar, -, -, -, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, hSizeOff, hVarSize⟩ := hVar
  refine ⟨hSizeOff, hVarSize, hPtr, ?_⟩
  rw [hVarSize, hPtr]

/-- The direct bytes span's pointer arithmetic and zero-length empty-document
choice: for a non-negative read length, the data pointer is the object's offset
32 pointer when positive, and the static empty byte when zero; every positive
span byte is readable from the data pointer. -/
def docViewBytesPtr (empty o : Ptr) (len : Int) : Ptr :=
  if len = 0 then empty else { o with offset := o.offset + 32 }

theorem docView_bytes_direct_span
    {m : Mem} (empty o : Ptr) (len : Int)
    (hread : ∀ i, i < len.toNat →
      ({ o with offset := o.offset + 32 } : Ptr).Readable m i) :
    (docViewBytesPtr empty o len).offset =
        (if len = 0 then empty.offset else o.offset + 32) ∧
    (len = 0 → docViewBytesPtr empty o len = empty) ∧
    (len ≠ 0 → ∀ i, i < len.toNat → (docViewBytesPtr empty o len).Readable m i) := by
  unfold docViewBytesPtr
  by_cases hz : len = 0
  · simp [hz]
  · rw [if_neg hz]
    refine ⟨?_, ?_, ?_⟩
    · rw [if_neg hz]
    · intro h; exact absurd h hz
    · intro _ i hi; exact hread i hi

/-- The buffer-protocol branch starts with `std.mem.zeroes(Py_buffer)`, a
successful acquisition populates `buf` and `len`, a negative length releases
the acquired buffer before the `ValueError` refusal, and a non-negative length
uses `@intCast` and unwraps `buffer.buf.?` (present by construction). -/
theorem docView_buffer_branch_contract
    (o : Ptr) (m : Mem) (empty : Ptr) (acq : BufferAcquire) :
    let buf := PyBuffer.ofAcquire o acq
    buf.buf = some acq.ptr ∧
    buf.len = acq.len ∧
    (acq.len = 0 →
      (if acq.len = 0 then empty else buf.buf.getD acq.ptr) = empty) ∧
    (0 < acq.len →
      (if acq.len = 0 then empty else buf.buf.getD acq.ptr) = acq.ptr) := by
  dsimp only
  refine ⟨(PyBuffer.ofAcquire_fields o acq).1,
    (PyBuffer.ofAcquire_fields o acq).2.2, ?_, ?_⟩
  · intro h
    simp [h]
  · intro h
    have hne : acq.len ≠ 0 := by omega
    simp [hne, PyBuffer.ofAcquire]

/-- The `docView` memory/refcount/ownership contract over the source branch
tree: a successful view has a readable span, preserves the input and static
empty cells, and (for the buffer branch) borrows the input cell once; a failure
preserves memory and the input/static cells, and the source error action is the
one attached to the branch result.  This is the source-denotation row for the
`docView` wall. -/
theorem docView_source_contract {ops : InputOps} (hops : ops.Admissible)
    {td : TypeDispatch}
    {bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int)}
    {empty o : Ptr} {m : Mem}
    (hkind : td.kindOf o = .kind (ops.kind o))
    (hbytes : ∀ (m : Mem) (o : Ptr),
      bytesDirect m o = ops.bytesAsStringAndSize m o)
    (hpair : ∀ (m : Mem) (o : Ptr),
      byteArrayPair m o = ops.byteArrayAsStringAndSize m o)
    (hwf : m.WF) (hemptyPre : StaticEmpty m empty)
    (hinputPre : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ sres : DocResult × SourceErrorAction,
      docViewSource? td ops bytesDirect byteArrayPair empty m (some o) =
        some sres ∧
      sres.1 = docView ops empty m o ∧
      sres.2 = docViewSourceAction sres.1 ∧
      (∀ view m', sres.1 = .ok view m' →
        m'.WF ∧ InputLive m' o ∧ StaticEmpty m' empty ∧
          ViewGood m' o empty view ∧
          (view.buffer = none → m' = m) ∧
          (∀ i, i < view.span.len → view.span.ptr.Readable m' i)) ∧
      (∀ why m', sres.1 = .fail why m' →
        m' = m ∧ InputLive m' o ∧ StaticEmpty m' empty) := by
  have hden := docView_source_denotation (td := td) (ops := ops)
    (bytesDirect := bytesDirect) (byteArrayPair := byteArrayPair)
    (empty := empty) (m := m) (o := o) hops hkind hbytes hpair
  refine ⟨(docView ops empty m o,
      docViewSourceAction (docView ops empty m o)),
    hden, rfl, rfl, ?_, ?_⟩
  · intro view m' hres
    have hok := docView_success_view hops hwf hemptyPre hinputPre
      hdist hres
    obtain ⟨hwf', hin', hem', hvgood, hnone, _⟩ := hok
    refine ⟨hwf', hin', hem', hvgood, hnone, ?_⟩
    intro i hi
    rcases hvgood with hz | hp
    · rw [hz.1] at hi; exact absurd hi (Nat.not_lt_zero _)
    · exact hp.2.2.2.2.1 i hi
  · intro why m' hres
    exact docView_fail_preserves_input hops hemptyPre hinputPre
      hdist hres

/-- The source `docView` success span is readable at every byte the parser may
read, transferred from `InputBuffer.docView_success_view`/`docView_success_span_readable`. -/
theorem docView_source_span_readable {ops : InputOps} (hops : ops.Admissible)
    {td : TypeDispatch}
    {bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int)}
    {empty o : Ptr} {m : Mem} {view : DocView} {m' : Mem} {act : SourceErrorAction}
    (hkind : td.kindOf o = .kind (ops.kind o))
    (hbytes : ∀ (m : Mem) (o : Ptr),
      bytesDirect m o = ops.bytesAsStringAndSize m o)
    (hpair : ∀ (m : Mem) (o : Ptr),
      byteArrayPair m o = ops.byteArrayAsStringAndSize m o)
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docViewSource? td ops bytesDirect byteArrayPair empty m (some o) =
      some (.ok view m', act)) :
    ∀ i, i < view.span.len → view.span.ptr.Readable m' i := by
  have hden := docView_source_denotation (td := td) (ops := ops)
    (bytesDirect := bytesDirect) (byteArrayPair := byteArrayPair)
    (empty := empty) (m := m) (o := o) hops hkind hbytes hpair
  have hpairEq := Option.some.inj (hres.symm.trans hden)
  have hresDoc : docView ops empty m o = .ok view m' :=
    ((Prod.mk.inj hpairEq).1).symm
  exact docView_success_span_readable hops hwf hempty hinput hdist hresDoc

/-- A buffered source `docView` view borrows the input cell once; the deferred
`docViewDeinit` restores the original cell, and a second release is refused
when the original borrow count was zero. -/
theorem docView_source_release_once {ops : InputOps} (hops : ops.Admissible)
    {td : TypeDispatch}
    {bytesDirect byteArrayPair : Mem → Ptr → Option (Ptr × Int)}
    {empty o : Ptr} {m : Mem} {view : DocView} {m1 : Mem} {act : SourceErrorAction}
    (hkind : td.kindOf o = .kind (ops.kind o))
    (hbytes : ∀ (m : Mem) (o : Ptr),
      bytesDirect m o = ops.bytesAsStringAndSize m o)
    (hpair : ∀ (m : Mem) (o : Ptr),
      byteArrayPair m o = ops.byteArrayAsStringAndSize m o)
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docViewSource? td ops bytesDirect byteArrayPair empty m (some o) =
      some (.ok view m1, act))
    (htok : ∃ tok, view.buffer = some tok) :
    ∃ (tok : Ptr) (m2 : Mem) (c0 : Cell),
      view.buffer = some tok ∧ tok = o ∧
        docViewDeinit ops view m1 = some m2 ∧ m2.WF ∧
        m1.cells o.prov.id = some (addBorrow c0) ∧
        m2.cells o.prov.id = some c0 ∧
        (c0.borrows = 0 → docViewDeinit ops view m2 = none) := by
  have hden := docView_source_denotation (td := td) (ops := ops)
    (bytesDirect := bytesDirect) (byteArrayPair := byteArrayPair)
    (empty := empty) (m := m) (o := o) hops hkind hbytes hpair
  have hpairEq := Option.some.inj (hres.symm.trans hden)
  have hresDoc : docView ops empty m o = .ok view m1 :=
    ((Prod.mk.inj hpairEq).1).symm
  exact docView_release_once hops hwf hempty hinput hdist hresDoc htok

/-! ## `zigolean_fused_materialize`: declaration/export ABI -/

inductive FusedAbiTy where
  | rawPtr (const : Bool)
  | u64
  | outcomePtr
  | optionalPyObjectPtr
deriving DecidableEq, Repr

structure FusedFnAbi where
  symbol : String
  params : List FusedAbiTy
  result : FusedAbiTy
  callConv : String
  linkage : String
  visibility : String
deriving DecidableEq, Repr

/-- The source extern declaration in `zigolean_json_ext.zig:1227-1231`. -/
def fusedMaterializeDeclAbi : FusedFnAbi :=
  { symbol := "zigolean_fused_materialize"
    params := [.rawPtr true, .u64, .outcomePtr]
    result := .optionalPyObjectPtr
    callConv := "C"
    linkage := "extern"
    visibility := "default" }

/-- The hidden export in `zigolean_fused_ext.zig:1577-1598`: `materialize` with
`callconv(.c)`, strong linkage, hidden visibility, exported under the extern
name. -/
def fusedMaterializeExportAbi : FusedFnAbi :=
  { symbol := "zigolean_fused_materialize"
    params := [.rawPtr true, .u64, .outcomePtr]
    result := .optionalPyObjectPtr
    callConv := "C"
    linkage := "strong"
    visibility := "hidden" }

def fusedMaterializeAbiMatch : Prop :=
  fusedMaterializeDeclAbi.symbol = fusedMaterializeExportAbi.symbol ∧
  fusedMaterializeDeclAbi.params = fusedMaterializeExportAbi.params ∧
  fusedMaterializeDeclAbi.result = fusedMaterializeExportAbi.result ∧
  fusedMaterializeDeclAbi.callConv = fusedMaterializeExportAbi.callConv ∧
  fusedMaterializeDeclAbi.params = [.rawPtr true, .u64, .outcomePtr] ∧
  fusedMaterializeDeclAbi.result = .optionalPyObjectPtr ∧
  fusedMaterializeExportAbi.linkage = "strong" ∧
  fusedMaterializeExportAbi.visibility = "hidden"

theorem fused_materialize_abi_match : fusedMaterializeAbiMatch := by
  unfold fusedMaterializeAbiMatch
  decide

/-- The `materialize` wrapper's error map (`1579-1583`): internal `Fail`
errors become the sink statuses `fail_no_memory`/`fail_bad_tape`/
`fail_py_error` and clear `reason`/`offset`; the caller's `raiseFusedFailure`
then handles those statuses. -/
inductive MaterializeInternalFail where
  | noMemory
  | badTape
  | pyError
deriving DecidableEq, Repr

def materializeFailStatus : MaterializeInternalFail → Nat
  | .noMemory => sinkFailNoMemory
  | .badTape => sinkFailBadTape
  | .pyError => sinkFailPyError

theorem materialize_export_fail_mapping :
    materializeFailStatus .noMemory = 100 ∧
    materializeFailStatus .badTape = 101 ∧
    materializeFailStatus .pyError = 102 ∧
    raiseFusedFailureAction ⟨materializeFailStatus .noMemory, 0, 0⟩ =
      .raise ⟨.memory, "No memory", none, none⟩ ∧
    raiseFusedFailureAction ⟨materializeFailStatus .badTape, 0, 0⟩ =
      .raise ⟨.value, "invalid tape", none, none⟩ ∧
    raiseFusedFailureAction ⟨materializeFailStatus .pyError, 0, 0⟩ = .keepError := by
  decide

/-! ## `fusedLoads`: short forms, deferred deinit and materialize call -/

inductive ShortForm where
  | emptyList
  | emptyDict
  | true
  | none
  | false
deriving DecidableEq, Repr

def ShortForm.width : ShortForm → Nat
  | .emptyList => 2
  | .emptyDict => 2
  | .true => 4
  | .none => 4
  | .false => 5

/-- Byte `i` of a span in memory (`0` when the cell is absent); the span read
is safe when `i < span.len` and the span pointer is readable. -/
def spanByte (m : Mem) (span : Span) (i : Nat) : UInt8 :=
  match m.cells span.ptr.prov.id with
  | none => 0
  | some c => c.bytes (span.ptr.offset + i * span.ptr.width)

/-- The exact short-form literal checks of `fusedLoads` in source order:
`[]`, `{}` for length 2; `true`, `null` for length 4; `false` for length 5. -/
def shortFormOf (m : Mem) (span : Span) : Option ShortForm :=
  if span.len = 2 then
    if spanByte m span 0 = 0x5B ∧ spanByte m span 1 = 0x5D then
      some .emptyList
    else if spanByte m span 0 = 0x7B ∧ spanByte m span 1 = 0x7D then
      some .emptyDict
    else none
  else if span.len = 4 then
    if spanByte m span 0 = 0x74 ∧ spanByte m span 1 = 0x72 ∧
        spanByte m span 2 = 0x75 ∧ spanByte m span 3 = 0x65 then
      some .true
    else if spanByte m span 0 = 0x6E ∧ spanByte m span 1 = 0x75 ∧
        spanByte m span 2 = 0x6C ∧ spanByte m span 3 = 0x6C then
      some .none
    else none
  else if span.len = 5 then
    if spanByte m span 0 = 0x66 ∧ spanByte m span 1 = 0x61 ∧
        spanByte m span 2 = 0x6C ∧ spanByte m span 3 = 0x73 ∧
        spanByte m span 4 = 0x65 then
      some .false
    else none
  else none

theorem shortFormOf_length {m : Mem} {span : Span} {sf : ShortForm}
    (h : shortFormOf m span = some sf) : span.len = sf.width := by
  unfold shortFormOf at h
  split at h
  · rename_i h2
    split at h
    · injection h with hsf; subst hsf; exact h2
    · split at h
      · injection h with hsf; subst hsf; exact h2
      · cases h
  · split at h
    · rename_i h4
      split at h
      · injection h with hsf; subst hsf; exact h4
      · split at h
        · injection h with hsf; subst hsf; exact h4
        · cases h
    · split at h
      · rename_i h5
        split at h
        · injection h with hsf; subst hsf; exact h5
        · cases h
      · cases h

/-- Every byte inspected by the short-form checks lies inside the view span;
the four- and five-byte checks only run after the matching length test. -/
theorem shortForm_reads_safe {m : Mem} {span : Span} {sf : ShortForm}
    (h : shortFormOf m span = some sf)
    (hread : ∀ i, i < span.len → span.ptr.Readable m i) :
    ∀ i, i < sf.width → i < span.len ∧ span.ptr.Readable m i := by
  intro i hi
  have hlen := shortFormOf_length h
  have hiLen : i < span.len := by rw [hlen]; exact hi
  exact ⟨hiLen, hread i hiLen⟩

/-- A short-form constructor outcome: a new/owned value and its post-memory. -/
structure ValueResult where
  value : Option Ptr
  mem : Mem

/-- The five `dom` short-form constructors called by `fusedLoads`. -/
structure ShortFormOps where
  newEmptyList : Mem → ValueResult
  newEmptyDict : Mem → ValueResult
  newTrue : Mem → ValueResult
  newNone : Mem → ValueResult
  newFalse : Mem → ValueResult

def applyShortForm (so : ShortFormOps) (m : Mem) : ShortForm → ValueResult
  | .emptyList => so.newEmptyList m
  | .emptyDict => so.newEmptyDict m
  | .true => so.newTrue m
  | .none => so.newNone m
  | .false => so.newFalse m

/-- A short-form call keeps memory well-formed, preserves the input and static
empty cells, and on success returns a live value distinct from both. -/
def NewValuePost (input empty : Ptr) (m : Mem) (r : ValueResult) : Prop :=
  r.mem.WF ∧
  (∀ (id : AllocId) (c : Cell), m.cells id = some c →
    (id = input.prov.id ∨ id = empty.prov.id) →
    r.mem.cells id = some c) ∧
  (∀ v, r.value = some v →
    v.prov.id ≠ input.prov.id ∧ v.prov.id ≠ empty.prov.id ∧
      ∃ c : Cell, r.mem.cells v.prov.id = some c ∧ c.gen = v.prov.gen)

def ShortFormOps.Admissible (so : ShortFormOps) (input empty : Ptr) : Prop :=
  ∀ (m : Mem), m.WF → ∀ sf : ShortForm,
    NewValuePost input empty m (applyShortForm so m sf)

/-- The `zigolean_fused_materialize` call result: a value or null, the
post-call memory, and the outcome fields the caller reads back. -/
structure MaterializeResult where
  value : Option Ptr
  mem : Mem
  outcome : SinkOutcome

/-- The `fusedLoads` operations: the `docView` input boundary, the five short
constructors, and the cross-module `zigolean_fused_materialize` call taking the
readable span and the zeroed `sink.Outcome`. -/
structure FusedLoadsOps where
  input : InputOps
  short : ShortFormOps
  materialize : Mem → Ptr → Nat → SinkOutcome → MaterializeResult

/-- The materialize contract relative to the pre-call memory `m`. -/
def MaterializeContract (input empty : Ptr) (m : Mem)
    (r : MaterializeResult) : Prop :=
  r.mem.WF ∧
  (∀ (id : AllocId) (c : Cell), m.cells id = some c →
    (id = input.prov.id ∨ id = empty.prov.id) →
    r.mem.cells id = some c) ∧
  (∀ v, r.value = some v →
    v.prov.id ≠ input.prov.id ∧ v.prov.id ≠ empty.prov.id ∧
      ∃ c : Cell, r.mem.cells v.prov.id = some c ∧ c.gen = v.prov.gen)

def FusedLoadsOps.Admissible (fo : FusedLoadsOps) (input empty : Ptr) : Prop :=
  fo.input.Admissible ∧
  fo.short.Admissible input empty ∧
  (∀ (m : Mem) (doc : Ptr) (n : Nat) (out0 : SinkOutcome),
    out0 = SinkOutcome.zero → m.WF →
    (∀ i, i < n → doc.Readable m i) →
    MaterializeContract input empty m (fo.materialize m doc n out0))

/-- The `fusedLoads` body actually executed under `defer view.deinit()`: a
recognized short form calls its constructor, otherwise the materialize extern
is called with the readable span and a zeroed outcome; a null materialize
result runs `raiseFusedFailure`. -/
structure FusedLoadsResult where
  value : Option Ptr
  mem : Mem
  failure : Option FusedFailureAction

def fusedLoadsBody (fo : FusedLoadsOps) (view : DocView) (m : Mem) :
    FusedLoadsResult :=
  match shortFormOf m view.span with
  | some sf =>
      let r := applyShortForm fo.short m sf
      { value := r.value, mem := r.mem, failure := none }
  | none =>
      let r := fo.materialize m view.span.ptr view.span.len SinkOutcome.zero
      { value := r.value, mem := r.mem,
        failure := match r.value with
          | some _ => none
          | none => some (raiseFusedFailureAction r.outcome) }

/-- The full source `fusedLoads`: `docView` first; on success the body runs and
the deferred `view.deinit()` is applied on every return path (short-form
success/failure, materialize success/failure).  The model returns `none` only
if the deferred release itself has no post-state. -/
def fusedLoadsDenotes (fo : FusedLoadsOps) (empty : Ptr) (m : Mem) (o : Ptr) :
    Option FusedLoadsResult :=
  match docView fo.input empty m o with
  | .fail _ m1 => some { value := none, mem := m1, failure := none }
  | .ok view m1 =>
      let body := fusedLoadsBody fo view m1
      match docViewDeinit fo.input view body.mem with
      | some m2 => some { body with mem := m2 }
      | none => none

/-- The body preserves the input/static cells and the live-value invariant for
both the short-form and materialize paths; a materialize null result carries
the exact `raiseFusedFailureAction` for its outcome. -/
theorem fusedLoadsBody_contract {fo : FusedLoadsOps} {input empty : Ptr}
    (hfo : fo.Admissible input empty) {m : Mem} (hwf : m.WF)
    {view : DocView}
    (hspan : ∀ i, i < view.span.len → view.span.ptr.Readable m i) :
    (fusedLoadsBody fo view m).mem.WF ∧
    (∀ (id : AllocId) (c : Cell), m.cells id = some c →
      (id = input.prov.id ∨ id = empty.prov.id) →
      (fusedLoadsBody fo view m).mem.cells id = some c) ∧
    (∀ v, (fusedLoadsBody fo view m).value = some v →
      v.prov.id ≠ input.prov.id ∧ v.prov.id ≠ empty.prov.id ∧
        ∃ c : Cell, (fusedLoadsBody fo view m).mem.cells v.prov.id = some c ∧
          c.gen = v.prov.gen) ∧
    ((fusedLoadsBody fo view m).failure = none ∨
      ∃ out : SinkOutcome,
        (fusedLoadsBody fo view m).failure = some (raiseFusedFailureAction out)) := by
  unfold fusedLoadsBody
  cases hsf : shortFormOf m view.span with
  | some sf =>
      have hnew := hfo.2.1 m hwf sf
      dsimp only
      exact ⟨hnew.1, hnew.2.1, hnew.2.2, Or.inl rfl⟩
  | none =>
      have hmat := hfo.2.2 m view.span.ptr view.span.len SinkOutcome.zero rfl hwf hspan
      dsimp only
      refine ⟨hmat.1, hmat.2.1, hmat.2.2, ?_⟩
      cases hv : (fo.materialize m view.span.ptr view.span.len SinkOutcome.zero).value with
      | some v => exact Or.inl rfl
      | none => exact Or.inr ⟨_, rfl⟩

/-! ## `fusedLoads` closure theorem -/

/-- The source `fusedLoads` memory/refcount/ownership contract: for a
well-formed memory with an input and static empty cell, the source returns
some value or null; the final memory is well-formed; the input and static empty
cells are preserved; a successful value is a live object distinct from both;
every post-`docView` return path—including short-form success/failure and
materialize success/failure—runs the deferred release exactly once; and a
materialize null result carries the `raiseFusedFailure` action. -/
theorem fusedLoads_contract {fo : FusedLoadsOps} {empty o : Ptr} {m : Mem}
    (hfo : fo.Admissible o empty)
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res : FusedLoadsResult,
      fusedLoadsDenotes fo empty m o = some res ∧
      res.mem.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → res.mem.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        res.mem.cells empty.prov.id = some c) ∧
      (∀ v, res.value = some v →
        v.prov.id ≠ o.prov.id ∧ v.prov.id ≠ empty.prov.id ∧
          ∃ c : Cell, res.mem.cells v.prov.id = some c ∧ c.gen = v.prov.gen) ∧
      (res.failure = none ∨
        ∃ out : SinkOutcome, res.failure = some (raiseFusedFailureAction out)) ∧
      (∀ (view : DocView) (m1 : Mem),
        docView fo.input empty m o = .ok view m1 →
        docViewDeinit fo.input view (fusedLoadsBody fo view m1).mem = some res.mem) := by
  have hAdm : fo.Admissible o empty := hfo
  rcases hfo with ⟨hops, hshort, hmat⟩
  rcases hops with ⟨hUni, hByt, hBA, hBufSpan, hBufAfter, hRelShape, hRelEx⟩
  cases hdoc : docView fo.input empty m o with
  | fail why m1 =>
      have hfail := docView_fail_preserves_input
        ⟨hUni, hByt, hBA, hBufSpan, hBufAfter, hRelShape, hRelEx⟩
        hempty hinput hdist hdoc
      obtain ⟨hm1, _, _⟩ := hfail
      have hwf1 : m1.WF := by rw [hm1]; exact hwf
      have hres : fusedLoadsDenotes fo empty m o =
          some { value := none, mem := m1, failure := none } := by
        simp [fusedLoadsDenotes, hdoc]
      refine ⟨{ value := none, mem := m1, failure := none }, hres, hwf1, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro c hc
        rw [hm1]; exact hc
      · intro c hc
        rw [hm1]; exact hc
      · intro v hv; cases hv
      · exact Or.inl rfl
      · intro view m1' hok
        cases hok
  | ok view m1 =>
      have hok := docView_success_view
        ⟨hUni, hByt, hBA, hBufSpan, hBufAfter, hRelShape, hRelEx⟩
        hwf hempty hinput hdist hdoc
      obtain ⟨hwf1, hin1, hem1, hvgood, hnone, hsome⟩ := hok
      have hspan : ∀ i, i < view.span.len → view.span.ptr.Readable m1 i := by
        intro i hi
        rcases hvgood with hz | hp
        · rw [hz.1] at hi; exact absurd hi (Nat.not_lt_zero _)
        · exact hp.2.2.2.2.1 i hi
      let body : FusedLoadsResult := fusedLoadsBody fo view m1
      have hbody : body.mem.WF ∧
          (∀ (id : AllocId) (c : Cell), m1.cells id = some c →
            (id = o.prov.id ∨ id = empty.prov.id) →
            body.mem.cells id = some c) ∧
          (∀ v, body.value = some v →
            v.prov.id ≠ o.prov.id ∧ v.prov.id ≠ empty.prov.id ∧
              ∃ c : Cell, body.mem.cells v.prov.id = some c ∧
                c.gen = v.prov.gen) ∧
          (body.failure = none ∨
            ∃ out : SinkOutcome,
              body.failure = some (raiseFusedFailureAction out)) := by
        have h := fusedLoadsBody_contract hAdm hwf1 hspan
        simpa only using h
      have hbodyDef : fusedLoadsBody fo view m1 = body := rfl
      obtain ⟨hbodyWF, hbodyPres, hbodyVal, hbodyFail⟩ := hbody
      cases hbuf : view.buffer with
      | none =>
          have hm1eq : m1 = m := hnone hbuf
          have hde : docViewDeinit fo.input view body.mem = some body.mem := by
            simp [docViewDeinit, hbuf]
          have hres : fusedLoadsDenotes fo empty m o =
              some { body with mem := body.mem } := by
            unfold fusedLoadsDenotes
            rw [hdoc]
            simp only
            rw [hbodyDef]
            rw [hde]
          refine ⟨{ body with mem := body.mem }, hres, hbodyWF, ?_, ?_, ?_,
            hbodyFail, ?_⟩
          · intro c hc
            have hc1 : m1.cells o.prov.id = some c := by rw [hm1eq]; exact hc
            exact hbodyPres o.prov.id c hc1 (Or.inl rfl)
          · intro c hc
            have hc1 : m1.cells empty.prov.id = some c := by rw [hm1eq]; exact hc
            exact hbodyPres empty.prov.id c hc1 (Or.inr rfl)
          · intro v hv
            exact hbodyVal v hv
          · intro view' m1' hok'
            cases hok' with
            | refl =>
                change docViewDeinit fo.input view (fusedLoadsBody fo view m1).mem =
                  some body.mem
                rw [hbodyDef]
                exact hde
      | some tok =>
          have htok := hsome tok hbuf
          obtain ⟨c0, hc0, hgen0, hm1set, htokEq⟩ := htok
          have hcell1 : m1.cells o.prov.id = some (addBorrow c0) := by
            rw [hm1set]
            show (m.setCell o.prov.id (addBorrow c0)).cells o.prov.id =
              some (addBorrow c0)
            simp [Mem.setCell]
          have hcellBody : body.mem.cells o.prov.id = some (addBorrow c0) :=
            hbodyPres o.prov.id (addBorrow c0) hcell1 (Or.inl rfl)
          obtain ⟨m2, hrel2⟩ := hRelEx body.mem o (addBorrow c0)
            hcellBody hgen0 (by simp [addBorrow])
          have hde : docViewDeinit fo.input view body.mem = some m2 := by
            simp [docViewDeinit, hbuf, htokEq, hrel2]
          have hres : fusedLoadsDenotes fo empty m o =
              some { body with mem := m2 } := by
            unfold fusedLoadsDenotes
            rw [hdoc]
            simp only
            rw [hbodyDef]
            rw [hde]
          have hshape := hRelShape body.mem o m2 hrel2
          obtain ⟨cr, hcr, hgenr, hbrr, hm2⟩ := hshape
          rw [hcellBody] at hcr
          have hcrEq : cr = addBorrow c0 := (Option.some.inj hcr).symm
          subst hcrEq
          have hm2' : m2 = body.mem.setCell o.prov.id c0 := by
            rw [hm2]
            show body.mem.setCell o.prov.id (subBorrow (addBorrow c0)) =
              body.mem.setCell o.prov.id c0
            rw [subBorrow_addBorrow]
          have hwf2 : m2.WF := by
            rw [hm2']
            exact Mem.setCell_wf hbodyWF hcellBody rfl
          have hcell2 : m2.cells o.prov.id = some c0 := by
            rw [hm2']
            show (body.mem.setCell o.prov.id c0).cells o.prov.id = some c0
            simp [Mem.setCell]
          refine ⟨{ body with mem := m2 }, hres, hwf2, ?_, ?_, ?_,
            hbodyFail, ?_⟩
          · intro c hc
            rw [hc0] at hc
            have hceq : c0 = c := Option.some.inj hc
            rw [← hceq]
            exact hcell2
          · intro c hc
            have hc1 : m1.cells empty.prov.id = some c := by
              rw [hm1set]
              show (if empty.prov.id = o.prov.id then some (addBorrow c0)
                else m.cells empty.prov.id) = some c
              rw [if_neg (Ne.symm hdist)]
              exact hc
            have hcBody : body.mem.cells empty.prov.id = some c :=
              hbodyPres empty.prov.id c hc1 (Or.inr rfl)
            rw [hm2']
            show (if empty.prov.id = o.prov.id then some c0
              else body.mem.cells empty.prov.id) = some c
            rw [if_neg (Ne.symm hdist)]
            exact hcBody
          · intro v hv
            obtain ⟨hvO, hvE, c, hc, hgen⟩ := hbodyVal v hv
            refine ⟨hvO, hvE, c, ?_, hgen⟩
            rw [hm2']
            show (if v.prov.id = o.prov.id then some c0
              else body.mem.cells v.prov.id) = some c
            rw [if_neg hvO]
            exact hc
          · intro view' m1' hok'
            cases hok' with
            | refl =>
                change docViewDeinit fo.input view (fusedLoadsBody fo view m1).mem =
                  some m2
                rw [hbodyDef]
                exact hde

/-! ## `zigolean_fused_materialize` call contract -/

/-- The extern call site in `fusedLoads` is the ABI-matched
`zigolean_fused_materialize` call: it receives the readable `docView` span and
the zeroed `sink.Outcome`, and its result satisfies the materialize contract.
The caller's null/value branching and `raiseFusedFailure` invocation are the
`fusedLoadsBody`/`fusedLoads_contract` branch contract. -/
theorem zigolean_fused_materialize_contract {fo : FusedLoadsOps} {input empty : Ptr}
    (hfo : fo.Admissible input empty) {m : Mem} (hwf : m.WF)
    {view : DocView} (hspan : ∀ i, i < view.span.len →
      view.span.ptr.Readable m i) :
    fusedMaterializeAbiMatch ∧
    SinkOutcome.zero = ⟨0, 0, 0⟩ ∧
    (∀ out0, out0 = SinkOutcome.zero →
      MaterializeContract input empty m
        (fo.materialize m view.span.ptr view.span.len out0)) := by
  refine ⟨fused_materialize_abi_match, by decide, ?_⟩
  intro out0 ho
  exact hfo.2.2 m view.span.ptr view.span.len out0 ho hwf hspan

/-! ## Axiom census -/

#print axioms jsonExtSourceSliceTexts
#print axioms py_buffer_layout_contract
#print axioms PyBufferLayout.pinned_assumptions
#print axioms PyBuffer.zero_fields
#print axioms py_buffer_length_read
#print axioms Py_buffer_contract
#print axioms sink_outcome_layout
#print axioms SinkOutcome.zero_fields
#print axioms raiseFusedFailure_contract
#print axioms isSubtype_layout
#print axioms isSubtype_contract
#print axioms isSubtype_alignment
#print axioms docView_bytes_direct_read_from_oracle
#print axioms docView_bytearray_pair_from_oracle
#print axioms docView_source_denotation
#print axioms docView_source_contract
#print axioms docView_source_span_readable
#print axioms docView_source_release_once
#print axioms docView_bytes_direct_layout
#print axioms docView_bytes_direct_span
#print axioms docView_buffer_branch_contract
#print axioms fused_materialize_abi_match
#print axioms materialize_export_fail_mapping
#print axioms fusedLoadsBody_contract
#print axioms fusedLoads_contract
#print axioms zigolean_fused_materialize_contract

end Zjson.MemoryBridge
