/-
Source-level denotations for the CPython direct-bytes sink in
`python/src/zigolean_json_ext.zig`: `verifyBytesSink` and the `BytesSink`
`grow`/`release`/`finish`/`take` methods.

The slices are pinned by exact text and SHA-256 digest.  The models keep the
source's early returns and ownership transitions explicit over the abstract
results of the CPython private `_PyBytes_Resize` and `PyBytes_*` calls: the
module-init probe installs `bytes_sink_ready` only after a successful resize,
pointer query, length check and dataPrefix check; `grow` creates or resizes and
clears the owned pointer on a failed resize; `release` drops the owned object
once; `finish` trims or clears; `take` transfers ownership and clears the
sink.  The interpreter/allocator call semantics remain the external X4/X5
boundary.  `Encoder.Checks` verifies the source pin anchors and digest shapes.
-/
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

/-! ## Pinned source slices -/

/-- Exact text of the `bytes_sink_ready` module-init declaration
(`python/src/zigolean_json_ext.zig:4437`),
sha256 `a3930a97b5a621d21eb08905474d45eccf6d585e88b97cc0d5979d978fbb6869`. -/
def bytesSinkReadyDeclSourceText : String :=
  "var bytes_sink_ready: bool = false;\n"

def bytesSinkReadyDeclSha256 : String :=
  "a3930a97b5a621d21eb08905474d45eccf6d585e88b97cc0d5979d978fbb6869"

/-- Exact text of `verifyBytesSink`
(`python/src/zigolean_json_ext.zig:4443-4464`),
sha256 `307106578083f6804f21b423adb154ef813c09fb8a9eeace8201e58de74177c8`. -/
def verifyBytesSinkSourceText : String :=
  "fn verifyBytesSink() void {\n" ++
  "    const resize = _PyBytes_Resize orelse return;\n" ++
  "    var obj: ?*PyObject = PyBytes_FromStringAndSize(\"abcd\"[0..4].ptr, 4) orelse {\n" ++
  "        PyErr_Clear();\n" ++
  "        return;\n" ++
  "    };\n" ++
  "    var p = obj;\n" ++
  "    if (resize(&p, 16) != 0) {\n" ++
  "        // On failure CPython has already dropped the object.\n" ++
  "        PyErr_Clear();\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    obj = p;\n" ++
  "    defer Py_DecRef(obj);\n" ++
  "    const data = PyBytes_AsString(obj) orelse {\n" ++
  "        PyErr_Clear();\n" ++
  "        return;\n" ++
  "    };\n" ++
  "    if (PyBytes_Size(obj) != 16) return;\n" ++
  "    if (!std.mem.eql(u8, data[0..4], \"abcd\")) return;\n" ++
  "    bytes_sink_ready = true;\n" ++
  "}\n"

def verifyBytesSinkSha256 : String :=
  "307106578083f6804f21b423adb154ef813c09fb8a9eeace8201e58de74177c8"

/-- Exact text of the `BytesSink` struct and its four methods
(`python/src/zigolean_json_ext.zig:4471-4515`),
sha256 `ecba280bd867792d0d4c9774566d2057ca899fbf6553a029f94bd0bbb497b5cd`. -/
def bytesSinkSourceText : String :=
  "const BytesSink = struct {\n" ++
  "    obj: ?*PyObject = null,\n" ++
  "\n" ++
  "    fn grow(ctx: *anyopaque, old: ?[*]u8, len: usize, new_cap: usize) ?[*]u8 {\n" ++
  "        _ = old;\n" ++
  "        _ = len;\n" ++
  "        const self: *BytesSink = @ptrCast(@alignCast(ctx));\n" ++
  "        const resize = _PyBytes_Resize orelse return null;\n" ++
  "        var p: ?*PyObject = self.obj;\n" ++
  "        if (p == null) {\n" ++
  "            p = PyBytes_FromStringAndSize(null, @intCast(new_cap)) orelse return null;\n" ++
  "        } else if (resize(&p, @intCast(new_cap)) != 0) {\n" ++
  "            // On failure CPython has already dropped the old object.\n" ++
  "            self.obj = null;\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        self.obj = p;\n" ++
  "        return PyBytes_AsString(p);\n" ++
  "    }\n" ++
  "\n" ++
  "    fn release(ctx: *anyopaque) void {\n" ++
  "        const self: *BytesSink = @ptrCast(@alignCast(ctx));\n" ++
  "        if (self.obj) |obj| Py_DecRef(obj);\n" ++
  "        self.obj = null;\n" ++
  "    }\n" ++
  "\n" ++
  "    /// Shrink the object to the bytes actually written.  False means the\n" ++
  "    /// resize raised its own exception.\n" ++
  "    fn finish(self: *BytesSink, len: usize) bool {\n" ++
  "        const resize = _PyBytes_Resize orelse return false;\n" ++
  "        var p: ?*PyObject = self.obj;\n" ++
  "        if (resize(&p, @intCast(len)) != 0) {\n" ++
  "            self.obj = null;\n" ++
  "            return false;\n" ++
  "        }\n" ++
  "        self.obj = p;\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "\n" ++
  "    fn take(self: *BytesSink) ?*PyObject {\n" ++
  "        const obj = self.obj;\n" ++
  "        self.obj = null;\n" ++
  "        return obj;\n" ++
  "    }\n" ++
  "};\n"

def bytesSinkSha256 : String :=
  "ecba280bd867792d0d4c9774566d2057ca899fbf6553a029f94bd0bbb497b5cd"

theorem sinkSource_pin_shape :
    bytesSinkReadyDeclSha256.length = 64 ∧
      verifyBytesSinkSha256.length = 64 ∧ bytesSinkSha256.length = 64 := by decide

/-- The declaration's initial flag value before module init runs the probe. -/
def bytesSinkReadyInitial : Bool := false

theorem bytesSinkReady_initial_false : bytesSinkReadyInitial = false := rfl

/-! ## `verifyBytesSink` module-init probe -/

/-- The probe's outcome: whether `bytes_sink_ready` is set, the error-clear and
reference-release trace, and whether a failed resize dropped the object. -/
structure VerifySinkResult where
  ready : Bool := false
  cleared : Nat := 0
  decRefs : List Nat := []
  droppedByResize : Bool := false
deriving Repr, DecidableEq

/-- Source `verifyBytesSink` over the abstract CPython call results: the resize
symbol availability, the bytes-object creation result, the resize code, the
`PyBytes_AsString` result, the size, and the first four bytes. -/
def verifyBytesSinkSource (resizeAvailable : Bool) (created : Option Nat)
    (resizeCode : Int) (data : Option Nat) (size : Int) (dataPrefix : List Nat) :
    VerifySinkResult :=
  if resizeAvailable then
    match created with
    | none => { cleared := 1 }
    | some obj =>
        if resizeCode = 0 then
          match data with
          | none => { cleared := 1, decRefs := [obj] }
          | some _ =>
              if size = 16 then
                if dataPrefix = [97, 98, 99, 100] then
                  { ready := true, decRefs := [obj] }
                else { decRefs := [obj] }
              else { decRefs := [obj] }
        else { cleared := 1, droppedByResize := true }
  else {}

theorem verifyBytesSink_source_ready_iff (resizeAvailable : Bool)
    (created : Option Nat) (resizeCode : Int) (data : Option Nat)
    (size : Int) (dataPrefix : List Nat) :
    (verifyBytesSinkSource resizeAvailable created resizeCode data size dataPrefix).ready = true ↔
      resizeAvailable = true ∧ ∃ obj, created = some obj ∧ resizeCode = 0 ∧
        (∃ d, data = some d) ∧ size = 16 ∧ dataPrefix = [97, 98, 99, 100] := by
  unfold verifyBytesSinkSource
  cases resizeAvailable with
  | false => simp
  | true =>
      simp only [if_true]
      cases created with
      | none => simp
      | some obj =>
          dsimp only
          by_cases hrc : resizeCode = 0
          · simp only [if_pos hrc]
            cases data with
            | none => simp
            | some d =>
                dsimp only
                by_cases hs : size = 16
                · simp only [if_pos hs]
                  by_cases hp : dataPrefix = [97, 98, 99, 100]
                  · simp [hp, hrc, hs]
                  · simp [hp, hrc, hs]
                · simp [hs]
          · simp only [if_neg hrc]
            simp [hrc]

/-- A failed creation clears its error before any resize or release. -/
theorem verifyBytesSink_creation_failure (resizeCode : Int) (data : Option Nat)
    (size : Int) (dataPrefix : List Nat) :
    verifyBytesSinkSource true none resizeCode data size dataPrefix =
      { ready := false, cleared := 1, decRefs := [], droppedByResize := false } := by
  simp [verifyBytesSinkSource]

/-- A failed resize clears its error and drops the object without a separate
`Py_DecRef` (CPython already dropped it). -/
theorem verifyBytesSink_resize_failure (obj : Nat) (resizeCode : Int)
    (data : Option Nat) (size : Int) (dataPrefix : List Nat) (h : resizeCode ≠ 0) :
    verifyBytesSinkSource true (some obj) resizeCode data size dataPrefix =
      { ready := false, cleared := 1, decRefs := [], droppedByResize := true } := by
  unfold verifyBytesSinkSource
  simp [h]

/-- After a successful resize the deferred release runs on every exit, and a
null data pointer clears the error. -/
theorem verifyBytesSink_data_failure (obj : Nat) (size : Int) (dataPrefix : List Nat) :
    verifyBytesSinkSource true (some obj) 0 none size dataPrefix =
      { ready := false, cleared := 1, decRefs := [obj], droppedByResize := false } := by
  simp [verifyBytesSinkSource]

/-- A successful size and dataPrefix check enables the sink; a mismatch returns
without clearing an error and still releases the trial object. -/
theorem verifyBytesSink_mismatch (obj : Nat) (d : Nat) (size : Int)
    (dataPrefix : List Nat) (h : size ≠ 16 ∨ dataPrefix ≠ [97, 98, 99, 100]) :
    (verifyBytesSinkSource true (some obj) 0 (some d) size dataPrefix).ready = false ∧
      (verifyBytesSinkSource true (some obj) 0 (some d) size dataPrefix).decRefs = [obj] ∧
      (verifyBytesSinkSource true (some obj) 0 (some d) size dataPrefix).cleared = 0 := by
  unfold verifyBytesSinkSource
  by_cases hs : size = 16
  · have hp : dataPrefix ≠ [97, 98, 99, 100] := by
      rcases h with h | h
      · exact absurd hs h
      · exact h
    simp [hs, hp]
  · simp [hs]

/-- With the resize symbol missing the probe returns immediately and never
touches the flag or the exception state. -/
theorem verifyBytesSink_no_resize_symbol (created : Option Nat) (resizeCode : Int)
    (data : Option Nat) (size : Int) (dataPrefix : List Nat) :
    verifyBytesSinkSource false created resizeCode data size dataPrefix = {} := by
  simp [verifyBytesSinkSource]

/-! ## `BytesSink` ownership transitions -/

/-- The one owned object slot of the sink. -/
structure SinkState where
  obj : Option Nat := none
deriving Repr, DecidableEq

structure GrowResult where
  state : SinkState
  returned : Option Nat
  droppedByResize : Bool := false
deriving Repr, DecidableEq

/-- Source `BytesSink.grow`: the resize symbol is checked first; an empty sink
allocates a fresh bytes object, a non-empty sink resizes it and clears the slot
on failure, and the returned data pointer is the `PyBytes_AsString` result. -/
def bytesSinkGrowSource (s : SinkState) (resizeAvailable : Bool)
    (created : Option Nat) (resized : Option Nat) (dataPtr : Option Nat) :
    GrowResult :=
  if resizeAvailable then
    match s.obj with
    | none =>
        match created with
        | none => { state := s, returned := none }
        | some p => { state := { obj := some p }, returned := dataPtr }
    | some _ =>
        match resized with
        | some p => { state := { obj := some p }, returned := dataPtr }
        | none => { state := { obj := none }, returned := none,
                    droppedByResize := true }
  else { state := s, returned := none }

theorem bytesSinkGrow_source_no_resize (s : SinkState) (created : Option Nat)
    (resized : Option Nat) (dataPtr : Option Nat) :
    bytesSinkGrowSource s false created resized dataPtr =
      { state := s, returned := none, droppedByResize := false } := by
  simp [bytesSinkGrowSource]

theorem bytesSinkGrow_source_empty_create (created : Option Nat)
    (resized : Option Nat) (dataPtr : Option Nat) :
    let s : SinkState := { obj := none }
    bytesSinkGrowSource s true created resized dataPtr =
      match created with
      | none => { state := s, returned := none, droppedByResize := false }
      | some p => { state := { obj := some p }, returned := dataPtr,
                    droppedByResize := false } := by
  simp [bytesSinkGrowSource]

theorem bytesSinkGrow_source_resize_success (old p : Nat)
    (created : Option Nat) (dataPtr : Option Nat) :
    bytesSinkGrowSource { obj := some old } true created (some p) dataPtr =
      { state := { obj := some p }, returned := dataPtr, droppedByResize := false } := by
  simp [bytesSinkGrowSource]

/-- A failed resize clears the owned slot instead of retaining the destroyed
object. -/
theorem bytesSinkGrow_source_resize_failure (old : Nat)
    (created : Option Nat) (dataPtr : Option Nat) :
    bytesSinkGrowSource { obj := some old } true created none dataPtr =
      { state := { obj := none }, returned := none, droppedByResize := true } := by
  simp [bytesSinkGrowSource]

/-- Source `BytesSink.release`: drop the owned object once and clear the slot. -/
def bytesSinkReleaseSource (s : SinkState) : SinkState × List Nat :=
  match s.obj with
  | none => ({ obj := none }, [])
  | some o => ({ obj := none }, [o])

theorem bytesSinkRelease_source (s : SinkState) :
    bytesSinkReleaseSource s = ({ obj := none }, s.obj.toList) := by
  unfold bytesSinkReleaseSource
  cases s.obj with
  | none => simp
  | some o => simp

structure FinishResult where
  state : SinkState
  ok : Bool
deriving Repr, DecidableEq

/-- Source `BytesSink.finish`: a missing resize symbol leaves state and returns
false; a resize failure clears the slot and returns false; success installs the
resized object and returns true. -/
def bytesSinkFinishSource (s : SinkState) (resizeAvailable : Bool)
    (resized : Option Nat) : FinishResult :=
  if resizeAvailable then
    match resized with
    | some p => { state := { obj := some p }, ok := true }
    | none => { state := { obj := none }, ok := false }
  else { state := s, ok := false }

theorem bytesSinkFinish_source_no_resize (s : SinkState) (resized : Option Nat) :
    bytesSinkFinishSource s false resized = { state := s, ok := false } := by
  simp [bytesSinkFinishSource]

theorem bytesSinkFinish_source_success (s : SinkState) (p : Nat) :
    bytesSinkFinishSource s true (some p) =
      { state := { obj := some p }, ok := true } := by
  simp [bytesSinkFinishSource]

theorem bytesSinkFinish_source_failure (s : SinkState) :
    bytesSinkFinishSource s true none =
      { state := { obj := none }, ok := false } := by
  simp [bytesSinkFinishSource]

/-- Source `BytesSink.take`: return the owned object and clear the slot. -/
def bytesSinkTakeSource (s : SinkState) : Option Nat × SinkState :=
  (s.obj, { obj := none })

theorem bytesSinkTake_source (s : SinkState) :
    bytesSinkTakeSource s = (s.obj, { obj := none }) ∧
      (bytesSinkTakeSource s).2 = { obj := none } := by
  simp [bytesSinkTakeSource]

#print axioms sinkSource_pin_shape
#print axioms bytesSinkReady_initial_false
#print axioms verifyBytesSink_source_ready_iff
#print axioms verifyBytesSink_creation_failure
#print axioms verifyBytesSink_resize_failure
#print axioms verifyBytesSink_data_failure
#print axioms verifyBytesSink_mismatch
#print axioms verifyBytesSink_no_resize_symbol
#print axioms bytesSinkGrow_source_no_resize
#print axioms bytesSinkGrow_source_empty_create
#print axioms bytesSinkGrow_source_resize_success
#print axioms bytesSinkGrow_source_resize_failure
#print axioms bytesSinkRelease_source
#print axioms bytesSinkFinish_source_no_resize
#print axioms bytesSinkFinish_source_success
#print axioms bytesSinkFinish_source_failure
#print axioms bytesSinkTake_source

end Zjson.CPython
