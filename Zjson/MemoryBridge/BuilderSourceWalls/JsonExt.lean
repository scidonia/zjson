/-
JSON-extension source walls from `python/src/zigolean_json_ext.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

def builderInputWallsJsonExt : List BuilderSourceWall :=
  [ ⟨"Py_buffer", "python/src/zigolean_json_ext.zig",
      "const Py_buffer = extern struct {", 60, 72,
      "externStructLayout",
      "Py_buffer: C ABI aggregate layout not derived from source"⟩
  , ⟨"raiseFusedFailure", "python/src/zigolean_json_ext.zig",
      "fn raiseFusedFailure(out: *sink.Outcome) void {", 904, 911,
      "errorSwitch/externCall/aggregateLayout",
      "raiseFusedFailure: switch over error status, PyErr_* C calls and sink.Outcome fields"⟩
  , ⟨"isSubtype", "python/src/zigolean_json_ext.zig",
      "fn isSubtype(obj: *PyObject, t: *PyTypeObject) bool {", 938, 941,
      "alignmentCast/pointerFieldRead/orelse/externCall",
      "isSubtype: @ptrCast(@alignCast(...)), pointer field read obj.ob_type, orelse and extern PyType_IsSubtype"⟩
  , ⟨"docView", "python/src/zigolean_json_ext.zig",
      "inline fn docView(obj: ?*PyObject) ?DocView {", 945, 1020,
      "optionalArgument/subtypeDispatch/externCalls/zeroes/optionalUnwrap/casts/returns",
      "docView: optional argument orelse, exact-type/subtype dispatch, extern CPython calls (PyErr_*, PyUnicode_AsUTF8AndSize, PyByteArray_AsString/Size, PyObject_GetBuffer, PyBuffer_Release), direct PyVarObject/PyBytes data reads, std.mem.zeroes(Py_buffer), optional unwrap p.?/buffer.buf.?, @ptrCast, integer casts and branch returns; pinned SourceSlices slice with no source-denotation row"⟩
  , ⟨"fusedLoads", "python/src/zigolean_json_ext.zig",
      "inline fn fusedLoads(args: [*]const ?*PyObject) ?*PyObject {", 1028, 1052,
      "defer/methodCall/qualifiedCall/earlyReturnOrelse/externCall/sinkOutcome",
      "fusedLoads: defer view.deinit(), `docView(args[0]) orelse return null` early-return orelse, qualified dom.newEmptyList/newEmptyDict/newTrue/newNone/newFalse calls, extern zigolean_fused_materialize, sink.Outcome initialization/fields and raiseFusedFailure"⟩
  , ⟨"zigolean_fused_materialize", "python/src/zigolean_json_ext.zig",
      "extern fn zigolean_fused_materialize(", 1227, 1231,
      "externBoundary/ABI",
      "zigolean_fused_materialize: cross-module extern boundary/ABI and hidden export call"⟩ ]

def builderInputWallZ0FeaturesJsonExt : List (String × List String) :=
  [ ⟨"Py_buffer",
      ["extern-struct-layout", "optional-pointer-fields", "extern-struct-abi"]⟩
  , ⟨"raiseFusedFailure",
      ["switch-stmt", "error-set-switch", "extern-call",
       "aggregate-layout"]⟩
  , ⟨"isSubtype",
      ["extern-struct-layout", "align-cast", "ptr-cast",
       "extern-call", "orelse-return"]⟩
  , ⟨"docView",
      ["optional-argument", "orelse-return", "extern-call",
       "std-mem-zeroes", "optional-unwrap", "ptr-cast", "align-cast",
       "int-cast", "extern-struct-layout", "extern-global-address",
       "defer", "aggregate-layout"]⟩
  , ⟨"fusedLoads",
      ["defer", "orelse-early-return", "extern-call",
       "method-call", "qualified-call", "aggregate-layout"]⟩
  , ⟨"zigolean_fused_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]

end Zjson.MemoryBridge
