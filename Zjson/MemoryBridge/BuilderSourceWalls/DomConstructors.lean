/-
Builder DOM constructor source walls from `python/src/zigolean_dom.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

def builderInputWallsDomConstructors : List BuilderSourceWall :=
  [ ⟨"newBigInt", "python/src/zigolean_dom.zig",
      "pub fn newBigInt(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1000, 1003,
      "externCall/tryStmt/cStringTransition/pointerString",
      "newBigInt: `try cString` failure propagation, cString scratch ensure/copy/NUL-terminator transition, plus PyLong_FromString extern call and a pointer-to-string content relation; the partial scratch bounds and CPython post do not tie doc/start/len to the returned pointer or model the cString failure branch"⟩
  , ⟨"newFloatLexeme", "python/src/zigolean_dom.zig",
      "pub fn newFloatLexeme(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1007, 1012,
      "externCall/tryStmt/cStringTransition/pointerString/floatResultTest",
      "newFloatLexeme: `try cString` failure propagation, cString transition/failure, PyOS_string_to_double pointer content, PyErr_Occurred result test and the newFloat bit conversion are not tied to the pinned doc/start/len inputs; the row remains a wall"⟩
  , ⟨"newUtf8String", "python/src/zigolean_dom.zig",
      "pub fn newUtf8String(p: [*]const u8, len: usize) Fail!*PyObject {", 1033, 1035,
      "externCall/pointerSlice/stringContentRelation",
      "newUtf8String: PyUnicode_FromStringAndSize extern call; its post bounds the code-point count and scalar discipline but does not relate the resulting string's code points to the bytes at p within len, so no exact content denotation is closed"⟩ ]

def builderInputWallZ0FeaturesDomConstructors : List (String × List String) :=
  [ ⟨"newBigInt",
      ["extern-call", "try-stmt", "cString-transition", "scratch-slice",
       "pointer-to-string"]⟩
  , ⟨"newFloatLexeme",
      ["extern-call", "try-stmt", "cString-transition", "scratch-slice",
       "pointer-to-string", "float-result-test"]⟩
  , ⟨"newUtf8String",
      ["extern-call", "pointer-slice", "string-content-relation"]⟩ ]

end Zjson.MemoryBridge
