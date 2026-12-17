/-
Parse-level behavior scenarios for the record unit with a nullable pointer
field: `const Node = extern struct { payload: u32, next: ?*Node };` followed
by one function over the closed node types.

Each scenario drives the public entry point `parse : String → Except
ParseError Module` and asserts the whole resulting value at build time. The
admitted sources are complete record units; the rejected sources are
base-stable forms whose rejection kind and span do not change when record
units are admitted. Every rejection span is derived from the source's own
bytes with `findToken?`, never retyped.
-/

import Zjson.Surface.Contract

namespace Zjson.Surface
namespace NodeContract

/-! ## The record header and the admitted units -/

/-- The record declaration line shared by every admitted record unit. -/
def recordHeader : String :=
  "const Node = extern struct { payload: u32, next: ?*Node };"

/-- The reversal unit: typed declarations, unwrap, field read, field store,
nullable coercion, `!=` with `null`, and `return`. -/
def nodeReverse : String :=
  recordHeader ++ "\n\n" ++
  "fn reverse(head: ?*Node) ?*Node {\n" ++
  "    var prev: ?*Node = null;\n" ++
  "    var curr: ?*Node = head;\n" ++
  "    while (curr != null) {\n" ++
  "        const n = curr.?;\n" ++
  "        const next = n.next;\n" ++
  "        n.next = prev;\n" ++
  "        prev = n;\n" ++
  "        curr = next;\n" ++
  "    }\n" ++
  "    return prev;\n" ++
  "}"

/-- A field read of `payload`. -/
def nodePeek : String :=
  recordHeader ++ "\n\n" ++ "fn peek(p: *Node) u32 { return p.payload; }"

/-- An equality comparison with `null` at `?*Node`. -/
def nodeIsNull : String :=
  recordHeader ++ "\n\n" ++ "fn isNull(p: ?*Node) bool { return p == null; }"

/-- A field store and a returned field read. -/
def nodeSetPayload : String :=
  recordHeader ++ "\n\n" ++
  "fn setPayload(p: *Node, v: u32) u32 { p.payload = v; return p.payload; }"

/-- A field read of `next` returned at `?*Node`. -/
def nodeNext : String :=
  recordHeader ++ "\n\n" ++ "fn nextOf(n: *Node) ?*Node { return n.next; }"

/-- An unwrap `.?` of an optional pointer. -/
def nodeUnwrap : String :=
  recordHeader ++ "\n\n" ++ "fn deref(p: ?*Node) *Node { return p.?; }"

/-- Pointer equality at `?*Node`. -/
def nodeSame : String :=
  recordHeader ++ "\n\n" ++ "fn same(p: ?*Node, q: ?*Node) bool { return p == q; }"

/-- A `*Node → ?*Node` coercion in `!=`. -/
def nodeDiffers : String :=
  recordHeader ++ "\n\n" ++
  "fn differs(p: *Node, q: ?*Node) bool { return p != q; }"

/-- A field read compared with `null`. -/
def nodeHasNext : String :=
  recordHeader ++ "\n\n" ++
  "fn hasNext(n: *Node) bool { return n.next != null; }"

/-- A literal at the expected `u32` type in `u32` equality. -/
def nodePayloadZero : String :=
  recordHeader ++ "\n\n" ++
  "fn payloadZero(p: *Node) bool { return p.payload == 0; }"

/-- `u32` local arithmetic and mutation. -/
def nodeBump : String :=
  recordHeader ++ "\n\n" ++
  "fn bump(p: *Node) u32 { var v = p.payload; v = v + 1; return v; }"

/-! ## The admitted units parse -/

#guard (parse nodeReverse).isOk

#guard (parse nodePeek).isOk

#guard (parse nodeIsNull).isOk

#guard (parse nodeSetPayload).isOk

#guard (parse nodeNext).isOk

#guard (parse nodeUnwrap).isOk

#guard (parse nodeSame).isOk

#guard (parse nodeDiffers).isOk

#guard (parse nodeHasNext).isOk

#guard (parse nodePayloadZero).isOk

#guard (parse nodeBump).isOk

/-! ## Base-stable rejections: exact kind and exact span -/

/-- The expected rejection whose span starts at the first occurrence of
`needle` in `src` and covers `needle`'s bytes. -/
def expectedAt (src needle : String) (kind : ParseErrorKind) : Option ParseError :=
  (findToken? src needle).map fun o =>
    { span := Span.of o (o + needle.length), kind := kind }

/-- An optional parameter type outside the admitted set. -/
def optionalParamSource : String := "fn f(x: ?u8) u8 { return 0; }"

def expectedOptionalParamError? : Option ParseError :=
  expectedAt optionalParamSource "?" (.unsupportedOperator "?")

def optionalParamRejected? : Option ParseError := errOf? optionalParamSource

#guard optionalParamRejected? == expectedOptionalParamError?

/-- A pointer type outside the admitted set. -/
def pointerTypeSource : String := "fn f(x: *u8) u8 { return 0; }"

def expectedPointerTypeError? : Option ParseError :=
  expectedAt pointerTypeSource "*u8" (.unsupportedType "pointer type")

def pointerTypeRejected? : Option ParseError := errOf? pointerTypeSource

#guard pointerTypeRejected? == expectedPointerTypeError?

/-- A field access other than `.len`. -/
def fieldAccessSource : String := "fn f(x: u32) u32 { return x.payload; }"

def expectedFieldAccessError? : Option ParseError :=
  expectedAt fieldAccessSource ".payload" (.unsupportedField "payload")

def fieldAccessRejected? : Option ParseError := errOf? fieldAccessSource

#guard fieldAccessRejected? == expectedFieldAccessError?

/-- The `null` literal outside the admitted set. -/
def nullLiteralSource : String := "fn f() u32 { return null; }"

def expectedNullLiteralError? : Option ParseError :=
  expectedAt nullLiteralSource "null" (.unsupportedKeyword "null")

def nullLiteralRejected? : Option ParseError := errOf? nullLiteralSource

#guard nullLiteralRejected? == expectedNullLiteralError?

/-- A top-level declaration other than a function. -/
def constDeclSource : String := "const x = 1;"

def expectedConstDeclError? : Option ParseError :=
  expectedAt constDeclSource "const" (.unsupportedForm "top-level declaration")

def constDeclRejected? : Option ParseError := errOf? constDeclSource

#guard constDeclRejected? == expectedConstDeclError?

/-- A multiplicative operator outside the admitted set. -/
def starOperatorSource : String := "fn f() u8 { return 1 * 2; }"

def expectedStarOperatorError? : Option ParseError :=
  expectedAt starOperatorSource "*" (.unsupportedOperator "*")

def starOperatorRejected? : Option ParseError := errOf? starOperatorSource

#guard starOperatorRejected? == expectedStarOperatorError?

/-- A builtin other than `@as` and `@intCast`. -/
def builtinSource : String := "fn f() u8 { return @ptrCast(p); }"

def expectedBuiltinError? : Option ParseError :=
  expectedAt builtinSource "@ptrCast" (.unsupportedBuiltin "@ptrCast")

def builtinRejected? : Option ParseError := errOf? builtinSource

#guard builtinRejected? == expectedBuiltinError?

/-- A function call, spanned from the callee through the opening parenthesis. -/
def callSource : String := "fn f() u8 { return g(1); }"

def expectedCallError? : Option ParseError :=
  expectedAt callSource "g(" (.unsupportedForm "function call")

def callRejected? : Option ParseError := errOf? callSource

#guard callRejected? == expectedCallError?

/-- An `orelse` expression, rejected where the statement's `;` was required. -/
def orelseSource : String := "fn f() u8 { return 1 orelse 2; }"

def expectedOrelseError? : Option ParseError :=
  expectedAt orelseSource "orelse" (.unexpectedToken "';'" "orelse")

def orelseRejected? : Option ParseError := errOf? orelseSource

#guard orelseRejected? == expectedOrelseError?

end NodeContract
end Zjson.Surface
