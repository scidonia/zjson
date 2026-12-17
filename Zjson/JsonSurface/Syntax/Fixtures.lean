/-
Source fixtures for the measured JSON fragment.

Each admitted fixture is a small Lean string constant that reproduces a
syntactic form the pinned kernel uses, with the kernel anchor it reproduces
named in a comment. The corpus is deliberately not a copy of the kernel: its
job is to exercise forms, so one or more fixtures cover each of the 31 census
rows. Each reject fixture is a realistic source at the position Zig would
permit the form, with the expected stable code and exact byte span.

All sources are ASCII, so a byte offset equals a character offset.
-/

import Zjson.JsonSurface.Syntax.Error

namespace Zjson.JsonSurface.Syntax

namespace Fixtures

/-! ## Admitted corpus

Every fixture below is admitted. Together they exercise all 31 nonzero census
rows of `json-surface/spec/zig-surface-json.md`. -/

/-- `walk.zig:43-109`: layout constants, an `extern struct` layout, a
`comptime` block, and an `extern fn`. -/
def kernelHeader : String :=
  "const REC_SIZE = @sizeOf(Rec); const TAG_OFF = @offsetOf(Rec, \"tag\"); " ++
  "const Rec = extern struct { tag: c_int, win: [*]const u8, }; " ++
  "comptime { @compileError(\"bad\"); } " ++
  "extern fn write(p: [*]const u8, q: *const c_uint) c_uint;"

/-- `walk.zig:143-158`: the `Writer` record and its `push`. -/
def writerStruct : String :=
  "const Writer = struct { rec: [*]u64, count: u64, " ++
  "fn push(t: *Writer, tag: u6, start: u6, stop: u6) void { " ++
  "t.rec[@intCast(t.count)] = tag | (start << 4) | (stop << 34); " ++
  "t.count += 1; } };"

/-- `walk.zig:177-183`: the `pub` configuration record with field defaults. -/
def configStruct : String :=
  "pub const Config = struct { validate_only: bool = false, };"

/-- `walk.zig:160-176`: the writer context record. -/
def ctxStruct : String :=
  "const Ctx = struct { tw: Writer, win: [*]const u8, };"

/-- `walk.zig:207-209`: the whitespace test and its `or` chain. -/
def isWs : String :=
  "fn isWs(c: u8) bool { return c == ' ' or c == '\\n' or c == '\\r' or c == '\\t'; }"

/-- `walk.zig:208-259`: the numeric grammar's forms: `if` expression, vector
type, casts, pointer alignment, and a `while` with a single-statement body. -/
def numGrammar : String :=
  "inline fn numGrammar(comptime fast_num: bool, m: u64, q: [*]const u8) u64 { " ++
  "const n = if (m == 0xFFFF) 16 else @as(u64, @bitCast(@as(u32, @truncate(m)))); " ++
  "var v: @Vector(16, u8) = undefined; const s = @splat(q[0]); " ++
  "const z = @ctz(m); " ++
  "const w = @as(*align(1) const @Vector(16, u8), @ptrCast(q)).*; " ++
  "while (fast_num and n > 0) n += 1; return @intCast(n); }"

/-- `walk.zig:290`: the walk body's parameters and its `_ = is_key` discard. -/
def walkBodyHeader : String :=
  "inline fn walkBody(comptime cfg: Config, is_key: bool) c_int { " ++
  "_ = is_key; var count: u64 = 0; return 0; }"

/-- `walk.zig:297-299`: a `comptime` condition with an `else` branch. -/
def comptimeBranch : String :=
  "fn f(cfg: Config) void { if (comptime cfg.validate_only) { } else { } }"

/-- `walk.zig:271`: a `while` with a continue-expression assignment. -/
def continueLoop : String :=
  "fn f(i: u64, ln: u64) void { while (i < ln) : (i += 1) { } }"

/-- `walk.zig:773-815`: the parameterised container returning a `struct` whose
function carries `callconv(.c)`. -/
def instanceContainer : String :=
  "pub fn Instance(comptime cfg: Config) type { return struct { " ++
  "pub fn walkNopol(self: *Val, w: Writer) callconv(.c) c_int { " ++
  "_ = self; _ = w; return 0; } }; }"

/-- `walk_matched.zig:8-28`: an `@import` and the `comptime { @export(…) }`
block. -/
def matchedRoot : String :=
  "const walk = @import(\"walk.zig\"); " ++
  "comptime { @export(&Val.walkNopol, .{ .name = \"walk_nopol\", }); }"

/-- `walk.zig:727`: a named struct literal whose fields are struct literals. -/
def namedStructInit : String :=
  "fn f(rec: [*]u64, win: [*]const u8) Ctx { " ++
  "var c = Ctx{ .tw = .{ .rec = rec, }, .win = win, }; return c; }"

/-- `walk.zig:210-211`, `:231`: scalar comparisons with `and`/`or` and a
single-statement `while` body. -/
def scalarBranches : String :=
  "fn digits(c0: u8, i: u64, n: u64) bool { " ++
  "if (c0 == '-' or (c0 >= '0' and c0 <= '9')) { return true; } " ++
  "while (i < n and c0 > 0) i += 1; return false; }"

/-- Brief-required type forms outside the census rows: slices, fixed arrays,
a many-item pointer, `*const`, `*align(1) const`, and `@Vector`. -/
def typesBeyondRows : String :=
  "fn t(a: []const u8, b: []u8, c: [4]u8, d: [*]u64, e: *const Limits, " ++
  "g: *align(1) const u64, h: @Vector(16, u8), i: i32) void { return; }"

/-- A `null` literal and a `!=` comparison. -/
def nullCompare : String :=
  "fn notNull(p: *u8) bool { return p != null; }"

/-- A range subscript, `x[0..1]`. -/
def sliceRange : String :=
  "fn r(x: []u8) []u8 { return x[0..1]; }"

/-- A plain function call. -/
def callExpr : String :=
  "fn f(x: u8) u8 { return g(x); }"

/-- Every admitted prefix operator, and a dereference expression. -/
def unaryOps : String :=
  "fn u(p: *u8, x: i32) i32 { const a = ~x; const b = -x; " ++
  "const c = !(x == 0); const d = *p; return a + b; }"

/-- The bitwise, shift, multiply and subtract binary operators. -/
def binaryOps : String :=
  "fn b(x: u64, y: u64) u64 { return (x & y) + (x >> 2) * 3 - 1; }"

/-- A dereference assignment target, `p.* = v`. -/
def derefAssign : String :=
  "fn d(p: *u8, v: u8) void { p.* = v; }"

/-- A nested block statement. -/
def nestedBlockFixture : String :=
  "fn n() void { { const x = 1; } }"

/-- A top-level mutable declaration. -/
def topVar : String :=
  "var counter: u64 = 0;"

/-- The admitted corpus as `(name, source)`, in inventory order. -/
def admittedCorpus : Array (String × String) := #[
  ("kernelHeader", kernelHeader),
  ("writerStruct", writerStruct),
  ("configStruct", configStruct),
  ("ctxStruct", ctxStruct),
  ("isWs", isWs),
  ("numGrammar", numGrammar),
  ("walkBodyHeader", walkBodyHeader),
  ("comptimeBranch", comptimeBranch),
  ("continueLoop", continueLoop),
  ("instanceContainer", instanceContainer),
  ("matchedRoot", matchedRoot),
  ("namedStructInit", namedStructInit),
  ("scalarBranches", scalarBranches),
  ("typesBeyondRows", typesBeyondRows),
  ("nullCompare", nullCompare),
  ("sliceRange", sliceRange),
  ("callExpr", callExpr),
  ("unaryOps", unaryOps),
  ("binaryOps", binaryOps),
  ("derefAssign", derefAssign),
  ("nestedBlockFixture", nestedBlockFixture),
  ("topVar", topVar)
]

/-! ## Reject corpus

One realistic fixture per census-absent form, with the form's stable code and
the exact byte span the parser rejects at. -/

/-- A forbidden-form reject: the source, the absent form, and the expected
half-open byte span of the offending token (or `?` pair). -/
structure RejectCase where
  name : String
  source : String
  form : ForbiddenForm
  start : Nat
  stop : Nat
  deriving Repr, BEq

/-- A syntax reject outside the forbidden-form table: the source, the expected
reason, and its exact half-open byte span. -/
structure SyntaxReject where
  name : String
  source : String
  kind : ErrorKind
  start : Nat
  stop : Nat
  deriving Repr, BEq

def rejectEnum : String := "enum E { a }"
def rejectUnion : String := "union U { a: u8 }"
def rejectExport : String := "export fn f() void {}"
def rejectNoalias : String := "fn f(noalias p: *u8) void {}"
def rejectFor : String := "fn f() void { for }"
def rejectBreak : String := "fn f() void { break }"
def rejectContinue : String := "fn f() void { continue }"
def rejectTry : String := "fn f() void { try }"
def rejectSwitch : String := "fn f() void { switch }"
def rejectCatch : String := "fn f() void { const x = a catch b; }"
def rejectOrelse : String := "fn f() void { const x = a orelse b; }"
def rejectDefer : String := "fn f() void { defer }"
def rejectErrdefer : String := "fn f() void { errdefer }"
def rejectAlignCast : String := "fn f() void { @alignCast(x); }"
def rejectOptPtr : String := "fn f(x: ?*u8) void {}"
def rejectOptSlice : String := "fn f(x: ?[]u8) void {}"
def rejectOptType : String := "fn f(x: ?u8) void {}"

/-- Every census-absent form, at the position Zig permits it. -/
def rejectCorpus : Array RejectCase := #[
  ⟨"rejectEnum", rejectEnum, .enumKw, 0, 4⟩,
  ⟨"rejectUnion", rejectUnion, .unionKw, 0, 5⟩,
  ⟨"rejectExport", rejectExport, .exportKw, 0, 6⟩,
  ⟨"rejectNoalias", rejectNoalias, .noaliasKw, 5, 12⟩,
  ⟨"rejectFor", rejectFor, .forKw, 14, 17⟩,
  ⟨"rejectBreak", rejectBreak, .breakKw, 14, 19⟩,
  ⟨"rejectContinue", rejectContinue, .continueKw, 14, 22⟩,
  ⟨"rejectTry", rejectTry, .tryKw, 14, 17⟩,
  ⟨"rejectSwitch", rejectSwitch, .switchKw, 14, 20⟩,
  ⟨"rejectCatch", rejectCatch, .catchKw, 26, 31⟩,
  ⟨"rejectOrelse", rejectOrelse, .orelseKw, 26, 32⟩,
  ⟨"rejectDefer", rejectDefer, .deferKw, 14, 19⟩,
  ⟨"rejectErrdefer", rejectErrdefer, .errdeferKw, 14, 22⟩,
  ⟨"rejectAlignCast", rejectAlignCast, .alignCastBuiltin, 14, 24⟩,
  ⟨"rejectOptPtr", rejectOptPtr, .optionalPointer, 8, 10⟩,
  ⟨"rejectOptSlice", rejectOptSlice, .optionalSlice, 8, 10⟩,
  ⟨"rejectOptType", rejectOptType, .optionalType, 8, 9⟩
]

/-- The reject corpus as `(name, source)`, for the lexical census. -/
def rejectSources : Array (String × String) :=
  rejectCorpus.map fun c => (c.name, c.source)

/-- The syntax forms outside the fragment beyond the forbidden-word table. -/
def syntaxRejects : Array SyntaxReject := #[
  ⟨"rejectFloat", "fn f() void { const x = 1.5; }", .unsupportedLiteral "float", 24, 27⟩,
  ⟨"rejectOperator", "fn f() void { const x = 1 / 2; }", .unsupportedOperator "/", 26, 27⟩,
  ⟨"rejectBuiltin", "fn f() void { @foo(1); }", .unsupportedBuiltin "@foo", 14, 18⟩,
  ⟨"rejectChain", "fn f() void { const x = 1 < 2 < 3; }", .chainedComparison "<", 30, 31⟩
]

end Fixtures

end Zjson.JsonSurface.Syntax
