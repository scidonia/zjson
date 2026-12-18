/-
A source encoder from the repository's parsed Zig surface AST into a Z0
`Program`.

The parser (`Zjson.JsonSurface.Syntax.parse`) is the measured Zig lexer and
recursive-descent parser; the encoding below is total on its AST subset and
rejects forms it does not encode. Source encodings of shipped functions pin
their exact source slices separately (`Encoded.lean`), assert at build time
that `encodeSource?` on the parsed slice produces the recorded Z0 program, and
then prove denotation for that program. Spans in the emitted Z0 term are
supplied by the encoder configuration, not copied from the parser, so a
source slice can be encoded with a normalized span policy; source locations
are pinned by the slice text, line range, and digest.

This is a source-to-Z0 encoding for the admitted syntax only. It does not
verify the Zig compiler's own lowering of these bytes; that boundary remains
external.

An unannotated local whose initializer has an inferable type uses that type.
A named comptime-integer-literal local may instead be given a type by the
caller's `EncCtx.comptimeLocalTypes`; this is not a default integer type and
does not change the E1/C9 rejection of literals with no expected type.

The encoder also lowers the opt-in extension forms used by the shipped parser
slices: switch expressions and switch statements (including `...` range
patterns), `return` in expression position, `continue` and `break`, slice-for
loops (`for (iter) |x| branch`), optional and error-union type annotations,
`orelse`, direct first-order calls to functions visible in the encoder
context, `callconv(.c)` function metadata, and `@export` declarations inside
`comptime` blocks. An `@export` target is a simple function identifier and
its options are restricted to a nonempty `.name` string literal, `.linkage =
.strong`, and `.visibility` `.hidden` or `.default`; the emitted declaration
records the target function id and metadata. Source-to-machine C ABI and
linker lowering remain external.
-/
import Zjson.Theory.ZigSubset.Semantics
import Zjson.JsonSurface.Syntax.Parser

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 10000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-- The Z0 spans the encoder assigns to each source construct. The parser's
exact byte spans are not retained in the Z0 term; `spans` is the policy the
caller records beside the source pin. -/
structure EncSpans where
  fnSpan : Span
  paramSpan : Span
  exprSpan : Span
  topExprSpan : Span
  stmtSpan : Span
  blockSpan : Span
deriving Repr, DecidableEq

/-- Encoder context: visible locals, scalar globals, table globals, named
types, fresh-local counter, return type, and the span policy. -/
structure EncCtx where
  locals : List (String × LocalId × Ty × Mutability) := []
  /-- Names whose address is taken in the current function body. Detection is
  function-wide by identifier name, so a same-named declaration in an
  unrelated scope may be lowered too; active bindings shadow by name. -/
  addrTaken : List String := []
  /-- Address-taken mutable locals lowered to pointer locals: source name,
  pointer local id, and pointed-to type. Entries shadow same-named `locals`
  bindings; a shadowing declaration removes or replaces the entry. An
  address-taken local whose initializer contains a return-in-if is not
  modeled and is rejected by the encoder. -/
  addrPointers : List (String × LocalId × Ty) := []
  globals : List GlobalDecl := []
  tables : List TableDecl := []
  types : List (String × Ty) := []
  /-- Concrete instantiations of source `anytype` parameters, keyed by
  function name and parameter name. -/
  anytypeParams : List (String × String × Ty) := []
  /-- Callees whose leading source arguments are comptime type arguments,
  with the number of leading type arguments to elide before matching the
  runtime parameter list. Each elided argument must name a visible type. -/
  typeArgCalls : List (String × Nat) := []
  defaults : List (String × List (String × Nat)) := []
  errorNames : List (String × Nat) := []
  /-- Named error sets already elaborated, with their members in declaration
  order and assigned codes. -/
  errorSets : List (String × List (String × Nat)) := []
  layout : LayoutTable := []
  /-- Explicit integer types for named, unannotated comptime-integer-literal
  locals in pinned source slices. This is a per-context fact, not a default. -/
  comptimeLocalTypes : List (String × Ty) := []
  /-- Functions already encoded before this source slice, included in the
  emitted program ahead of the newly encoded functions. -/
  baseFuncs : List Func := []
  /-- Callable signatures of the base and already encoded functions: name,
  function id, parameter types, and result type. -/
  funcSigs : List (String × Nat × List Ty × Ty) := []
  /-- Comptime assertions collected from encoded `comptime` blocks. -/
  asserts : List ComptimeAssertion := []
  /-- Export declarations collected from encoded `comptime` blocks. -/
  exports : List ExportDecl := []
  /-- Extern declarations already in scope, and their callable signatures. -/
  externs : List ExternDecl := []
  externSigs : List (String × Nat × List Ty × Ty) := []
  /-- First fresh id assigned to an extern declaration encoded from source. -/
  nextExtern : Nat := 1000
  next : Nat := 0
  retTy : Ty := .unit
  spans : EncSpans

/-- Decode the body text of a Zig character literal. -/
def decodeCharLit (text : String) : Option Nat :=
  match text.toList with
  | [c] => some c.toNat
  | ['\\', 'n'] => some 0x0A
  | ['\\', 'r'] => some 0x0D
  | ['\\', 't'] => some 0x09
  | ['\\', '0'] => some 0
  | ['\\', 'b'] => some 0x08
  | ['\\', 'f'] => some 0x0C
  | ['\\', '\\'] => some 0x5C
  | ['\\', '\''] => some 0x27
  | ['\\', '"'] => some 0x22
  | _ => none

/-- Decode a Zig string literal body into its bytes, supporting the same
escapes as `decodeCharLit`. -/
private def decodeStringLitGo : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | '\\' :: [], _ => none
  | '\\' :: c :: rest, acc =>
      let b? : Option UInt8 :=
        match c with
        | 'n' => some 0x0A
        | 'r' => some 0x0D
        | 't' => some 0x09
        | '0' => some 0
        | 'b' => some 0x08
        | 'f' => some 0x0C
        | '\\' => some 0x5C
        | '\'' => some 0x27
        | '"' => some 0x22
        | _ => none
      match b? with
      | some b => decodeStringLitGo rest (b :: acc)
      | none => none
  | c :: rest, acc =>
      if c.toNat < 256 then
        decodeStringLitGo rest (UInt8.ofNat c.toNat :: acc)
      else none

private def decodeStringLitBytes (text : String) : Option (List UInt8) :=
  decodeStringLitGo text.toList []

/-- Store decoded string bytes as a Lean string whose characters carry those
code points unchanged; the Z0 `.strLit` evaluator reads each character's code
point as one byte. -/
private def bytesToRawString (bs : List UInt8) : String :=
  String.ofList (bs.map (fun b => Char.ofNat b.toNat))

/-- The integer code of a `std.mem.Order` enum literal. The source-encoder
models `std.mem.order`'s result as this `u8` code: `lt = 0`, `eq = 1`, `gt = 2`. -/
private def enumOrderCode? : String → Option Nat
  | ".lt" => some 0
  | ".eq" => some 1
  | ".gt" => some 2
  | _ => none

private def isByteSliceTy (t : Ty) : Bool :=
  match t with
  | .slice _ elem => elem == Ty.u8
  | _ => false

private def stdMemOrderCallee (callee : Zjson.JsonSurface.Syntax.Expr) : Bool :=
  match callee with
  | .field _ (.field _ (.ident _ "std") "mem") "order" => true
  | _ => false

/-- Whether a field read through pointer type `bty` is modeled: a scalar
field, pointer-valued field, optional pointer, or plain-struct field whose
layout entry supplies an in-bounds slot offset. -/
private def encPtrFieldOK (ctx : EncCtx) (bty : Ty) (name : String)
    (fty : Ty) : Bool :=
  match bty with
  | .ptr _ elem =>
      (match elem with
       | .strct nm _ _ =>
           match ctx.layout.lookup nm, fieldSlotSize? ctx.layout fty with
           | some entry, some sz =>
               match lookupPair? entry.offsets name with
               | some off => decide (off + sz ≤ entry.size)
               | none => false
           | _, _ => false
       | _ => false)
  | _ => true

partial def resolveEncTy (types : List (String × Ty))
    (t : Zjson.JsonSurface.Syntax.Ty) : Except String Ty :=
  match t with
  | .prim _ n =>
      match n with
      | "bool" => .ok .bool
      | "u8" => .ok Ty.u8
      | "u16" => .ok Ty.u16
      | "u32" => .ok Ty.u32
      | "u64" => .ok Ty.u64
      | "usize" => .ok Ty.usize
      | "isize" => .ok Ty.isize
      | "i8" => .ok Ty.i8
      | "i16" => .ok Ty.i16
      | "i32" => .ok Ty.i32
      | "i64" => .ok Ty.i64
      | "c_int" => .ok Ty.cInt
      | "c_uint" => .ok Ty.cUint
      | "f64" => .ok .f64
      | "anyopaque" => .ok .opaque
      | "void" => .ok .unit
      | _ =>
          match types.find? (fun p => p.1 == n) with
          | some p => .ok p.2
          | none => .error s!"unknown type {n}"
  | .int _ signed bits => .ok (.int signed bits)
  | .manyPtr _ isConst elem =>
      match resolveEncTy types elem with
      | .ok e => .ok (.manyPtr isConst e)
      | .error msg => .error msg
  | .ptr _ isConst align elem =>
      match align with
      | none =>
          match resolveEncTy types elem with
          | .ok e => .ok (.ptr isConst e)
          | .error msg => .error msg
      | some (.intLit _ 1) =>
          match resolveEncTy types elem with
          | .ok e => .ok (.ptr isConst e)
          | .error msg => .error msg
      | _ => .error "only natural or explicit align(1) pointer types are encoded"
  | .slice _ isConst elem =>
      match resolveEncTy types elem with
      | .ok e => .ok (.slice isConst e)
      | .error msg => .error msg
  | .array _ len elem =>
      match resolveEncTy types elem with
      | .ok e => .ok (.array len e)
      | .error msg => .error msg
  | .vector _ lanes elem =>
      match resolveEncTy types elem with
      | .ok e => .ok (.vector lanes e)
      | .error msg => .error msg
  | .optional _ elem =>
      match resolveEncTy types elem with
      | .ok e => .ok (.optional e)
      | .error msg => .error msg
  | .errorUnion _ errs ok =>
      match resolveEncTy types errs with
      | .error msg => .error msg
      | .ok (.errorUnion codes _) =>
          match resolveEncTy types ok with
          | .error msg => .error msg
          | .ok okTy => .ok (.errorUnion codes okTy)
      | .ok _ => .error "error-union prefix is not a named error set"

partial def lookupLocal (ctx : EncCtx) (n : String) :
    Option (LocalId × Ty × Mutability) :=
  match ctx.locals.find? (fun p : String × LocalId × Ty × Mutability => p.1 == n) with
  | some (_, id, ty, mt) => some (id, ty, mt)
  | none => none

def lookupAddrPointer (ctx : EncCtx) (n : String) :
    Option (LocalId × Ty) :=
  match ctx.addrPointers.find? (fun p : String × LocalId × Ty => p.1 == n) with
  | some (_, id, ty) => some (id, ty)
  | none => none

/-- Resolve an identifier used as an lvalue base: an address-taken local is
read through its pointer local, and any other local uses its own local id.
Returns the base expression and its source-visible type. -/
private def pointerBase? (ctx : EncCtx) (sp : Span) (name : String) :
    Option (Expr × Ty) :=
  match lookupAddrPointer ctx name with
  | some (pid, ty) =>
      some (.deref sp ty (.local sp pid (.ptr false ty)), ty)
  | none =>
      match ctx.locals.find?
          (fun p : String × LocalId × Ty × Mutability => p.1 == name) with
      | some (_, id, bty, _) => some (.local sp id bty, bty)
      | none => none

mutual

/-- Collect the local names whose address is taken directly in an expression. -/
partial def addrTakenExpr (e : Zjson.JsonSurface.Syntax.Expr) : List String :=
  match e with
  | .intLit _ _ | .charLit _ _ | .stringLit _ _ | .boolLit _ _
  | .nullLit _ | .undefinedLit _ | .ident _ _ => []
  | .field _ recv _ => addrTakenExpr recv
  | .deref _ e => addrTakenExpr e
  | .index _ e idx => addrTakenExpr e ++ addrTakenExpr idx
  | .range _ e lo hi => addrTakenExpr e ++ addrTakenExpr lo ++ addrTakenExpr hi
  | .call _ callee args => addrTakenExpr callee ++ args.toList.flatMap addrTakenExpr
  | .builtin _ _ args => addrTakenBuiltinArgs args
  | .structLit _ _ fields => fields.toList.flatMap addrTakenFieldInit
  | .anonStruct _ _ items =>
      items.toList.flatMap fun it =>
        match it with
        | .field (.mk _ _ _ dflt _) =>
            match dflt with
            | some e => addrTakenExpr e
            | none => []
        | .fnDecl (.mk _ _ _ body _ _ _ _ _) =>
            match body with
            | some b => addrTakenBlock b
            | none => []
  | .unary _ op e =>
      match op with
      | .addrOf =>
          match e with
          | .ident _ n => [n]
          | _ => addrTakenExpr e
      | _ => addrTakenExpr e
  | .bin _ _ lhs rhs => addrTakenExpr lhs ++ addrTakenExpr rhs
  | .ifExpr _ cond thenE elseE =>
      addrTakenExpr cond ++ addrTakenExpr thenE ++ addrTakenExpr elseE
  | .comptimeExpr _ e => addrTakenExpr e
  | .switchExpr _ scrut arms dflt =>
      addrTakenExpr scrut ++ arms.toList.flatMap addrTakenSwitchArm ++
        (match dflt with | some d => addrTakenExpr d | none => [])
  | .retExpr _ e => addrTakenExpr e
  | .orelseExpr _ e d => addrTakenExpr e ++ addrTakenExpr d
  | .tryExpr _ e => addrTakenExpr e
  | .catchBlock _ e _ handler => addrTakenExpr e ++ addrTakenBlock handler
  | .catchExpr _ e _ handler => addrTakenExpr e ++ addrTakenExpr handler

partial def addrTakenBuiltinArgs (a : Zjson.JsonSurface.Syntax.BuiltinArgs) :
    List String :=
  match a with
  | .exprs args => args.toList.flatMap addrTakenExpr
  | .asArg _ e => addrTakenExpr e
  | .sizeOf _ => []
  | .offsetOf _ _ => []
  | .importPath _ => []

partial def addrTakenFieldInit (f : Zjson.JsonSurface.Syntax.FieldInit) :
    List String :=
  match f with
  | .mk _ _ value _ => addrTakenExpr value

partial def addrTakenSwitchArm (a : Zjson.JsonSurface.Syntax.SwitchArm) :
    List String :=
  match a with
  | .mk _ body _ => addrTakenExpr body
  | .block _ body _ => addrTakenBlock body

partial def addrTakenSwitchStmtArm (a : Zjson.JsonSurface.Syntax.SwitchStmtArm) :
    List String :=
  match a with
  | .mk _ body _ => addrTakenBranch body

partial def addrTakenLValue (l : Zjson.JsonSurface.Syntax.LValue) : List String :=
  match l with
  | .ident _ _ => []
  | .field _ base _ => addrTakenLValue base
  | .deref _ base => addrTakenLValue base
  | .derefExpr _ ptr => addrTakenExpr ptr
  | .index _ base idx => addrTakenLValue base ++ addrTakenExpr idx
  | .indexExpr _ base idx => addrTakenExpr base ++ addrTakenExpr idx

partial def addrTakenBranch (b : Zjson.JsonSurface.Syntax.Branch) : List String :=
  match b with
  | .block blk => addrTakenBlock blk
  | .stmt s => addrTakenStmt s

partial def addrTakenBlock (b : Zjson.JsonSurface.Syntax.Block) : List String :=
  match b with
  | .mk stmts _ => stmts.toList.flatMap addrTakenStmt

partial def addrTakenStmt (s : Zjson.JsonSurface.Syntax.Stmt) : List String :=
  match s with
  | .letConst _ _ _ init => addrTakenExpr init
  | .letVar _ _ _ init => addrTakenExpr init
  | .assign _ lhs _ value => addrTakenLValue lhs ++ addrTakenExpr value
  | .discard _ value => addrTakenExpr value
  | .exprStmt _ e => addrTakenExpr e
  | .ifThen _ cond thenB elseB =>
      addrTakenExpr cond ++ addrTakenBranch thenB ++
        (match elseB with
         | some eb => addrTakenBranch eb
         | none => [])
  | .ifOptThen _ cond _ thenB elseB =>
      addrTakenExpr cond ++ addrTakenBranch thenB ++
        (match elseB with
         | some eb => addrTakenBranch eb
         | none => [])
  | .whileLoop _ cond body cont =>
      addrTakenExpr cond ++ addrTakenBranch body ++
        (match cont with
         | some cs => addrTakenStmt cs
         | none => [])
  | .sliceFor _ iter _ body =>
      addrTakenExpr iter ++ addrTakenBranch body
  | .inlineFor _ lo hi _ body =>
      addrTakenExpr lo ++ addrTakenExpr hi ++ addrTakenBranch body
  | .ret _ value =>
      match value with
      | some e => addrTakenExpr e
      | none => []
  | .nestedBlock b => addrTakenBlock b
  | .continueStmt _ => []
  | .breakStmt _ => []
  | .switchStmt _ scrut arms dflt =>
      addrTakenExpr scrut ++ arms.toList.flatMap addrTakenSwitchStmtArm ++
        (match dflt with
         | some db => addrTakenBranch db
         | none => [])
  | .deferStmt _ body => addrTakenStmt body
  | .errdeferStmt _ body => addrTakenStmt body

end

/-- View an assignment target as the equivalent surface expression, so a
store through an lvalue base reuses expression encoding. -/
partial def lvalueAsExpr? : Zjson.JsonSurface.Syntax.LValue →
    Option Zjson.JsonSurface.Syntax.Expr
  | .ident sp name => some (.ident sp name)
  | .field sp base name => do
      let baseE ← lvalueAsExpr? base
      pure (.field sp baseE name)
  | .deref sp base => do
      let baseE ← lvalueAsExpr? base
      pure (.deref sp baseE)
  | .derefExpr sp ptr => some (.deref sp ptr)
  | .index sp base idx => do
      let baseE ← lvalueAsExpr? base
      pure (.index sp baseE idx)
  | .indexExpr sp base idx => some (.index sp base idx)

/-- The result type of `std.math.maxInt(T)` when `T` is a fixed-width
integer type visible in the encoder context. Zig evaluates `maxInt` at
comptime; the encoder lowers it to the type's largest representable value. -/
private def stdMathMaxIntTy? (ctx : EncCtx)
    (callee : Zjson.JsonSurface.Syntax.Expr)
    (args : Array Zjson.JsonSurface.Syntax.Expr) : Option Ty :=
  match callee, args.toList with
  | .field _ (.field _ (.ident _ "std") "math") "maxInt", [.ident _ nm] =>
      match resolveEncTy ctx.types
          (.prim (Zjson.Surface.Span.of 0 0) nm) with
      | .ok ty =>
          match ty with
          | .int _ b => if decide (0 < b) then some ty else none
          | _ => none
      | .error _ => none
  | _, _ => none

/-- The largest integer value at a fixed-width integer type. -/
private def intMaxValue : Ty → Option Nat
  | .int false b => if decide (0 < b) then some (2 ^ b - 1) else none
  | .int true b => if decide (0 < b) then some (2 ^ (b - 1) - 1) else none
  | _ => none

/-- Whether a nonnegative comptime integer value coerces to a target scalar
type. `std.math.maxInt(T)` yields a comptime integer, so its value may be
used at any integer context that can represent it, not only at `T`. -/
private def intFitsTy (v : Nat) (ty : Ty) : Bool :=
  match ty with
  | .int false b => decide (v < 2 ^ b)
  | .int true b => if decide (0 < b) then decide (v < 2 ^ (b - 1)) else false
  | _ => false

/-- Resolve the type argument of an atomic builtin from the source identifier. -/
private def encAtomicElemTy? (ctx : EncCtx)
    (e : Zjson.JsonSurface.Syntax.Expr) : Option Ty :=
  match e with
  | .ident sp name =>
      match resolveEncTy ctx.types (.prim sp name) with
      | .ok t => if atomicElemOK t then some t else none
      | .error _ => none
  | _ => none

/-- Decode a source memory-order enum literal for an atomic builtin. -/
private def encAtomicOrder? (e : Zjson.JsonSurface.Syntax.Expr) :
    Option AtomicOrder :=
  match e with
  | .ident _ ".monotonic" => some .relaxed
  | .ident _ ".relaxed" => some .relaxed
  | .ident _ ".acquire" => some .acquire
  | .ident _ ".release" => some .release
  | .ident _ ".acq_rel" => some .acqRel
  | .ident _ ".seq_cst" => some .seqCst
  | _ => none

mutual

/-- The slice type produced by slicing `base`: a slice keeps its constness, a
many-item pointer becomes a slice of the same constness, and an array field of
a struct reached through a pointer takes the pointer's constness. Direct array
bases are not admitted here; slicing a struct array field through a pointer is
lowered to `.fieldSlice`, while a direct array range has no Z0 `subslice`
semantics. -/
partial def rangeBaseSliceTy? (ctx : EncCtx)
    (base : Zjson.JsonSurface.Syntax.Expr) : Option Ty :=
  match base with
  | .field _ recv fname =>
      match inferEncTy ctx recv with
      | some (.ptr c (.strct _ _ fts)) =>
          match lookupPair? fts fname with
          | some (.array _ elem) => some (.slice c elem)
          | _ =>
              match inferEncTy ctx base with
              | some (.manyPtr c' elem) => some (.slice c' elem)
              | some (.slice c' elem) => some (.slice c' elem)
              | _ => none
      | _ =>
          match inferEncTy ctx base with
          | some (.manyPtr c' elem) => some (.slice c' elem)
          | some (.slice c' elem) => some (.slice c' elem)
          | _ => none
  | .ident _ n =>
      match inferEncTy ctx base with
      | some (.manyPtr c elem) => some (.slice c elem)
      | some (.slice c elem) => some (.slice c elem)
      | _ => none
  | _ =>
      match inferEncTy ctx base with
      | some (.manyPtr c elem) => some (.slice c elem)
      | some (.slice c elem) => some (.slice c elem)
      | _ => none

partial def inferEncTy (ctx : EncCtx)
    (e : Zjson.JsonSurface.Syntax.Expr) : Option Ty :=
  match e with
  | .ident _ n =>
      match enumOrderCode? n with
      | some _ => some Ty.u8
      | none =>
          match lookupAddrPointer ctx n with
          | some (_, ty) => some ty
          | none =>
              match lookupLocal ctx n with
              | some p => some p.2.1
              | none =>
                  match ctx.globals.find? (fun g => g.name == n) with
                  | some g => some g.ty
                  | none =>
                      match ctx.tables.find? (fun d => d.name == n) with
                      | some d => some d.ty
                      | none => none
  | .charLit _ _ => some Ty.u8
  | .stringLit _ _ => some (Ty.slice true Ty.u8)
  | .boolLit _ _ => some .bool
  | .bin _ op lhs rhs =>
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge =>
          match inferEncTy ctx lhs with
          | some (.vector n _) => some (.vector n .bool)
          | _ =>
              match inferEncTy ctx rhs with
              | some (.vector n _) => some (.vector n .bool)
              | _ => some .bool
      | .andOp | .orOp => some .bool
      | _ =>
          match inferEncTy ctx lhs with
          | some t => some t
          | none => inferEncTy ctx rhs
  | .index _ base _ =>
      match inferEncTy ctx base with
      | some t => t.indexElem?
      | none => none
  | .structLit _ (some n) _ =>
      match ctx.types.find? (fun p : String × Ty => p.1 == n) with
      | some (_, ty) => some ty
      | none => none
  | .unary _ .not _ => some .bool
  | .unary _ .addrOf e =>
      match e with
      | .ident _ n =>
          match lookupAddrPointer ctx n with
          | some (_, ty) => some (.ptr false ty)
          | none =>
              match lookupLocal ctx n with
              | some (_, ty, .var) => some (.ptr false ty)
              | _ => none
      | _ => none
  | .unary _ _ e => inferEncTy ctx e
  | .deref _ e =>
      match inferEncTy ctx e with
      | some t => t.ptrElem?
      | none => none
  | .field _ base name =>
      match inferEncTy ctx base with
      | some t =>
          match name == "len", t with
          | true, .slice _ _ => some Ty.usize
          | true, .array _ _ => some Ty.usize
          | _, .strct _ _ _ => t.fieldType? name
          | _, .ptr _ elem => elem.fieldType? name
          | _, _ => none
      | none => none
  | .ifExpr _ _ thenE elseE =>
      match inferEncTy ctx thenE, inferEncTy ctx elseE with
      | some a, some b => if a == b then some a else none
      | some a, none => some a
      | none, some b => some b
      | none, none => none
  | .builtin _ .ctz (.exprs args) =>
      if args.size == 1 then
        match args[0]? with
        | some arg => inferEncTy ctx arg
        | none => none
      else none
  | .builtin _ .clz (.exprs args) =>
      if args.size == 1 then
        match args[0]? with
        | some arg =>
            match inferEncTy ctx arg with
            | some aty => aty.clzResult?
            | none => none
        | none => none
      else none
  | .builtin _ .reduceOr (.exprs args) =>
      if args.size == 1 then
        match args[0]? with
        | some arg =>
            match inferEncTy ctx arg with
            | some (.vector _ elem) => some elem
            | _ => none
        | none => none
      else none
  | .switchExpr _ _ arms dflt =>
      match arms.toList with
      | Zjson.JsonSurface.Syntax.SwitchArm.mk _ body _ :: _ =>
          inferEncTy ctx body
      | Zjson.JsonSurface.Syntax.SwitchArm.block _ _ _ :: _ => none
      | [] =>
          match dflt with
          | some d => inferEncTy ctx d
          | none => none
  | .call _ callee args =>
      match stdMathMaxIntTy? ctx callee args with
      | some _ => none
      | none =>
          if stdMemOrderCallee callee then some Ty.u8
          else
            match callee with
            | .field _ (.field _ (.ident _ "std") "fmt") "parseInt" =>
                if args.size = 3 then
                  match args.toList with
                  | [.ident _ "i32", _, .intLit _ 10] => some parseIntErrorTy
                  | _ => none
                else none
            | .ident _ n =>
                match ctx.funcSigs.find? (fun p => p.1 == n) with
                | some (_, _, _, ret) => some ret
                | none =>
                    match ctx.externSigs.find? (fun p => p.1 == n) with
                    | some (_, _, _, ret) => some ret
                    | none => none
            | .field _ recv name =>
                match ctx.funcSigs.find? (fun p => p.1 == name) with
                | some (_, _, (_ :: _), ret) => some ret
                | _ =>
                    match ctx.externSigs.find? (fun p => p.1 == name) with
                    | some (_, _, (_ :: _), ret) => some ret
                    | _ =>
                        let fnRet? : Option (List Ty × Ty) :=
                          match inferEncTy ctx recv with
                          | some (.strct _ _ fts) =>
                              match lookupPair? fts name with
                              | some (.fnPtr ps ret _) => some (ps, ret)
                              | _ => none
                          | some (.ptr _ (.strct _ _ fts)) =>
                              match lookupPair? fts name with
                              | some (.fnPtr ps ret _) => some (ps, ret)
                              | _ => none
                          | _ => none
                        match fnRet? with
                        | some (ps, ret) => if args.size == ps.length then some ret else none
                        | none => none
            | _ => none
  | .orelseExpr _ e _ =>
      match inferEncTy ctx e with
      | some (.optional t) => some t
      | _ => none
  | .tryExpr _ e =>
      match inferEncTy ctx e with
      | some (.errorUnion _ ok) => some ok
      | _ => none
  | .catchExpr _ _ _ handler => inferEncTy ctx handler
  | .retExpr _ _ => none
  | .builtin _ .asCast (.asArg t _) =>
      (resolveEncTy ctx.types t).toOption
  | .builtin _ .sizeOf (.sizeOf _) => some Ty.usize
  | .builtin _ .alignCast (.exprs args) =>
      if args.size == 1 then
        match args[0]? with
        | some arg => inferEncTy ctx arg
        | none => none
      else none
  | .builtin _ .intFromPtr (.exprs args) =>
      if args.size == 1 then some Ty.usize else none
  | .builtin _ .atomicLoad (.exprs args) =>
      if args.size == 3 then
        match args[0]? with
        | some tyE => encAtomicElemTy? ctx tyE
        | none => none
      else none
  | .builtin _ .atomicStore _ => some Ty.unit
  | .range _ base _ _ => rangeBaseSliceTy? ctx base
  | .builtin _ .memset _ => some Ty.unit
  | .builtin _ .memcpy _ => some Ty.unit
  | .builtin _ .sliceToEnd (.exprs args) =>
      if args.size == 2 then
        match args[0]? with
        | some base => rangeBaseSliceTy? ctx base
        | none => none
      else none
  | _ => none

end

private def zBinOp? : Zjson.JsonSurface.Syntax.BinOp → Option BinOp
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .andOp => some .and
  | .orOp => some .or
  | .bitAnd => some .bitAnd
  | .bitOr => some .bitOr
  | .shl => some .shl
  | .shr => some .shr
  | .add => some .add
  | .addWrap => some .addWrap
  | .sub => some .sub
  | .subWrap => some .subWrap
  | .mul => some .mul
  | .mulWrap => some .mulWrap

private def isCmpOp : Zjson.JsonSurface.Syntax.BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

private def encLiteralNat? (e : Zjson.JsonSurface.Syntax.Expr) : Option Nat :=
  match e with
  | .intLit _ v => some v
  | .boolLit _ b => some (if b then 1 else 0)
  | .charLit _ txt => decodeCharLit txt
  | _ => none

private def defaultFieldExpr (sp : Span) (ty : Ty) (v : Nat) :
    Except String Expr :=
  match ty with
  | .bool =>
      if v ≤ 1 then .ok (.boolLit sp (decide (v ≠ 0)))
      else .error "bool field default out of range"
  | .int _ b =>
      if v < 2 ^ b then .ok (.intLit sp ty v)
      else .error "integer field default out of range"
  | _ => .error "non-scalar field default in Z0 source encoder"

private def encSwitchPatAtom? (ctx : EncCtx) (scrutTy : Ty)
    (pat : Zjson.JsonSurface.Syntax.SwitchPat) : Option Nat :=
  match pat with
  | .intLit _ v => some v
  | .charLit _ txt => decodeCharLit txt
  | .ident _ n =>
      match ctx.globals.find? (fun g => g.name == n) with
      | some g => if g.ty == scrutTy then some g.value else none
      | none => none
  | .errorName _ _ => none
  | .range _ _ _ => none

/-- Encode a switch pattern: an integer or character literal, a typed global
constant, or an inclusive `lo...hi` range over those atoms. -/
private def encSwitchPat? (ctx : EncCtx) (scrutTy : Ty)
    (pat : Zjson.JsonSurface.Syntax.SwitchPat) : Option Pat :=
  match pat with
  | .range _ lo hi =>
      match encSwitchPatAtom? ctx scrutTy lo, encSwitchPatAtom? ctx scrutTy hi with
      | some a, some b => if a ≤ b then some (.intRange a b) else none
      | _, _ => none
  | .errorName _ name =>
      match scrutTy with
      | .errorUnion errs _ =>
          match ctx.errorNames.find? (fun p : String × Nat => p.1 == name) with
          | some (_, code) =>
              if errs.contains code then some (.errorName code) else none
          | none => none
      | _ => none
  | p =>
      match encSwitchPatAtom? ctx scrutTy p with
      | some v => some (.intExact v)
      | none => none

private def encCallResultWith (isExtern : Bool) (sp : Span) (fid : Nat) (ret : Ty)
    (aes : List Expr) (expected : Option Ty) : Except String (Expr × Ty) :=
  let res : Expr := if isExtern then .callExtern sp fid ret aes else .call sp fid ret aes
  match expected with
  | none => .ok (res, ret)
  | some t =>
      if ret == t then .ok (res, ret)
      else if castOK .ascribe ret t then
        .ok (.cast sp .ascribe t res, t)
      else .error s!"call result {reprStr ret} where {reprStr t} expected"

private def encCallResult (sp : Span) (fid : Nat) (ret : Ty)
    (aes : List Expr) (expected : Option Ty) : Except String (Expr × Ty) :=
  encCallResultWith false sp fid ret aes expected

/-- Drop the declared leading comptime type arguments of a call, checking
that each elided argument names a type visible in the encoder context. -/
private def elideTypeArgs (ctx : EncCtx) (name : String)
    (args : Array Zjson.JsonSurface.Syntax.Expr) :
    Except String (Array Zjson.JsonSurface.Syntax.Expr) :=
  match ctx.typeArgCalls.find? (fun p : String × Nat => p.1 == name) with
  | none => .ok args
  | some (_, k) =>
      if args.size < k then
        .error s!"call {name} has fewer arguments than type parameters"
      else
        let pre := (args.toList.take k)
        let rest := (args.toList.drop k)
        if pre.all (fun ae =>
            match ae with
            | .ident _ tyname => ctx.types.any (fun p : String × Ty => p.1 == tyname)
            | _ => false) then
          .ok rest.toArray
        else
          .error s!"call {name} has a non-type comptime argument"

private def callSig? (ctx : EncCtx)
    (callee : Zjson.JsonSurface.Syntax.Expr) :
    Option (String × Nat × List Ty × Ty) :=
  match callee with
  | .ident _ n =>
      match ctx.funcSigs.find? (fun p => p.1 == n) with
      | some s => some s
      | none => ctx.externSigs.find? (fun p => p.1 == n)
  | .field _ _ n => ctx.funcSigs.find? (fun p => p.1 == n)
  | _ => none

/-- Recognise a range base that is a fixed-array struct field reached through
a single-item pointer: returns the receiver expression, its pointer type, the
result slice type (with the pointer's constness), and the field name when the
field declaration and layout slot agree. -/
private def ptrArrayField? (ctx : EncCtx)
    (base : Zjson.JsonSurface.Syntax.Expr) :
    Option (Zjson.JsonSurface.Syntax.Expr × Ty × Ty × String) :=
  match base with
  | .field _ recv fname =>
      match inferEncTy ctx recv with
      | some (.ptr c (.strct sn isExt fts)) =>
          match lookupPair? fts fname with
          | some (.array n elem) =>
              match elem.byteSize?, ctx.layout.lookup sn with
              | some sz, some entry =>
                  match lookupPair? entry.offsets fname with
                  | some off =>
                      if decide (off + n * sz ≤ entry.size) then
                        some (recv, .ptr c (.strct sn isExt fts), .slice c elem, fname)
                      else none
                  | none => none
              | _, _ => none
          | _ => none
      | _ => none
  | _ => none

/-- Attach the expected-type equality or ascription cast to an encoded result. -/
private def encResultWith (sp : Span) (expected : Option Ty)
    (res : Expr) (resTy : Ty) : Except String (Expr × Ty) :=
  match expected with
  | none => .ok (res, resTy)
  | some t =>
      if t == resTy then .ok (res, resTy)
      else if castOK .ascribe resTy t then
        .ok (.cast sp .ascribe t res, t)
      else .error s!"result {reprStr resTy} where {reprStr t} expected"

mutual

/-- Encode a slice bound expression, requiring an integer result type. -/
partial def encodeBound (ctx : EncCtx)
    (e : Zjson.JsonSurface.Syntax.Expr) : Except String Expr :=
  match encodeEncExpr ctx false none e with
  | .error msg => .error msg
  | .ok (ee, ety) =>
      if ety.isInt then .ok ee
      else .error s!"slice bound has non-integer type {reprStr ety}"

partial def encodeEncExpr (ctx : EncCtx) (top : Bool) (expected : Option Ty)
    (e : Zjson.JsonSurface.Syntax.Expr) : Except String (Expr × Ty) :=
  let sp := if top then ctx.spans.topExprSpan else ctx.spans.exprSpan
  match e with
  | .intLit _ v =>
      let ty := expected.getD Ty.usize
      match ty with
      | .int _ b =>
          if v < 2 ^ b then .ok (.intLit sp ty v, ty)
          else .error s!"integer literal {v} out of range for {reprStr ty}"
      | _ => .error "integer literal at non-integer type"
  | .charLit _ txt =>
      let ty := expected.getD Ty.u8
      match decodeCharLit txt, ty with
      | some v, .int _ b =>
          if v < 2 ^ b then .ok (.intLit sp ty v, ty)
          else .error s!"character literal out of range for {reprStr ty}"
      | none, _ => .error s!"unsupported character literal {txt}"
      | _, _ => .error "character literal at non-integer type"
  | .stringLit _ txt =>
      match decodeStringLitBytes txt with
      | none => .error s!"unsupported string literal {txt}"
      | some bs =>
          let ty := Ty.slice true Ty.u8
          let res : Expr := .strLit sp (bytesToRawString bs)
          match expected with
          | none => .ok (res, ty)
          | some t =>
              if t == ty then .ok (res, ty)
              else if castOK .ascribe ty t then
                .ok (.cast sp .ascribe t res, t)
              else .error s!"string literal at {reprStr ty} where {reprStr t} expected"
  | .boolLit _ b =>
      match expected with
      | none => .ok (.boolLit sp b, .bool)
      | some .bool => .ok (.boolLit sp b, .bool)
      | some t => .error s!"bool literal where {reprStr t} expected"
  | .nullLit _ =>
      match expected with
      | some ty@(.optional _) => .ok (.nullLit sp ty, ty)
      | _ => .error "null literal needs an expected optional type"
  | .orelseExpr _ e d =>
      let resTy? : Option Ty :=
        match expected with
        | some t => some t
        | none =>
            match inferEncTy ctx e with
            | some (.optional t) => some t
            | _ => none
      match resTy? with
      | none => .error "cannot infer orelse result type"
      | some t =>
          match encodeEncExpr ctx false (some (.optional t)) e,
                encodeEncExpr ctx false (some t) d with
          | .ok (ee, ety), .ok (de, dty) =>
              if ety == .optional t && dty == t then
                let res : Expr := .orelseE sp t ee de
                match expected with
                | none => .ok (res, t)
                | some T =>
                    if T == t then .ok (res, t)
                    else if castOK .ascribe t T then
                      .ok (.cast sp .ascribe T res, T)
                    else .error s!"orelse result {reprStr t} where {reprStr T} expected"
              else .error "orelse operand type mismatch in Z0 source encoder"
          | .error msg, _ => .error msg
          | _, .error msg => .error msg
  | .call _ callee args =>
      let step : Zjson.JsonSurface.Syntax.Expr × Ty → Except String Expr :=
        fun xt =>
          match encodeEncExpr ctx false (some xt.2) xt.1 with
          | .error msg => .error msg
          | .ok (xe, xety) =>
              if xety == xt.2 then .ok xe
              else .error "call argument type mismatch in Z0 source encoder"
      match callee with
      | .field _ (.field _ (.ident _ "std") "math") "maxInt" =>
          match stdMathMaxIntTy? ctx callee args with
          | some ty =>
              match intMaxValue ty with
              | some v =>
                  match expected with
                  | some t =>
                      if intFitsTy v t then .ok (.intLit sp t v, t)
                      else .error s!"std.math.maxInt value does not fit expected type {reprStr t}"
                  | none => .error "std.math.maxInt needs an integer context type"
              | none => .error "std.math.maxInt type is not an integer"
          | none => .error "std.math.maxInt expects an integer type argument"
      | .field _ (.field _ (.ident _ "std") "mem") "order" =>
          match args.toList with
          | [.ident _ "u8", a, b] =>
              match encodeEncExpr ctx false (some (Ty.slice true Ty.u8)) a,
                    encodeEncExpr ctx false (some (Ty.slice true Ty.u8)) b with
              | .ok (ae, aty), .ok (be, bty) =>
                  if isByteSliceTy aty && isByteSliceTy bty then
                    let res : Expr := .builtin sp Ty.u8 .memOrder [ae, be]
                    match expected with
                    | none => .ok (res, Ty.u8)
                    | some t =>
                        if t == Ty.u8 then .ok (res, Ty.u8)
                        else if castOK .ascribe Ty.u8 t then
                          .ok (.cast sp .ascribe t res, t)
                        else .error s!"std.mem.order result {reprStr Ty.u8} where {reprStr t} expected"
                  else .error "std.mem.order operands are not []const u8"
              | .error msg, _ => .error msg
              | _, .error msg => .error msg
          | _ => .error "std.mem.order expects (u8, []const u8, []const u8)"
      | .field _ (.field _ (.ident _ "std") "fmt") "parseInt" =>
          match args.toList with
          | [.ident _ "i32", bufExpr, .intLit _ 10] =>
              match encodeEncExpr ctx false (some (Ty.slice true Ty.u8)) bufExpr with
              | .error msg => .error msg
              | .ok (be, bty) =>
                  if isByteSliceTy bty then
                    let res : Expr :=
                      .builtin sp parseIntErrorTy .parseIntI32 [be]
                    match expected with
                    | none => .ok (res, parseIntErrorTy)
                    | some t =>
                        if t == parseIntErrorTy then
                          .ok (res, parseIntErrorTy)
                        else
                          .error s!"std.fmt.parseInt result where {reprStr t} expected"
                  else .error "std.fmt.parseInt buffer is not []const u8"
          | _ => .error "std.fmt.parseInt expects (i32, []const u8, 10)"
      | .ident _ n =>
          match elideTypeArgs ctx n args with
          | .error msg => .error msg
          | .ok args' =>
              match ctx.funcSigs.find? (fun p => p.1 == n) with
              | some (_, fid, ps, ret) =>
                  if args'.size ≠ ps.length then
                    .error s!"call {n} arity mismatch"
                  else
                    match (args'.toList.zip ps).mapM step with
                    | .error msg => .error msg
                    | .ok aes => encCallResult sp fid ret aes expected
              | none =>
                  match ctx.externSigs.find? (fun p => p.1 == n) with
                  | none => .error "unsupported call target in Z0 source encoder"
                  | some (_, fid, ps, ret) =>
                      if args'.size ≠ ps.length then
                        .error s!"extern call {n} arity mismatch"
                      else
                        match (args'.toList.zip ps).mapM step with
                        | .error msg => .error msg
                        | .ok aes => encCallResultWith true sp fid ret aes expected
      | .field _ (.ident _ "sink") "rejectOf" =>
          match args.toList with
          | [arg] =>
              match ctx.externSigs.find? (fun p => p.1 == "rejectOf") with
              | some (_, fid, [pty], ret) =>
                  match encodeEncExpr ctx false (some pty) arg with
                  | .error msg => .error msg
                  | .ok (argE, argTy) =>
                      if argTy == pty then
                        encCallResultWith true sp fid ret [argE] expected
                      else
                        .error "sink.rejectOf argument type mismatch in Z0 source encoder"
              | some _ =>
                  .error "sink.rejectOf extern signature is not unary"
              | none => .error "unknown sink.rejectOf extern boundary"
          | _ => .error "sink.rejectOf expects one argument"
      | .field _ recv name =>
          match ctx.funcSigs.find? (fun p => p.1 == name) with
          | some (_, fid, (rty :: rest), ret) =>
              if args.size ≠ rest.length then
                .error s!"call {name} arity mismatch"
              else
                match encodeEncExpr ctx false (some rty) recv with
                | .error msg => .error msg
                | .ok (recvE, recvTy) =>
                    if recvTy == rty then
                      match (args.toList.zip rest).mapM step with
                      | .error msg => .error msg
                      | .ok argEs =>
                          encCallResult sp fid ret (recvE :: argEs) expected
                    else .error "method receiver type mismatch in Z0 source encoder"
          | some (_, _, [], _) =>
              .error "method call on function with no receiver parameter"
          | none =>
              match ctx.externSigs.find? (fun p => p.1 == name) with
              | some (_, fid, (rty :: rest), ret) =>
                  if args.size ≠ rest.length then
                    .error s!"extern call {name} arity mismatch"
                  else
                    match encodeEncExpr ctx false (some rty) recv with
                    | .error msg => .error msg
                    | .ok (recvE, recvTy) =>
                        if recvTy == rty then
                          match (args.toList.zip rest).mapM step with
                          | .error msg => .error msg
                          | .ok argEs =>
                              encCallResultWith true sp fid ret
                                (recvE :: argEs) expected
                        else
                          .error "method receiver type mismatch in Z0 source encoder"
              | some (_, _, [], _) =>
                  .error "method call on extern with no receiver parameter"
              | none =>
                  let fnField? : Option (List Ty × Ty) :=
                    match inferEncTy ctx recv with
                    | some (.strct _ _ fts) =>
                        match lookupPair? fts name with
                        | some (.fnPtr ps ret _) => some (ps, ret)
                        | _ => none
                    | some (.ptr _ (.strct _ _ fts)) =>
                        match lookupPair? fts name with
                        | some (.fnPtr ps ret _) => some (ps, ret)
                        | _ => none
                    | _ => none
                  match fnField? with
                  | none => .error "unsupported call target in Z0 source encoder"
                  | some (ps, ret) =>
                      if args.size ≠ ps.length then
                        .error s!"function-pointer field {name} arity mismatch"
                      else
                        match encodeEncExpr ctx false none callee with
                        | .error msg => .error msg
                        | .ok (calleeE, calleeTy) =>
                            match calleeTy with
                            | .fnPtr _ _ _ =>
                                match (args.toList.zip ps).mapM step with
                                | .error msg => .error msg
                                | .ok argEs =>
                                    encResultWith sp expected
                                      (.callIndirect sp ret calleeE argEs) ret
                            | _ =>
                                .error "function-pointer field has non-function type"
      | _ => .error "unsupported call target in Z0 source encoder"
  | .ident _ n =>
      match enumOrderCode? n with
      | some code =>
          match expected with
          | none => .ok (.intLit sp Ty.u8 code, Ty.u8)
          | some t =>
              if t == Ty.u8 then .ok (.intLit sp Ty.u8 code, Ty.u8)
              else .error s!"enum literal {n} at {reprStr Ty.u8} where {reprStr t} expected"
      | none =>
          match lookupAddrPointer ctx n with
          | some (pid, ty) =>
              let res : Expr := .deref sp ty (.local sp pid (.ptr false ty))
              match expected with
              | some t =>
                  if ty == t then .ok (res, ty)
                  else .error s!"local {n} has type {reprStr ty}, expected {reprStr t}"
              | none => .ok (res, ty)
          | none =>
              match lookupLocal ctx n with
              | some p =>
                  let ty := p.2.1
                  match expected with
                  | some t =>
                      if ty == t then .ok (.local sp p.1 ty, ty)
                      else if castOK .ascribe ty t then
                        .ok (.cast sp .ascribe t (.local sp p.1 ty), t)
                      else .error s!"local {n} has type {reprStr ty}, expected {reprStr t}"
                  | none => .ok (.local sp p.1 ty, ty)
              | none =>
                  match ctx.globals.find? (fun g => g.name == n) with
                  | some g =>
                      match expected with
                      | some t => if g.ty == t then
                            .ok (.comptimeConst sp g.ty g.name, g.ty)
                          else .error s!"global {n} has type {reprStr g.ty}, expected {reprStr t}"
                      | none => .ok (.comptimeConst sp g.ty g.name, g.ty)
                  | none =>
                      match ctx.tables.find? (fun d => d.name == n) with
                      | some d =>
                          match expected with
                          | some t => if d.ty == t then
                                .ok (.tableConst sp d.ty d.name, d.ty)
                              else .error s!"table {n} has type {reprStr d.ty}, expected {reprStr t}"
                          | none => .ok (.tableConst sp d.ty d.name, d.ty)
                      | none => .error s!"unbound name {n}"
  | .ifExpr _ cond thenE elseE =>
      let branchTy? : Option Ty :=
        match expected with
        | some t => some t
        | none =>
            match inferEncTy ctx thenE, inferEncTy ctx elseE with
            | some a, some b => if a == b then some a else none
            | some a, none => some a
            | none, some b => some b
            | none, none => none
      match branchTy? with
      | none => .error "cannot infer if expression branch type"
      | some ty =>
          match encodeEncExpr ctx false (some .bool) cond with
          | .error msg => .error msg
          | .ok (ce, _) =>
              match encodeEncExpr ctx false (some ty) thenE with
              | .error msg => .error msg
              | .ok (te, _) =>
                  match encodeEncExpr ctx false (some ty) elseE with
                  | .error msg => .error msg
                  | .ok (ee, _) => .ok (.ifE sp ty ce te ee, ty)
  | .bin _ op lhs rhs =>
      match zBinOp? op with
      | none => .error s!"unsupported binary operator in source encoding"
      | some zop =>
          if isCmpOp op then
            let operandTy? :=
              match inferEncTy ctx lhs with
              | some t => some t
              | none => inferEncTy ctx rhs
            match operandTy? with
            | none => .error "cannot infer comparison operand type"
            | some ot =>
                let resultTy : Ty :=
                  match ot with
                  | .vector n _ => .vector n .bool
                  | _ => .bool
                match encodeEncExpr ctx false (some ot) lhs,
                      encodeEncExpr ctx false (some ot) rhs with
                | .ok (a, _), .ok (b, _) =>
                    .ok (.binop sp resultTy zop a b, resultTy)
                | .error msg, _ => .error msg
                | _, .error msg => .error msg
          else if op == .andOp || op == .orOp then
            match encodeEncExpr ctx false (some .bool) lhs,
                  encodeEncExpr ctx false (some .bool) rhs with
            | .ok (a, _), .ok (b, _) =>
                .ok (.binop sp .bool zop a b, .bool)
            | .error msg, _ => .error msg
            | _, .error msg => .error msg
          else
            let ty? :=
              match expected with
              | some t => some t
              | none =>
                  match inferEncTy ctx lhs with
                  | some t => some t
                  | none => inferEncTy ctx rhs
            match ty? with
            | none => .error "cannot infer binary operand type"
            | some ot =>
                let isPtrAdd : Bool := op == .add && ot.ptrAddOK
                let allowed : Bool :=
                  isPtrAdd || ot.isUnsigned ||
                    (match op, ot with
                     | .bitAnd, .vector _ e => e == .bool || e.isUnsigned
                     | .bitOr, .vector _ e => e == .bool || e.isUnsigned
                     | _, _ => false)
                if !allowed then
                  .error s!"binary operator at non-unsigned type {reprStr ot}"
                else if isPtrAdd then
                  match encodeEncExpr ctx false (some ot) lhs,
                        encodeEncExpr ctx false none rhs with
                  | .ok (a, _), .ok (b, bty) =>
                      if bty.isUnsigned then
                        .ok (.binop sp ot .add a b, ot)
                      else
                        .error s!"pointer offset at non-unsigned type {reprStr bty}"
                  | .error msg, _ => .error msg
                  | _, .error msg => .error msg
                else
                  match encodeEncExpr ctx false (some ot) lhs,
                        encodeEncExpr ctx false (some ot) rhs with
                  | .ok (a, _), .ok (b, _) =>
                      .ok (.binop sp ot zop a b, ot)
                  | .error msg, _ => .error msg
                  | _, .error msg => .error msg
  | .index _ base idx =>
      match encodeEncExpr ctx false none base with
      | .error msg => .error msg
      | .ok (be, bty) =>
          match bty.indexElem? with
          | none => .error s!"index of non-indexable type {reprStr bty}"
          | some elem =>
              let encIdx : Except String (Expr × Ty) :=
                match encodeEncExpr ctx false none idx with
                | .ok r => .ok r
                | .error _ => encodeEncExpr ctx false (some Ty.usize) idx
              match encIdx with
              | .error msg => .error msg
              | .ok (ie, _) =>
                  let indexed := Expr.index sp elem be ie
                  match expected with
                  | none => .ok (indexed, elem)
                  | some t =>
                      if elem == t then .ok (indexed, elem)
                      else if castOK .ascribe elem t then
                        .ok (.cast sp .ascribe t indexed, t)
                      else .error s!"index at {reprStr elem} where {reprStr t} expected"
  | .range _ base lo hi =>
      match ptrArrayField? ctx base with
      | some (recv, pty, resTy, fname) =>
          match encodeEncExpr ctx false (some pty) recv with
          | .error msg => .error msg
          | .ok (recvE, rty) =>
              if rty != pty then
                .error "range receiver type mismatch in Z0 source encoder"
              else
                match encodeBound ctx lo with
                | .error msg => .error msg
                | .ok loE =>
                    match encodeBound ctx hi with
                    | .error msg => .error msg
                    | .ok hiE =>
                        let res : Expr :=
                          .builtin sp resTy (.fieldSlice fname) [recvE, loE, hiE]
                        encResultWith sp expected res resTy
      | none =>
          match encodeEncExpr ctx false none base with
          | .error msg => .error msg
          | .ok (be, bty) =>
              let resTy? : Option Ty :=
                match bty with
                | .slice c elem => some (.slice c elem)
                | .manyPtr c elem => some (.slice c elem)
                | _ => none
              match resTy? with
              | none =>
                  .error s!"range base is not a slice or many-item pointer: {reprStr bty}"
              | some resTy =>
                  match encodeBound ctx lo with
                  | .error msg => .error msg
                  | .ok loE =>
                      match encodeBound ctx hi with
                      | .error msg => .error msg
                      | .ok hiE =>
                          let res : Expr := .subslice sp resTy be loE hiE
                          encResultWith sp expected res resTy
  | .structLit _ tyName fields =>
      let ty? :=
        match tyName with
        | some n =>
            match ctx.types.find? (fun p : String × Ty => p.1 == n) with
            | some (_, ty) => some ty
            | none => none
        | none => expected
      match ty? with
      | none => .error "struct literal has no resolvable type"
      | some tys =>
          match tys with
          | .strct sname _ fts =>
              let rec go (acc : List (String × Expr))
                  (fs : List Zjson.JsonSurface.Syntax.FieldInit) :
                  Except String (List (String × Expr)) :=
                match fs with
                | [] => .ok acc.reverse
                | f :: rest =>
                    match f with
                    | .mk fname _ fval _ =>
                        if acc.any (fun p : String × Expr => p.1 == fname) then
                          .error s!"duplicate field {fname}"
                        else
                          match fts.find? (fun p : String × Ty => p.1 == fname) with
                          | none => .error s!"unknown field {fname}"
                          | some (_, fty) =>
                              match encodeEncExpr ctx false (some fty) fval with
                              | .error msg => .error msg
                              | .ok (fe, _) => go ((fname, fe) :: acc) rest
              let rec complete (provided : List (String × Expr))
                  (acc : List (String × Expr))
                  (rest : List (String × Ty)) : Except String (List (String × Expr)) :=
                match rest with
                | [] => .ok acc
                | (fname, fty) :: more =>
                    match provided.find? (fun p : String × Expr => p.1 == fname) with
                    | some (_, fe) => complete provided (acc ++ [(fname, fe)]) more
                    | none =>
                        match ctx.defaults.find?
                            (fun p : String × List (String × Nat) => p.1 == sname) with
                        | some (_, defs) =>
                            match defs.find? (fun p : String × Nat => p.1 == fname) with
                            | some (_, dv) =>
                                match defaultFieldExpr sp fty dv with
                                | .error msg => .error msg
                                | .ok de => complete provided (acc ++ [(fname, de)]) more
                            | none => .error s!"missing field {fname} and no default"
                        | none => .error s!"missing field {fname} and no default"
              match go [] fields.toList with
              | .error msg => .error msg
              | .ok fieldsZ =>
                  match complete fieldsZ [] fts with
                  | .error msg => .error msg
                  | .ok fieldsC =>
                      if fieldsC.length = fts.length then
                        .ok (.structLit sp tys fieldsC, tys)
                      else .error "struct literal field count mismatch"
          | _ => .error "struct literal at non-struct type"
  | .field _ base name =>
      match base with
      | .ident _ "error" =>
          match expected with
          | none => .error "error literal needs an expected error-union type"
          | some ty =>
              match ty, ctx.errorNames.find? (fun p : String × Nat => p.1 == name) with
              | .errorUnion errs _, some (_, code) =>
                  if errs.contains code then .ok (.errLit sp ty code, ty)
                  else .error s!"error {name} is not in the expected error set"
              | .errorUnion _ _, none =>
                  .error s!"unknown error name {name}"
              | _, _ => .error "error literal at non-error-union type"
      | .ident _ "sink" =>
          match ctx.globals.find? (fun g => g.name == name) with
          | none => .error s!"unknown sink constant {name}"
          | some g =>
              match expected with
              | some t =>
                  if g.ty == t then .ok (.comptimeConst sp g.ty g.name, g.ty)
                  else
                    let coerced : Bool :=
                      match g.ty, t with
                      | .int true sb, .int false tb =>
                          decide (0 < sb) && decide (0 < tb) &&
                            decide (g.value < 2 ^ tb)
                      | .int true sb, .int true tb =>
                          decide (0 < sb) && decide (sb < tb) &&
                            decide (g.value < 2 ^ (tb - 1))
                      | _, _ => false
                    if coerced then
                      .ok (.cast sp .intCast t
                        (.comptimeConst sp g.ty g.name), t)
                    else
                      .error s!"sink constant {name} has type {reprStr g.ty}, expected {reprStr t}"
              | none => .ok (.comptimeConst sp g.ty g.name, g.ty)
      | _ =>
          match encodeEncExpr ctx false none base with
          | .error msg => .error msg
          | .ok (be, bty) =>
              match name == "len", bty with
              | true, .slice _ _ =>
                  let res : Expr := .len sp be
                  match expected with
                  | none => .ok (res, Ty.usize)
                  | some t =>
                      if t == Ty.usize then .ok (res, Ty.usize)
                      else if castOK .ascribe Ty.usize t then
                        .ok (.cast sp .ascribe t res, t)
                      else .error s!"slice len at {reprStr Ty.usize} where {reprStr t} expected"
              | true, .array _ _ =>
                  let res : Expr := .len sp be
                  match expected with
                  | none => .ok (res, Ty.usize)
                  | some t =>
                      if t == Ty.usize then .ok (res, Ty.usize)
                      else if castOK .ascribe Ty.usize t then
                        .ok (.cast sp .ascribe t res, t)
                      else .error s!"array len at {reprStr Ty.usize} where {reprStr t} expected"
              | _, _ =>
                  let fieldTy? : Option Ty :=
                    match bty with
                    | .strct _ _ _ => bty.fieldType? name
                    | .ptr _ elem => elem.fieldType? name
                    | _ => none
                  match fieldTy? with
                  | none => .error s!"unknown field {name} on {reprStr bty}"
                  | some fty =>
                      let readable : Bool := encPtrFieldOK ctx bty name fty
                      if !readable then
                        .error s!"pointer field read of non-scalar or unlaid-out field {name}"
                      else
                        let res : Expr := .field sp fty be name
                        match expected with
                        | none => .ok (res, fty)
                        | some t =>
                            if fty == t then .ok (res, fty)
                            else if castOK .ascribe fty t then
                              .ok (.cast sp .ascribe t res, t)
                            else .error s!"field {name} at {reprStr fty} where {reprStr t} expected"
  | .unary _ .not e =>
      match encodeEncExpr ctx false (some .bool) e with
      | .error msg => .error msg
      | .ok (ee, _) => .ok (.unop sp .bool .not ee, .bool)
  | .unary _ .addrOf e =>
      match e with
      | .ident _ n =>
          match lookupAddrPointer ctx n with
          | some (pid, ty) =>
              let ptrTy : Ty := .ptr false ty
              match expected with
              | some t =>
                  if t != ptrTy then
                    .error "addrOf result type mismatch in Z0 source encoder"
                  else .ok (.local sp pid ptrTy, ptrTy)
              | none => .ok (.local sp pid ptrTy, ptrTy)
          | none =>
              match lookupLocal ctx n with
              | none => .error s!"addrOf of unbound local {n}"
              | some (id, ty, mt) =>
                  if mt != .var then
                    .error s!"addrOf of const local {n} is not encoded"
                  else
                    let ptrTy : Ty := .ptr false ty
                    match expected with
                    | some t =>
                        if t != ptrTy then
                          .error "addrOf result type mismatch in Z0 source encoder"
                        else .ok (.addrOf sp ptrTy (.local sp id ty), ptrTy)
                    | none => .ok (.addrOf sp ptrTy (.local sp id ty), ptrTy)
      | .field _ recv name =>
          match encodeEncExpr ctx false none recv with
          | .error msg => .error msg
          | .ok (recvE, recvTy) =>
              match recvTy with
              | .ptr false (.strct sn false fts) =>
                  match lookupPair? fts name, ctx.layout.lookup sn with
                  | some fty, some entry =>
                      match fty.byteSize?, addrOfFieldCore? fty,
                            lookupPair? entry.offsets name with
                      | some sz, some _, some off =>
                          if decide (off + sz ≤ entry.size) then
                            let ptrTy : Ty := .ptr false fty
                            match expected with
                            | none =>
                                .ok (.addrOf sp ptrTy
                                  (.field sp fty recvE name), ptrTy)
                            | some t =>
                                if t != ptrTy then
                                  .error "addrOf result type mismatch in Z0 source encoder"
                                else
                                  .ok (.addrOf sp ptrTy
                                    (.field sp fty recvE name), ptrTy)
                          else
                            .error "addrOf field offset outside struct layout"
                      | _, _, _ =>
                          .error "address-of field lacks modeled size, core width, or layout offset"
                  | _, _ =>
                      .error "address-of unknown field or layout"
              | _ =>
                  .error "addrOf requires a direct mutable local or a field through a mutable plain-struct pointer"
      | _ => .error "addrOf requires a direct mutable local in Z0 source encoder"
  | .unary _ .bitNot e =>
      let ty? : Option Ty :=
        match expected with
        | some t => some t
        | none => inferEncTy ctx e
      match ty? with
      | none => .error "cannot infer bitNot operand type"
      | some ty =>
          if !ty.isUnsigned then
            .error s!"bitNot at non-unsigned type {reprStr ty}"
          else
            match encodeEncExpr ctx false (some ty) e with
            | .error msg => .error msg
            | .ok (ee, ety) =>
                if ety == ty then .ok (.unop sp ty .bitNot ee, ty)
                else .error s!"bitNot operand has type {reprStr ety}, expected {reprStr ty}"
  | .deref _ e =>
      match encodeEncExpr ctx false none e with
      | .error msg => .error msg
      | .ok (ee, ety) =>
          match ety.ptrElem? with
          | none => .error s!"deref of non-pointer type {reprStr ety}"
          | some elem =>
              match expected with
              | none => .ok (.deref sp elem ee, elem)
              | some t =>
                  if elem == t then .ok (.deref sp elem ee, elem)
                  else if castOK .ascribe elem t then
                    .ok (.cast sp .ascribe t (.deref sp elem ee), t)
                  else .error s!"deref at {reprStr elem} where {reprStr t} expected"
  | .builtin _ .asCast (.asArg t e) =>
      match resolveEncTy ctx.types t with
      | .error msg => .error msg
      | .ok ty =>
          let maxIntCast : Option (Except String (Expr × Ty)) :=
            match e with
            | .call _ callee args =>
                match stdMathMaxIntTy? ctx callee args with
                | some srcTy =>
                    match intMaxValue srcTy with
                    | some v =>
                        if intFitsTy v ty then
                          some (.ok (.intLit sp ty v, ty))
                        else
                          some (.error s!"std.math.maxInt value does not fit {reprStr ty}")
                    | none =>
                        some (.error "std.math.maxInt type is not an integer")
                | none => none
            | _ => none
          match maxIntCast with
          | some r => r
          | none =>
              let inner : Except String (Expr × Ty) :=
                match inferEncTy ctx e with
                | some src =>
                    if src == ty then encodeEncExpr ctx false (some ty) e
                    else if castOK .ascribe src ty then
                      encodeEncExpr ctx false (some src) e
                    else .error s!"cannot ascribe {reprStr src} to {reprStr ty}"
                | none => encodeEncExpr ctx false (some ty) e
              match inner with
              | .error msg => .error msg
              | .ok (ee, _) => .ok (.cast sp .ascribe ty ee, ty)
  | .builtin _ .sizeOf (.sizeOf ty) =>
      match resolveEncTy ctx.types ty with
      | .error msg => .error msg
      | .ok tyZ =>
          let res : Expr := .builtin sp Ty.usize .sizeOf [.typeRef sp tyZ]
          match expected with
          | none => .ok (res, Ty.usize)
          | some t =>
              if t == Ty.usize then .ok (res, Ty.usize)
              else if castOK .ascribe Ty.usize t then
                .ok (.cast sp .ascribe t res, t)
              else .error s!"sizeOf result {reprStr Ty.usize} where {reprStr t} expected"
  | .builtin _ .alignCast (.exprs args) =>
      if args.size ≠ 1 then .error "alignCast arity"
      else
        match args[0]? with
        | none => .error "alignCast arity"
        | some arg =>
            match encodeEncExpr ctx false none arg with
            | .error msg => .error msg
            | .ok (ae, aty) =>
                if !aty.isPointer then
                  .error s!"alignCast of non-pointer {reprStr aty}"
                else
                  let res : Expr := .cast sp .alignCast aty ae
                  match expected with
                  | none => .ok (res, aty)
                  | some t =>
                      if t == aty then .ok (res, aty)
                      else if castOK .ascribe aty t then
                        .ok (.cast sp .ascribe t res, t)
                      else .error s!"alignCast result {reprStr aty} where {reprStr t} expected"
  | .builtin _ .intFromPtr (.exprs args) =>
      if args.size ≠ 1 then .error "intFromPtr arity"
      else
        match args[0]? with
        | none => .error "intFromPtr arity"
        | some arg =>
            match encodeEncExpr ctx false none arg with
            | .error msg => .error msg
            | .ok (ae, aty) =>
                if !aty.isPointer then
                  .error s!"intFromPtr argument is not a pointer: {reprStr aty}"
                else
                  let res : Expr := .cast sp .intFromPtr Ty.usize ae
                  match expected with
                  | none => .ok (res, Ty.usize)
                  | some t =>
                      if t == Ty.usize then .ok (res, Ty.usize)
                      else if castOK .ascribe Ty.usize t then
                        .ok (.cast sp .ascribe t res, t)
                      else .error s!"intFromPtr result {reprStr Ty.usize} where {reprStr t} expected"
  | .builtin _ .splat (.exprs args) =>
      if args.size ≠ 1 then .error "splat arity"
      else
        match expected with
        | none => .error "splat needs an expected vector or array type"
        | some ty =>
            match ty with
            | .vector _ elem =>
                match args[0]? with
                | none => .error "splat arity"
                | some arg =>
                    match encodeEncExpr ctx false (some elem) arg with
                    | .error msg => .error msg
                    | .ok (ae, _) => .ok (.builtin sp ty .splat [ae], ty)
            | .array _ elem =>
                match args[0]? with
                | none => .error "splat arity"
                | some arg =>
                    match encodeEncExpr ctx false (some elem) arg with
                    | .error msg => .error msg
                    | .ok (ae, _) => .ok (.builtin sp ty .splat [ae], ty)
            | _ => .error "splat expects a vector or array type"
  | .builtin _ .bitCast (.exprs args) =>
      if args.size ≠ 1 then .error "bitCast arity"
      else
        match expected with
        | none => .error "bitCast needs an expected type"
        | some ty =>
            match args[0]? with
            | none => .error "bitCast arity"
            | some arg =>
                match encodeEncExpr ctx false none arg with
                | .error msg => .error msg
                | .ok (inner, srcTy) =>
                    if castOK .bitCast srcTy ty then
                      .ok (.cast sp .bitCast ty inner, ty)
                    else .error "bitCast types are not compatible"
  | .builtin _ .ptrCast (.exprs args) =>
      if args.size ≠ 1 then .error "ptrCast arity"
      else
        match expected with
        | none => .error "ptrCast needs an expected pointer type"
        | some ty =>
            if !ty.isPointer then .error "ptrCast target is not a pointer"
            else
              match args[0]? with
              | none => .error "ptrCast arity"
              | some arg =>
                  match encodeEncExpr ctx false none arg with
                  | .error msg => .error msg
                  | .ok (ee, _) => .ok (.cast sp .ptrCast ty ee, ty)
  | .builtin _ .intCast (.exprs args) =>
      if args.size ≠ 1 then .error "intCast arity"
      else
        match expected with
        | none => .error "intCast needs an expected type"
        | some ty =>
            match args[0]? with
            | none => .error "intCast arity"
            | some arg =>
                match encodeEncExpr ctx false none arg with
                | .error msg => .error msg
                | .ok (ee, _) => .ok (.cast sp .intCast ty ee, ty)
  | .builtin _ .truncate (.exprs args) =>
      if args.size ≠ 1 then .error "truncate arity"
      else
        match expected with
        | none => .error "truncate needs an expected type"
        | some ty =>
            match args[0]? with
            | none => .error "truncate arity"
            | some arg =>
                match encodeEncExpr ctx false none arg with
                | .error msg => .error msg
                | .ok (ee, _) => .ok (.cast sp .truncate ty ee, ty)
  | .builtin _ .ctz (.exprs args) =>
      if args.size ≠ 1 then .error "ctz arity"
      else
        match args[0]? with
        | none => .error "ctz arity"
        | some arg =>
            match encodeEncExpr ctx false none arg with
            | .error msg => .error msg
            | .ok (ae, aty) =>
                if !aty.isUnsigned then
                  .error s!"ctz argument at non-unsigned type {reprStr aty}"
                else
                  match expected with
                  | none => .ok (.builtin sp aty .ctz [ae], aty)
                  | some t =>
                      if t == aty then
                        .ok (.builtin sp aty .ctz [ae], aty)
                      else if castOK .ascribe aty t then
                        .ok (.cast sp .ascribe t (.builtin sp aty .ctz [ae]), t)
                      else
                        .error s!"ctz result {reprStr aty} where {reprStr t} expected"
  | .builtin _ .clz (.exprs args) =>
      if args.size ≠ 1 then .error "clz arity"
      else
        match args[0]? with
        | none => .error "clz arity"
        | some arg =>
            match encodeEncExpr ctx false none arg with
            | .error msg => .error msg
            | .ok (ae, aty) =>
                match aty.clzResult? with
                | none => .error s!"clz argument at non-unsigned type {reprStr aty}"
                | some rty =>
                    let res : Expr := .builtin sp rty .clz [ae]
                    match expected with
                    | none => .ok (res, rty)
                    | some t =>
                        if t == rty then .ok (res, rty)
                        else if castOK .ascribe rty t then
                          .ok (.cast sp .ascribe t res, t)
                        else
                          .error s!"clz result {reprStr rty} where {reprStr t} expected"
  | .builtin _ .intFromBool (.exprs args) =>
      if args.size ≠ 1 then .error "intFromBool arity"
      else
        match args[0]? with
        | none => .error "intFromBool arity"
        | some arg =>
            match expected with
            | none => .error "intFromBool needs an expected type"
            | some ty =>
                if !ty.isUnsigned then
                  .error s!"intFromBool result at non-unsigned type {reprStr ty}"
                else
                  match encodeEncExpr ctx false (some .bool) arg with
                  | .error msg => .error msg
                  | .ok (ae, _) => .ok (.builtin sp ty .intFromBool [ae], ty)
  | .builtin _ .atomicLoad (.exprs args) =>
      if args.size ≠ 3 then .error "atomicLoad arity"
      else
        match args[0]?, args[1]?, args[2]? with
        | some tyE, some ptrE, some ordE =>
            match encAtomicElemTy? ctx tyE, encAtomicOrder? ordE with
            | some ty, some order =>
                if !(AtomicOrder.loadOK order) then
                  .error "atomicLoad with a non-load memory order"
                else
                  match encodeEncExpr ctx false (some (.ptr false ty)) ptrE with
                  | .error msg => .error msg
                  | .ok (pe, pty) =>
                      if pty != .ptr false ty then
                        .error "atomicLoad pointer type mismatch in Z0 source encoder"
                      else
                        let res : Expr := .builtin sp ty (.atomicLoad order) [pe]
                        match expected with
                        | none => .ok (res, ty)
                        | some t =>
                            if t == ty then .ok (res, ty)
                            else if castOK .ascribe ty t then
                              .ok (.cast sp .ascribe t res, t)
                            else .error s!"atomicLoad result {reprStr ty} where {reprStr t} expected"
            | _, _ => .error "atomicLoad requires a modeled element type and memory order"
        | _, _, _ => .error "atomicLoad arity"
  | .builtin _ .atomicStore (.exprs args) =>
      if args.size ≠ 4 then .error "atomicStore arity"
      else
        match args[0]?, args[1]?, args[2]?, args[3]? with
        | some tyE, some ptrE, some valE, some ordE =>
            match encAtomicElemTy? ctx tyE, encAtomicOrder? ordE with
            | some ty, some order =>
                if !(AtomicOrder.storeOK order) then
                  .error "atomicStore with a non-store memory order"
                else
                  match encodeEncExpr ctx false (some (.ptr false ty)) ptrE,
                        encodeEncExpr ctx false (some ty) valE with
                  | .ok (pe, pty), .ok (ve, vty) =>
                      if pty != .ptr false ty || vty != ty then
                        .error "atomicStore operand type mismatch in Z0 source encoder"
                      else
                        let res : Expr :=
                          .builtin sp Ty.unit (.atomicStore order) [pe, ve]
                        match expected with
                        | none => .ok (res, Ty.unit)
                        | some t =>
                            if t == Ty.unit then .ok (res, Ty.unit)
                            else .error "atomicStore result where unit expected"
                  | .error msg, _ => .error msg
                  | _, .error msg => .error msg
            | _, _ => .error "atomicStore requires a modeled element type and memory order"
        | _, _, _, _ => .error "atomicStore arity"
  | .builtin _ .reduceOr (.exprs args) =>
      if args.size ≠ 1 then .error "reduce arity"
      else
        match args[0]? with
        | none => .error "reduce arity"
        | some arg =>
            match encodeEncExpr ctx false none arg with
            | .error msg => .error msg
            | .ok (ae, aty) =>
                match aty with
                | .vector _ elem =>
                    if !elem.isUnsigned then
                      .error s!"reduce element at non-unsigned type {reprStr elem}"
                    else
                      let res : Expr := .builtin sp elem .reduceOr [ae]
                      match expected with
                      | none => .ok (res, elem)
                      | some t =>
                          if t == elem then .ok (res, elem)
                          else if castOK .ascribe elem t then
                            .ok (.cast sp .ascribe t res, t)
                          else
                            .error s!"reduce result {reprStr elem} where {reprStr t} expected"
                | _ => .error "reduce expects a vector argument"
  | .builtin _ .sliceToEnd (.exprs args) =>
      if args.size ≠ 2 then .error "sliceToEnd arity"
      else
        match args[0]?, args[1]? with
        | some base, some lo =>
            match ptrArrayField? ctx base with
            | some (recv, pty, resTy, fname) =>
                match encodeEncExpr ctx false (some pty) recv with
                | .error msg => .error msg
                | .ok (recvE, rty) =>
                    if rty != pty then
                      .error "sliceToEnd receiver type mismatch in Z0 source encoder"
                    else
                      match encodeBound ctx lo with
                      | .error msg => .error msg
                      | .ok loE =>
                          let res : Expr :=
                            .builtin sp resTy (.fieldSlice fname) [recvE, loE]
                          encResultWith sp expected res resTy
            | none =>
                match encodeEncExpr ctx false none base with
                | .error msg => .error msg
                | .ok (be, bty) =>
                    match bty with
                    | .slice c elem =>
                        match encodeBound ctx lo with
                        | .error msg => .error msg
                        | .ok loE =>
                            let resTy := Ty.slice c elem
                            let res : Expr := .builtin sp resTy .sliceToEnd [be, loE]
                            encResultWith sp expected res resTy
                    | _ =>
                        .error s!"sliceToEnd base is not a slice or struct array field: {reprStr bty}"
        | _, _ => .error "sliceToEnd arity"
  | .builtin _ .memset (.exprs args) =>
      if args.size ≠ 2 then .error "memset arity"
      else
        match args[0]?, args[1]? with
        | some dest, some value =>
            match inferEncTy ctx dest with
            | some (.slice false elem) =>
                if !elem.copyElemOK then
                  .error s!"memset element type {reprStr elem} is not copyable"
                else
                  match encodeEncExpr ctx false (some (.slice false elem)) dest with
                  | .error msg => .error msg
                  | .ok (de, dty) =>
                      if dty != .slice false elem then
                        .error "memset destination type mismatch in Z0 source encoder"
                      else
                        match encodeEncExpr ctx false (some elem) value with
                        | .error msg => .error msg
                        | .ok (ve, vty) =>
                            if vty != elem then
                              .error "memset value type mismatch in Z0 source encoder"
                            else
                              let res : Expr := .builtin sp Ty.unit .memset [de, ve]
                              encResultWith sp expected res Ty.unit
            | some (.slice _ _) =>
                .error "memset destination is not a writable slice in Z0 source encoder"
            | some _ => .error "memset destination is not a slice in Z0 source encoder"
            | none => .error "cannot infer memset destination type in Z0 source encoder"
        | _, _ => .error "memset arity"
  | .builtin _ .memcpy (.exprs args) =>
      if args.size ≠ 2 then .error "memcpy arity"
      else
        match args[0]?, args[1]? with
        | some dest, some src =>
            match inferEncTy ctx dest, inferEncTy ctx src with
            | some (.slice false elem), some (.slice _ selem) =>
                if selem != elem then
                  .error "memcpy element types differ in Z0 source encoder"
                else if !elem.copyElemOK then
                  .error s!"memcpy element type {reprStr elem} is not copyable"
                else
                  match encodeEncExpr ctx false (some (.slice false elem)) dest with
                  | .error msg => .error msg
                  | .ok (de, dty) =>
                      if dty != .slice false elem then
                        .error "memcpy destination type mismatch in Z0 source encoder"
                      else
                        match encodeEncExpr ctx false (some (.slice true elem)) src with
                        | .error msg => .error msg
                        | .ok (se, sty) =>
                            if sty != .slice true elem then
                              .error "memcpy source type mismatch in Z0 source encoder"
                            else
                              let res : Expr := .builtin sp Ty.unit .memcpy [de, se]
                              encResultWith sp expected res Ty.unit
            | _, _ => .error "memcpy operands are not slices in Z0 source encoder"
        | _, _ => .error "memcpy arity"
  | .switchExpr _ scrut arms dflt =>
      match inferEncTy ctx scrut with
      | none => .error "cannot infer switch scrutinee type"
      | some scrutTy =>
          let resultTy? : Option Ty :=
            match expected with
            | some t => some t
            | none =>
                match arms.toList with
                | Zjson.JsonSurface.Syntax.SwitchArm.mk _ body _ :: _ =>
                    inferEncTy ctx body
                | Zjson.JsonSurface.Syntax.SwitchArm.block _ _ _ :: _ => none
                | [] =>
                    match dflt with
                    | some d => inferEncTy ctx d
                    | none => none
          match resultTy? with
          | none => .error "cannot infer switch result type"
          | some resultTy =>
              match encodeEncExpr ctx false (some scrutTy) scrut with
              | .error msg => .error msg
              | .ok (se, _) =>
                  let rec encArms
                      (xs : List Zjson.JsonSurface.Syntax.SwitchArm)
                      (acc : List (Pat × Expr)) :
                      Except String (List (Pat × Expr)) :=
                    match xs with
                    | [] => .ok acc.reverse
                    | Zjson.JsonSurface.Syntax.SwitchArm.mk pat body _ :: rest =>
                        match encSwitchPat? ctx scrutTy pat with
                        | none => .error "unsupported switch pattern in Z0 source encoder"
                        | some pz =>
                            match encodeEncExpr ctx false (some resultTy) body with
                            | .error msg => .error msg
                            | .ok (be, _) => encArms rest ((pz, be) :: acc)
                    | Zjson.JsonSurface.Syntax.SwitchArm.block _ _ _ :: _ =>
                        .error "block switch arm outside catch-switch lowering in Z0 source encoder"
                  match encArms arms.toList [] with
                  | .error msg => .error msg
                  | .ok armsZ =>
                      match dflt with
                      | none =>
                          .ok (.switchE sp resultTy se armsZ none, resultTy)
                      | some dfltE =>
                          match encodeEncExpr ctx false (some resultTy) dfltE with
                          | .error msg => .error msg
                          | .ok (de, _) =>
                              .ok (.switchE sp resultTy se armsZ (some de), resultTy)
  | .tryExpr _ e =>
      match inferEncTy ctx e with
      | none => .error "cannot infer try operand type"
      | some (.errorUnion errs ok) =>
          match ctx.retTy with
          | .errorUnion retErrs _ =>
              if errs.subset retErrs then
                match encodeEncExpr ctx false (some (.errorUnion errs ok)) e with
                | .error msg => .error msg
                | .ok (ee, ety) =>
                    if ety != .errorUnion errs ok then
                      .error "try operand type mismatch in Z0 source encoder"
                    else
                      let res : Expr := .tryE sp ok errs ee
                      match expected with
                      | none => .ok (res, ok)
                      | some t =>
                          if t == ok then .ok (res, ok)
                          else if castOK .ascribe ok t then
                            .ok (.cast sp .ascribe t res, t)
                          else .error "try result type mismatch in Z0 source encoder"
              else .error "try propagates an error outside the function error set"
          | _ => .error "try is not inside an error-union function"
      | some _ => .error "try operand is not an error union"
  | .retExpr _ _ =>
      .error "return expression outside an if-expression initializer in Z0 source encoder"
  | .catchBlock _ _ _ _ =>
      .error "catch block expression only supported in return position in Z0 source encoder"
  | .catchExpr _ inner errName handler =>
      match encodeEncExpr ctx false none inner with
      | .error msg => .error msg
      | .ok (innerE, innerTy) =>
          match innerTy with
          | .errorUnion errs payloadTy =>
              let resultTy? : Option Ty :=
                match expected with
                | some t => some t
                | none => inferEncTy ctx handler
              match resultTy? with
              | none => .error "cannot infer catch result type"
              | some resultTy =>
                  if payloadTy != resultTy && !castOK .ascribe payloadTy resultTy then
                    .error s!"catch result {reprStr payloadTy} where {reprStr resultTy} expected"
                  else
                    let errId := ctx.next
                    let ctxH := { ctx with
                      locals := (errName, errId, innerTy, .const) :: ctx.locals
                      addrPointers := ctx.addrPointers.filter
                        (fun p : String × LocalId × Ty => p.1 != errName)
                      next := ctx.next + 1 }
                    match encodeEncExpr ctxH false (some resultTy) handler with
                    | .error msg => .error msg
                    | .ok (handlerE, _) =>
                        let catchZ : Expr :=
                          .catchE sp payloadTy errs innerE errId handlerE
                        let res : Expr :=
                          if payloadTy == resultTy then catchZ
                          else .cast sp .ascribe resultTy catchZ
                        .ok (res, resultTy)
          | _ => .error "catch operand is not an error union"
  | _ => .error "unsupported expression form in Z0 source encoder"

end

private def exprHasRetIf (e : Zjson.JsonSurface.Syntax.Expr) : Bool :=
  match e with
  | .retExpr _ _ => true
  | .ifExpr _ c t f => exprHasRetIf c || exprHasRetIf t || exprHasRetIf f
  | _ => false

private def resolveRetIfTy (ctx : EncCtx) (name : String)
    (ty? : Option Zjson.JsonSurface.Syntax.Ty) : Except String Ty :=
  match ty? with
  | some t =>
      match resolveEncTy ctx.types t with
      | .ok ty => .ok ty
      | .error _ => .error s!"cannot resolve type of local {name}"
  | none =>
      match ctx.comptimeLocalTypes.find? (fun p : String × Ty => p.1 == name) with
      | some (_, ty) => .ok ty
      | none => .error s!"return-in-if initializer for {name} needs an annotated type"

private def scalarDefaultExpr (sp : Span) (ty : Ty) : Except String Expr :=
  match ty with
  | .int _ _ => .ok (.intLit sp ty 0)
  | .bool => .ok (.boolLit sp false)
  | _ => .error "return-in-if initializer requires a scalar local type"

partial def encodeInitTree (ctx : EncCtx) (id : LocalId) (ty : Ty)
    (e : Zjson.JsonSurface.Syntax.Expr) : Except String Stmt :=
  match e with
  | .retExpr _ value =>
      match encodeEncExpr ctx false (some ctx.retTy) value with
      | .error msg => .error msg
      | .ok (ve, _) => .ok (.ret ctx.spans.stmtSpan ve)
  | .ifExpr _ cond thenE elseE =>
      match encodeEncExpr ctx false (some .bool) cond with
      | .error msg => .error msg
      | .ok (ce, _) =>
          match encodeInitTree ctx id ty thenE with
          | .error msg => .error msg
          | .ok tS =>
              match encodeInitTree ctx id ty elseE with
              | .error msg => .error msg
              | .ok eS => .ok (.ite ctx.spans.stmtSpan ce tS eS)
  | _ =>
      match encodeEncExpr ctx false (some ty) e with
      | .error msg => .error msg
      | .ok (ve, _) => .ok (.assign ctx.spans.stmtSpan id ve)

private def encodeLocalInit (ctx : EncCtx) (name : String)
    (ty? : Option Zjson.JsonSurface.Syntax.Ty)
    (init : Zjson.JsonSurface.Syntax.Expr) : Except String (Ty × Expr) :=
  match ty? with
  | some t =>
      match resolveEncTy ctx.types t with
      | .ok ty =>
          match encodeEncExpr ctx false (some ty) init with
          | .error msg => .error msg
          | .ok (ie, _) => .ok (ty, ie)
      | .error _ => .error s!"cannot resolve type of local {name}"
  | none =>
      match inferEncTy ctx init with
      | some ty =>
          match encodeEncExpr ctx false (some ty) init with
          | .error msg => .error msg
          | .ok (ie, _) => .ok (ty, ie)
      | none =>
          match init with
          | .intLit _ _ =>
              match ctx.comptimeLocalTypes.find? (fun p : String × Ty => p.1 == name) with
              | none => .error s!"cannot resolve type of local {name}"
              | some (_, ty) =>
                  match ty with
                  | .int _ _ =>
                      match encodeEncExpr ctx false (some ty) init with
                      | .error msg => .error msg
                      | .ok (ie, _) => .ok (ty, ie)
                  | _ => .error s!"comptime local type for {name} is not an integer type"
          | _ => .error s!"cannot resolve type of local {name}"

private def comptimeNat? (ctx : EncCtx)
    (e : Zjson.JsonSurface.Syntax.Expr) : Option Nat :=
  match e with
  | .intLit _ v => some v
  | .ident _ n =>
      if ctx.locals.any (fun p : String × LocalId × Ty × Mutability => p.1 == n) ||
          ctx.addrPointers.any (fun p : String × LocalId × Ty => p.1 == n) then
        none
      else
        match ctx.globals.find? (fun g => g.name == n) with
        | some g =>
            match g.ty with
            | .int false _ => some g.value
            | _ => none
        | none => none
  | _ => none

mutual

/-- Encode a control-flow branch: a block's statements, or one statement. -/
partial def encodeEncBranch (ctx : EncCtx)
    (b : Zjson.JsonSurface.Syntax.Branch) : Except String Stmt :=
  match b with
  | .block blk =>
      match blk with
      | .mk stmts _ => encodeEncBlockStmts ctx stmts.toList
  | .stmt st => encodeEncBlockStmts ctx [st]

partial def encodeEncBlockStmts (ctx : EncCtx)
    (ss : List Zjson.JsonSurface.Syntax.Stmt) : Except String Stmt :=
  match ss with
  | [] => .ok (.skip ctx.spans.stmtSpan)
  | s :: rest =>
      match s with
      | .ret _ none =>
          let r : Stmt := .ret ctx.spans.stmtSpan (.unitLit ctx.spans.exprSpan)
          match encodeEncBlockStmts ctx rest with
          | .error msg => .error msg
          | .ok restE =>
              if rest.isEmpty then .ok r
              else .ok (.seq ctx.spans.stmtSpan r restE)
      | .ret _ (some e) =>
          let retStmt : Except String Stmt :=
            match e with
            | .catchBlock _ inner errName handler =>
                match encodeEncExpr ctx false none inner with
                | .error msg => .error msg
                | .ok (innerE, innerTy) =>
                    match innerTy with
                    | .errorUnion errs payloadTy =>
                        if payloadTy != ctx.retTy then
                          .error "catch-block return payload type mismatch in Z0 source encoder"
                        else
                          let tmpId := ctx.next
                          let errId := ctx.next + 1
                          let dummyId := ctx.next + 2
                          let errSetTy : Ty := .errorUnion errs .unit
                          let ctxArm := { ctx with
                            locals := (errName, errId, errSetTy, .const) ::
                              ctx.locals
                            addrPointers := ctx.addrPointers.filter
                              (fun p : String × LocalId × Ty => p.1 != errName)
                            next := ctx.next + 3 }
                          match encodeEncBranch ctxArm (.block handler) with
                          | .error msg => .error msg
                          | .ok handlerZ =>
                              let armOf (code : Nat) : Pat × Stmt :=
                                (Pat.errorName code,
                                 .decl ctx.spans.stmtSpan .const errId errSetTy
                                   (.errLit ctx.spans.exprSpan errSetTy code)
                                   handlerZ)
                              let arms := errs.map armOf
                              let defaultStmt : Stmt :=
                                .ret ctx.spans.stmtSpan
                                  (.catchE ctx.spans.exprSpan payloadTy errs
                                    (.local ctx.spans.exprSpan tmpId innerTy)
                                    dummyId
                                    (.undefinedLit ctx.spans.exprSpan payloadTy))
                              let sw : Stmt :=
                                .switchStmt ctx.spans.stmtSpan
                                  (.local ctx.spans.exprSpan tmpId innerTy)
                                  arms (some defaultStmt)
                              .ok (.decl ctx.spans.stmtSpan .const tmpId innerTy
                                innerE sw)
                    | _ => .error "catch-block operand is not an error union"
            | _ =>
                let enc : Except String (Expr × Ty) :=
                  match encodeEncExpr ctx true (some ctx.retTy) e with
                  | .ok r => .ok r
                  | .error msg =>
                      match ctx.retTy with
                      | .errorUnion retErrs ok =>
                          match encodeEncExpr ctx true (some ok) e with
                          | .ok r => .ok r
                          | .error msgOk =>
                              match e with
                              | .call _ callee _ =>
                                  match callSig? ctx callee with
                                  | some (_, _, _, .errorUnion errs' .unit) =>
                                      if errs'.subset retErrs then
                                        match encodeEncExpr ctx true none e with
                                        | .ok r => .ok r
                                        | .error msgCall => .error msgCall
                                      else .error msgOk
                                  | _ => .error msgOk
                              | _ => .error msgOk
                      | _ => .error msg
                match enc with
                | .error msg => .error msg
                | .ok (ee, _) => .ok (.ret ctx.spans.stmtSpan ee)
          match retStmt with
          | .error msg => .error msg
          | .ok r =>
              match encodeEncBlockStmts ctx rest with
              | .error msg => .error msg
              | .ok restE =>
                  if rest.isEmpty then .ok r
                  else .ok (.seq ctx.spans.stmtSpan r restE)
      | .letConst _ name ty? init =>
          match init with
          | .orelseExpr _ optE (.retExpr _ retV) =>
              match inferEncTy ctx optE with
              | some (.optional elemTy) =>
                  let resolvedTy? : Except String Ty :=
                    match ty? with
                    | some t =>
                        match resolveEncTy ctx.types t with
                        | .ok ty =>
                            if ty == elemTy then .ok ty
                            else .error s!"orelse local {name} type mismatch"
                        | .error msg => .error msg
                    | none => .ok elemTy
                  match resolvedTy? with
                  | .error msg => .error msg
                  | .ok payloadTy =>
                      match encodeEncExpr ctx false (some (.optional payloadTy)) optE with
                      | .error msg => .error msg
                      | .ok (optZ, optTy) =>
                          if optTy != .optional payloadTy then
                            .error "orelse operand type mismatch in Z0 source encoder"
                          else
                            let retEnc : Except String (Expr × Ty) :=
                              match encodeEncExpr ctx true (some ctx.retTy) retV with
                              | .ok r => .ok r
                              | .error _ =>
                                  match ctx.retTy with
                                  | .errorUnion _ ok =>
                                      encodeEncExpr ctx true (some ok) retV
                                  | _ => .error "orelse return value type mismatch in Z0 source encoder"
                            match retEnc with
                            | .error msg => .error msg
                            | .ok (retZ, _) =>
                                match scalarDefaultExpr ctx.spans.exprSpan payloadTy with
                                | .ok defaultVal =>
                                    let id := ctx.next
                                    let boundId := ctx.next + 1
                                    let ctxRest := { ctx with
                                      locals := (name, id, payloadTy, .const) ::
                                        ctx.locals
                                      addrPointers := ctx.addrPointers.filter
                                        (fun p : String × LocalId × Ty => p.1 != name)
                                      next := ctx.next + 2 }
                                    match encodeEncBlockStmts ctxRest rest with
                                    | .error msg => .error msg
                                    | .ok restE =>
                                        let thenS : Stmt :=
                                          .seq ctx.spans.stmtSpan
                                            (.assign ctx.spans.stmtSpan id
                                              (.local ctx.spans.exprSpan boundId payloadTy))
                                            restE
                                        let elseS : Stmt :=
                                          .ret ctx.spans.stmtSpan retZ
                                        let body : Stmt :=
                                          .ifOpt ctx.spans.stmtSpan optZ boundId
                                            thenS elseS
                                        .ok (.decl ctx.spans.stmtSpan .var id
                                          payloadTy defaultVal body)
                                | .error _ =>
                                    let id := ctx.next
                                    let ctxRest := { ctx with
                                      locals := (name, id, payloadTy, .const) ::
                                        ctx.locals
                                      addrPointers := ctx.addrPointers.filter
                                        (fun p : String × LocalId × Ty => p.1 != name)
                                      next := ctx.next + 1 }
                                    match encodeEncBlockStmts ctxRest rest with
                                    | .error msg => .error msg
                                    | .ok restE =>
                                        let elseS : Stmt :=
                                          .ret ctx.spans.stmtSpan retZ
                                        .ok (.ifOpt ctx.spans.stmtSpan optZ id
                                          restE elseS)
              | _ => .error "orelse-return local initializer is not over an optional"
          | .catchExpr _ inner errName (.retExpr _ retV) =>
              match encodeEncExpr ctx false none inner with
              | .error msg => .error msg
              | .ok (innerE, innerTy) =>
                  match innerTy with
                  | .errorUnion errs payloadTy =>
                      let resolvedTy? : Except String Ty :=
                        match ty? with
                        | some t =>
                            match resolveEncTy ctx.types t with
                            | .ok ty =>
                                if ty == payloadTy then .ok ty
                                else .error s!"catch-return local {name} type mismatch"
                            | .error msg => .error msg
                        | none => .ok payloadTy
                      match resolvedTy? with
                      | .error msg => .error msg
                      | .ok payloadTy' =>
                          let tmpId := ctx.next
                          let errId := ctx.next + 1
                          let id := ctx.next + 2
                          let ctxArm := { ctx with
                            locals := (errName, errId, innerTy, .const) ::
                              ctx.locals
                            addrPointers := ctx.addrPointers.filter
                              (fun p : String × LocalId × Ty => p.1 != errName)
                            next := ctx.next + 3 }
                          let retEnc : Except String (Expr × Ty) :=
                            match encodeEncExpr ctxArm true (some ctx.retTy) retV with
                            | .ok r => .ok r
                            | .error msg =>
                                match ctx.retTy with
                                | .errorUnion _ ok =>
                                    match encodeEncExpr ctxArm true (some ok) retV with
                                    | .ok r => .ok r
                                    | .error _ => .error msg
                                | _ => .error msg
                          match retEnc with
                          | .error msg => .error msg
                          | .ok (retE, _) =>
                              let retStmt := .ret ctx.spans.stmtSpan retE
                              let armOf (code : Nat) : Pat × Stmt :=
                                (Pat.errorName code,
                                 .decl ctx.spans.stmtSpan .const errId innerTy
                                   (.errLit ctx.spans.exprSpan innerTy code)
                                   retStmt)
                              let ctxRest := { ctx with
                                locals := (name, id, payloadTy', .const) ::
                                  ctx.locals
                                addrPointers := ctx.addrPointers.filter
                                  (fun p : String × LocalId × Ty => p.1 != name)
                                next := ctx.next + 3 }
                              match encodeEncBlockStmts ctxRest rest with
                              | .error msg => .error msg
                              | .ok restE =>
                                  let successS : Stmt :=
                                    .tryStmt ctx.spans.stmtSpan
                                      (.local ctx.spans.exprSpan tmpId innerTy)
                                      id restE
                                  let switchS : Stmt :=
                                    .switchStmt ctx.spans.stmtSpan
                                      (.local ctx.spans.exprSpan tmpId innerTy)
                                      (errs.map armOf) (some successS)
                                  .ok (.decl ctx.spans.stmtSpan .const tmpId
                                    innerTy innerE switchS)
                  | _ => .error "catch-return local initializer is not over an error union"
          | _ =>
          if exprHasRetIf init then
            match resolveRetIfTy ctx name ty? with
            | .error msg => .error msg
            | .ok ty =>
                match scalarDefaultExpr ctx.spans.exprSpan ty with
                | .error msg => .error msg
                | .ok defaultVal =>
                    let id := ctx.next
                    let ctx' := { ctx with
                      locals := (name, id, ty, .var) :: ctx.locals
                      addrPointers := ctx.addrPointers.filter
                        (fun p : String × LocalId × Ty => p.1 != name)
                      next := ctx.next + 1 }
                    match encodeInitTree ctx' id ty init with
                    | .error msg => .error msg
                    | .ok tree =>
                        match encodeEncBlockStmts ctx' rest with
                        | .error msg => .error msg
                        | .ok restE =>
                            let body :=
                              if rest.isEmpty then tree
                              else .seq ctx.spans.stmtSpan tree restE
                            .ok (.decl ctx.spans.stmtSpan .var id ty defaultVal body)
          else
            match encodeLocalInit ctx name ty? init with
            | .error msg => .error msg
            | .ok (ty, ie) =>
                let id := ctx.next
                let ctx' := { ctx with
                  locals := (name, id, ty, .const) :: ctx.locals
                  addrPointers := ctx.addrPointers.filter
                    (fun p : String × LocalId × Ty => p.1 != name)
                  next := ctx.next + 1 }
                match encodeEncBlockStmts ctx' rest with
                | .error msg => .error msg
                | .ok body =>
                    .ok (.decl ctx.spans.stmtSpan .const id ty ie body)
      | .letVar _ name ty? init =>
          if ctx.addrTaken.contains name then
            if exprHasRetIf init then
              .error s!"address-taken local {name} with return-in-if initializer is not modeled in Z0 source encoder"
            else
              match encodeLocalInit ctx name ty? init with
              | .error msg => .error msg
              | .ok (ty, ie) =>
                  let id := ctx.next
                  let ctx' := { ctx with
                    addrPointers := (name, id, ty) ::
                      ctx.addrPointers.filter
                        (fun p : String × LocalId × Ty => p.1 != name)
                    next := ctx.next + 1 }
                  match encodeEncBlockStmts ctx' rest with
                  | .error msg => .error msg
                  | .ok bodyZ =>
                      let sp := ctx.spans.stmtSpan
                      .ok (.decl sp .var id (.ptr false ty)
                        (.addrOf sp (.ptr false ty) ie) bodyZ)
          else if exprHasRetIf init then
            match resolveRetIfTy ctx name ty? with
            | .error msg => .error msg
            | .ok ty =>
                match scalarDefaultExpr ctx.spans.exprSpan ty with
                | .error msg => .error msg
                | .ok defaultVal =>
                    let id := ctx.next
                    let ctx' := { ctx with
                      locals := (name, id, ty, .var) :: ctx.locals
                      addrPointers := ctx.addrPointers.filter
                        (fun p : String × LocalId × Ty => p.1 != name)
                      next := ctx.next + 1 }
                    match encodeInitTree ctx' id ty init with
                    | .error msg => .error msg
                    | .ok tree =>
                        match encodeEncBlockStmts ctx' rest with
                        | .error msg => .error msg
                        | .ok restE =>
                            let body :=
                              if rest.isEmpty then tree
                              else .seq ctx.spans.stmtSpan tree restE
                            .ok (.decl ctx.spans.stmtSpan .var id ty defaultVal body)
          else
            match encodeLocalInit ctx name ty? init with
            | .error msg => .error msg
            | .ok (ty, ie) =>
                let id := ctx.next
                let ctx' := { ctx with
                  locals := (name, id, ty, .var) :: ctx.locals
                  addrPointers := ctx.addrPointers.filter
                    (fun p : String × LocalId × Ty => p.1 != name)
                  next := ctx.next + 1 }
                match encodeEncBlockStmts ctx' rest with
                | .error msg => .error msg
                | .ok body =>
                    .ok (.decl ctx.spans.stmtSpan .var id ty ie body)
      | .assign _ lhs .eq value =>
          match lhs with
          | .ident _ name =>
              match lookupAddrPointer ctx name with
              | some (pid, ty) =>
                  let ptrTy : Ty := .ptr false ty
                  match encodeEncExpr ctx false (some ty) value with
                  | .error msg => .error msg
                  | .ok (ve, _) =>
                      let baseE := Expr.local ctx.spans.exprSpan pid ptrTy
                      let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.store ctx.spans.stmtSpan baseE idxE ve) body)
              | none =>
                  match ctx.locals.find? (fun p : String × LocalId × Ty × Mutability => p.1 == name) with
                  | none => .error s!"unbound assignment target {name}"
                  | some (_, id, ty, mt) =>
                      if mt != .var then .error s!"assignment to const local {name}"
                      else
                        match encodeEncExpr ctx false (some ty) value with
                        | .error msg => .error msg
                        | .ok (ve, _) =>
                            match encodeEncBlockStmts ctx rest with
                            | .error msg => .error msg
                            | .ok body =>
                                .ok (.seq ctx.spans.stmtSpan
                                  (.assign ctx.spans.stmtSpan id ve) body)
          | .field _ base name =>
              match base with
              | .ident _ bname =>
                  match pointerBase? ctx ctx.spans.exprSpan bname with
                  | none => .error s!"unbound field assignment base {bname}"
                  | some (baseE, bty) =>
                      match bty with
                      | .ptr false elem =>
                          match elem.fieldType? name with
                          | none => .error s!"unknown field {name}"
                          | some fty =>
                              match encodeEncExpr ctx false (some fty) value with
                              | .error msg => .error msg
                              | .ok (ve, _) =>
                                  match encodeEncBlockStmts ctx rest with
                                  | .error msg => .error msg
                                  | .ok body =>
                                      .ok (.seq ctx.spans.stmtSpan
                                        (.storeField ctx.spans.stmtSpan baseE name ve) body)
                      | _ => .error "field assignment base is not a mutable pointer"
              | _ => .error "unsupported field assignment base"
          | .indexExpr _ baseExpr idxExpr =>
              match encodeEncExpr ctx false none baseExpr with
              | .error msg => .error msg
              | .ok (baseZ, baseTy) =>
                  match baseTy.indexElem? with
                  | none => .error "index assignment base is not indexable"
                  | some elemTy =>
                      match encodeEncExpr ctx false none idxExpr with
                      | .error msg => .error msg
                      | .ok (idxZ, idxTy) =>
                          if !idxTy.isInt then
                            .error "index assignment index has non-integer type"
                          else
                            match encodeEncExpr ctx false (some elemTy) value with
                            | .error msg => .error msg
                            | .ok (valZ, _) =>
                                match encodeEncBlockStmts ctx rest with
                                | .error msg => .error msg
                                | .ok body =>
                                    .ok (.seq ctx.spans.stmtSpan
                                      (.store ctx.spans.stmtSpan baseZ idxZ valZ)
                                      body)
          | .index _ base idx =>
              match lvalueAsExpr? base with
              | none => .error "unsupported index assignment base lvalue"
              | some baseExpr =>
                  match encodeEncExpr ctx false none baseExpr with
                  | .error msg => .error msg
                  | .ok (baseZ, baseTy) =>
                      match baseTy.indexElem? with
                      | none => .error "index assignment base is not indexable"
                      | some elemTy =>
                          match encodeEncExpr ctx false none idx with
                          | .error msg => .error msg
                          | .ok (idxZ, idxTy) =>
                              if !idxTy.isInt then
                                .error "index assignment index has non-integer type"
                              else
                                match encodeEncExpr ctx false (some elemTy) value with
                                | .error msg => .error msg
                                | .ok (valZ, _) =>
                                    match encodeEncBlockStmts ctx rest with
                                    | .error msg => .error msg
                                    | .ok body =>
                                        .ok (.seq ctx.spans.stmtSpan
                                          (.store ctx.spans.stmtSpan baseZ idxZ valZ)
                                          body)
          | .derefExpr _ pexpr =>
              match encodeEncExpr ctx false none pexpr with
              | .error msg => .error msg
              | .ok (baseE, bty) =>
                  match bty with
                  | .ptr false elem =>
                      match encodeEncExpr ctx false (some elem) value with
                      | .error msg => .error msg
                      | .ok (ve, _) =>
                          let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                          match encodeEncBlockStmts ctx rest with
                          | .error msg => .error msg
                          | .ok body =>
                              .ok (.seq ctx.spans.stmtSpan
                                (.store ctx.spans.stmtSpan baseE idxE ve) body)
                  | _ => .error "deref assignment base is not a mutable single-item pointer"
          | .deref _ (.ident _ bname) =>
              match pointerBase? ctx ctx.spans.exprSpan bname with
              | none => .error s!"unbound deref assignment base {bname}"
              | some (baseE, bty) =>
                  match bty with
                  | .ptr false elem =>
                      match encodeEncExpr ctx false (some elem) value with
                      | .error msg => .error msg
                      | .ok (ve, _) =>
                          let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                          match encodeEncBlockStmts ctx rest with
                          | .error msg => .error msg
                          | .ok body =>
                              .ok (.seq ctx.spans.stmtSpan
                                (.store ctx.spans.stmtSpan baseE idxE ve) body)
                  | _ => .error "deref assignment base is not a mutable pointer"
          | .deref _ (.field _ (.ident _ bname) fname) =>
              match pointerBase? ctx ctx.spans.exprSpan bname with
              | none => .error s!"unbound deref-field assignment base {bname}"
              | some (baseE, bty) =>
                  match bty with
                  | .ptr false elem =>
                      match elem.fieldType? fname with
                      | none => .error s!"unknown field {fname}"
                      | some fty =>
                          match fty with
                          | .ptr false innerTy =>
                              if !encPtrFieldOK ctx bty fname fty then
                                .error s!"unmodeled pointer field {fname}"
                              else
                                match encodeEncExpr ctx false (some innerTy) value with
                                | .error msg => .error msg
                                | .ok (ve, _) =>
                                    let fieldE := Expr.field ctx.spans.exprSpan fty baseE fname
                                    let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                                    match encodeEncBlockStmts ctx rest with
                                    | .error msg => .error msg
                                    | .ok body =>
                                        .ok (.seq ctx.spans.stmtSpan
                                          (.store ctx.spans.stmtSpan fieldE idxE ve) body)
                          | _ => .error "deref-field assignment field is not a mutable pointer"
                  | _ => .error "deref-field assignment base is not a mutable pointer"
          | _ => .error "unsupported assignment target in Z0 source encoder"
      | .assign _ lhs .addEq value =>
          match lhs with
          | .ident _ name =>
              match lookupAddrPointer ctx name with
              | some (pid, ty) =>
                  let ptrTy : Ty := .ptr false ty
                  match encodeEncExpr ctx false (some ty) value with
                  | .error msg => .error msg
                  | .ok (ve, _) =>
                      let ptrE := Expr.local ctx.spans.exprSpan pid ptrTy
                      let oldE := Expr.deref ctx.spans.exprSpan ty ptrE
                      let rhs := Expr.binop ctx.spans.exprSpan ty .add oldE ve
                      let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.store ctx.spans.stmtSpan ptrE idxE rhs) body)
              | none =>
                  match ctx.locals.find? (fun p : String × LocalId × Ty × Mutability => p.1 == name) with
                  | none => .error s!"unbound assignment target {name}"
                  | some (_, id, ty, mt) =>
                      if mt != .var then .error s!"assignment to const local {name}"
                      else
                        match encodeEncExpr ctx false (some ty) value with
                        | .error msg => .error msg
                        | .ok (ve, _) =>
                            let localE := Expr.local ctx.spans.exprSpan id ty
                            let rhs := Expr.binop ctx.spans.exprSpan ty .add localE ve
                            match encodeEncBlockStmts ctx rest with
                            | .error msg => .error msg
                            | .ok body =>
                                .ok (.seq ctx.spans.stmtSpan
                                  (.assign ctx.spans.stmtSpan id rhs) body)
          | .field _ base name =>
              match base with
              | .ident _ bname =>
                  match pointerBase? ctx ctx.spans.exprSpan bname with
                  | none => .error s!"unbound field assignment base {bname}"
                  | some (baseE, bty) =>
                      match bty with
                      | .ptr false elem =>
                          match elem.fieldType? name with
                          | none => .error s!"unknown field {name}"
                          | some fty =>
                              if !(fty.isUnsigned && fieldReadable? fty &&
                                  encPtrFieldOK ctx bty name fty) then
                                .error "field += target is not a modeled unsigned scalar pointer field"
                              else
                                match encodeEncExpr ctx false (some fty) value with
                                | .error msg => .error msg
                                | .ok (ve, _) =>
                                    let readE := Expr.field ctx.spans.exprSpan fty baseE name
                                    let rhs := Expr.binop ctx.spans.exprSpan fty .add readE ve
                                    match encodeEncBlockStmts ctx rest with
                                    | .error msg => .error msg
                                    | .ok body =>
                                        .ok (.seq ctx.spans.stmtSpan
                                          (.storeField ctx.spans.stmtSpan baseE name rhs) body)
                      | _ => .error "field assignment base is not a mutable pointer"
              | _ => .error "unsupported field assignment base"
          | _ => .error "unsupported += target in Z0 source encoder"
      | .assign _ lhs .subEq value =>
          match lhs with
          | .ident _ name =>
              match lookupAddrPointer ctx name with
              | some (pid, ty) =>
                  let ptrTy : Ty := .ptr false ty
                  match encodeEncExpr ctx false (some ty) value with
                  | .error msg => .error msg
                  | .ok (ve, _) =>
                      let ptrE := Expr.local ctx.spans.exprSpan pid ptrTy
                      let oldE := Expr.deref ctx.spans.exprSpan ty ptrE
                      let rhs := Expr.binop ctx.spans.exprSpan ty .sub oldE ve
                      let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.store ctx.spans.stmtSpan ptrE idxE rhs) body)
              | none =>
                  match ctx.locals.find? (fun p : String × LocalId × Ty × Mutability => p.1 == name) with
                  | none => .error s!"unbound assignment target {name}"
                  | some (_, id, ty, mt) =>
                      if mt != .var then .error s!"assignment to const local {name}"
                      else
                        match encodeEncExpr ctx false (some ty) value with
                        | .error msg => .error msg
                        | .ok (ve, _) =>
                            let localE := Expr.local ctx.spans.exprSpan id ty
                            let rhs := Expr.binop ctx.spans.exprSpan ty .sub localE ve
                            match encodeEncBlockStmts ctx rest with
                            | .error msg => .error msg
                            | .ok body =>
                                .ok (.seq ctx.spans.stmtSpan
                                  (.assign ctx.spans.stmtSpan id rhs) body)
          | _ => .error "unsupported -= target in Z0 source encoder"
      | .assign _ lhs .orEq value =>
          match lhs with
          | .ident _ name =>
              match lookupAddrPointer ctx name with
              | some (pid, ty) =>
                  let ptrTy : Ty := .ptr false ty
                  match encodeEncExpr ctx false (some ty) value with
                  | .error msg => .error msg
                  | .ok (ve, _) =>
                      let ptrE := Expr.local ctx.spans.exprSpan pid ptrTy
                      let oldE := Expr.deref ctx.spans.exprSpan ty ptrE
                      let rhs := Expr.binop ctx.spans.exprSpan ty .bitOr oldE ve
                      let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.store ctx.spans.stmtSpan ptrE idxE rhs) body)
              | none =>
                  match ctx.locals.find? (fun p : String × LocalId × Ty × Mutability => p.1 == name) with
                  | none => .error s!"unbound assignment target {name}"
                  | some (_, id, ty, mt) =>
                      if mt != .var then .error s!"assignment to const local {name}"
                      else
                        match encodeEncExpr ctx false (some ty) value with
                        | .error msg => .error msg
                        | .ok (ve, _) =>
                            let localE := Expr.local ctx.spans.exprSpan id ty
                            let rhs := Expr.binop ctx.spans.exprSpan ty .bitOr localE ve
                            match encodeEncBlockStmts ctx rest with
                            | .error msg => .error msg
                            | .ok body =>
                                .ok (.seq ctx.spans.stmtSpan
                                  (.assign ctx.spans.stmtSpan id rhs) body)
          | _ => .error "unsupported |= target in Z0 source encoder"
      | .assign _ lhs .andEq value =>
          match lhs with
          | .ident _ name =>
              match lookupAddrPointer ctx name with
              | some (pid, ty) =>
                  let ptrTy : Ty := .ptr false ty
                  match encodeEncExpr ctx false (some ty) value with
                  | .error msg => .error msg
                  | .ok (ve, _) =>
                      let ptrE := Expr.local ctx.spans.exprSpan pid ptrTy
                      let oldE := Expr.deref ctx.spans.exprSpan ty ptrE
                      let rhs := Expr.binop ctx.spans.exprSpan ty .bitAnd oldE ve
                      let idxE := Expr.intLit ctx.spans.exprSpan Ty.usize 0
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.store ctx.spans.stmtSpan ptrE idxE rhs) body)
              | none =>
                  match ctx.locals.find? (fun p : String × LocalId × Ty × Mutability => p.1 == name) with
                  | none => .error s!"unbound assignment target {name}"
                  | some (_, id, ty, mt) =>
                      if mt != .var then .error s!"assignment to const local {name}"
                      else
                        match encodeEncExpr ctx false (some ty) value with
                        | .error msg => .error msg
                        | .ok (ve, _) =>
                            let localE := Expr.local ctx.spans.exprSpan id ty
                            let rhs := Expr.binop ctx.spans.exprSpan ty .bitAnd localE ve
                            match encodeEncBlockStmts ctx rest with
                            | .error msg => .error msg
                            | .ok body =>
                                .ok (.seq ctx.spans.stmtSpan
                                  (.assign ctx.spans.stmtSpan id rhs) body)
          | _ => .error "unsupported &= target in Z0 source encoder"
      | .ifThen _ cond thenB elseB =>
          match encodeEncExpr ctx false (some .bool) cond with
          | .error msg => .error msg
          | .ok (ce, _) =>
              match encodeEncBranch ctx thenB with
              | .error msg => .error msg
              | .ok thenS =>
                  match elseB with
                  | none =>
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.ite ctx.spans.stmtSpan ce thenS
                              (.skip ctx.spans.stmtSpan)) body)
                  | some eb =>
                      match encodeEncBranch ctx eb with
                      | .error msg => .error msg
                      | .ok elseS =>
                          match encodeEncBlockStmts ctx rest with
                          | .error msg => .error msg
                          | .ok body =>
                              .ok (.seq ctx.spans.stmtSpan
                                (.ite ctx.spans.stmtSpan ce thenS elseS) body)
      | .whileLoop _ cond body cont =>
          match encodeEncExpr ctx false (some .bool) cond with
          | .error msg => .error msg
          | .ok (ce, _) =>
              match encodeEncBranch ctx body with
              | .error msg => .error msg
              | .ok bodyS =>
                  let fullBody : Except String Stmt :=
                    match cont with
                    | none => .ok bodyS
                    | some cs =>
                        match encodeEncBlockStmts ctx [cs] with
                        | .error msg => .error msg
                        | .ok csE =>
                            .ok (.seq ctx.spans.stmtSpan bodyS csE)
                  match fullBody with
                  | .error msg => .error msg
                  | .ok bodyFull =>
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok body =>
                          .ok (.seq ctx.spans.stmtSpan
                            (.while ctx.spans.stmtSpan ce none bodyFull) body)
      | .sliceFor _ iter name body =>
          match encodeEncExpr ctx false none iter with
          | .error msg => .error msg
          | .ok (iterZ, ity) =>
              match ity with
              | .slice _ elemTy =>
                  let id := ctx.next
                  let ctxBody := { ctx with
                    locals := (name, id, elemTy, .const) :: ctx.locals
                    addrPointers := ctx.addrPointers.filter
                      (fun p : String × LocalId × Ty => p.1 != name)
                    next := ctx.next + 1 }
                  match encodeEncBranch ctxBody body with
                  | .error msg => .error msg
                  | .ok bodyS =>
                      let loopS : Stmt :=
                        .sliceFor ctx.spans.stmtSpan iterZ id bodyS
                      match encodeEncBlockStmts ctx rest with
                      | .error msg => .error msg
                      | .ok restZ =>
                          if rest.isEmpty then .ok loopS
                          else .ok (.seq ctx.spans.stmtSpan loopS restZ)
              | _ => .error "slice-for iterable is not a slice"
      | .inlineFor _ lo hi name body =>
          match comptimeNat? ctx lo, comptimeNat? ctx hi with
          | some loV, some hiV =>
              if loV ≠ 0 then
                .error "inline-for lower bound must be zero in Z0 source encoder"
              else
                let id := ctx.next
                let ctxBody := { ctx with
                  locals := (name, id, Ty.usize, .const) :: ctx.locals
                  addrPointers := ctx.addrPointers.filter
                    (fun p : String × LocalId × Ty => p.1 != name)
                  next := ctx.next + 1 }
                match encodeEncBranch ctxBody body with
                | .error msg => .error msg
                | .ok bodyS =>
                    let loopS : Stmt :=
                      .inlineFor ctx.spans.stmtSpan hiV id bodyS
                    match encodeEncBlockStmts ctx rest with
                    | .error msg => .error msg
                    | .ok restZ =>
                        if rest.isEmpty then .ok loopS
                        else .ok (.seq ctx.spans.stmtSpan loopS restZ)
          | _, _ =>
              .error "inline-for bounds must be comptime integer constants"
      | .discard _ value =>
          match encodeEncExpr ctx false none value with
          | .error msg => .error msg
          | .ok (ve, _) =>
              match encodeEncBlockStmts ctx rest with
              | .error msg => .error msg
              | .ok body =>
                  .ok (.seq ctx.spans.stmtSpan
                    (.exprStmt ctx.spans.stmtSpan ve) body)
      | .exprStmt _ e =>
          match e with
          | .catchExpr _ inner errName (.switchExpr _ (.ident _ sn) arms none) =>
              if sn != errName then
                .error "catch-switch scrutinee must be the captured error name"
              else
                match encodeEncExpr ctx false none inner with
                | .error msg => .error msg
                | .ok (innerE, innerTy) =>
                    match innerTy with
                    | .errorUnion errs .unit =>
                        let tmpId := ctx.next
                        let errId := ctx.next + 1
                        let errSetTy : Ty := .errorUnion errs .unit
                        let sp := ctx.spans.stmtSpan
                        let ctxArm := { ctx with
                          locals := (errName, errId, errSetTy, .const) :: ctx.locals
                          addrPointers := ctx.addrPointers.filter
                            (fun p : String × LocalId × Ty => p.1 != errName)
                          next := ctx.next + 2 }
                        let wrapArm (pz : Pat) (bodyS : Stmt) : Stmt :=
                          match pz with
                          | .errorName code =>
                              .decl sp .const errId errSetTy
                                (.errLit ctx.spans.exprSpan errSetTy code)
                                bodyS
                          | _ => bodyS
                        let encodeArm
                            (arm : Zjson.JsonSurface.Syntax.SwitchArm) :
                            Except String (Pat × Stmt) :=
                          match arm with
                          | .block pat blk _ =>
                              match encSwitchPat? ctx innerTy pat with
                              | none =>
                                  .error "unsupported switch pattern in catch-switch statement"
                              | some pz =>
                                  match encodeEncBranch ctxArm (.block blk) with
                                  | .error msg => .error msg
                                  | .ok bodyS => .ok (pz, wrapArm pz bodyS)
                          | .mk pat bod _ =>
                              match encSwitchPat? ctx innerTy pat with
                              | none =>
                                  .error "unsupported switch pattern in catch-switch statement"
                              | some pz =>
                                  let bodyEnc : Except String Stmt :=
                                    match bod with
                                    | .retExpr _ retV =>
                                        let retEnc : Except String (Expr × Ty) :=
                                          match encodeEncExpr ctxArm false
                                              (some ctxArm.retTy) retV with
                                          | .ok r => .ok r
                                          | .error msg =>
                                              match ctxArm.retTy with
                                              | .errorUnion _ ok =>
                                                  match encodeEncExpr ctxArm false
                                                      (some ok) retV with
                                                  | .ok r => .ok r
                                                  | .error _ => .error msg
                                              | _ => .error msg
                                        match retEnc with
                                        | .error msg => .error msg
                                        | .ok (retE, _) => .ok (.ret sp retE)
                                    | _ =>
                                        match encodeEncExpr ctxArm false
                                            (some .unit) bod with
                                        | .error msg => .error msg
                                        | .ok (be, bty) =>
                                            if bty != .unit then
                                              .error "catch-switch arm expression statement at non-unit type"
                                            else .ok (.exprStmt sp be)
                                  match bodyEnc with
                                  | .error msg => .error msg
                                  | .ok bodyS => .ok (pz, wrapArm pz bodyS)
                        let rec encCatchArms
                            (xs : List Zjson.JsonSurface.Syntax.SwitchArm)
                            (acc : List (Pat × Stmt)) (codes : List Nat) :
                            Except String (List (Pat × Stmt) × List Nat) :=
                          match xs with
                          | [] => .ok (acc.reverse, codes)
                          | arm :: rest =>
                              match encodeArm arm with
                              | .error msg => .error msg
                              | .ok (pz, armBody) =>
                                  let codes' : List Nat :=
                                    match pz with
                                    | .errorName code => code :: codes
                                    | _ => codes
                                  encCatchArms rest ((pz, armBody) :: acc) codes'
                        match encCatchArms arms.toList [] [] with
                        | .error msg => .error msg
                        | .ok (armsZ, codes) =>
                            if !errs.all (fun c => codes.contains c) then
                              .error "catch-switch arms do not cover the error set"
                            else
                              let sw : Stmt :=
                                .switchStmt sp
                                  (.local ctx.spans.exprSpan tmpId innerTy)
                                  armsZ (some (.skip sp))
                              let catchStmt : Stmt :=
                                .decl sp .const tmpId innerTy innerE sw
                              match encodeEncBlockStmts ctx rest with
                              | .error msg => .error msg
                              | .ok restE =>
                                  if rest.isEmpty then .ok catchStmt
                                  else .ok (.seq sp catchStmt restE)
                    | _ => .error "catch-switch operand is not a unit error union"
          | .catchExpr _ inner errName (.retExpr _ retV) =>
              match encodeEncExpr ctx false none inner with
              | .error msg => .error msg
              | .ok (innerE, innerTy) =>
                  match innerTy with
                  | .errorUnion errs payloadTy =>
                      let tmpId := ctx.next
                      let errId := ctx.next + 1
                      let ctxArm := { ctx with
                        locals := (errName, errId, innerTy, .const) :: ctx.locals
                        addrPointers := ctx.addrPointers.filter
                          (fun p : String × LocalId × Ty => p.1 != errName)
                        next := ctx.next + 2 }
                      let retEnc : Except String (Expr × Ty) :=
                        match encodeEncExpr ctxArm false (some ctx.retTy) retV with
                        | .ok r => .ok r
                        | .error msg =>
                            match ctx.retTy with
                            | .errorUnion retErrs ok =>
                                match encodeEncExpr ctxArm false (some ok) retV with
                                | .ok r => .ok r
                                | .error _ => .error msg
                            | _ => .error msg
                      match retEnc with
                      | .error msg => .error msg
                      | .ok (retE, _) =>
                          let retStmt : Stmt := .ret ctx.spans.stmtSpan retE
                          -- The error arms cover the declared error set; the
                          -- default is the successful payload path.  Callers
                          -- whose error values can carry an out-of-set code
                          -- must establish that code is in the declared set.
                          let armOf (code : Nat) : Pat × Stmt :=
                            (Pat.errorName code,
                             .decl ctx.spans.stmtSpan .const errId innerTy
                               (.errLit ctx.spans.exprSpan innerTy code)
                               retStmt)
                          let sw : Stmt :=
                            .switchStmt ctx.spans.stmtSpan
                              (.local ctx.spans.exprSpan tmpId innerTy)
                              (errs.map armOf) (some (.skip ctx.spans.stmtSpan))
                          let catchStmt : Stmt :=
                            .decl ctx.spans.stmtSpan .const tmpId innerTy
                              innerE sw
                          match encodeEncBlockStmts ctx rest with
                          | .error msg => .error msg
                          | .ok restE =>
                              if rest.isEmpty then .ok catchStmt
                              else .ok (.seq ctx.spans.stmtSpan catchStmt restE)
                  | _ => .error "catch-return operand is not an error union"
          | _ =>
              match encodeEncExpr ctx false (some .unit) e with
              | .error msg => .error msg
              | .ok (ve, vty) =>
                  if vty != .unit then
                    .error "expression statement at non-unit type in Z0 source encoder"
                  else
                    match encodeEncBlockStmts ctx rest with
                    | .error msg => .error msg
                    | .ok body =>
                        if rest.isEmpty then
                          .ok (.exprStmt ctx.spans.stmtSpan ve)
                        else
                          .ok (.seq ctx.spans.stmtSpan
                            (.exprStmt ctx.spans.stmtSpan ve) body)
      | .continueStmt _ =>
          let c : Stmt := .cont ctx.spans.stmtSpan
          match encodeEncBlockStmts ctx rest with
          | .error msg => .error msg
          | .ok restE =>
              if rest.isEmpty then .ok c
              else .ok (.seq ctx.spans.stmtSpan c restE)
      | .breakStmt _ =>
          let b : Stmt := .brk ctx.spans.stmtSpan
          match encodeEncBlockStmts ctx rest with
          | .error msg => .error msg
          | .ok restE =>
              if rest.isEmpty then .ok b
              else .ok (.seq ctx.spans.stmtSpan b restE)
      | .deferStmt _ body =>
          match encodeEncBlockStmts ctx [body] with
          | .error msg => .error msg
          | .ok bodyE =>
              let d : Stmt := .deferStmt ctx.spans.stmtSpan bodyE
              match encodeEncBlockStmts ctx rest with
              | .error msg => .error msg
              | .ok restE =>
                  if rest.isEmpty then .ok d
                  else .ok (.seq ctx.spans.stmtSpan d restE)
      | .errdeferStmt _ body =>
          match encodeEncBlockStmts ctx [body] with
          | .error msg => .error msg
          | .ok bodyE =>
              let d : Stmt := .errdeferStmt ctx.spans.stmtSpan bodyE
              match encodeEncBlockStmts ctx rest with
              | .error msg => .error msg
              | .ok restE =>
                  if rest.isEmpty then .ok d
                  else .ok (.seq ctx.spans.stmtSpan d restE)
      | .ifOptThen _ cond name thenB elseB =>
          match inferEncTy ctx cond with
          | some (.optional elem) =>
              match encodeEncExpr ctx false (some (.optional elem)) cond with
              | .error msg => .error msg
              | .ok (condE, condTy) =>
                  if condTy != .optional elem then
                    .error "optional if condition type mismatch in Z0 source encoder"
                  else
                    let boundId := ctx.next
                    let ctxThen := { ctx with
                      locals := (name, boundId, elem, .const) :: ctx.locals
                      addrPointers := ctx.addrPointers.filter
                        (fun p : String × LocalId × Ty => p.1 != name)
                      next := ctx.next + 1 }
                    let ctxRest := { ctx with next := ctx.next + 1 }
                    match encodeEncBranch ctxThen thenB with
                    | .error msg => .error msg
                    | .ok thenS =>
                        let elseEnc : Except String Stmt :=
                          match elseB with
                          | some eb => encodeEncBranch ctxRest eb
                          | none => .ok (.skip ctx.spans.stmtSpan)
                        match elseEnc with
                        | .error msg => .error msg
                        | .ok elseS =>
                            let io : Stmt :=
                              .ifOpt ctx.spans.stmtSpan condE boundId thenS elseS
                            match encodeEncBlockStmts ctxRest rest with
                            | .error msg => .error msg
                            | .ok restE =>
                                if rest.isEmpty then .ok io
                                else .ok (.seq ctx.spans.stmtSpan io restE)
          | _ =>
              .error "optional if condition is not over an optional in Z0 source encoder"
      | .switchStmt _ scrut arms dflt =>
          match inferEncTy ctx scrut with
          | none => .error "cannot infer switch scrutinee type"
          | some scrutTy =>
              if !scrutTy.isInt then
                .error s!"switch scrutinee has non-integer type {reprStr scrutTy}"
              else
                match encodeEncExpr ctx false (some scrutTy) scrut with
                | .error msg => .error msg
                | .ok (se, _) =>
                    let rec encArms
                        (xs : List Zjson.JsonSurface.Syntax.SwitchStmtArm)
                        (acc : List (Pat × Stmt)) :
                        Except String (List (Pat × Stmt)) :=
                      match xs with
                      | [] => .ok acc.reverse
                      | Zjson.JsonSurface.Syntax.SwitchStmtArm.mk pat body _ :: rest =>
                          match encSwitchPat? ctx scrutTy pat with
                          | none => .error "unsupported switch pattern in Z0 source encoder"
                          | some pz =>
                              match encodeEncBranch ctx body with
                              | .error msg => .error msg
                              | .ok bs => encArms rest ((pz, bs) :: acc)
                    match encArms arms.toList [] with
                    | .error msg => .error msg
                    | .ok armsZ =>
                        match dflt with
                        | none =>
                            let sw : Stmt := .switchStmt ctx.spans.stmtSpan se armsZ none
                            match encodeEncBlockStmts ctx rest with
                            | .error msg => .error msg
                            | .ok body =>
                                if rest.isEmpty then .ok sw
                                else .ok (.seq ctx.spans.stmtSpan sw body)
                        | some db =>
                            match encodeEncBranch ctx db with
                            | .error msg => .error msg
                            | .ok dfltZ =>
                                let sw : Stmt := .switchStmt ctx.spans.stmtSpan se armsZ (some dfltZ)
                                match encodeEncBlockStmts ctx rest with
                                | .error msg => .error msg
                                | .ok body =>
                                    if rest.isEmpty then .ok sw
                                    else .ok (.seq ctx.spans.stmtSpan sw body)
      | _ => .error "unsupported statement form in Z0 source encoder"

end

partial def encodeEncFn (ctx : EncCtx) (fid : Nat)
    (f : Zjson.JsonSurface.Syntax.FnDecl) : Except String Func :=
  match f with
  | .mk fname params retTy body _ _ isExtern callconv fspan =>
      if isExtern then .error "extern function in Z0 source encoder"
      else if callconv.isSome && callconv ≠ some "c" then
        .error "unsupported callconv in Z0 source encoder"
      else
        match resolveEncTy ctx.types retTy with
        | .error msg => .error msg
        | .ok ret =>
            let rec encParams (i : Nat) (acc : List (String × LocalId × Ty × Mutability))
                (ps : List Zjson.JsonSurface.Syntax.Param) :
                Except String (List Param × List (String × LocalId × Ty × Mutability)) :=
              match ps with
              | [] =>
                  let locals := acc.reverse
                  .ok (locals.map (fun (_, id, ty, _) =>
                    (⟨ctx.spans.paramSpan, id, ty⟩ : Param)), locals)
              | p :: rest =>
                  match p with
                  | .mk pname pty _ isComptime =>
                      if isComptime then .error "comptime parameter in Z0 source encoder"
                      else
                        let pty? : Except String Ty :=
                          match pty with
                          | .prim _ "anytype" =>
                              match ctx.anytypeParams.find?
                                  (fun q : String × String × Ty =>
                                    q.1 == fname && q.2.1 == pname) with
                              | some q => .ok q.2.2
                              | none => .error s!"unknown anytype instantiation {fname}.{pname}"
                          | _ => resolveEncTy ctx.types pty
                        match pty? with
                        | .error msg => .error msg
                        | .ok ptyz =>
                            encParams (i + 1)
                              ((pname, i, ptyz, .const) :: acc) rest
            match encParams 0 [] params.toList with
            | .error msg => .error msg
            | .ok (paramsZ, locals) =>
                match body with
                | none => .error "function without body in Z0 source encoder"
                | some b =>
                    match b with
                    | .mk stmts _ =>
                        let ctx' := { ctx with
                          locals := locals
                          addrTaken := addrTakenBlock b
                          addrPointers := []
                          next := params.size
                          retTy := ret }
                        match encodeEncBlockStmts ctx' stmts.toList with
                        | .error msg => .error msg
                        | .ok bodyZ =>
                            .ok { span := ctx.spans.fnSpan
                                  id := fid
                                  params := paramsZ
                                  ret := ret
                                  body := bodyZ
                                  callconv :=
                                    match callconv with
                                    | some "c" => .c
                                    | _ => .zig }

private def fnDeclName (f : Zjson.JsonSurface.Syntax.FnDecl) : String :=
  match f with
  | .mk name _ _ _ _ _ _ _ _ => name

private def parseExportLinkage? : String → Option ExportLinkage
  | ".strong" => some .strong
  | _ => none

private def parseExportVisibility? : String → Option ExportVisibility
  | ".hidden" => some .hidden
  | ".default" => some .default
  | _ => none

private def encodeExportOptions
    (fields : List Zjson.JsonSurface.Syntax.FieldInit) :
    Except String (String × ExportLinkage × ExportVisibility) :=
  let rec go (name? : Option String) (link? : Option ExportLinkage)
      (vis? : Option ExportVisibility)
      (fs : List Zjson.JsonSurface.Syntax.FieldInit) :
      Except String (Option String × Option ExportLinkage ×
        Option ExportVisibility) :=
    match fs with
    | [] => .ok (name?, link?, vis?)
    | f :: rest =>
        match f with
        | .mk fname _ fval _ =>
            match fname with
            | "name" =>
                match name?, fval with
                | some _, _ => .error "duplicate @export option .name"
                | none, .stringLit _ txt =>
                    match decodeStringLitBytes txt with
                    | some bs =>
                        let name := bytesToRawString bs
                        if name.isEmpty then
                          .error "@export .name must be nonempty"
                        else go (some name) link? vis? rest
                    | none => .error "unsupported string literal in @export .name"
                | none, _ => .error "@export .name must be a string literal"
            | "linkage" =>
                match link?, fval with
                | some _, _ => .error "duplicate @export option .linkage"
                | none, .ident _ val =>
                    match parseExportLinkage? val with
                    | some l => go name? (some l) vis? rest
                    | none =>
                        .error "unsupported @export linkage (only .strong is modeled)"
                | none, _ => .error "@export .linkage must be .strong"
            | "visibility" =>
                match vis?, fval with
                | some _, _ => .error "duplicate @export option .visibility"
                | none, .ident _ val =>
                    match parseExportVisibility? val with
                    | some v => go name? link? (some v) rest
                    | none =>
                        .error "unsupported @export visibility (only .hidden or .default is modeled)"
                | none, _ => .error "@export .visibility must be .hidden or .default"
            | _ => .error s!"unknown @export option .{fname}"
  match go none none none fields with
  | .error msg => .error msg
  | .ok (name?, link?, vis?) =>
      match name?, link?, vis? with
      | some name, some link, some vis => .ok (name, link, vis)
      | _, _, _ => .error "@export options require .name, .linkage, and .visibility"

private def encodeExportDecl (ctx : EncCtx)
    (e : Zjson.JsonSurface.Syntax.Expr) : Except String ExportDecl :=
  match e with
  | .builtin _ .exportSymbol (.exprs args) =>
      if args.size ≠ 2 then .error "@export arity"
      else
        match args.toList with
        | [.unary _ .addrOf (.ident _ target),
            .structLit _ none fields] =>
            match ctx.funcSigs.find?
                (fun p : String × Nat × List Ty × Ty => p.1 == target) with
            | none =>
                .error s!"@export target {target} does not resolve to an encoded function"
            | some (_, fid, _, _) =>
                match encodeExportOptions fields.toList with
                | .error msg => .error msg
                | .ok (name, linkage, visibility) =>
                    .ok ⟨name, fid, linkage, visibility⟩
        | [.unary _ .addrOf (.field _ _ _), _] =>
            .error "@export target field access is not modeled; use a simple function identifier"
        | [.unary _ .addrOf _, _] =>
            .error "@export target must be a simple function identifier"
        | _ => .error "malformed @export expression in Z0 source encoder"
  | .builtin _ .exportSymbol _ => .error "@export expects two arguments"
  | _ => .error "unsupported @export form in Z0 source encoder"

def nextErrorCode (names : List (String × Nat)) : Nat :=
  names.foldl (fun m p => max m (p.2 + 1)) 0

def mergeErrorNames (acc : List (String × Nat))
    (members : List (String × Nat)) : List (String × Nat) :=
  members.foldl (fun a p =>
    if a.any (fun q => q.1 == p.1) then a else a ++ [p]) acc

def extendErrorNames (acc : List (String × Nat))
    (names : List String) : List (String × Nat) :=
  names.foldl (fun a nm =>
    if a.any (fun q => q.1 == nm) then a
    else a ++ [(nm, nextErrorCode a)]) acc

/-- Resolve the `||`-separated parts of a source error-set declaration in
declaration order: named aliases keep their members' codes, inline `error{…}`
sets receive fresh codes after the accumulated members. -/
def resolveErrorSetDecl (ctx : EncCtx)
    (parts : List Zjson.JsonSurface.Syntax.ErrorSetPart) :
    Except String (List (String × Nat)) :=
  let rec go (resolved : List (String × Nat))
      (ps : List Zjson.JsonSurface.Syntax.ErrorSetPart) :
      Except String (List (String × Nat)) :=
    match ps with
    | [] => .ok resolved
    | part :: more =>
        match part with
        | .alias _ aliasName =>
            match ctx.errorSets.find? (fun p => p.1 == aliasName) with
            | some (_, members) =>
                go (mergeErrorNames resolved members) more
            | none => .error s!"unknown error set {aliasName}"
        | .inline _ names =>
            go (extendErrorNames resolved names.toList) more
  go [] parts

partial def encodeEncItems (ctx : EncCtx)
    (items : List Zjson.JsonSurface.Syntax.Item) (funcs : List Func) :
    Except String (EncCtx × List Func) :=
  match items with
  | [] => .ok (ctx, funcs)
  | it :: rest =>
      match it with
      | .constDecl _ _ name ty? init =>
          match init with
          | .anonStruct _ isExtern sItems =>
              let rec fieldsOf (acc : List (String × Ty))
                  (defs : List (String × Nat))
                  (xs : List Zjson.JsonSurface.Syntax.StructItem) :
                  Except String (List (String × Ty) × List (String × Nat)) :=
                match xs with
                | [] => .ok (acc.reverse, defs.reverse)
                | .field fd :: more =>
                    match fd with
                    | .mk fname _ fty default _ =>
                        match resolveEncTy ctx.types fty with
                        | .error msg => .error msg
                        | .ok ft =>
                            let defs' :=
                              match default.bind encLiteralNat? with
                              | some v => (fname, v) :: defs
                              | none => defs
                            fieldsOf ((fname, ft) :: acc) defs' more
                | .fnDecl _ :: more => fieldsOf acc defs more
              match fieldsOf [] [] sItems.toList with
              | .error msg => .error msg
              | .ok (fields, defs) =>
                  let strTy : Ty := .strct name isExtern fields
                  let layout :=
                    if isExtern then
                      match externLayoutEntry? fields with
                      | some entry =>
                          ctx.layout.filter (fun p => p.1 != name) ++ [(name, entry)]
                      | none => ctx.layout
                    else ctx.layout
                  let ctx1 := { ctx with
                    types := (name, strTy) :: ctx.types
                    defaults := (name, defs) :: ctx.defaults
                    layout := layout }
                  let rec encStructFns (c : EncCtx) (fs : List Func)
                      (xs : List Zjson.JsonSurface.Syntax.StructItem) :
                      Except String (EncCtx × List Func) :=
                    match xs with
                    | [] => .ok (c, fs)
                    | .fnDecl f :: more =>
                        let fid := c.baseFuncs.length + fs.length
                        match encodeEncFn c fid f with
                        | .error msg => .error msg
                        | .ok fn =>
                            let c' := { c with
                              funcSigs := c.funcSigs ++
                                [(fnDeclName f, fid,
                                  fn.params.map (fun p => p.ty), fn.ret)] }
                            encStructFns c' (fs ++ [fn]) more
                    | .field _ :: more => encStructFns c fs more
                  match encStructFns ctx1 funcs sItems.toList with
                  | .error msg => .error msg
                  | .ok (c, fs) => encodeEncItems c rest fs
          | _ =>
              let ty? :=
                match ty? with
                | some t =>
                    match resolveEncTy ctx.types t with
                    | .ok tt => some tt
                    | .error _ => none
                | none => inferEncTy ctx init
              match ty? with
              | none => .error s!"cannot resolve global {name} type"
              | some gty =>
                  let value? : Option Nat :=
                    match init with
                    | .intLit _ v => some v
                    | .boolLit _ b => some (if b then 1 else 0)
                    | .charLit _ txt => decodeCharLit txt
                    | .call _ callee args =>
                        match stdMathMaxIntTy? ctx callee args with
                        | some ty =>
                            match intMaxValue ty with
                            | some v => if intFitsTy v gty then some v else none
                            | none => none
                        | none => none
                    | _ => none
                  match value? with
                  | none => .error s!"unsupported general initializer for global {name}"
                  | some v =>
                      let g : GlobalDecl := ⟨name, gty, v⟩
                      if !g.wf then .error s!"global {name} fails well-formedness"
                      else encodeEncItems { ctx with globals := ctx.globals ++ [g] } rest funcs
      | .errorSetDecl _ _ name parts =>
          match resolveErrorSetDecl ctx parts.toList with
          | .error msg => .error msg
          | .ok members =>
              let codes : ErrorSet := members.map (fun p => p.2)
              let ty : Ty := .errorUnion codes .unit
              let globalNames := mergeErrorNames ctx.errorNames members
              let ctx' := { ctx with
                types := (name, ty) :: ctx.types
                errorSets := (name, members) :: ctx.errorSets
                errorNames := globalNames }
              encodeEncItems ctx' rest funcs
      | .fnItem f =>
          match f with
          | .mk name params retTy body _ _ isExtern callconv _ =>
              if isExtern then
                if callconv.isSome && callconv ≠ some "c" then
                  .error "unsupported callconv in Z0 source encoder"
                else if body.isSome then .error "extern declaration with body in Z0 source encoder"
                else
                  let rec encExternParams (acc : List Ty)
                      (ps : List Zjson.JsonSurface.Syntax.Param) : Except String (List Ty) :=
                    match ps with
                    | [] => .ok acc.reverse
                    | p :: more =>
                        match p with
                        | .mk _ pty _ isComptime =>
                            if isComptime then .error "comptime parameter in extern declaration"
                            else
                              match resolveEncTy ctx.types pty with
                              | .error msg => .error msg
                              | .ok ptyz => encExternParams (ptyz :: acc) more
                  match encExternParams [] params.toList, resolveEncTy ctx.types retTy with
                  | .error msg, _ => .error msg
                  | _, .error msg => .error msg
                  | .ok psZ, .ok retZ =>
                      let fid := ctx.nextExtern + ctx.externs.length
                      let decl : ExternDecl :=
                        { id := fid, params := psZ, ret := retZ,
                          variadic := false, cCall := true }
                      let ctx' := { ctx with
                        externs := ctx.externs ++ [decl]
                        externSigs := ctx.externSigs ++ [(name, fid, psZ, retZ)] }
                      encodeEncItems ctx' rest funcs
              else
                let fid := ctx.baseFuncs.length + funcs.length
                match encodeEncFn ctx fid f with
                | .error msg => .error msg
                | .ok fn =>
                    let ctx' := { ctx with
                      funcSigs := ctx.funcSigs ++
                        [(fnDeclName f, fid, fn.params.map (fun p => p.ty), fn.ret)] }
                    encodeEncItems ctx' rest (funcs ++ [fn])
      | .comptimeBlock _ blk =>
          let rec encAssertionCond (cond : Zjson.JsonSurface.Syntax.Expr) :
              Except String (List ComptimeAssertion) :=
            match cond with
            | .bin _ .orOp a b =>
                match encAssertionCond a, encAssertionCond b with
                | .ok as, .ok bs => .ok (as ++ bs)
                | .error msg, _ => .error msg
                | _, .error msg => .error msg
            | .bin _ .ne (.builtin _ .sizeOf (.sizeOf ty)) (.intLit _ n) =>
                match resolveEncTy ctx.types ty with
                | .error msg => .error msg
                | .ok tyZ => .ok [.sizeOfEq tyZ n]
            | .bin _ .ne (.builtin _ .offsetOf (.offsetOf ty field)) (.intLit _ n) =>
                match resolveEncTy ctx.types ty with
                | .error msg => .error msg
                | .ok tyZ => .ok [.offsetOfEq tyZ field n]
            | _ => .error "unsupported comptime assertion in Z0 source encoder"
          let rec encComptime (accAssertions : List ComptimeAssertion)
              (accExports : List ExportDecl)
              (ss : List Zjson.JsonSurface.Syntax.Stmt) :
              Except String (List ComptimeAssertion × List ExportDecl) :=
            match ss with
            | [] => .ok (accAssertions, accExports)
            | s :: rest =>
                match s with
                | .ifThen _ cond (.stmt (.exprStmt _ (.builtin _ .compileError _))) none =>
                    match encAssertionCond cond with
                    | .error msg => .error msg
                    | .ok new => encComptime (accAssertions ++ new) accExports rest
                | .exprStmt _ e =>
                    match encodeExportDecl ctx e with
                    | .error msg => .error msg
                    | .ok decl =>
                        if (ctx.exports ++ accExports).any
                            (fun d => d.name == decl.name) then
                          .error s!"duplicate @export name {decl.name}"
                        else encComptime accAssertions (accExports ++ [decl]) rest
                | .nestedBlock (.mk inner _) =>
                    match encComptime accAssertions accExports inner.toList with
                    | .error msg => .error msg
                    | .ok (accA, accE) => encComptime accA accE rest
                | _ => .error "unsupported comptime statement in Z0 source encoder"
          match blk with
          | .mk stmts _ =>
              match encComptime [] [] stmts.toList with
              | .error msg => .error msg
              | .ok (newAssertions, newExports) =>
                  encodeEncItems { ctx with
                    asserts := ctx.asserts ++ newAssertions
                    exports := ctx.exports ++ newExports } rest funcs
      | _ => .error "unsupported top-level item in Z0 source encoder"

partial def encodeJsonModule (ctx : EncCtx)
    (m : Zjson.JsonSurface.Syntax.Module) : Except String Program :=
  match encodeEncItems ctx m.items.toList [] with
  | .error msg => .error msg
  | .ok (ctx', funcs) =>
      if funcs.isEmpty then .error "no function to encode"
      else .ok
        { funcs := ctx'.baseFuncs ++ funcs
          externs := ctx'.externs
          asserts := ctx'.asserts
          entry := ctx'.baseFuncs.length
          layout := ctx'.layout
          globals := ctx'.globals
          tables := ctx'.tables
          exports := ctx'.exports }

/-- Parse `src` and encode its declaration items into an encoder context,
returning the new context (visible types, globals, and tables) or `none` on a
parse/encoding error. Used to derive context facts from pinned source
declarations without requiring a function body in the same slice. -/
partial def encodeSourceCtx? (ctx : EncCtx) (src : String) : Option EncCtx :=
  match Zjson.JsonSurface.Syntax.parse src with
  | .error _ => none
  | .ok m =>
      match encodeEncItems ctx m.items.toList [] with
      | .error _ => none
      | .ok (ctx', _) => some ctx'

/-- Parse `src` with the opt-in extension grammar and encode its declaration
items into an encoder context. -/
partial def encodeSourceExtCtx? (ctx : EncCtx) (src : String) : Option EncCtx :=
  match Zjson.JsonSurface.Syntax.parseExt src with
  | .error _ => none
  | .ok m =>
      match encodeEncItems ctx m.items.toList [] with
      | .error _ => none
      | .ok (ctx', _) => some ctx'

/-- Parse `src` with the repository's measured Zig parser and encode the
resulting module into a Z0 program, returning `none` on parse/encoding error. -/
def encodeSource? (ctx : EncCtx) (src : String) : Option Program :=
  match Zjson.JsonSurface.Syntax.parse src with
  | .error _ => none
  | .ok m =>
      match encodeJsonModule ctx m with
      | .error _ => none
      | .ok p => some p

/-- Parse `src` with the opt-in extension grammar and encode the resulting
module into a Z0 program, returning `none` on parse/encoding error. -/
def encodeSourceExt? (ctx : EncCtx) (src : String) : Option Program :=
  match Zjson.JsonSurface.Syntax.parseExt src with
  | .error _ => none
  | .ok m =>
      match encodeJsonModule ctx m with
      | .error _ => none
      | .ok p => some p

end Zjson.Theory.ZigSubset.SourceClosure
