/-
The span-carrying surface AST.

Every node carries the half-open byte span of the source text it was parsed
from. The AST records syntax only: no name resolution, mutability check, type
check, or coercion check happens here.
-/

import Zjson.Surface.Span

namespace Zjson.Surface

/-- A word of the shape `i<digits>`, `u<digits>` or `f<digits>`. -/
def isTypeShapeName (n : String) : Bool :=
  match n.toList with
  | c :: rest =>
      (c == 'i' || c == 'u' || c == 'f') && !rest.isEmpty &&
      rest.all (fun d => d.isDigit)
  | [] => false

/-- The closed reserved-word set of the surface grammar, transcribed group by
group from the specification's section 3. It is one shared definition: the
parser rejects these spellings at every identifier position — a binding, a
parameter, a function name, an assignment target, an expression start, and a
top-level name — and the elaborator keeps the same check as a redundant guard
for a directly constructed `Module`.

The keyword spellings the lexer already emits as their own token kind (`fn`,
`const`, `if`, …) are included: they can never reach an identifier position,
and this is the specification's closed list rather than a lexer-dependent
subset. -/
def reservedWords : List String :=
  -- Zig keyword spellings.
  ["addrspace", "align", "allowzero", "and", "anyframe", "anytype", "asm",
   "break", "callconv", "catch", "comptime", "const", "continue", "defer",
   "else", "enum", "errdefer", "error", "export", "extern", "fn", "for", "if",
   "inline", "linksection", "noalias", "noinline", "nosuspend", "opaque", "or",
   "orelse", "packed", "pub", "resume", "return", "struct", "suspend",
   "switch", "test", "threadlocal", "try", "union", "unreachable", "var",
   "volatile", "while"] ++
  -- Former keyword spellings reserved for compatibility.
  ["async", "await", "usingnamespace"] ++
  -- Literal words.
  ["true", "false", "null", "undefined"] ++
  -- The admitted type names that are word spellings.
  ["bool", "u8", "u32", "u64", "usize"] ++
  -- Other primitive-type spellings and width-suffixed compatibility spellings.
  ["type", "void", "noreturn", "anyopaque", "anyerror", "comptime_int",
   "comptime_float", "isize", "c_char", "c_short", "c_ushort", "c_int",
   "c_uint", "c_long", "c_ulong", "c_longlong", "c_ulonglong",
   "c_longdouble"] ++
  -- The single underscore.
  ["_"]

/-- Whether a name is reserved and may not be used as an identifier: a word of
the closed set, or one of the `i<digits>`/`u<digits>`/`f<digits>` shapes. -/
def isReservedName (n : String) : Bool :=
  reservedWords.contains n || isTypeShapeName n

/-- An admitted type. -/
inductive Ty where
  | bool (span : Span)
  | u8 (span : Span)
  | u32 (span : Span)
  | u64 (span : Span)
  | usize (span : Span)
  /-- A byte slice, `[]const u8` when `isConst` and `[]u8` otherwise. -/
  | slice (span : Span) (isConst : Bool) (elem : Ty)
  /-- The record pointer `*Node`. -/
  | nodePtr (span : Span)
  /-- The optional record pointer `?*Node`. -/
  | nodeOptPtr (span : Span)
  deriving Repr, BEq, DecidableEq

namespace Ty

/-- The source span of a type. -/
def span : Ty → Span
  | .bool s => s
  | .u8 s => s
  | .u32 s => s
  | .u64 s => s
  | .usize s => s
  | .slice s _ _ => s
  | .nodePtr s => s
  | .nodeOptPtr s => s

end Ty

/-- A field of the admitted record: the `u32` payload or the optional
`?*Node` successor. -/
inductive NodeField where
  | payload
  | next
  deriving Repr, BEq, DecidableEq

/-- An admitted binary operator. -/
inductive BinOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | add
  | addWrap
  | sub
  deriving Repr, BEq, DecidableEq

/-- An admitted expression. -/
inductive Expr where
  | intLit (span : Span) (value : Nat)
  | boolLit (span : Span) (value : Bool)
  | var (span : Span) (name : String)
  | bin (span : Span) (op : BinOp) (lhs rhs : Expr)
  | len (span : Span) (e : Expr)
  | index (span : Span) (e : Expr) (idx : Expr)
  | subslice (span : Span) (e : Expr) (lo hi : Expr)
  | ascribe (span : Span) (ty : Ty) (e : Expr)
  | intCast (span : Span) (e : Expr)
  /-- The `null` literal of the admitted record unit. -/
  | nullLit (span : Span)
  /-- A record field read, `recv.payload` or `recv.next`. -/
  | field (span : Span) (recv : Expr) (field : NodeField)
  /-- An optional-pointer unwrap, `recv.?`. -/
  | unwrap (span : Span) (e : Expr)
  deriving Repr, BEq, DecidableEq

namespace Expr

/-- The source span of an expression. -/
def span : Expr → Span
  | .intLit s _ => s
  | .boolLit s _ => s
  | .var s _ => s
  | .bin s _ _ _ => s
  | .len s _ => s
  | .index s _ _ => s
  | .subslice s _ _ _ => s
  | .ascribe s _ _ => s
  | .intCast s _ => s
  | .nullLit s => s
  | .field s _ _ => s
  | .unwrap s _ => s

end Expr

/-- The target of an assignment. -/
inductive LValue where
  /-- A local variable assignment, `x = e`. -/
  | local (span : Span) (name : String)
  /-- A byte store, `base[index] = e`. `base` is the receiver expression,
  which may be a subsliced view. -/
  | byteStore (span : Span) (base : Expr) (index : Expr)
  /-- A record field store, `base.field = e`. -/
  | fieldStore (span : Span) (base : Expr) (field : NodeField)
  deriving Repr, BEq, DecidableEq

namespace LValue

/-- The source span of an assignment target. -/
def span : LValue → Span
  | .local s _ => s
  | .byteStore s _ _ => s
  | .fieldStore s _ _ => s

end LValue

mutual
  /-- An admitted statement. -/
  inductive Stmt where
    | letConst (span : Span) (name : String) (ty : Option Ty) (init : Expr)
    | letVar (span : Span) (name : String) (ty : Option Ty) (init : Expr)
    | assign (span : Span) (lhs : LValue) (value : Expr)
    | nestedBlock (body : Block)
    | ifThen (span : Span) (cond : Expr) (thenB : Block) (elseB : Option Block)
    | whileLoop (span : Span) (cond : Expr) (body : Block)
    | ret (span : Span) (value : Expr)
    deriving Repr, BEq

  /-- A brace-delimited sequence of statements. -/
  inductive Block where
    | mk (stmts : Array Stmt) (span : Span)
    deriving Repr, BEq
end

namespace Block

/-- The statements of a block, in source order. -/
def stmts : Block → Array Stmt
  | .mk ss _ => ss

/-- The source span of a block, from `{` through `}`. -/
def span : Block → Span
  | .mk _ s => s

end Block

namespace Stmt

/-- The source span of a statement. -/
def span : Stmt → Span
  | .letConst s _ _ _ => s
  | .letVar s _ _ _ => s
  | .assign s _ _ => s
  | .nestedBlock b => b.span
  | .ifThen s _ _ _ => s
  | .whileLoop s _ _ => s
  | .ret s _ => s

end Stmt

/-- A function parameter. -/
structure Param where
  name : String
  ty : Ty
  span : Span
  deriving Repr, BEq

/-- A function declaration. -/
structure Func where
  name : String
  params : Array Param
  retTy : Ty
  body : Block
  span : Span
  deriving Repr, BEq

/-- One field of the admitted record declaration. -/
structure RecordField where
  name : String
  nameSpan : Span
  ty : Ty
  /-- From the field name's first byte through its type's last byte. -/
  span : Span
  deriving Repr, BEq

/-- The admitted record declaration, `const Node = extern struct { … };`. -/
structure RecordDecl where
  name : String
  nameSpan : Span
  fields : Array RecordField
  span : Span
  deriving Repr, BEq

/-- A record unit: the record declaration and its one function. -/
structure NodeUnit where
  record : RecordDecl
  func : Func
  deriving Repr, BEq

/-- A parsed module: a sequence of scalar functions covering the whole input,
or one record unit. -/
structure Module where
  funcs : Array Func
  span : Span
  nodeUnit : Option NodeUnit := none
  deriving Repr, BEq

end Zjson.Surface
