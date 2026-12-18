/-
The span-carrying surface AST for the measured JSON fragment.

Every node carries the half-open byte span of the source text it was parsed
from. The AST records syntax only: a named type is an identifier awaiting
resolution, and no mutability, type, or coercion check happens here.

The declaration cluster is one `mutual` block because it is cyclically shaped:
a pointer type may carry an alignment expression, an expression may contain a
struct literal whose items include function declarations, and a function body
is a block of statements that contain expressions.
-/

import Zjson.Surface.Span

namespace Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

/-- Whether a name has the `u<digits>` or `i<digits>` width-type shape. -/
def isWidthShapeName (n : String) : Bool :=
  match n.toList with
  | c :: rest => (c == 'u' || c == 'i') && !rest.isEmpty && rest.all (fun d => d.isDigit)
  | [] => false

/-- Whether a name has the `f<digits>` float-type shape, which the fragment
rejects because floats are outside it. -/
def isFloatShapeName (n : String) : Bool :=
  match n.toList with
  | c :: rest => c == 'f' && !rest.isEmpty && rest.all (fun d => d.isDigit)
  | [] => false

/-- A builtin the fragment admits. `@Vector` is a type constructor and is
reached through the type parser, not this set. -/
inductive Builtin where
  | asCast | intCast | truncate | bitCast | ptrCast | alignCast | splat | ctz | clz
  | intFromBool | intFromPtr
  | memset | memcpy | sliceToEnd
  | atomicLoad | atomicStore
  | reduceOr
  | sizeOf | offsetOf | compileError | importModule | exportSymbol
  deriving Repr, BEq, DecidableEq

/-- An admitted prefix operator. -/
inductive UnOp where
  | addrOf | deref | neg | bitNot | not
  deriving Repr, BEq, DecidableEq

/-- An admitted binary operator. -/
inductive BinOp where
  | orOp | andOp | eq | ne | lt | le | gt | ge
  | bitOr | bitAnd | shl | shr | add | sub | addWrap | mul | mulWrap
  | subWrap
  deriving Repr, BEq, DecidableEq

/-- An admitted assignment operator. -/
inductive AssignOp where
  | eq | addEq | subEq | orEq | andEq
  deriving Repr, BEq, DecidableEq

/-- One pattern in an extended `switch` expression: an integer literal, a
character literal, or a global-constant identifier. -/
inductive SwitchPat where
  | intLit (span : Span) (value : Nat)
  | charLit (span : Span) (text : String)
  | ident (span : Span) (name : String)
  | errorName (span : Span) (name : String)
  | range (span : Span) (lo hi : SwitchPat)
  deriving Repr, BEq, DecidableEq

namespace SwitchPat

/-- The source span of a switch pattern. -/
def span : SwitchPat → Span
  | .intLit s _ => s
  | .charLit s _ => s
  | .ident s _ => s
  | .errorName s _ => s
  | .range s _ _ => s

end SwitchPat

mutual

  /-- A syntactic type. `prim` holds any word-shaped type name; resolution is
  a later concern. -/
  inductive Ty where
    | prim (span : Span) (name : String)
    | int (span : Span) (signed : Bool) (bits : Nat)
    | slice (span : Span) (isConst : Bool) (elem : Ty)
    | array (span : Span) (len : Nat) (elem : Ty)
    | manyPtr (span : Span) (isConst : Bool) (elem : Ty)
    | ptr (span : Span) (isConst : Bool) (align : Option Expr) (elem : Ty)
    | vector (span : Span) (lanes : Nat) (elem : Ty)
    | optional (span : Span) (elem : Ty)
    | errorUnion (span : Span) (errs : Ty) (ok : Ty)

  /-- The argument shape of one builtin call. -/
  inductive BuiltinArgs where
    | exprs (args : Array Expr)
    | asArg (ty : Ty) (e : Expr)
    | sizeOf (ty : Ty)
    | offsetOf (ty : Ty) (field : String)
    | importPath (path : String)

  /-- A structural expression with its exact source span. -/
  inductive Expr where
    | intLit (span : Span) (value : Nat)
    | charLit (span : Span) (text : String)
    | stringLit (span : Span) (text : String)
    | boolLit (span : Span) (value : Bool)
    | nullLit (span : Span)
    | undefinedLit (span : Span)
    | ident (span : Span) (name : String)
    | field (span : Span) (recv : Expr) (name : String)
    | deref (span : Span) (e : Expr)
    | index (span : Span) (e : Expr) (idx : Expr)
    | range (span : Span) (e : Expr) (lo hi : Expr)
    | call (span : Span) (callee : Expr) (args : Array Expr)
    | builtin (span : Span) (b : Builtin) (args : BuiltinArgs)
    | structLit (span : Span) (tyName : Option String) (fields : Array FieldInit)
    | anonStruct (span : Span) (isExtern : Bool) (items : Array StructItem)
    | unary (span : Span) (op : UnOp) (e : Expr)
    | bin (span : Span) (op : BinOp) (lhs rhs : Expr)
    | ifExpr (span : Span) (cond thenE elseE : Expr)
    | comptimeExpr (span : Span) (e : Expr)
    | switchExpr (span : Span) (scrut : Expr) (arms : Array SwitchArm)
        (dflt : Option Expr)
    | retExpr (span : Span) (value : Expr)
    | orelseExpr (span : Span) (e d : Expr)
    | tryExpr (span : Span) (e : Expr)
    | catchBlock (span : Span) (e : Expr) (errName : String) (handler : Block)
    | catchExpr (span : Span) (e : Expr) (errName : String) (handler : Expr)

  /-- One arm of an extended `switch` expression: pattern, expression body, or
  block body, with its span. -/
  inductive SwitchArm where
    | mk (pat : SwitchPat) (body : Expr) (span : Span)
    | block (pat : SwitchPat) (body : Block) (span : Span)

  /-- One `.{ .name = value }` field initializer. `nameSpan` is the identifier
  after the leading dot; `span` runs from the dot through the value. -/
  inductive FieldInit where
    | mk (name : String) (nameSpan : Span) (value : Expr) (span : Span)

  /-- The target of an assignment. -/
  inductive LValue where
    | ident (span : Span) (name : String)
    | field (span : Span) (base : LValue) (name : String)
    | deref (span : Span) (base : LValue)
    | derefExpr (span : Span) (ptr : Expr)
    | index (span : Span) (base : LValue) (idx : Expr)
    | indexExpr (span : Span) (base : Expr) (idx : Expr)

  /-- A function parameter. -/
  inductive Param where
    | mk (name : String) (ty : Ty) (span : Span) (isComptime : Bool)

  /-- One struct field declaration. -/
  inductive FieldDecl where
    | mk (name : String) (nameSpan : Span) (ty : Ty) (default : Option Expr) (span : Span)

  /-- A function declaration, at item or struct-item position. An `extern`
  declaration has no body and ends at its semicolon. -/
  inductive FnDecl where
    | mk (name : String) (params : Array Param) (retTy : Ty) (body : Option Block)
         (isPub : Bool) (isInline : Bool) (isExtern : Bool)
         (callconv : Option String) (span : Span)

  /-- One item of a `struct { … }` body. -/
  inductive StructItem where
    | field (f : FieldDecl)
    | fnDecl (f : FnDecl)

  /-- The body of a control-flow statement: a block or a single statement. -/
  inductive Branch where
    | block (b : Block)
    | stmt (s : Stmt)

  /-- One arm of an extended `switch` statement: pattern, body, span. -/
  inductive SwitchStmtArm where
    | mk (pat : SwitchPat) (body : Branch) (span : Span)

  /-- An admitted statement. -/
  inductive Stmt where
    | letConst (span : Span) (name : String) (ty : Option Ty) (init : Expr)
    | letVar (span : Span) (name : String) (ty : Option Ty) (init : Expr)
    | assign (span : Span) (lhs : LValue) (op : AssignOp) (value : Expr)
    | discard (span : Span) (value : Expr)
    | exprStmt (span : Span) (e : Expr)
    | ifThen (span : Span) (cond : Expr) (thenB : Branch) (elseB : Option Branch)
    | ifOptThen (span : Span) (cond : Expr) (name : String) (thenB : Branch)
        (elseB : Option Branch)
    | whileLoop (span : Span) (cond : Expr) (body : Branch) (cont : Option Stmt)
    | sliceFor (span : Span) (iter : Expr) (elem : String) (body : Branch)
    | inlineFor (span : Span) (lo : Expr) (hi : Expr) (elem : String) (body : Branch)
    | ret (span : Span) (value : Option Expr)
    | nestedBlock (b : Block)
    | continueStmt (span : Span)
    | breakStmt (span : Span)
    | switchStmt (span : Span) (scrut : Expr) (arms : Array SwitchStmtArm)
        (dflt : Option Branch)
    | deferStmt (span : Span) (body : Stmt)
    | errdeferStmt (span : Span) (body : Stmt)

  /-- A brace-delimited sequence of statements. -/
  inductive Block where
    | mk (stmts : Array Stmt) (span : Span)

  /-- One part of a source-level error-set declaration: a named alias, or an
  inline `error{…}` set of constructor names. -/
  inductive ErrorSetPart where
    | alias (span : Span) (name : String)
    | inline (span : Span) (names : Array String)

  /-- A top-level declaration. -/
  inductive Item where
    | constDecl (span : Span) (isPub : Bool) (name : String) (ty : Option Ty) (init : Expr)
    | varDecl (span : Span) (isPub : Bool) (name : String) (ty : Option Ty) (init : Expr)
    | fnItem (f : FnDecl)
    | comptimeBlock (span : Span) (b : Block)
    | errorSetDecl (span : Span) (isPub : Bool) (name : String)
        (parts : Array ErrorSetPart)

end

deriving instance Repr for Ty, BuiltinArgs, Expr, FieldInit, LValue, Param, FieldDecl,
  FnDecl, StructItem, Branch, SwitchStmtArm, Stmt, Block, ErrorSetPart, Item, SwitchArm
deriving instance BEq for Ty, BuiltinArgs, Expr, FieldInit, LValue, Param, FieldDecl,
  FnDecl, StructItem, Branch, SwitchStmtArm, Stmt, Block, ErrorSetPart, Item, SwitchArm

/-- A parsed module: the top-level items covering the whole input. -/
structure Module where
  items : Array Item
  span : Span
  deriving Repr, BEq

namespace Ty

/-- The source span of a type. -/
def span : Ty → Span
  | .prim s _ => s
  | .int s _ _ => s
  | .slice s _ _ => s
  | .array s _ _ => s
  | .manyPtr s _ _ => s
  | .ptr s _ _ _ => s
  | .vector s _ _ => s
  | .optional s _ => s
  | .errorUnion s _ _ => s

end Ty

namespace Expr

/-- The source span of an expression. -/
def span : Expr → Span
  | .intLit s _ => s
  | .charLit s _ => s
  | .stringLit s _ => s
  | .boolLit s _ => s
  | .nullLit s => s
  | .undefinedLit s => s
  | .ident s _ => s
  | .field s _ _ => s
  | .deref s _ => s
  | .index s _ _ => s
  | .range s _ _ _ => s
  | .call s _ _ => s
  | .builtin s _ _ => s
  | .structLit s _ _ => s
  | .anonStruct s _ _ => s
  | .unary s _ _ => s
  | .bin s _ _ _ => s
  | .ifExpr s _ _ _ => s
  | .comptimeExpr s _ => s
  | .switchExpr s _ _ _ => s
  | .retExpr s _ => s
  | .orelseExpr s _ _ => s
  | .tryExpr s _ => s
  | .catchBlock s _ _ _ => s
  | .catchExpr s _ _ _ => s

end Expr

namespace SwitchArm

/-- The source span of a switch arm. -/
def span : SwitchArm → Span
  | .mk _ _ s => s
  | .block _ _ s => s

end SwitchArm

namespace SwitchStmtArm

/-- The source span of a switch statement arm. -/
def span : SwitchStmtArm → Span
  | .mk _ _ s => s

end SwitchStmtArm

namespace FieldInit

/-- The source span of a field initializer, from its leading dot. -/
def span : FieldInit → Span
  | .mk _ _ _ s => s

end FieldInit

namespace LValue

/-- The source span of an assignment target. -/
def span : LValue → Span
  | .ident s _ => s
  | .field s _ _ => s
  | .deref s _ => s
  | .derefExpr s _ => s
  | .index s _ _ => s
  | .indexExpr s _ _ => s

end LValue

namespace Param

/-- The source span of a parameter. -/
def span : Param → Span
  | .mk _ _ s _ => s

end Param

namespace FieldDecl

/-- The source span of a field declaration. -/
def span : FieldDecl → Span
  | .mk _ _ _ _ s => s

end FieldDecl

namespace FnDecl

/-- The source span of a function declaration. -/
def span : FnDecl → Span
  | .mk _ _ _ _ _ _ _ _ s => s

end FnDecl

namespace StructItem

/-- The source span of a struct item. -/
def span : StructItem → Span
  | .field f => f.span
  | .fnDecl f => f.span

end StructItem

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
  | .assign s _ _ _ => s
  | .discard s _ => s
  | .exprStmt s _ => s
  | .ifThen s _ _ _ => s
  | .ifOptThen s _ _ _ _ => s
  | .whileLoop s _ _ _ => s
  | .sliceFor s _ _ _ => s
  | .inlineFor s _ _ _ _ => s
  | .ret s _ => s
  | .nestedBlock b => (match b with | .mk _ bs => bs)
  | .continueStmt s => s
  | .breakStmt s => s
  | .switchStmt s _ _ _ => s
  | .deferStmt s _ => s
  | .errdeferStmt s _ => s

end Stmt

namespace Branch

/-- The source span of a control-flow body. -/
def span : Branch → Span
  | .block b => (match b with | .mk _ bs => bs)
  | .stmt s => Stmt.span s

end Branch

namespace Item

/-- The source span of a top-level declaration. -/
def span : Item → Span
  | .constDecl s _ _ _ _ => s
  | .varDecl s _ _ _ _ => s
  | .fnItem f => f.span
  | .comptimeBlock s _ => s
  | .errorSetDecl s _ _ _ => s

end Item

end Zjson.JsonSurface.Syntax
