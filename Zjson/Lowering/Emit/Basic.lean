/-
Lowering the admitted core to the pinned Lean-LLVM AST: the error and value
types, the builder state, and the register, block, and type machinery the
lowering modules share.

The public entry is `Zjson.Lowering.Emit.Function.lower`, which lowers a
`Core.Func` to an `LLVM.Function`. It is declared there rather than here
because its implementation drives the statement lowering, which this module
cannot import without a cycle; consumers take `lower` from
`Zjson.Lowering.Emit.Function` and the error and value types from this
module.

Locals are SSA values carried in `Build.env`; no instruction allocates a stack
slot. A slice is a pointer and a length held as two operands, never an
aggregate value.
-/

import Zjson.Core.Basic
import LeanLLVM.Syntax

namespace Zjson.Lowering.Emit

open LeanLLVM

/-- Why a lowering stopped. Every case is decided from the node being lowered;
the admitted core needs none of them. -/
inductive LowerErrorKind where
  /-- A `local` or `assign` named an identifier that is not in scope. -/
  | unboundLocal (x : Core.LocalId)
  /-- An operand's carried LLVM type did not match the position it occupies. -/
  | typeMismatch (expected actual : Ty)
  /-- A function returned a slice, which has no single result type. -/
  | unsupportedReturn (t : Core.Ty)
  /-- Two parameters carried the same identifier. -/
  | duplicateParam (x : Core.LocalId)
  /-- A parameter of a type the private ABI does not pass yet. -/
  | unsupportedParam (t : Core.Ty)
  /-- An expression form the lowering does not emit. -/
  | unsupportedExpr (what : String)
deriving Repr, DecidableEq

/-- A lowering error, located at the span of the node that raised it. -/
structure LowerError where
  span : Core.Span
  kind : LowerErrorKind
deriving Repr, DecidableEq

/-- A lowered value. A scalar carries its width and its operand; a slice
carries the pointer and the length separately. -/
inductive Val where
  | scalar (ty : Ty) (op : Operand)
  | slice (ptr len : Operand)
deriving Repr, DecidableEq

/-- The builder state. `blocks` is in definition order with the entry first,
`cur` is the index of the single open block (`none` after a terminator),
`regNext` and `bbNext` name fresh registers and blocks, and `env` holds the
local bindings innermost first. -/
structure Build where
  blocks : List Block
  cur : Option Nat
  regNext : Nat
  bbNext : Nat
  env : List (Core.LocalId × Val)

/-- The lowering monad: a builder state over a located error. -/
abbrev LowerM (α : Type) := StateT Build (Except LowerError) α

/-- Rewrite the block at `n`. -/
def updateAt : Nat → (Block → Block) → List Block → List Block
  | 0, f, b :: bs => f b :: bs
  | n + 1, f, b :: bs => b :: updateAt n f bs
  | _, _, [] => []

/-- Append one block, with the element type fixed for the literal at the call
site. -/
def appendBlock (bs : List Block) (blk : Block) : List Block := bs ++ [blk]

/-- A block opened but not yet terminated. It is always terminated before the
builder is finished; the placeholder terminator keeps the block list total while
it is open. -/
def openBlock (name : String) : Block :=
  { name := name, instrs := [], term := .unreachable }

/-- The LLVM type of a scalar core type; a slice has none. -/
def llvmTy? : Core.Ty → Option Ty
  | .bool => some (.int 1)
  | .u8 => some (.int 8)
  | .u32 => some (.int 32)
  | .u64 => some (.int 64)
  | .usize => some (.int 64)
  | .sliceConstU8 => none
  | .sliceU8 => none
  | .manyPtr _ _ => none
  | .ptr _ _ => none

/-- The LLVM type of a scalar core type, refusing a slice with the span of the
position that required a single result type. -/
def llvmTy (t : Core.Ty) (s : Core.Span) : Except LowerError Ty :=
  match llvmTy? t with
  | some ty => .ok ty
  | none => .error { span := s, kind := .unsupportedReturn t }

/-- An integer immediate at width `w`. -/
def immInt (w : Nat) (v : Nat) : Operand := .imm (.int w (BitVec.ofNat w v))

/-- A fresh register, `%r<next>`. -/
def freshReg : LowerM String := do
  let b ← get
  set { b with regNext := b.regNext + 1 }
  pure ("%r" ++ toString b.regNext)

/-- A fresh block name, `bb<next>`, without a `%` because Lean-LLVM stores block
names bare. -/
def freshBb : LowerM String := do
  let b ← get
  set { b with bbNext := b.bbNext + 1 }
  pure ("bb" ++ toString b.bbNext)

/-- Open a fresh block when the current one is terminated. -/
def ensureBlock : LowerM Unit := do
  let b ← get
  match b.cur with
  | some _ => pure ()
  | none =>
      set { b with
        blocks := appendBlock b.blocks (openBlock ("bb" ++ toString b.bbNext)),
        cur := some b.blocks.length,
        bbNext := b.bbNext + 1 }

/-- Append a block with a reserved name and open it. -/
def pushNamed (name : String) : LowerM Unit := do
  let b ← get
  set { b with
    blocks := appendBlock b.blocks (openBlock name),
    cur := some b.blocks.length }

/-- Append an instruction to the open block. -/
def emit (i : Instr) : LowerM Unit := do
  ensureBlock
  let b ← get
  match b.cur with
  | some idx =>
      set { b with
        blocks := updateAt idx (fun blk => { blk with instrs := blk.instrs ++ [i] }) b.blocks }
  | none => pure ()

/-- Terminate the open block and close it. -/
def terminate (t : Term) : LowerM Unit := do
  ensureBlock
  let b ← get
  match b.cur with
  | some idx =>
      set { b with
        blocks := updateAt idx (fun blk => { blk with term := t }) b.blocks
        cur := none }
  | none => pure ()

/-- The name of the open block. -/
def curName : LowerM String := do
  ensureBlock
  let b ← get
  match b.cur with
  | some idx =>
      match b.blocks[idx]? with
      | some blk => pure blk.name
      | none => pure ""
  | none => pure ""

/-- The value bound to a local, or `unboundLocal` at `s`. -/
def lookupLocal (s : Core.Span) (x : Core.LocalId) : LowerM Val := do
  let b ← get
  match b.env.find? (fun kv => kv.1 == x) with
  | some kv => pure kv.2
  | none => throw { span := s, kind := .unboundLocal x }

/-- Replace the first binding of `x`. -/
def rebind : List (Core.LocalId × Val) → Core.LocalId → Val →
    List (Core.LocalId × Val)
  | [], _, _ => []
  | (y, w) :: rest, x, v =>
      if y == x then (y, v) :: rest else (y, w) :: rebind rest x v

/-- Rebind an existing local. Callers that hold the node's span resolve the
binding with `lookupLocal` first, so this arm is not reached for the admitted
core; it keeps the operation total on a hand-built value. -/
def bindLocal (x : Core.LocalId) (v : Val) : LowerM Unit := do
  let b ← get
  if b.env.any (fun kv => kv.1 == x) then
    set { b with env := rebind b.env x v }
  else
    throw { span := ⟨0, 0⟩, kind := .unboundLocal x }

/-- Insert an identifier unless it is already present. -/
def insertId (x : Core.LocalId) (xs : List Core.LocalId) : List Core.LocalId :=
  if xs.contains x then xs else x :: xs

/-- Union of two identifier lists, deduplicated. -/
def unionIds (a b : List Core.LocalId) : List Core.LocalId :=
  b.foldl (fun acc x => insertId x acc) a

/-- The identifiers a statement assigns, syntactically and deduplicated. -/
def assignedIds : Core.Stmt → List Core.LocalId
  | .skip _ => []
  | .seq _ a b => unionIds (assignedIds a) (assignedIds b)
  | .decl _ _ _ _ _ body => assignedIds body
  | .assign _ x _ => [x]
  | .store .. => []
  | .block _ body => assignedIds body
  | .ite _ _ t e => unionIds (assignedIds t) (assignedIds e)
  | .while _ _ body => assignedIds body
  | .ret .. => []

end Zjson.Lowering.Emit
