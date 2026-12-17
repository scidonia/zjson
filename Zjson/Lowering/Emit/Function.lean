/-
Function lowering: the public entry from an admitted core function to the pinned
Lean-LLVM AST.

Parameters become SSA values in the entry block: a scalar parameter is one
operand at its mapped width, and a slice parameter is a pointer and a length
named `%p<id>` and `%p<id>_len`. A function's return type is scalar by
construction, so `lower` refuses a slice return. A body that falls off the end
leaves an open block, which `finish` closes with `unreachable`.
-/

import Zjson.Lowering.Emit.Stmt

namespace Zjson.Lowering.Emit

open LeanLLVM

/-- The register name of a scalar parameter, and the prefix of a slice
parameter's two components. -/
def paramName (x : Core.LocalId) : String := "%p" ++ toString x

/-- The LLVM parameters and bound values of one core parameter. -/
def lowerParam (p : Core.Param) :
    Except LowerError (List (String × Ty) × List (Core.LocalId × Val)) :=
  let r := paramName p.id
  let l := r ++ "_len"
  match p.ty with
  | .bool => .ok ([(r, .int 1)], [(p.id, .scalar (.int 1) (.reg r))])
  | .u8 => .ok ([(r, .int 8)], [(p.id, .scalar (.int 8) (.reg r))])
  | .u32 => .ok ([(r, .int 32)], [(p.id, .scalar (.int 32) (.reg r))])
  | .u64 => .ok ([(r, .int 64)], [(p.id, .scalar (.int 64) (.reg r))])
  | .usize => .ok ([(r, .int 64)], [(p.id, .scalar (.int 64) (.reg r))])
  | .sliceConstU8 =>
      .ok ([(r, .ptr), (l, .int 64)], [(p.id, .slice (.reg r) (.reg l))])
  | .sliceU8 =>
      .ok ([(r, .ptr), (l, .int 64)], [(p.id, .slice (.reg r) (.reg l))])
  | .manyPtr _ _ | .ptr _ _ =>
      .error { span := p.span, kind := .unsupportedParam p.ty }

/-- The parameter list and the values bound in the entry block, refusing a
repeated parameter identifier. -/
def lowerParamList (s : Core.Span) :
    List Core.Param → Except LowerError (List (String × Ty) × List (Core.LocalId × Val))
  | [] => .ok ([], [])
  | p :: rest =>
      if rest.any (fun q => q.id == p.id) then
        .error { span := p.span, kind := .duplicateParam p.id }
      else do
        let (params, env) ← lowerParam p
        let (params', env') ← lowerParamList s rest
        pure (params ++ params', env ++ env')

/-- Close an open block with `unreachable` and assemble the function. The block
list is never empty: the entry block is created before the body is lowered. -/
def finish (name : String) (retTy : Ty) (params : List (String × Ty))
    (b : Build) : Function :=
  let blocks :=
    match b.cur with
    | some idx => updateAt idx (fun blk => { blk with term := .unreachable }) b.blocks
    | none => b.blocks
  { name := name, retTy := retTy, params := params, blocks := blocks }

/-- Lower a core function to the pinned Lean-LLVM AST. The result type is
scalar by construction; a slice return is `unsupportedReturn`, and a repeated
parameter identifier is `duplicateParam`. -/
def lower (f : Core.Func) : Except LowerError Function := do
  let retTy ← llvmTy f.ret f.span
  let (params, env) ← lowerParamList f.span f.params
  let init : Build :=
    { blocks := [openBlock "bb0"]
      cur := some 0
      regNext := 0
      bbNext := 1
      env := env }
  match (lowerStmt f.body).run init with
  | .error e => .error e
  | .ok (_, b) => .ok (finish f.name retTy params b)

end Zjson.Lowering.Emit
