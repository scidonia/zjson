/-
The kernel signature scan, the kernel syntax checks, the single erasure, and
the kernel denotation.

`eraseTy` produces both the ABI type the kernel signature is checked at and the
surface syntax `DenoteExt.denote` resolves, so there is no second, semantic
erasure to drift from it. The rewrite keeps the extern items, prepends a
body-carrying stub for each extern so that a statement-root call to it resolves
as an ordinary call to an earlier function, drops `comptime` parameters, keeps
spans, and leaves the last original body-carrying function as the entry. A
module whose only body-carrying functions would be stubs is rejected.

The static checks run over the kernel syntax before the rewrite, in the order
item scan, extern signature scan, per-function signature scan, body check. Each
walker is fuel-bounded over the syntax tree, so it is total without a
termination proof; the fuel is the module's source-length upper bound
`m.span.stop`.
-/

import Zjson.JsonSurface.DenoteKernel.Aty
import Zjson.JsonSurface.DenoteExt.Resolve
import Zjson.JsonSurface.Syntax.Ast
import Zjson.Elab.Basic

namespace Zjson.JsonSurface.DenoteKernel

open Zjson.Core (Ty LocalId Mutability)
open Zjson.Surface (Span)
open Zjson.JsonSurface.Denote (DenoteError DenoteErrorKind)
open Zjson.JsonSurface.DenoteExt

/-! ## The single erasure -/

/-- A pointer or slice element admitted unchanged: the unsigned scalar
spellings. -/
def scalarElem? : Syntax.Ty → Option Ty
  | .prim _ "u8" => some .u8
  | .prim _ "u32" => some .u32
  | .prim _ "u64" => some .u64
  | .int _ false 8 => some .u8
  | .int _ false 32 => some .u32
  | .int _ false 64 => some .u64
  | _ => none

/-- The admitted scalar syntax at a span. -/
def scalarSyntax (sp : Span) (t : Ty) : Syntax.Ty :=
  match t with
  | .u8 => .prim sp "u8"
  | .u32 => .prim sp "u32"
  | .u64 => .prim sp "u64"
  | _ => .prim sp "u8"

/-- The ABI type a type spelling denotes without consulting the layout
environment: the specialisation inputs of a `comptime` parameter, and the
`c_int`/`c_uint` classifier of an explicitly typed literal binding. -/
def syntacticAty? : Syntax.Ty → Option Aty
  | .prim _ "bool" => some (.prim .bool)
  | .prim _ "u8" => some (.prim .u8)
  | .prim _ "u32" => some (.prim .u32)
  | .prim _ "u64" => some (.prim .u64)
  | .prim _ "usize" => some (.prim .usize)
  | .prim _ "c_int" => some .cInt
  | .prim _ "c_uint" => some .cUInt
  | .int _ false 8 => some (.prim .u8)
  | .int _ false 32 => some (.prim .u32)
  | .int _ false 64 => some (.prim .u64)
  | _ => none

/-- Erase one kernel type to the ABI type it is checked at and the L5-admitted
syntax it denotes. Named pointees are admitted only when declared by a
module-local layout constant; a named type in a value position, an aligned
pointer, and an unadmitted element are rejected at their own span. -/
def eraseTy (layouts : List String) : Syntax.Ty → Except DenoteError (Aty × Syntax.Ty)
  | .prim sp n =>
      match n with
      | "c_int" => .ok (.cInt, .prim sp "u32")
      | "c_uint" => .ok (.cUInt, .prim sp "u32")
      | "bool" => .ok (.prim .bool, .prim sp "bool")
      | "u8" => .ok (.prim .u8, .prim sp "u8")
      | "u32" => .ok (.prim .u32, .prim sp "u32")
      | "u64" => .ok (.prim .u64, .prim sp "u64")
      | "usize" => .ok (.prim .usize, .prim sp "usize")
      | _ => .error ⟨sp, .unsupportedType n⟩
  | .int sp signed bits =>
      if signed then .error ⟨sp, .unsupportedType "signed integer"⟩
      else
        match bits with
        | 8 => .ok (.prim .u8, .prim sp "u8")
        | 32 => .ok (.prim .u32, .prim sp "u32")
        | 64 => .ok (.prim .u64, .prim sp "u64")
        | _ => .error ⟨sp, .unsupportedType "unsigned width"⟩
  | .slice sp isConst elem =>
      match elem with
      | .prim _ "u8" =>
          .ok (.prim (if isConst then .sliceConstU8 else .sliceU8),
            .slice sp isConst (.prim (Syntax.Ty.span elem) "u8"))
      | .int _ false 8 =>
          .ok (.prim (if isConst then .sliceConstU8 else .sliceU8),
            .slice sp isConst (.prim (Syntax.Ty.span elem) "u8"))
      | _ => .error ⟨sp, .unsupportedType "slice element"⟩
  | .manyPtr sp isConst elem =>
      match scalarElem? elem with
      | some t => .ok (.prim (.manyPtr isConst t),
          .manyPtr sp isConst (scalarSyntax (Syntax.Ty.span elem) t))
      | none => .error ⟨Syntax.Ty.span elem, .unsupportedType "pointer element"⟩
  | .ptr sp isConst align elem =>
      match align with
      | some _ => .error ⟨sp, .unsupportedType "aligned pointer"⟩
      | none =>
          match elem with
          | .prim esp n =>
              if layouts.contains n then
                .ok (.layout isConst n, .ptr sp isConst none (.prim esp "u8"))
              else
                match scalarElem? elem with
                | some t => .ok (.prim (.ptr isConst t),
                    .ptr sp isConst none (scalarSyntax esp t))
                | none =>
                    if n = "bool" || n = "usize" || n = "c_int" || n = "c_uint" then
                      .error ⟨esp, .unsupportedType "pointer element"⟩
                    else .error ⟨esp, .unsupportedType "undeclared layout"⟩
          | _ =>
              match scalarElem? elem with
              | some t => .ok (.prim (.ptr isConst t),
                  .ptr sp isConst none (scalarSyntax (Syntax.Ty.span elem) t))
              | none => .error ⟨Syntax.Ty.span elem, .unsupportedType "pointer element"⟩
  | .array sp _ _ => .error ⟨sp, .unsupportedType "array"⟩
  | .vector sp _ _ => .error ⟨sp, .unsupportedType "vector"⟩
  | .optional sp _ => .error ⟨sp, .unsupportedType "optional"⟩
  | .errorUnion sp _ _ => .error ⟨sp, .unsupportedType "error union"⟩

/-- Rewrite a type to its erased syntax. -/
def rewriteTy (layouts : List String) (t : Syntax.Ty) : Except DenoteError Syntax.Ty :=
  match eraseTy layouts t with
  | .ok (_, t') => .ok t'
  | .error e => .error e

/-- The names a module declares as layout constants: a top-level `const` whose
initializer is a `struct {…}` or `extern struct {…}` literal. -/
def layoutNames : List Syntax.Item → List String
  | [] => []
  | it :: rest =>
      match it with
      | .constDecl _ _ name _ init =>
          match init with
          | .anonStruct _ _ _ => name :: layoutNames rest
          | _ => layoutNames rest
      | _ => layoutNames rest

/-! ## The item scan and the extern signature scan -/

/-- Reject an extern declaration that carries a body. -/
def scanKernelItems : List Syntax.Item → Except DenoteError Unit
  | [] => .ok ()
  | it :: rest =>
      match it with
      | .fnItem (.mk _ _ _ body _ _ true _ sp) =>
          match body with
          | some _ => .error ⟨sp, .unsupportedItem "extern function with a body"⟩
          | none => scanKernelItems rest
      | _ => scanKernelItems rest

/-- The ABI type of one extern parameter. A `comptime` parameter is rejected
before its type is resolved: a C ABI declaration has no specialisation input. -/
def externParamAty (layouts : List String) : Syntax.Param → Except DenoteError Aty
  | .mk _ _ sp true => .error ⟨sp, .comptimeOutsideCore⟩
  | .mk _ ty _ false => do
      let (a, _) ← eraseTy layouts ty
      pure a

/-- The ABI types of an extern parameter list. -/
def externParams (layouts : List String) :
    List Syntax.Param → Except DenoteError (List Aty)
  | [] => .ok []
  | p :: ps => do
      let a ← externParamAty layouts p
      let as_ ← externParams layouts ps
      pure (a :: as_)

/-- The ABI result type of an extern: an integer scalar. A pointer, slice,
`bool`, layout pointer, or `void` result is rejected at the return type
span. -/
def externRetAty (layouts : List String) (ty : Syntax.Ty) : Except DenoteError Aty := do
  let (a, _) ← eraseTy layouts ty
  match a with
  | .cInt => pure a
  | .cUInt => pure a
  | .prim t =>
      if t.isUnsigned then pure a
      else throw (⟨Syntax.Ty.span ty, .unsupportedType "extern result"⟩ : DenoteError)
  | .layout _ _ =>
      throw (⟨Syntax.Ty.span ty, .unsupportedType "extern result"⟩ : DenoteError)

/-- Scan every extern declaration in source order. -/
def scanKernelExterns (layouts : List String) :
    List Syntax.Item → Except DenoteError (List ExternSig)
  | [] => .ok []
  | it :: rest =>
      match it with
      | .fnItem (.mk name params retTy body _ _ true _ sp) =>
          match body with
          | some _ => .error ⟨sp, .unsupportedItem "extern function with a body"⟩
          | none => do
              let as_ ← externParams layouts params.toList
              let r ← externRetAty layouts retTy
              let rest' ← scanKernelExterns layouts rest
              pure (⟨name, as_, r, sp⟩ :: rest')
      | _ => scanKernelExterns layouts rest

/-! ## Locals and the per-function signature scan -/

/-- What the body check knows about a name: it is a `comptime` binding, it has
an ABI type, it carries a layout pointer (possibly through a typed alias), or
its type is not tracked. -/
inductive KLocal where
  | comptime
  | typed (a : Aty)
  | tainted
  | other

/-- Look up a name in the body-check environment, innermost binding first. -/
def lookupKLocal : List (String × KLocal) → String → Option KLocal
  | [], _ => none
  | (n, k) :: rest, x => if n = x then some k else lookupKLocal rest x

/-- Whether a name is bound to a layout pointer, directly or through a tainted
alias. -/
def layoutLocal? (env : List (String × KLocal)) (name : String) : Bool :=
  match lookupKLocal env name with
  | some (.typed (.layout _ _)) => true
  | some .tainted => true
  | _ => false

/- Whether an expression carries a layout pointer: a local bound to one, or a
conversion builtin over one. The expression-argument shapes propagate the
taint, so an admitted conversion such as `@intCast` cannot launder it.
Parentheses have no syntax node, so they need no case. The fuel keeps the
walk total without a termination proof. -/
mutual

/-- Whether an expression carries a layout pointer: a local bound to one, or a
conversion builtin over one. -/
def layoutTaint (env : List (String × KLocal)) : Nat → Syntax.Expr → Bool
  | 0, _ => false
  | n + 1, e =>
      match e with
      | .ident _ name => layoutLocal? env name
      | .builtin _ _ (.exprs es) => layoutTaintList env n es.toList
      | .builtin _ _ (.asArg _ x) => layoutTaint env n x
      | _ => false

/-- Whether any expression of a list carries a layout pointer. -/
def layoutTaintList (env : List (String × KLocal)) : Nat → List Syntax.Expr → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | n + 1, x :: xs => layoutTaint env n x || layoutTaintList env n xs

end

/-- Unwrap the admitted conversion nodes — nested `@as(…)` and the
single-argument `@intCast(…)` — down to an integer literal, returning the
literal's own span and value. A literal reaching a kernel `Aty` slot through
any other expression shape is not recovered here. The fuel keeps the walk
total without a termination proof. -/
def literalOf? : Nat → Syntax.Expr → Option (Span × Nat)
  | 0, _ => none
  | n + 1, e =>
      match e with
      | .intLit sp v => some (sp, v)
      | .builtin _ .asCast (.asArg _ x) => literalOf? n x
      | .builtin _ .intCast (.exprs es) =>
          match es.toList with
          | [x] => literalOf? n x
          | _ => none
      | _ => none

/-- Check an integer literal against the ABI value set at its type. -/
def checkLitFor (a : Aty) (sp : Span) (v : Nat) : Except DenoteError Unit :=
  match a with
  | .cInt =>
      if v ≤ Aty.cIntMax then .ok ()
      else .error ⟨sp, .elaboration (.literalOutOfRange v .u32)⟩
  | .cUInt =>
      if v ≤ Aty.cUIntMax then .ok ()
      else .error ⟨sp, .elaboration (.literalOutOfRange v .u32)⟩
  | _ => .ok ()

/-- Check an explicitly typed binding's literal initializer at the ABI range.
The literal is recovered through admitted conversion nodes. -/
def checkLitAtTy (fuel : Nat) (ty : Syntax.Ty) (init : Syntax.Expr) : Except DenoteError Unit :=
  match syntacticAty? ty, literalOf? fuel init with
  | some a, some (sp, v) => checkLitFor a sp v
  | _, _ => .ok ()

/-- The call context the body check needs: the module's extern declarations
and the parameter ABI types of the body-carrying functions scanned so far. -/
structure KCallCtx where
  externs : List ExternSig
  sigs    : List (String × List Aty)

/-- The parameter ABI types of a direct callee name, from the extern table
first and then the already-scanned kernel functions. -/
def callParamAty? (ctx : KCallCtx) (name : String) : Option (List Aty) :=
  match ctx.externs.find? (fun s => s.name == name) with
  | some s => some s.params
  | none => (ctx.sigs.find? (fun p => p.1 == name)).map (fun p => p.2)

/-- Check literal arguments of a call against the callee's ABI parameter
types. Argument and parameter lists are zipped; an arity mismatch is left to
L5's resolver. -/
def checkCallArgs (ctx : KCallCtx) (env : List (String × KLocal)) (fuel : Nat) :
    List Aty → List Syntax.Expr → Except DenoteError Unit
  | [], _ => .ok ()
  | _, [] => .ok ()
  | a :: as_, arg :: args => do
      match literalOf? fuel arg with
      | some (sp, v) => checkLitFor a sp v
      | none => pure ()
      checkCallArgs ctx env fuel as_ args

/-- The ABI type of one kernel parameter, and its recorded `comptime` form.
The `comptime` marker is checked before its type is resolved. -/
def kernelParam (layouts : List String) (fnName : String) (p : Syntax.Param) :
    Except DenoteError (Option Aty × Option KComptimeParam × (String × KLocal)) :=
  match p with
  | .mk name ty sp isComptime =>
      if isComptime then
        match syntacticAty? ty with
        | some a => .ok (none, some ⟨fnName, name, a, sp⟩, (name, KLocal.comptime))
        | none => .error ⟨sp, .comptimeOutsideCore⟩
      else do
        let (a, _) ← eraseTy layouts ty
        pure (some a, none, (name, KLocal.typed a))

/-- Scan a parameter list: the runtime ABI types, the elided `comptime`
parameters, and the body-check environment. -/
def kernelParams (layouts : List String) (fnName : String) :
    List Syntax.Param →
      Except DenoteError (List Aty × List KComptimeParam × List (String × KLocal))
  | [] => .ok ([], [], [])
  | p :: ps => do
      let (a?, cp?, k) ← kernelParam layouts fnName p
      let (as_, cps, env) ← kernelParams layouts fnName ps
      pure ((a?.toList ++ as_), (cp?.toList ++ cps), (k :: env))

/-- The binding a `const`/`var` introduces for the body check, including the
range check of an explicitly typed literal initializer and the rejection of an
unannotated layout-pointer alias. -/
def letKLocal (layouts : List String) (fuel : Nat) (env : List (String × KLocal))
    (tyOpt : Option Syntax.Ty) (init : Syntax.Expr) : Except DenoteError KLocal :=
  match tyOpt with
  | some ty => do
      checkLitAtTy fuel ty init
      let (a, _) ← eraseTy layouts ty
      match a with
      | .layout _ _ => pure KLocal.tainted
      | _ =>
          if layoutTaint env fuel init then pure KLocal.tainted
          else pure (.typed a)
  | none =>
      if layoutTaint env fuel init then
        .error ⟨Syntax.Expr.span init,
          .unsupportedType "layout pointer requires an annotation"⟩
      else .ok KLocal.other

/-! ## The body check -/

mutual

/-- Check one expression: no runtime use of a `comptime` name, no layout
pointer access, and every `c_int`/`c_uint` literal introduced at its range. -/
def checkExpr (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (e : Syntax.Expr) : Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match e with
      | .intLit _ _ => .ok ()
      | .charLit _ _ => .ok ()
      | .stringLit _ _ => .ok ()
      | .boolLit _ _ => .ok ()
      | .nullLit _ => .ok ()
      | .undefinedLit _ => .ok ()
      | .ident sp name =>
          match lookupKLocal env name with
          | some .comptime => .error ⟨sp, .comptimeOutsideCore⟩
          | _ => .ok ()
      | .field _ recv _ => checkExpr layouts ctx n env recv
      | .deref sp x =>
          if layoutTaint env n x then
            .error ⟨sp, .unsupportedType "layout pointer access"⟩
          else checkExpr layouts ctx n env x
      | .index sp base idx =>
          if layoutTaint env n base then
            .error ⟨sp, .unsupportedType "layout pointer access"⟩
          else do
            checkExpr layouts ctx n env base
            checkExpr layouts ctx n env idx
      | .range _ base lo hi => do
          checkExpr layouts ctx n env base
          checkExpr layouts ctx n env lo
          checkExpr layouts ctx n env hi
      | .call sp callee args => do
          if args.toList.any (layoutTaint env n) then
            match callee with
            | .ident _ name =>
                if ctx.externs.any (fun s => s.name == name) then pure ()
                else throw (⟨sp, .unsupportedType
                  "layout pointer escapes to a modelled call"⟩ : DenoteError)
            | _ => throw (⟨sp, .unsupportedType
              "layout pointer escapes to a modelled call"⟩ : DenoteError)
          match callee with
          | .ident _ name =>
              match callParamAty? ctx name with
              | some ps => checkCallArgs ctx env n ps args.toList
              | none => pure ()
          | _ => pure ()
          checkExpr layouts ctx n env callee
          checkExprs layouts ctx n env args
      | .builtin _ b args => checkBuiltinArgs layouts ctx n env b args
      | .structLit _ _ fields => checkFieldInits layouts ctx n env fields
      | .anonStruct _ _ _ => .ok ()
      | .unary sp op x => do
          match op with
          | .deref =>
              if layoutTaint env n x then
                throw (⟨sp, .unsupportedType
                  "layout pointer access"⟩ : DenoteError)
              else pure ()
          | _ => pure ()
          checkExpr layouts ctx n env x
      | .bin sp op a b => do
          match op with
          | .add | .sub =>
              if layoutTaint env n a then
                throw (⟨sp, .unsupportedType "layout pointer access"⟩ : DenoteError)
              else pure ()
          | _ => pure ()
          checkExpr layouts ctx n env a
          checkExpr layouts ctx n env b
      | .ifExpr _ cond thenE elseE => do
          checkExpr layouts ctx n env cond
          checkExpr layouts ctx n env thenE
          checkExpr layouts ctx n env elseE
      | .comptimeExpr _ x => checkExpr layouts ctx n env x
      | .switchExpr sp _ _ _ =>
          .error ⟨sp, .unsupportedExpr "switch expression"⟩
      | .retExpr sp _ =>
          .error ⟨sp, .unsupportedExpr "return expression"⟩
      | .orelseExpr sp _ _ =>
          .error ⟨sp, .unsupportedExpr "orelse"⟩
      | .tryExpr sp _ =>
          .error ⟨sp, .unsupportedExpr "try"⟩
      | .catchBlock sp _ _ _ =>
          .error ⟨sp, .unsupportedExpr "catch"⟩
      | .catchExpr sp _ _ _ =>
          .error ⟨sp, .unsupportedExpr "catch"⟩

/-- Check every expression of an argument array. -/
def checkExprs (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (es : Array Syntax.Expr) : Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 => checkExprList layouts ctx n env es.toList

/-- Check every expression of an argument list. -/
def checkExprList (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (es : List Syntax.Expr) : Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match es with
      | [] => .ok ()
      | x :: xs => do
          checkExpr layouts ctx n env x
          checkExprList layouts ctx n env xs

/-- Check every field initializer of a struct literal. -/
def checkFieldInits (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (fs : Array Syntax.FieldInit) :
    Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 => checkFieldInitList layouts ctx n env fs.toList

/-- Check every field initializer of a list. -/
def checkFieldInitList (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (fs : List Syntax.FieldInit) :
    Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match fs with
      | [] => .ok ()
      | f :: rest =>
          match f with
          | .mk _ _ v _ => do
              checkExpr layouts ctx n env v
              checkFieldInitList layouts ctx n env rest

/-- Check the argument shape of a builtin: `@as` introduces a range-checked
`c_int`/`c_uint` literal, every nested expression is checked. -/
def checkBuiltinArgs (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (b : Syntax.Builtin) (args : Syntax.BuiltinArgs) :
    Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match args with
      | .exprs es => checkExprs layouts ctx n env es
      | .asArg ty x => do
          if b == .asCast then checkLitAtTy n ty x else pure ()
          checkExpr layouts ctx n env x
      | .sizeOf _ => .ok ()
      | .offsetOf _ _ => .ok ()
      | .importPath _ => .ok ()

/-- Check an assignment target: no runtime use of a `comptime` name, and no
layout-pointer access. -/
def checkLValue (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (env : List (String × KLocal)) (lv : Syntax.LValue) : Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match lv with
      | .ident sp name =>
          match lookupKLocal env name with
          | some .comptime => .error ⟨sp, .comptimeOutsideCore⟩
          | _ => .ok ()
      | .field _ base _ => checkLValue layouts ctx n env base
      | .deref sp base => do
          match base with
          | .ident _ nm =>
              if layoutLocal? env nm then
                throw (⟨sp, .unsupportedType "layout pointer access"⟩ : DenoteError)
              else pure ()
          | _ => pure ()
          checkLValue layouts ctx n env base
      | .derefExpr sp _ =>
          throw (⟨sp, .unsupportedStmt "expression dereference assignment"⟩ :
            DenoteError)
      | .indexExpr sp _ _ =>
          throw (⟨sp, .unsupportedStmt "expression index assignment"⟩ :
            DenoteError)
      | .index sp base idx => do
          match base with
          | .ident _ nm =>
              if layoutLocal? env nm then
                throw (⟨sp, .unsupportedType "layout pointer access"⟩ : DenoteError)
              else pure ()
          | _ => pure ()
          checkLValue layouts ctx n env base
          checkExpr layouts ctx n env idx

/-- Check a statement list in order, extending the environment with each
binding. -/
def checkStmts (layouts : List String) (ctx : KCallCtx) (retAty : Aty) (fuel : Nat)
    (env : List (String × KLocal)) (ss : List Syntax.Stmt) : Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match ss with
      | [] => .ok ()
      | s :: rest =>
          match s with
          | .letConst _ name tyOpt init => do
              checkExpr layouts ctx n env init
              let k ← letKLocal layouts n env tyOpt init
              checkStmts layouts ctx retAty n ((name, k) :: env) rest
          | .letVar _ name tyOpt init => do
              checkExpr layouts ctx n env init
              let k ← letKLocal layouts n env tyOpt init
              checkStmts layouts ctx retAty n ((name, k) :: env) rest
          | .assign sp lhs _ value => do
              checkLValue layouts ctx n env lhs
              checkExpr layouts ctx n env value
              if layoutTaint env n value then
                throw (⟨sp, .unsupportedType
                  "layout pointer escapes through assignment"⟩ : DenoteError)
              else pure ()
              match lhs with
              | .ident _ name =>
                  match lookupKLocal env name with
                  | some (.typed a) =>
                      match literalOf? n value with
                      | some (lsp, v) => checkLitFor a lsp v
                      | none => pure ()
                  | _ => pure ()
              | _ => pure ()
              checkStmts layouts ctx retAty n env rest
          | .discard _ value => do
              checkExpr layouts ctx n env value
              checkStmts layouts ctx retAty n env rest
          | .exprStmt _ e => do
              checkExpr layouts ctx n env e
              checkStmts layouts ctx retAty n env rest
          | .ifThen _ cond thenB elseB => do
              checkExpr layouts ctx n env cond
              checkBranch layouts ctx retAty n env thenB
              match elseB with
              | some b => checkBranch layouts ctx retAty n env b
              | none => pure ()
              checkStmts layouts ctx retAty n env rest
          | .whileLoop _ cond bodyB cont => do
              checkExpr layouts ctx n env cond
              checkBranch layouts ctx retAty n env bodyB
              match cont with
              | some c => checkStmts layouts ctx retAty n env [c]
              | none => pure ()
              checkStmts layouts ctx retAty n env rest
          | .ret _ value => do
              match value with
              | some e =>
                  match literalOf? n e with
                  | some (lsp, v) => checkLitFor retAty lsp v
                  | none => pure ()
                  checkExpr layouts ctx n env e
              | none => pure ()
              checkStmts layouts ctx retAty n env rest
          | .nestedBlock b => do
              checkBranch layouts ctx retAty n env (.block b)
              checkStmts layouts ctx retAty n env rest
          | .continueStmt sp => throw ⟨sp, .unsupportedStmt "continue"⟩
          | .breakStmt sp => throw ⟨sp, .unsupportedStmt "break"⟩
          | .switchStmt sp _ _ _ => throw ⟨sp, .unsupportedStmt "switch"⟩
          | .sliceFor sp _ _ _ => throw ⟨sp, .unsupportedStmt "slice for-loop"⟩
          | .inlineFor sp _ _ _ _ => throw ⟨sp, .unsupportedStmt "inline for-loop"⟩
          | .deferStmt sp _ => throw ⟨sp, .unsupportedStmt "defer"⟩
          | .errdeferStmt sp _ => throw ⟨sp, .unsupportedStmt "errdefer"⟩
          | .ifOptThen sp _ _ _ _ =>
              throw ⟨sp, .unsupportedStmt "optional if capture"⟩

/-- Check a control-flow branch. -/
def checkBranch (layouts : List String) (ctx : KCallCtx) (retAty : Aty) (fuel : Nat)
    (env : List (String × KLocal)) (br : Syntax.Branch) : Except DenoteError Unit :=
  match fuel with
  | 0 => .ok ()
  | n + 1 =>
      match br with
      | .block b => checkStmts layouts ctx retAty n env b.stmts.toList
      | .stmt s => checkStmts layouts ctx retAty n env [s]

end

/-- Scan one body-carrying function's kernel signature and check its body. -/
def kernelSig (layouts : List String) (ctx : KCallCtx) (fuel : Nat)
    (f : Syntax.FnDecl) :
    Except DenoteError
      (KFuncSig × List KComptimeParam × List (String × KLocal)) :=
  match f with
  | .mk name params retTy body _ _ _ _ sp =>
      match body with
      | none => .error ⟨sp, .unsupportedItem "function with no body"⟩
      | some b => do
          let (atys, cps, env) ← kernelParams layouts name params.toList
          let (ret, _) ← eraseTy layouts retTy
          match ret with
          | .cInt => pure ()
          | .cUInt => pure ()
          | .prim t =>
              if t.isUnsigned then pure ()
              else throw (⟨Syntax.Ty.span retTy, .unsupportedType
                "kernel function result"⟩ : DenoteError)
          | .layout _ _ =>
              throw (⟨Syntax.Ty.span retTy, .unsupportedType
                "kernel function result"⟩ : DenoteError)
          checkStmts layouts ctx ret (fuel * 3 + 16) env b.stmts.toList
          pure (⟨name, atys, ret⟩, cps, env)

/-- Scan every non-extern body-carrying function in source order, accumulating
each scanned function's parameter ABI types so a later body can range-check a
literal argument to it. The accumulator holds only earlier functions, so a
forward or unknown callee gets no parameter list and no range check. -/
def scanKernelFunctions (layouts : List String) (externs : List ExternSig) (fuel : Nat) :
    List Syntax.Item → List (String × List Aty) →
      Except DenoteError (List (KFuncSig × List KComptimeParam))
  | [], _ => .ok []
  | it :: rest, acc =>
      match it with
      | .fnItem f =>
          match f with
          | .mk _ _ _ body _ _ isExtern _ _ =>
              if isExtern then scanKernelFunctions layouts externs fuel rest acc
              else
                match body with
                | none => scanKernelFunctions layouts externs fuel rest acc
                | some _ => do
                    let (sig, cps, _) ← kernelSig layouts ⟨externs, acc⟩ fuel f
                    let fns ← scanKernelFunctions layouts externs fuel rest
                      (acc ++ [(sig.name, sig.params)])
                    pure ((sig, cps) :: fns)
      | _ => scanKernelFunctions layouts externs fuel rest acc

/-- Flatten the recorded `comptime` parameters in source order. -/
def collectComptime :
    List (KFuncSig × List KComptimeParam) → List KComptimeParam
  | [] => []
  | (_, cps) :: rest => cps ++ collectComptime rest

/-! ## The rewrite to the L5-admissible surface -/

/-- Rewrite an optional type annotation. -/
def rewriteTyOpt (layouts : List String) :
    Option Syntax.Ty → Except DenoteError (Option Syntax.Ty)
  | none => .ok none
  | some ty => do
      let ty' ← rewriteTy layouts ty
      pure (some ty')

mutual

/-- Rewrite one expression's type annotations. -/
def rewriteExpr (layouts : List String) (fuel : Nat) (e : Syntax.Expr) :
    Except DenoteError Syntax.Expr :=
  match fuel with
  | 0 => .ok e
  | n + 1 =>
      match e with
      | .intLit _ _ => .ok e
      | .charLit _ _ => .ok e
      | .stringLit _ _ => .ok e
      | .boolLit _ _ => .ok e
      | .nullLit _ => .ok e
      | .undefinedLit _ => .ok e
      | .ident _ _ => .ok e
      | .field sp recv name => do
          let recv' ← rewriteExpr layouts n recv
          pure (.field sp recv' name)
      | .deref sp x => do
          let x' ← rewriteExpr layouts n x
          pure (.deref sp x')
      | .index sp base idx => do
          let base' ← rewriteExpr layouts n base
          let idx' ← rewriteExpr layouts n idx
          pure (.index sp base' idx')
      | .range sp base lo hi => do
          let base' ← rewriteExpr layouts n base
          let lo' ← rewriteExpr layouts n lo
          let hi' ← rewriteExpr layouts n hi
          pure (.range sp base' lo' hi')
      | .call sp callee args => do
          let callee' ← rewriteExpr layouts n callee
          let args' ← rewriteExprs layouts n args
          pure (.call sp callee' args')
      | .builtin sp b args => do
          let args' ← rewriteBuiltinArgs layouts n args
          pure (.builtin sp b args')
      | .structLit sp ty fields => do
          let fields' ← rewriteFieldInits layouts n fields
          pure (.structLit sp ty fields')
      | .anonStruct _ _ _ => .ok e
      | .unary sp op x => do
          let x' ← rewriteExpr layouts n x
          pure (.unary sp op x')
      | .bin sp op a b => do
          let a' ← rewriteExpr layouts n a
          let b' ← rewriteExpr layouts n b
          pure (.bin sp op a' b')
      | .ifExpr sp c t f => do
          let c' ← rewriteExpr layouts n c
          let t' ← rewriteExpr layouts n t
          let f' ← rewriteExpr layouts n f
          pure (.ifExpr sp c' t' f')
      | .comptimeExpr sp x => do
          let x' ← rewriteExpr layouts n x
          pure (.comptimeExpr sp x')
      | .switchExpr sp _ _ _ =>
          .error ⟨sp, .unsupportedExpr "switch expression"⟩
      | .retExpr sp _ =>
          .error ⟨sp, .unsupportedExpr "return expression"⟩
      | .orelseExpr sp _ _ =>
          .error ⟨sp, .unsupportedExpr "orelse"⟩
      | .tryExpr sp _ =>
          .error ⟨sp, .unsupportedExpr "try"⟩
      | .catchBlock sp _ _ _ =>
          .error ⟨sp, .unsupportedExpr "catch"⟩
      | .catchExpr sp _ _ _ =>
          .error ⟨sp, .unsupportedExpr "catch"⟩

/-- Rewrite every expression of an array. -/
def rewriteExprs (layouts : List String) (fuel : Nat) (es : Array Syntax.Expr) :
    Except DenoteError (Array Syntax.Expr) :=
  match fuel with
  | 0 => .ok es
  | n + 1 => do
      let l ← rewriteExprList layouts n es.toList
      pure l.toArray

/-- Rewrite every expression of a list. -/
def rewriteExprList (layouts : List String) (fuel : Nat) (es : List Syntax.Expr) :
    Except DenoteError (List Syntax.Expr) :=
  match fuel with
  | 0 => .ok es
  | n + 1 =>
      match es with
      | [] => .ok []
      | x :: xs => do
          let x' ← rewriteExpr layouts n x
          let xs' ← rewriteExprList layouts n xs
          pure (x' :: xs')

/-- Rewrite the type of a builtin argument. -/
def rewriteBuiltinArgs (layouts : List String) (fuel : Nat)
    (args : Syntax.BuiltinArgs) : Except DenoteError Syntax.BuiltinArgs :=
  match fuel with
  | 0 => .ok args
  | n + 1 =>
      match args with
      | .exprs es => do
          let es' ← rewriteExprs layouts n es
          pure (.exprs es')
      | .asArg ty x => do
          let ty' ← rewriteTy layouts ty
          let x' ← rewriteExpr layouts n x
          pure (.asArg ty' x')
      | _ => .ok args

/-- Rewrite every field initializer of an array. -/
def rewriteFieldInits (layouts : List String) (fuel : Nat)
    (fs : Array Syntax.FieldInit) : Except DenoteError (Array Syntax.FieldInit) :=
  match fuel with
  | 0 => .ok fs
  | n + 1 => do
      let l ← rewriteFieldInitList layouts n fs.toList
      pure l.toArray

/-- Rewrite every field initializer of a list. -/
def rewriteFieldInitList (layouts : List String) (fuel : Nat)
    (fs : List Syntax.FieldInit) : Except DenoteError (List Syntax.FieldInit) :=
  match fuel with
  | 0 => .ok fs
  | n + 1 =>
      match fs with
      | [] => .ok []
      | f :: rest =>
          match f with
          | .mk name nsp v sp => do
              let v' ← rewriteExpr layouts n v
              let rest' ← rewriteFieldInitList layouts n rest
              pure (.mk name nsp v' sp :: rest')

end

mutual

/-- Rewrite one statement's type annotations and expressions. -/
def rewriteStmt (layouts : List String) (fuel : Nat) (s : Syntax.Stmt) :
    Except DenoteError Syntax.Stmt :=
  match fuel with
  | 0 => .ok s
  | n + 1 =>
      match s with
      | .letConst sp name tyOpt init => do
          let init' ← rewriteExpr layouts n init
          let tyOpt' ← rewriteTyOpt layouts tyOpt
          pure (.letConst sp name tyOpt' init')
      | .letVar sp name tyOpt init => do
          let init' ← rewriteExpr layouts n init
          let tyOpt' ← rewriteTyOpt layouts tyOpt
          pure (.letVar sp name tyOpt' init')
      | .assign sp lhs op value => do
          let lhs' ← rewriteLValue layouts n lhs
          let value' ← rewriteExpr layouts n value
          pure (.assign sp lhs' op value')
      | .discard sp value => do
          let value' ← rewriteExpr layouts n value
          pure (.discard sp value')
      | .exprStmt sp e => do
          let e' ← rewriteExpr layouts n e
          pure (.exprStmt sp e')
      | .ifThen sp cond thenB elseB => do
          let cond' ← rewriteExpr layouts n cond
          let thenB' ← rewriteBranch layouts n thenB
          let elseB' ←
            match elseB with
            | some b => do
                let b' ← rewriteBranch layouts n b
                pure (some b')
            | none => pure none
          pure (.ifThen sp cond' thenB' elseB')
      | .whileLoop sp cond bodyB cont => do
          let cond' ← rewriteExpr layouts n cond
          let bodyB' ← rewriteBranch layouts n bodyB
          let cont' ←
            match cont with
            | some c => do
                let c' ← rewriteStmt layouts n c
                pure (some c')
            | none => pure none
          pure (.whileLoop sp cond' bodyB' cont')
      | .ret sp value => do
          let value' ←
            match value with
            | some e => do
                let e' ← rewriteExpr layouts n e
                pure (some e')
            | none => pure none
          pure (.ret sp value')
      | .nestedBlock b => do
          let b' ← rewriteBlock layouts n b
          pure (.nestedBlock b')
      | .continueStmt sp => .error ⟨sp, .unsupportedStmt "continue"⟩
      | .breakStmt sp => .error ⟨sp, .unsupportedStmt "break"⟩
      | .switchStmt sp _ _ _ => .error ⟨sp, .unsupportedStmt "switch"⟩
      | .sliceFor sp _ _ _ => .error ⟨sp, .unsupportedStmt "slice for-loop"⟩
      | .inlineFor sp _ _ _ _ => .error ⟨sp, .unsupportedStmt "inline for-loop"⟩
      | .deferStmt sp _ => .error ⟨sp, .unsupportedStmt "defer"⟩
      | .errdeferStmt sp _ => .error ⟨sp, .unsupportedStmt "errdefer"⟩
      | .ifOptThen sp _ _ _ _ =>
          .error ⟨sp, .unsupportedStmt "optional if capture"⟩

/-- Rewrite a statement list. -/
def rewriteStmts (layouts : List String) (fuel : Nat) (ss : List Syntax.Stmt) :
    Except DenoteError (List Syntax.Stmt) :=
  match fuel with
  | 0 => .ok ss
  | n + 1 =>
      match ss with
      | [] => .ok []
      | s :: rest => do
          let s' ← rewriteStmt layouts n s
          let rest' ← rewriteStmts layouts n rest
          pure (s' :: rest')

/-- Rewrite a block. -/
def rewriteBlock (layouts : List String) (fuel : Nat) (b : Syntax.Block) :
    Except DenoteError Syntax.Block :=
  match fuel with
  | 0 => .ok b
  | n + 1 =>
      match b with
      | .mk ss sp => do
          let ss' ← rewriteStmts layouts n ss.toList
          pure (.mk ss'.toArray sp)

/-- Rewrite a control-flow branch. -/
def rewriteBranch (layouts : List String) (fuel : Nat) (br : Syntax.Branch) :
    Except DenoteError Syntax.Branch :=
  match fuel with
  | 0 => .ok br
  | n + 1 =>
      match br with
      | .block b => do
          let b' ← rewriteBlock layouts n b
          pure (.block b')
      | .stmt s => do
          let s' ← rewriteStmt layouts n s
          pure (.stmt s')

/-- Rewrite an assignment target's expressions. -/
def rewriteLValue (layouts : List String) (fuel : Nat) (lv : Syntax.LValue) :
    Except DenoteError Syntax.LValue :=
  match fuel with
  | 0 => .ok lv
  | n + 1 =>
      match lv with
      | .ident _ _ => .ok lv
      | .field sp base name => do
          let base' ← rewriteLValue layouts n base
          pure (.field sp base' name)
      | .deref sp base => do
          let base' ← rewriteLValue layouts n base
          pure (.deref sp base')
      | .derefExpr sp e => do
          let e' ← rewriteExpr layouts n e
          pure (.derefExpr sp e')
      | .index sp base idx => do
          let base' ← rewriteLValue layouts n base
          let idx' ← rewriteExpr layouts n idx
          pure (.index sp base' idx')
      | .indexExpr sp base idx => do
          let base' ← rewriteExpr layouts n base
          let idx' ← rewriteExpr layouts n idx
          pure (.indexExpr sp base' idx')

end

/-- Rewrite a parameter list, dropping `comptime` parameters. -/
def rewriteParams (layouts : List String) :
    List Syntax.Param → Except DenoteError (List Syntax.Param)
  | [] => .ok []
  | p :: ps =>
      match p with
      | .mk name ty sp isComptime =>
          if isComptime then rewriteParams layouts ps
          else do
            let ty' ← rewriteTy layouts ty
            let ps' ← rewriteParams layouts ps
            pure (.mk name ty' sp false :: ps')

/-- Rewrite one function declaration: erase its signature types, drop its
`comptime` parameters, and rewrite its body. -/
def rewriteFn (layouts : List String) (fuel : Nat) (f : Syntax.FnDecl) :
    Except DenoteError Syntax.FnDecl :=
  match f with
  | .mk name params retTy body isPub isInline isExtern callconv sp => do
      let params' ← rewriteParams layouts params.toList
      let retTy' ← rewriteTy layouts retTy
      match body with
      | none =>
          pure (.mk name params'.toArray retTy' none isPub isInline isExtern callconv sp)
      | some b => do
          let b' ← rewriteBlock layouts (fuel * 3 + 16) b
          pure (.mk name params'.toArray retTy' (some b') isPub isInline isExtern callconv sp)

/-- The body-carrying stub for an extern declaration: the erased parameter and
result types, and a body returning zero. It is prepended so that a
statement-root call to the extern resolves as a call to an earlier function. -/
def stubOf (layouts : List String) (f : Syntax.FnDecl) : Except DenoteError Syntax.Item :=
  match f with
  | .mk name params retTy _ _ _ true _ sp => do
      let ps ← rewriteParams layouts params.toList
      let rt ← rewriteTy layouts retTy
      let body : Syntax.Block := .mk #[.ret sp (some (.intLit sp 0))] sp
      pure (.fnItem (.mk name ps.toArray rt (some body) false false false none sp))
  | _ => .error ⟨Syntax.FnDecl.span f, .unsupportedItem "extern declaration"⟩

/-- The stubs for every extern declaration, in source order. -/
def stubsOf (layouts : List String) :
    List Syntax.Item → Except DenoteError (List Syntax.Item)
  | [] => .ok []
  | it :: rest =>
      match it with
      | .fnItem f =>
          match f with
          | .mk _ _ _ _ _ _ true _ _ => do
              let s ← stubOf layouts f
              let ss ← stubsOf layouts rest
              pure (s :: ss)
          | _ => stubsOf layouts rest
      | _ => stubsOf layouts rest

/-- Rewrite one item. -/
def rewriteItem (layouts : List String) (fuel : Nat) :
    Syntax.Item → Except DenoteError Syntax.Item
  | .fnItem f => do
      let f' ← rewriteFn layouts fuel f
      pure (.fnItem f')
  | it => .ok it

/-- Rewrite every item. -/
def rewriteItems (layouts : List String) (fuel : Nat) :
    List Syntax.Item → Except DenoteError (List Syntax.Item)
  | [] => .ok []
  | it :: rest => do
      let it' ← rewriteItem layouts fuel it
      let rest' ← rewriteItems layouts fuel rest
      pure (it' :: rest')

/-- Rewrite a module's items to the L5-admissible surface: prepend the extern
stubs, keep the extern items, drop `comptime` parameters, and erase types. -/
def rewriteModule (layouts : List String) (fuel : Nat) (items : List Syntax.Item) :
    Except DenoteError (List Syntax.Item) := do
  let stubs ← stubsOf layouts items
  let items' ← rewriteItems layouts fuel items
  pure (stubs ++ items')

/-! ## The kernel denotation -/

/-- A denoted kernel module: the extended denotation of the rewritten module,
the entry's kernel signature, the recorded extern signatures, the elided
`comptime` parameters, and the declared layout names. -/
structure KDenotation where
  den : Denotation
  entrySig : Option KFuncSig
  externs : List ExternSig
  comptime : List KComptimeParam
  layouts : List String

namespace KDenotation

/-- The recorded surface body of the entry. -/
def surface (d : KDenotation) : Option SStmt := d.den.surface

/-- The recorded extended core entry. -/
def entry (d : KDenotation) : Option EFunc := d.den.entry

end KDenotation

/-- Run the static checks and the rewrite, returning the rewritten item list
and the recorded tables. -/
def denoteKernelPre (m : Syntax.Module) :
    Except DenoteError
      (List Syntax.Item × List ExternSig ×
        List (KFuncSig × List KComptimeParam) × List String) := do
  let items := m.items.toList
  let layouts := layoutNames items
  let fuel := m.span.stop
  scanKernelItems items
  let externs ← scanKernelExterns layouts items
  let sigs ← scanKernelFunctions layouts externs fuel items []
  if sigs.isEmpty && !externs.isEmpty then
    throw (⟨m.span, .unsupportedItem "module has no body-carrying function"⟩ :
      DenoteError)
  let items' ← rewriteModule layouts fuel items
  pure (items', externs, sigs, layouts)

/-- The total kernel denotation: the static checks, the rewrite, and the
extended denotation of the rewritten module. -/
def denoteKernel (m : Syntax.Module) : Except DenoteError KDenotation :=
  match denoteKernelPre m with
  | .error e => .error e
  | .ok (items', externs, sigs, layouts) =>
      match Zjson.JsonSurface.DenoteExt.denote
          { m with items := items'.toArray } with
      | .error e => .error e
      | .ok den =>
          .ok { den := den
                entrySig := sigs.getLast?.map (fun s => s.1)
                externs := externs
                comptime := collectComptime sigs
                layouts := layouts }

/-- A denoting module's recorded `KDenotation` holds the extended denotation of
some rewritten module. -/
theorem denoteKernel_den {m : Syntax.Module} {d : KDenotation}
    (h : denoteKernel m = .ok d) :
    ∃ m' : Syntax.Module, Zjson.JsonSurface.DenoteExt.denote m' = .ok d.den := by
  unfold denoteKernel at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨_, by assumption⟩

end Zjson.JsonSurface.DenoteKernel
