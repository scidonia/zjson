/-
Resolution of the measured fragment's syntax AST into the resolved surface IR,
together with the declaration tables a denoted module records.

Resolution is total and pure. Names become fresh `LocalId`s in the same
numbering the core entry uses, types and literals are checked with the
elaborator's pure helpers, and unsupported forms are rejected at the span of
the failing construct. The declaration tables are surface syntax only; their
initializer scan records layout operands and calls without executing them.
-/

import Zjson.JsonSurface.Syntax.Ast
import Zjson.JsonSurface.Denote.IR
import Zjson.JsonSurface.Denote.Error
import Zjson.Surface.Ast
import Zjson.Elab.Basic

namespace Zjson.JsonSurface.Denote

open Zjson.Surface (Span)

/-! ## Declaration tables -/

/-- An extern function's declaration: its name, parameter list, result type,
and source span. It carries surface syntax only and no executable command. -/
structure ExternDecl where
  name   : String
  params : Array Syntax.Param
  retTy  : Syntax.Ty
  span   : Span
deriving Repr, BEq

/-- A top-level constant declaration: its name, optional annotation, recorded
initializer, and source span. The initializer is declaration data and is never
executed. -/
structure ConstDecl where
  name : String
  ty   : Option Syntax.Ty
  init : Syntax.Expr
  span : Span
deriving Repr, BEq

/-- Which layout builtin a recorded constant names. -/
inductive LayoutKind where
  | sizeOf
  | offsetOf
deriving Repr, BEq

/-- A layout constant recognized among the top-level constants. The operand
shape is recorded; the target-dependent numeric value is deliberately not
computed. -/
structure LayoutDecl where
  constName : String
  kind      : LayoutKind
  operandTy : Syntax.Ty
  field     : Option String
  span      : Span
deriving Repr, BEq

/-- The callee of a recorded call: a plain identifier or a compound
expression. -/
inductive CalleeShape where
  | name (n : String)
  | compound
deriving Repr, BEq

/-- A call found in a top-level constant initializer. `resultTy` is the
enclosing constant's annotated type when the call is that initializer's root
expression and `none` otherwise; no expected-type propagation is modelled. -/
structure CallDecl where
  callee   : CalleeShape
  argCount : Nat
  resultTy : Option Syntax.Ty
  span     : Span
deriving Repr, BEq

/-- The declaration tables a denoted module records. -/
structure Tables where
  externs : List ExternDecl := []
  consts  : List ConstDecl := []
  layouts : List LayoutDecl := []
  calls   : List CallDecl := []

/-- The accumulated result of scanning a module's items. `func` is the one
body-carrying function, if the module has one. -/
structure ScanState where
  tables : Tables := {}
  func   : Option Syntax.FnDecl := none

/-! ## Errors -/

/-- A resolver rejection carrying an elaboration-style kind. -/
def elabError (sp : Span) (k : Zjson.Elab.ElabErrorKind) : DenoteError :=
  ⟨sp, .elaboration k⟩

/-- Convert an elaborator rejection into a denotation rejection. -/
def ofElabError (e : Zjson.Elab.ElabError) : DenoteError :=
  ⟨⟨e.span.start, e.span.stop⟩, .elaboration e.kind⟩

/-! ## Types -/

/-- Translate one surface type to an admitted surface type. A width spelling
carries its own constructor (`int`); a word spelling is a `prim`. The only
admitted slice element is `u8`. -/
def toSurfaceTy (t : Syntax.Ty) : Except DenoteError Surface.Ty :=
  match t with
  | .prim sp n =>
      match n with
      | "bool" => .ok (.bool sp)
      | "u8" => .ok (.u8 sp)
      | "u32" => .ok (.u32 sp)
      | "u64" => .ok (.u64 sp)
      | "usize" => .ok (.usize sp)
      | _ => .error ⟨sp, .unsupportedType n⟩
  | .int sp signed bits =>
      if signed then .error ⟨sp, .unsupportedType "signed integer"⟩
      else
        match bits with
        | 8 => .ok (.u8 sp)
        | 32 => .ok (.u32 sp)
        | 64 => .ok (.u64 sp)
        | _ => .error ⟨sp, .unsupportedType s!"unsigned {bits}-bit integer"⟩
  | .slice sp isConst elem =>
      match elem with
      | .int _ false 8 => .ok (.slice sp isConst (.u8 (Syntax.Ty.span elem)))
      | .prim _ "u8" => .ok (.slice sp isConst (.u8 (Syntax.Ty.span elem)))
      | _ => .error ⟨sp, .unsupportedType "non-u8 slice element"⟩
  | .array sp _ _ => .error ⟨sp, .unsupportedType "array"⟩
  | .manyPtr sp _ _ => .error ⟨sp, .unsupportedType "many-item pointer"⟩
  | .ptr sp _ _ _ => .error ⟨sp, .unsupportedType "pointer"⟩
  | .vector sp _ _ => .error ⟨sp, .unsupportedType "vector"⟩
  | .optional sp _ => .error ⟨sp, .unsupportedType "optional"⟩
  | .errorUnion sp _ _ => .error ⟨sp, .unsupportedType "error union"⟩

/-- Resolve a surface type to its core type through the elaborator's pure type
image. -/
def resolveTy (t : Syntax.Ty) : Except DenoteError Zjson.Core.Ty :=
  match toSurfaceTy t with
  | .error e => .error e
  | .ok t' => .ok (Zjson.Elab.elabTy t')

/-! ## Resolution state -/

/-- Resolution state: the name environment, innermost first, and the fresh
identifier counter, which is global to the function. -/
structure RCtx where
  env  : List (String × Zjson.Core.LocalDecl) := []
  next : Nat := 0

/-- The resolution monad: a rejection at its span, or a value and the advanced
state. -/
abbrev RM (α : Type) := StateT RCtx (Except DenoteError) α

/-- Lift a pure rejection result into the resolution monad. -/
def liftExceptD {α : Type} (x : Except DenoteError α) : RM α :=
  fun s =>
    match x with
    | .ok a => .ok (a, s)
    | .error e => .error e

/-- Allocate a fresh identifier for a binding and record it in the
environment, returning the declaration. -/
def freshS (name : String) (ty : Zjson.Core.Ty) (m : Zjson.Core.Mutability) :
    RM Zjson.Core.LocalDecl := do
  let s ← get
  let d : Zjson.Core.LocalDecl := ⟨s.next, ty, m⟩
  set { s with env := (name, d) :: s.env, next := s.next + 1 }
  pure d

/-- Check a binding name against the reserved set and the current environment,
converting the elaborator's rejection when one applies. -/
def checkBindingD (sp : Span) (name : String)
    (env : List (String × Zjson.Core.LocalDecl)) : Option DenoteError :=
  match Zjson.Elab.checkBinding sp name env with
  | some e => some (ofElabError e)
  | none => none

/-! ## Literals and coercions -/

/-- Resolve an integer literal directly at its expected type, reusing the
elaborator's width and range checks. -/
def litS (sp : Span) (expected : Option Zjson.Core.Ty) (v : Nat) :
    Except DenoteError SExpr :=
  match Zjson.Elab.elabLit sp expected v with
  | .ok (.u8Lit _ v) => .ok (.u8Lit sp v)
  | .ok (.u32Lit _ v) => .ok (.u32Lit sp v)
  | .ok (.u64Lit _ v) => .ok (.u64Lit sp v)
  | .ok (.usizeLit _ v) => .ok (.usizeLit sp v)
  | .ok _ => .error ⟨sp, .unsupportedLiteral "literal"⟩
  | .error e => .error (ofElabError e)

/-- Coerce a resolved expression to a target type: the identity at a matching
type, an admitted coercion node at a coercible pair, and a rejection
otherwise. -/
def coerceS (site : Span) (target : Zjson.Core.Ty) (e : SExpr) :
    Except DenoteError SExpr :=
  if e.ty == target then .ok e
  else
    match Zjson.Elab.coercion? e.ty target with
    | some c => .ok (.coerce site c e)
    | none => .error (elabError site (.coercionRejected e.ty target))

/-- The span an expected-type coercion is attributed to. -/
def siteSpanS (sp : Span) (site : Option Span) : Span := site.getD sp

/-- Whether an expression is an integer literal. -/
def isIntLitS : Syntax.Expr → Bool
  | .intLit _ _ => true
  | _ => false

/-- The span and value of an integer literal, when the expression is one. -/
def intLitS? : Syntax.Expr → Option (Span × Nat)
  | .intLit sp v => some (sp, v)
  | _ => none

private theorem sizeOf_toList {α : Type} [SizeOf α] (a : Array α) :
    sizeOf a = 1 + sizeOf a.toList := rfl

/-- The single expression of a one-element argument array, with the proof that
it is smaller than the array. -/
private def singleArg? (es : Array Syntax.Expr) :
    Option { x : Syntax.Expr // sizeOf x < sizeOf es.toList } :=
  match h : es.toList with
  | [x] =>
      some ⟨x, by
        simp
        omega⟩
  | _ => none

/-- An assignment target after resolution: a local to assign, or a slice base
and index to store through. -/
inductive LvPlanS where
  | local (id : Zjson.Core.LocalId) (ty : Zjson.Core.Ty)
  | store (base idx : SExpr)

/-! ## Expressions, statements, and blocks -/

mutual

  /-- Resolve an expression at an expected type. `site` is the span of the
  node's expected-type coercion, `none` meaning the node's own span. -/
  def resolveExpr (expected : Option Zjson.Core.Ty) (site : Option Span)
      (e : Syntax.Expr) : RM SExpr :=
    match e with
    | .intLit sp v => liftExceptD (litS sp expected v)
    | .charLit sp _ => throw ⟨sp, .unsupportedLiteral "character literal"⟩
    | .stringLit sp _ => throw ⟨sp, .unsupportedLiteral "string literal"⟩
    | .boolLit sp b =>
        let node : SExpr := .boolLit sp b
        match expected with
        | none => pure node
        | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
    | .nullLit sp => throw ⟨sp, .unsupportedExpr "null"⟩
    | .undefinedLit sp => throw ⟨sp, .unsupportedExpr "undefined"⟩
    | .ident sp name => do
        let ctx ← get
        match Zjson.Elab.lookupName ctx.env name with
        | none => throw (elabError sp (.unboundName name))
        | some d =>
            let node : SExpr := .local sp d.id d.ty
            match expected with
            | none => pure node
            | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
    | .field sp _ _ => throw ⟨sp, .unsupportedExpr "field access"⟩
    | .deref sp _ => throw ⟨sp, .unsupportedExpr "dereference"⟩
    | .index sp s idx => do
        let s' ← resolveExpr none none s
        if !(Zjson.Core.Ty.wf .slice s'.ty) then
          throw (elabError (Syntax.Expr.span s) (.operandNotAdmitted .slice s'.ty))
        else do
          let i' ← resolveExpr (some .usize) none idx
          let node : SExpr := .loadByte sp s' i'
          match expected with
          | none => pure node
          | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
    | .range sp base lo hi => do
        let s' ← resolveExpr none none base
        if !(Zjson.Core.Ty.wf .slice s'.ty) then
          throw (elabError (Syntax.Expr.span base) (.operandNotAdmitted .slice s'.ty))
        else do
          let lo' ← resolveExpr (some .usize) none lo
          let hi' ← resolveExpr (some .usize) none hi
          let node : SExpr := .subslice sp s' lo' hi'
          match expected with
          | none => pure node
          | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
    | .call sp _ _ => throw ⟨sp, .unsupportedCall⟩
    | .builtin sp b args =>
        match b, args with
        | .asCast, .asArg ty x => do
            let T ← liftExceptD (resolveTy ty)
            let inner ← resolveExpr (some T) (some sp) x
            match expected with
            | none => pure inner
            | some T' => liftExceptD (coerceS sp T' inner)
        | .intCast, .exprs es =>
            match singleArg? es with
            | some ⟨x, _hx⟩ =>
                match expected with
                | none => throw (elabError sp .castNeedsExpected)
                | some T =>
                    match intLitS? x with
                    | some (lsp, v) => liftExceptD (litS lsp (some T) v)
                    | none => do
                        let x' ← resolveExpr none none x
                        liftExceptD (coerceS sp T x')
            | none => throw (⟨sp, .unsupportedBuiltin "@intCast"⟩ : DenoteError)
        | .intCast, _ => throw (⟨sp, .unsupportedBuiltin "@intCast"⟩ : DenoteError)
        | .sizeOf, _ => throw (⟨sp, .unsupportedBuiltin "@sizeOf"⟩ : DenoteError)
        | .offsetOf, _ => throw (⟨sp, .unsupportedBuiltin "@offsetOf"⟩ : DenoteError)
        | .truncate, _ => throw (⟨sp, .unsupportedBuiltin "@truncate"⟩ : DenoteError)
        | .bitCast, _ => throw (⟨sp, .unsupportedBuiltin "@bitCast"⟩ : DenoteError)
        | .ptrCast, _ => throw (⟨sp, .unsupportedBuiltin "@ptrCast"⟩ : DenoteError)
        | .alignCast, _ =>
            throw (⟨sp, .unsupportedBuiltin "@alignCast"⟩ : DenoteError)
        | .splat, _ => throw (⟨sp, .unsupportedBuiltin "@splat"⟩ : DenoteError)
        | .ctz, _ => throw (⟨sp, .unsupportedBuiltin "@ctz"⟩ : DenoteError)
        | .clz, _ => throw (⟨sp, .unsupportedBuiltin "@clz"⟩ : DenoteError)
        | .intFromBool, _ =>
            throw (⟨sp, .unsupportedBuiltin "@intFromBool"⟩ : DenoteError)
        | .intFromPtr, _ =>
            throw (⟨sp, .unsupportedBuiltin "@intFromPtr"⟩ : DenoteError)
        | .atomicLoad, _ =>
            throw (⟨sp, .unsupportedBuiltin "@atomicLoad"⟩ : DenoteError)
        | .atomicStore, _ =>
            throw (⟨sp, .unsupportedBuiltin "@atomicStore"⟩ : DenoteError)
        | .memset, _ => throw (⟨sp, .unsupportedBuiltin "@memset"⟩ : DenoteError)
        | .memcpy, _ => throw (⟨sp, .unsupportedBuiltin "@memcpy"⟩ : DenoteError)
        | .sliceToEnd, _ =>
            throw (⟨sp, .unsupportedBuiltin "@sliceToEnd"⟩ : DenoteError)
        | .reduceOr, _ => throw (⟨sp, .unsupportedBuiltin "@reduce"⟩ : DenoteError)
        | .compileError, _ =>
            throw (⟨sp, .unsupportedBuiltin "@compileError"⟩ : DenoteError)
        | .importModule, _ => throw (⟨sp, .unsupportedBuiltin "@import"⟩ : DenoteError)
        | .exportSymbol, _ => throw (⟨sp, .unsupportedBuiltin "@export"⟩ : DenoteError)
        | .asCast, _ => throw (⟨sp, .unsupportedBuiltin "@as"⟩ : DenoteError)
    | .structLit sp _ _ => throw ⟨sp, .unsupportedExpr "struct literal"⟩
    | .anonStruct sp _ _ => throw ⟨sp, .unsupportedExpr "anonymous struct"⟩
    | .unary sp op x =>
        match op with
        | .deref => throw ⟨sp, .unsupportedExpr "dereference"⟩
        | .addrOf => throw ⟨sp, .unsupportedOperator "&"⟩
        | .neg => throw ⟨sp, .unsupportedOperator "-"⟩
        | .bitNot => throw ⟨sp, .unsupportedOperator "~"⟩
        | .not => do
            let x' ← resolveExpr none none x
            if !(x'.ty == .bool) then
              throw (elabError (Syntax.Expr.span x) (.typeMismatch .bool x'.ty))
            else
              let node : SExpr := .notE sp x'
              match expected with
              | none => pure node
              | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
    | .bin sp op a b =>
        match op with
        | .andOp => do
            let x ← resolveExpr none none a
            let y ← resolveExpr none none b
            if !(x.ty == .bool) then
              throw (elabError (Syntax.Expr.span a) (.typeMismatch .bool x.ty))
            else if !(y.ty == .bool) then
              throw (elabError (Syntax.Expr.span b) (.typeMismatch .bool y.ty))
            else
              let node : SExpr := .andE sp x y
              match expected with
              | none => pure node
              | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
        | .orOp => do
            let x ← resolveExpr none none a
            let y ← resolveExpr none none b
            if !(x.ty == .bool) then
              throw (elabError (Syntax.Expr.span a) (.typeMismatch .bool x.ty))
            else if !(y.ty == .bool) then
              throw (elabError (Syntax.Expr.span b) (.typeMismatch .bool y.ty))
            else
              let node : SExpr := .orE sp x y
              match expected with
              | none => pure node
              | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
        | .bitOr => throw ⟨sp, .unsupportedOperator "|"⟩
        | .bitAnd => throw ⟨sp, .unsupportedOperator "&"⟩
        | .shl => throw ⟨sp, .unsupportedOperator "<<"⟩
        | .shr => throw ⟨sp, .unsupportedOperator ">>"⟩
        | .addWrap => throw ⟨sp, .unsupportedOperator "+%"⟩
        | .subWrap => throw ⟨sp, .unsupportedOperator "-%"⟩
        | .mulWrap => throw ⟨sp, .unsupportedOperator "*%"⟩
        | .mul => throw ⟨sp, .unsupportedOperator "*"⟩
        | .eq | .ne | .lt | .le | .gt | .ge | .add | .sub => do
            let req : Zjson.Core.TyReq :=
              match op with
              | .eq | .ne => .scalar
              | _ => .unsigned
            let litA := isIntLitS a
            let litB := isIntLitS b
            let (x, y) ←
              if litA && litB then
                match expected with
                | none =>
                    throw (elabError (Syntax.Expr.span a) .literalNeedsType)
                | some T =>
                    if !(T.isUnsigned) then
                      throw (elabError (Syntax.Expr.span a) (.literalAtNonInteger T))
                    else do
                      let x ← resolveExpr (some T) none a
                      let y ← resolveExpr (some T) none b
                      pure (x, y)
              else if litA then do
                let y ← resolveExpr none none b
                if !(Zjson.Core.Ty.wf req y.ty) then
                  throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted req y.ty))
                else do
                  let x ← resolveExpr (some y.ty) none a
                  pure (x, y)
              else if litB then do
                let x ← resolveExpr none none a
                if !(Zjson.Core.Ty.wf req x.ty) then
                  throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted req x.ty))
                else do
                  let y ← resolveExpr (some x.ty) none b
                  pure (x, y)
              else do
                let x ← resolveExpr none none a
                let y ← resolveExpr none none b
                if !(Zjson.Core.Ty.wf req x.ty) then
                  throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted req x.ty))
                else if !(Zjson.Core.Ty.wf req y.ty) then
                  throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted req y.ty))
                else pure (x, y)
            let (x', y') ←
              if x.ty == y.ty then pure (x, y)
              else
                match Zjson.Elab.arithCoercion? x.ty y.ty with
                | some c =>
                    pure ((.coerce (Syntax.Expr.span a) c x : SExpr), y)
                | none =>
                    match Zjson.Elab.arithCoercion? y.ty x.ty with
                    | some c =>
                        pure (x, (.coerce (Syntax.Expr.span b) c y : SExpr))
                    | none =>
                        throw (elabError sp (.typeMismatch x.ty y.ty))
            let node : SExpr :=
              match op with
              | .add => .add sp x' y'
              | .sub => .sub sp x' y'
              | .eq => .cmp sp .eq x' y'
              | .ne => .cmp sp .ne x' y'
              | .lt => .cmp sp .lt x' y'
              | .le => .cmp sp .le x' y'
              | .gt => .cmp sp .gt x' y'
              | .ge => .cmp sp .ge x' y'
              | _ => .add sp x' y'
            match expected with
            | none => pure node
            | some T => liftExceptD (coerceS (siteSpanS sp site) T node)
    | .ifExpr sp _ _ _ => throw ⟨sp, .unsupportedExpr "if expression"⟩
    | .comptimeExpr sp _ => throw ⟨sp, .comptimeOutsideCore⟩
    | .switchExpr sp _ _ _ => throw ⟨sp, .unsupportedExpr "switch expression"⟩
    | .retExpr sp _ => throw ⟨sp, .unsupportedExpr "return expression"⟩
    | .orelseExpr sp _ _ => throw ⟨sp, .unsupportedExpr "orelse"⟩
    | .tryExpr sp _ => throw ⟨sp, .unsupportedExpr "try"⟩
    | .catchBlock sp _ _ _ => throw ⟨sp, .unsupportedExpr "catch"⟩
    | .catchExpr sp _ _ _ => throw ⟨sp, .unsupportedExpr "catch"⟩
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- Resolve an assignment target to a local assignment or a slice store. -/
  def resolveLValue (l : Syntax.LValue) : RM LvPlanS :=
    match l with
    | .ident sp name => do
        let ctx ← get
        match Zjson.Elab.lookupName ctx.env name with
        | none => throw (elabError sp (.unboundName name))
        | some d =>
            if d.mut != .var then
              throw (elabError sp (.immutableWrite name))
            else pure (.local d.id d.ty)
    | .index sp base idx =>
        match base with
        | .ident bsp name => do
            let ctx ← get
            match Zjson.Elab.lookupName ctx.env name with
            | none => throw (elabError bsp (.unboundName name))
            | some d =>
                if d.ty == .sliceU8 then do
                  let i' ← resolveExpr (some .usize) none idx
                  pure (.store (.local bsp d.id d.ty) i')
                else if d.ty == .sliceConstU8 then
                  throw (elabError sp .readonlyStore)
                else
                  throw (elabError sp .nonStoreTarget)
        | _ => throw (elabError sp .nonStoreTarget)
    | .field sp _ _ => throw (elabError sp .nonStoreTarget)
    | .deref sp _ => throw (elabError sp .nonStoreTarget)
    | .derefExpr sp _ => throw (elabError sp .nonStoreTarget)
    | .indexExpr sp _ _ => throw (elabError sp .nonStoreTarget)

  /-- Resolve a statement list as a sequence: declarations wrap their tail,
  other statements sequence onto it, and an empty list is `skip` at the block
  span. -/
  def resolveStmts (retTy : Zjson.Core.Ty) (ss : List Syntax.Stmt)
      (blockSpan : Span) : RM SStmt :=
    match ss with
    | [] => pure (.skip blockSpan)
    | s :: rest =>
        match s with
        | .letConst sp name tyOpt init => do
            let ctx ← get
            match checkBindingD sp name ctx.env with
            | some err => throw err
            | none =>
                match tyOpt with
                | some sty => do
                    let ty ← liftExceptD (resolveTy sty)
                    let init' ← resolveExpr (some ty) none init
                    let d ← freshS name ty .const
                    let body ← resolveStmts retTy rest blockSpan
                    pure (.decl sp .const d.id d.ty init' body)
                | none => do
                    let init' ← resolveExpr none none init
                    let d ← freshS name init'.ty .const
                    let body ← resolveStmts retTy rest blockSpan
                    pure (.decl sp .const d.id d.ty init' body)
        | .letVar sp name tyOpt init => do
            let ctx ← get
            match checkBindingD sp name ctx.env with
            | some err => throw err
            | none =>
                match tyOpt with
                | some sty => do
                    let ty ← liftExceptD (resolveTy sty)
                    let init' ← resolveExpr (some ty) none init
                    let d ← freshS name ty .var
                    let body ← resolveStmts retTy rest blockSpan
                    pure (.decl sp .var d.id d.ty init' body)
                | none => do
                    let init' ← resolveExpr none none init
                    let d ← freshS name init'.ty .var
                    let body ← resolveStmts retTy rest blockSpan
                    pure (.decl sp .var d.id d.ty init' body)
        | .assign sp lhs op value =>
          match op with
          | .addEq => throw (⟨sp, .unsupportedOperator "+="⟩ : DenoteError)
          | .subEq => throw (⟨sp, .unsupportedOperator "-="⟩ : DenoteError)
          | .orEq => throw (⟨sp, .unsupportedOperator "|="⟩ : DenoteError)
          | .andEq => throw (⟨sp, .unsupportedOperator "&="⟩ : DenoteError)
          | .eq => do
            match ← resolveLValue lhs with
            | .local id ty => do
                let rhs ← resolveExpr (some ty) none value
                let body ← resolveStmts retTy rest blockSpan
                pure (.seq (Span.join sp (SStmt.span body)) (.assign sp id rhs) body)
            | .store base idx => do
                let v ← resolveExpr (some .u8) none value
                let body ← resolveStmts retTy rest blockSpan
                pure (.seq (Span.join sp (SStmt.span body)) (.store sp base idx v) body)
        | .discard sp _ => throw ⟨sp, .unsupportedStmt "discard"⟩
        | .exprStmt sp _ => throw ⟨sp, .unsupportedStmt "expression statement"⟩
        | .ifThen sp cond thenB elseB => do
            let c' ← resolveExpr none none cond
            if !(c'.ty == .bool) then
              throw (elabError (Syntax.Expr.span cond) (.typeMismatch .bool c'.ty))
            else do
              let t' ← match thenB with
                | .block bb => resolveBlock retTy bb
                | .stmt st => do
                    let saved := (← get).env
                    let inner ← resolveStmts retTy [st] (Syntax.Stmt.span st)
                    modify fun st' => { st' with env := saved }
                    pure (.block (Syntax.Stmt.span st) inner)
              let e' ← match elseB with
                | some (.block bb) => resolveBlock retTy bb
                | some (.stmt st) => do
                    let saved := (← get).env
                    let inner ← resolveStmts retTy [st] (Syntax.Stmt.span st)
                    modify fun st' => { st' with env := saved }
                    pure (.block (Syntax.Stmt.span st) inner)
                | none => pure (.skip sp)
              let body ← resolveStmts retTy rest blockSpan
              pure (.seq (Span.join sp (SStmt.span body)) (.ite sp c' t' e') body)
        | .whileLoop sp cond bodyB cont =>
            match cont with
            | some c => throw (⟨Syntax.Stmt.span c,
                .unsupportedStmt "while continue-expression"⟩ : DenoteError)
            | none => do
                let c' ← resolveExpr none none cond
                if !(c'.ty == .bool) then
                  throw (elabError (Syntax.Expr.span cond) (.typeMismatch .bool c'.ty))
                else do
                  let b' ← match bodyB with
                    | .block bb => resolveBlock retTy bb
                    | .stmt st => do
                        let saved := (← get).env
                        let inner ← resolveStmts retTy [st] (Syntax.Stmt.span st)
                        modify fun st' => { st' with env := saved }
                        pure (.block (Syntax.Stmt.span st) inner)
                  let body ← resolveStmts retTy rest blockSpan
                  pure (.seq (Span.join sp (SStmt.span body)) (.while sp c' b') body)
        | .ret sp value =>
            match value with
            | none => throw ⟨sp, .unsupportedStmt "return without a value"⟩
            | some e => do
                let v' ← resolveExpr (some retTy) none e
                let body ← resolveStmts retTy rest blockSpan
                pure (.seq (Span.join sp (SStmt.span body)) (.ret sp v') body)
        | .nestedBlock b => do
            let head ← resolveBlock retTy b
            let body ← resolveStmts retTy rest blockSpan
            pure (.seq (Span.join (Syntax.Block.span b) (SStmt.span body)) head body)
        | .continueStmt sp => throw ⟨sp, .unsupportedStmt "continue"⟩
        | .breakStmt sp => throw ⟨sp, .unsupportedStmt "break"⟩
        | .switchStmt sp _ _ _ => throw ⟨sp, .unsupportedStmt "switch"⟩
        | .sliceFor sp _ _ _ => throw ⟨sp, .unsupportedStmt "slice for-loop"⟩
        | .inlineFor sp _ _ _ _ => throw ⟨sp, .unsupportedStmt "inline for-loop"⟩
        | .deferStmt sp _ => throw ⟨sp, .unsupportedStmt "defer"⟩
        | .errdeferStmt sp _ => throw ⟨sp, .unsupportedStmt "errdefer"⟩
        | .ifOptThen sp _ _ _ _ =>
            throw ⟨sp, .unsupportedStmt "optional if capture"⟩
  termination_by sizeOf ss
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); omega)

  /-- Resolve a block: a `block` node over its statements, with the names it
  introduces leaving scope afterwards while its fresh identifiers persist. -/
  def resolveBlock (retTy : Zjson.Core.Ty) (b : Syntax.Block) : RM SStmt := do
    let saved := (← get).env
    let inner ← resolveStmts retTy b.stmts.toList (Syntax.Block.span b)
    modify fun s => { s with env := saved }
    pure (.block (Syntax.Block.span b) inner)
  termination_by sizeOf b
  decreasing_by
    simp_wf
    have h1 : sizeOf b = 1 + sizeOf b.stmts + sizeOf b.span := by
      cases b; simp [Syntax.Block.stmts, Syntax.Block.span]
    have h2 : sizeOf b.stmts = 1 + sizeOf b.stmts.toList := rfl
    omega

end

/-! ## Parameters and functions -/

/-- Resolve a parameter list: identifiers `0..n-1` in source order, all
`const`, rejecting a reserved or repeated name at the later parameter. -/
def resolveParams (i : Nat) (seen : List (String × Zjson.Core.LocalDecl))
    (ps : List Syntax.Param) :
    Except DenoteError (List Zjson.Core.Param × List (String × Zjson.Core.LocalDecl)) :=
  match ps with
  | [] => .ok ([], seen)
  | (.mk name ty sp _) :: rest =>
      if Zjson.Surface.isReservedName name then
        .error (elabError sp (.reservedBinding name))
      else if seen.any (fun entry => entry.1 == name) then
        .error (elabError sp (.duplicateBinding name))
      else
        match resolveTy ty with
        | .error e => .error e
        | .ok ty' =>
            match resolveParams (i + 1)
                ((name, (⟨i, ty', .const⟩ : Zjson.Core.LocalDecl)) :: seen) rest with
            | .error e => .error e
            | .ok (cps, env) =>
                .ok ((⟨toCoreSpan sp, i, ty'⟩ : Zjson.Core.Param) :: cps, env)

/-- A resolved function: signature and fixed-identifier body. -/
structure ResolvedFunc where
  name   : String
  span   : Span
  params : List Zjson.Core.Param
  ret    : Zjson.Core.Ty
  body   : SStmt

/-- Resolve one body-carrying function: parameters, result type, then body.
Type resolution precedes body resolution so a type rejection wins over a body
rejection. -/
def resolveFunction (f : Syntax.FnDecl) : Except DenoteError ResolvedFunc :=
  match f with
  | .mk name params retTy body _ _ _ _ sp =>
      match body with
      | none => .error ⟨sp, .unsupportedItem "function with no body"⟩
      | some b =>
          match resolveParams 0 [] params.toList with
          | .error e => .error e
          | .ok (cps, env) =>
              match resolveTy retTy with
              | .error e => .error e
              | .ok ret =>
                  match (resolveBlock ret b).run
                      ({ env := env, next := params.size } : RCtx) with
                  | .error e => .error e
                  | .ok (s, _) => .ok ⟨name, sp, cps, ret, s⟩

/-! ## Constant initializers -/

/-- Whether a parameter list has a `comptime` parameter. -/
def checkNoComptimeParams : List Syntax.Param → Except DenoteError Unit
  | [] => .ok ()
  | (.mk _ _ sp true) :: _ => .error ⟨sp, .comptimeOutsideCore⟩
  | _ :: rest => checkNoComptimeParams rest

mutual

  /-- Scan a constant initializer: reject a builtin with no declaration-side
  meaning, record a root layout builtin, and record every call. A root
  `@sizeOf`/`@offsetOf` becomes a `LayoutDecl`; the same builtin nested inside
  another expression has no recorded shape, so it is rejected rather than
  silently dropped. -/
  def scanInitExpr (constName : String) (isRoot : Bool)
      (tyOpt : Option Syntax.Ty) (e : Syntax.Expr) :
      Except DenoteError (List LayoutDecl × List CallDecl) :=
    match e with
    | .call sp callee args => do
        let calleeShape : CalleeShape :=
          match callee with
          | .ident _ n => .name n
          | _ => .compound
        let s1 ← scanInitExpr constName false tyOpt callee
        let s2 ← scanInitExprs constName args.toList
        let decl : CallDecl :=
          ⟨calleeShape, args.size, if isRoot then tyOpt else none, sp⟩
        .ok (s1.1 ++ s2.1, decl :: (s1.2 ++ s2.2))
    | .builtin sp b args =>
        match b with
        | .sizeOf =>
            match args with
            | .sizeOf ty =>
                if isRoot then .ok ([⟨constName, .sizeOf, ty, none, sp⟩], [])
                else .error ⟨sp, .unsupportedBuiltin "@sizeOf"⟩
            | _ => .error ⟨sp, .unsupportedBuiltin "@sizeOf"⟩
        | .offsetOf =>
            match args with
            | .offsetOf ty field =>
                if isRoot then .ok ([⟨constName, .offsetOf, ty, some field, sp⟩], [])
                else .error ⟨sp, .unsupportedBuiltin "@offsetOf"⟩
            | _ => .error ⟨sp, .unsupportedBuiltin "@offsetOf"⟩
        | .compileError => .error ⟨sp, .unsupportedBuiltin "@compileError"⟩
        | .importModule => .error ⟨sp, .unsupportedBuiltin "@import"⟩
        | .exportSymbol => .error ⟨sp, .unsupportedBuiltin "@export"⟩
        | .truncate => .error ⟨sp, .unsupportedBuiltin "@truncate"⟩
        | .bitCast => .error ⟨sp, .unsupportedBuiltin "@bitCast"⟩
        | .ptrCast => .error ⟨sp, .unsupportedBuiltin "@ptrCast"⟩
        | .alignCast => .error ⟨sp, .unsupportedBuiltin "@alignCast"⟩
        | .splat => .error ⟨sp, .unsupportedBuiltin "@splat"⟩
        | .ctz => .error ⟨sp, .unsupportedBuiltin "@ctz"⟩
        | .clz => .error ⟨sp, .unsupportedBuiltin "@clz"⟩
        | .intFromBool => .error ⟨sp, .unsupportedBuiltin "@intFromBool"⟩
        | .intFromPtr => .error ⟨sp, .unsupportedBuiltin "@intFromPtr"⟩
        | .atomicLoad => .error ⟨sp, .unsupportedBuiltin "@atomicLoad"⟩
        | .atomicStore => .error ⟨sp, .unsupportedBuiltin "@atomicStore"⟩
        | .memset => .error ⟨sp, .unsupportedBuiltin "@memset"⟩
        | .memcpy => .error ⟨sp, .unsupportedBuiltin "@memcpy"⟩
        | .sliceToEnd => .error ⟨sp, .unsupportedBuiltin "@sliceToEnd"⟩
        | .reduceOr => .error ⟨sp, .unsupportedBuiltin "@reduce"⟩
        | .asCast =>
            match args with
            | .asArg _ x => scanInitExpr constName false tyOpt x
            | .exprs es => scanInitExprs constName es.toList
            | _ => .ok ([], [])
        | .intCast =>
            match args with
            | .exprs es => scanInitExprs constName es.toList
            | .asArg _ x => scanInitExpr constName false tyOpt x
            | _ => .ok ([], [])
    | .comptimeExpr sp _ => .error ⟨sp, .comptimeOutsideCore⟩
    | .field _ base _ => scanInitExpr constName false tyOpt base
    | .deref _ base => scanInitExpr constName false tyOpt base
    | .index _ base idx => do
        let s1 ← scanInitExpr constName false tyOpt base
        let s2 ← scanInitExpr constName false tyOpt idx
        .ok (s1.1 ++ s2.1, s1.2 ++ s2.2)
    | .range _ base lo hi => do
        let s1 ← scanInitExpr constName false tyOpt base
        let s2 ← scanInitExpr constName false tyOpt lo
        let s3 ← scanInitExpr constName false tyOpt hi
        .ok (s1.1 ++ s2.1 ++ s3.1, s1.2 ++ s2.2 ++ s3.2)
    | .unary _ _ x => scanInitExpr constName false tyOpt x
    | .bin _ _ a b => do
        let s1 ← scanInitExpr constName false tyOpt a
        let s2 ← scanInitExpr constName false tyOpt b
        .ok (s1.1 ++ s2.1, s1.2 ++ s2.2)
    | .ifExpr _ c t f => do
        let s1 ← scanInitExpr constName false tyOpt c
        let s2 ← scanInitExpr constName false tyOpt t
        let s3 ← scanInitExpr constName false tyOpt f
        .ok (s1.1 ++ s2.1 ++ s3.1, s1.2 ++ s2.2 ++ s3.2)
    | .structLit _ _ fields => scanFieldInits constName fields.toList
    -- A nested `struct` in a constant initializer contributes its field
    -- default expressions; the bodies of its nested functions are
    -- declarations rather than part of the initializer expression.
    | .anonStruct _ _ items => scanStructItems constName items.toList
    | _ => .ok ([], [])
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); omega)

  /-- Scan a list of initializer expressions. -/
  def scanInitExprs (constName : String) (es : List Syntax.Expr) :
      Except DenoteError (List LayoutDecl × List CallDecl) :=
    match es with
    | [] => .ok ([], [])
    | e :: rest => do
        let s1 ← scanInitExpr constName false none e
        let s2 ← scanInitExprs constName rest
        .ok (s1.1 ++ s2.1, s1.2 ++ s2.2)
  termination_by sizeOf es
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); omega)

  /-- Scan the field values of a struct literal. -/
  def scanFieldInits (constName : String) (fields : List Syntax.FieldInit) :
      Except DenoteError (List LayoutDecl × List CallDecl) :=
    match fields with
    | [] => .ok ([], [])
    | (.mk _ _ value _) :: rest => do
        let s1 ← scanInitExpr constName false none value
        let s2 ← scanFieldInits constName rest
        .ok (s1.1 ++ s2.1, s1.2 ++ s2.2)
  termination_by sizeOf fields
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); omega)

  /-- Scan the field defaults of an anonymous struct. -/
  def scanStructItems (constName : String) (items : List Syntax.StructItem) :
      Except DenoteError (List LayoutDecl × List CallDecl) :=
    match items with
    | [] => .ok ([], [])
    | .field (.mk _ _ _ defOpt _) :: rest => do
        let s1 ← match defOpt with
          | none => .ok ([], [])
          | some e => scanInitExpr constName false none e
        let s2 ← scanStructItems constName rest
        .ok (s1.1 ++ s2.1, s1.2 ++ s2.2)
    | .fnDecl _ :: rest => scanStructItems constName rest
  termination_by sizeOf items
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); omega)

end

/-- Scan a top-level constant's initializer. -/
def scanConstInit (constName : String) (tyOpt : Option Syntax.Ty)
    (init : Syntax.Expr) : Except DenoteError (List LayoutDecl × List CallDecl) :=
  scanInitExpr constName true tyOpt init

/-! ## Items and the module -/

/-- Scan one top-level item into the accumulated state. -/
def scanItem (acc : ScanState) (it : Syntax.Item) : Except DenoteError ScanState :=
  match it with
  | .constDecl sp _ name tyOpt init => do
      let (layouts, calls) ← scanConstInit name tyOpt init
      .ok { acc with tables :=
        { acc.tables with
            consts := acc.tables.consts ++ [⟨name, tyOpt, init, sp⟩],
            layouts := acc.tables.layouts ++ layouts,
            calls := acc.tables.calls ++ calls } }
  | .varDecl sp _ _ _ _ => .error ⟨sp, .unsupportedItem "file-scope var"⟩
  | .comptimeBlock sp _ => .error ⟨sp, .comptimeOutsideCore⟩
  | .errorSetDecl sp _ _ _ => .error ⟨sp, .unsupportedItem "error-set declaration"⟩
  | .fnItem f =>
      match f with
      | .mk name params retTy body _ _ isExtern _ sp =>
          if isExtern then
            match body with
            | some _ => .error ⟨sp, .unsupportedItem "extern function with a body"⟩
            | none => do
                checkNoComptimeParams params.toList
                .ok { acc with tables :=
                  { acc.tables with
                      externs := acc.tables.externs ++ [⟨name, params, retTy, sp⟩] } }
          else
            match body with
            | none => .error ⟨sp, .unsupportedItem "non-extern function with no body"⟩
            | some _ =>
                if acc.func.isSome then .error ⟨sp, .multipleFunctions⟩
                else .ok { acc with func := some f }

/-- Fold the item list into the accumulated state. -/
def scanItems : List Syntax.Item → ScanState → Except DenoteError ScanState
  | [], acc => .ok acc
  | it :: rest, acc => do
      let acc' ← scanItem acc it
      scanItems rest acc'

end Zjson.JsonSurface.Denote
