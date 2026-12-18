/-
Resolution of the extended fragment's syntax AST into the resolved surface IR,
and the denotation that records it beside the extended core entry.

Resolution is total and pure. Names become fresh local identifiers, types and
literals are checked with the elaborator's pure helpers, and unsupported forms
are rejected at the span of the failing construct. Pointer types, pointer
arithmetic, pointer loads and pointer stores are admitted; statement-root calls
to earlier body-carrying functions resolve to the extended machine's call
statement, whose frame model binds a value call's result and runs the
continuation; a void call's frame resumes the continuation without a result.
Nested calls, self-calls, forward calls, and calls to externs are rejected at
the call expression's span.
-/

import Zjson.JsonSurface.Syntax.Ast
import Zjson.JsonSurface.Denote.Resolve
import Zjson.JsonSurface.DenoteExt.IR
import Zjson.Surface.Ast
import Zjson.Elab.Basic

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Core (Ty LocalId Mutability TyReq LocalDecl Param LocalCtx)
open Zjson.Surface (Span)
open Zjson.JsonSurface.Denote (DenoteError DenoteErrorKind)

/-! ## Errors and shared vocabulary -/

/-- A resolver rejection carrying an elaboration-style kind. -/
def elabError (sp : Span) (k : Zjson.Elab.ElabErrorKind) : DenoteError :=
  ⟨sp, .elaboration k⟩

/-- Convert an elaborator rejection into a denotation rejection. -/
def ofElabError (e : Zjson.Elab.ElabError) : DenoteError :=
  ⟨⟨e.span.start, e.span.stop⟩, .elaboration e.kind⟩

/-- Check a binding name against the reserved set and the current environment. -/
def checkBindingD (sp : Span) (name : String)
    (env : List (String × LocalDecl)) : Option DenoteError :=
  match Zjson.Elab.checkBinding sp name env with
  | some e => some (ofElabError e)
  | none => none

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

/-! ## Types -/

/-- An admitted pointer element: `u8`, `u32`, `u64`. The rejection is at the
element's span. -/
def ptrElemTy? (t : Syntax.Ty) : Except DenoteError Ty :=
  match t with
  | .prim _ "u8" => .ok .u8
  | .prim _ "u32" => .ok .u32
  | .prim _ "u64" => .ok .u64
  | .int _ false 8 => .ok .u8
  | .int _ false 32 => .ok .u32
  | .int _ false 64 => .ok .u64
  | _ => .error ⟨Syntax.Ty.span t, .unsupportedType "pointer element"⟩

/-- Resolve a surface type: the L3 admitted set, plus many-item and
single-item pointers over admitted elements. An aligned pointer is rejected at
the pointer type's span. -/
def resolveTyE : Syntax.Ty → Except DenoteError Ty
  | .manyPtr sp isConst elem =>
      match ptrElemTy? elem with
      | .ok et => .ok (.manyPtr isConst et)
      | .error e => .error e
  | .ptr sp isConst align elem =>
      match align with
      | some _ => .error ⟨sp, .unsupportedType "aligned pointer"⟩
      | none =>
          match ptrElemTy? elem with
          | .ok et => .ok (.ptr isConst et)
          | .error e => .error e
  | t => Zjson.JsonSurface.Denote.resolveTy t

/-- Resolve a return type. `void` names the absence of a value, so it is only
admitted in return position; every other type resolves as an ordinary type at
its span. -/
def resolveRetTyE : Syntax.Ty → Except DenoteError (Option Ty)
  | .prim _ "void" => .ok none
  | t =>
      match resolveTyE t with
      | .ok ty => .ok (some ty)
      | .error e => .error e

/-! ## Resolution state -/

/-- Resolution state: the name environment, the fresh identifier counter, and
the functions resolved before the current one in source order. A call may
target only a function in `funcs`, which makes self, forward, mutual, and extern
calls unresolvable and therefore rejected. -/
structure RCtx where
  env   : List (String × LocalDecl) := []
  next  : Nat := 0
  funcs : List SFunc := []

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
environment. -/
def freshSE (name : String) (ty : Ty) (m : Mutability) : RM LocalDecl := do
  let s ← get
  let d : LocalDecl := ⟨s.next, ty, m⟩
  set { s with env := (name, d) :: s.env, next := s.next + 1 }
  pure d

/-- Allocate a fresh identifier without binding it in the environment. A void
call statement carries no result local to name. -/
def freshIdE : RM LocalId := do
  let s ← get
  set { s with next := s.next + 1 }
  pure s.next

/-! ## Literals and coercions -/

/-- Resolve an integer literal at its expected type. -/
def litSE (sp : Span) (expected : Option Ty) (v : Nat) : Except DenoteError SExpr :=
  match Zjson.Elab.elabLit sp expected v with
  | .ok (.u8Lit _ v) => .ok (.u8Lit sp v)
  | .ok (.u32Lit _ v) => .ok (.u32Lit sp v)
  | .ok (.u64Lit _ v) => .ok (.u64Lit sp v)
  | .ok (.usizeLit _ v) => .ok (.usizeLit sp v)
  | .ok _ => .error ⟨sp, .unsupportedLiteral "literal"⟩
  | .error e => .error (ofElabError e)

/-- Coerce a resolved expression to a target type. -/
def coerceSE (site : Span) (target : Ty) (e : SExpr) : Except DenoteError SExpr :=
  if e.ty == target then .ok e
  else
    match Zjson.Elab.coercion? e.ty target with
    | some c => .ok (.coerce site c e)
    | none => .error (elabError site (.coercionRejected e.ty target))

private theorem sizeOf_toList {α : Type} [SizeOf α] (a : Array α) :
    sizeOf a = 1 + sizeOf a.toList := rfl

/-- The single expression of a one-element argument array. -/
private def singleArg? (es : Array Syntax.Expr) :
    Option { x : Syntax.Expr // sizeOf x < sizeOf es.toList } :=
  match h : es.toList with
  | [x] => some ⟨x, by simp; omega⟩
  | _ => none

/-- An assignment target after resolution. -/
inductive LvPlanE where
  | local (id : LocalId) (ty : Ty)
  | store (base idx : SExpr)
  | ptrStore (base idx : SExpr)
  | derefStore (base : SExpr)

/-! ## Expressions, statements, and blocks -/

mutual

  /-- Resolve an expression at an expected type. -/
  def resolveExpr (expected : Option Ty) (site : Option Span)
      (e : Syntax.Expr) : RM SExpr :=
    match e with
    | .intLit sp v => liftExceptD (litSE sp expected v)
    | .charLit sp _ => throw ⟨sp, .unsupportedLiteral "character literal"⟩
    | .stringLit sp _ => throw ⟨sp, .unsupportedLiteral "string literal"⟩
    | .boolLit sp b =>
        let node : SExpr := .boolLit sp b
        match expected with
        | none => pure node
        | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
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
            | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
    | .field sp _ _ => throw ⟨sp, .unsupportedExpr "field access"⟩
    | .deref sp x => do
        let x' ← resolveExpr none none x
        match x'.ty with
        | .ptr _ _ => pure (.derefPtr sp x')
        | .manyPtr _ _ => pure (.ptrLoad sp x' (.usizeLit sp (UInt64.ofNat 0)))
        | _ => throw ⟨sp, .unsupportedExpr "dereference"⟩
    | .index sp s idx => do
        let s' ← resolveExpr none none s
        if s'.ty.isManyPtr then do
          let i' ← resolveExpr (some .usize) none idx
          if !(i'.ty == .usize) then
            throw (elabError (Syntax.Expr.span idx) (.operandNotAdmitted .unsigned i'.ty))
          else
            let node : SExpr := .ptrLoad sp s' i'
            match expected with
            | none => pure node
            | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
        else if !(Ty.wf .slice s'.ty) then
          throw (elabError (Syntax.Expr.span s) (.operandNotAdmitted .slice s'.ty))
        else do
          let i' ← resolveExpr (some .usize) none idx
          let node : SExpr := .loadByte sp s' i'
          match expected with
          | none => pure node
          | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
    | .range sp base lo hi => do
        let s' ← resolveExpr none none base
        if !(Ty.wf .slice s'.ty) then
          throw (elabError (Syntax.Expr.span base) (.operandNotAdmitted .slice s'.ty))
        else do
          let lo' ← resolveExpr (some .usize) none lo
          let hi' ← resolveExpr (some .usize) none hi
          let node : SExpr := .subslice sp s' lo' hi'
          match expected with
          | none => pure node
          | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
    | .call sp _ _ => throw ⟨sp, .unsupportedCall⟩
    | .builtin sp b args =>
        match b, args with
        | .asCast, .asArg ty x => do
            let T ← liftExceptD (resolveTyE ty)
            let inner ← resolveExpr (some T) (some sp) x
            match expected with
            | none => pure inner
            | some T' => liftExceptD (coerceSE sp T' inner)
        | .intCast, .exprs es =>
            match singleArg? es with
            | some ⟨x, _hx⟩ =>
                match expected with
                | none => throw (elabError sp .castNeedsExpected)
                | some T =>
                    match intLitS? x with
                    | some (lsp, v) => liftExceptD (litSE lsp (some T) v)
                    | none => do
                        let x' ← resolveExpr none none x
                        liftExceptD (coerceSE sp T x')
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
        | .deref => do
            let x' ← resolveExpr none none x
            match x'.ty with
            | .ptr _ _ => pure (.derefPtr sp x')
            | .manyPtr _ _ => pure (.ptrLoad sp x' (.usizeLit sp (UInt64.ofNat 0)))
            | _ => throw ⟨sp, .unsupportedExpr "dereference"⟩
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
              | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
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
              | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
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
              | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
        | .bitOr => bitBin sp site .bitOr expected a b
        | .bitAnd => throw ⟨sp, .unsupportedOperator "&"⟩
        | .shl => bitBin sp site .shl expected a b
        | .shr => throw ⟨sp, .unsupportedOperator ">>"⟩
        | .addWrap => throw ⟨sp, .unsupportedOperator "+%"⟩
        | .subWrap => throw ⟨sp, .unsupportedOperator "-%"⟩
        | .mulWrap => throw ⟨sp, .unsupportedOperator "*%"⟩
        | .mul => throw ⟨sp, .unsupportedOperator "*"⟩
        | .add | .sub =>
            if isIntLitS a then
              numericBin sp op expected site a b
            else do
              let x ← resolveExpr none none a
              if x.ty.isManyPtr then do
                let y ← resolveExpr (some .usize) none b
                if !(y.ty == .usize) then
                  throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted .unsigned y.ty))
                else
                  let node : SExpr :=
                    match op with
                    | .add => .addPtr sp x y
                    | _ => .subPtr sp x y
                  match expected with
                  | none => pure node
                  | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
              else numericBinFromX sp op expected site a b x
        | .eq | .ne | .lt | .le | .gt | .ge => numericBin sp op expected site a b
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

  /-- The scalar binary-operator algorithm shared with L3: literal-directed
  resolution, the arithmetic coercion pair, and the operator node. -/
  def numericBin (sp : Span) (op : Syntax.BinOp) (expected : Option Ty)
      (site : Option Span) (a b : Syntax.Expr) : RM SExpr := do
    let req : TyReq :=
      match op with
      | .eq | .ne => .scalar
      | _ => .unsigned
    let litA := isIntLitS a
    let litB := isIntLitS b
    let (x, y) ←
      if litA && litB then
        match expected with
        | none => throw (elabError (Syntax.Expr.span a) .literalNeedsType)
        | some T =>
            if !(T.isUnsigned) then
              throw (elabError (Syntax.Expr.span a) (.literalAtNonInteger T))
            else do
              let x ← resolveExpr (some T) none a
              let y ← resolveExpr (some T) none b
              pure (x, y)
      else if litA then do
        let y ← resolveExpr none none b
        if !(Ty.wf req y.ty) then
          throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted req y.ty))
        else do
          let x ← resolveExpr (some y.ty) none a
          pure (x, y)
      else if litB then do
        let x ← resolveExpr none none a
        if !(Ty.wf req x.ty) then
          throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted req x.ty))
        else do
          let y ← resolveExpr (some x.ty) none b
          pure (x, y)
      else do
        let x ← resolveExpr none none a
        let y ← resolveExpr none none b
        if !(Ty.wf req x.ty) then
          throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted req x.ty))
        else if !(Ty.wf req y.ty) then
          throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted req y.ty))
        else pure (x, y)
    finishBin sp op expected site a b x y
  termination_by 1 + sizeOf a + sizeOf b
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- The same scalar operator algorithm when the left operand has already been
  resolved to `x`. -/
  def numericBinFromX (sp : Span) (op : Syntax.BinOp) (expected : Option Ty)
      (site : Option Span) (a b : Syntax.Expr) (x : SExpr) : RM SExpr := do
    let req : TyReq :=
      match op with
      | .eq | .ne => .scalar
      | _ => .unsigned
    if isIntLitS b then
      if !(Ty.wf req x.ty) then
        throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted req x.ty))
      else do
        let y ← resolveExpr (some x.ty) none b
        finishBin sp op expected site a b x y
    else do
      let y ← resolveExpr none none b
      if !(Ty.wf req x.ty) then
        throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted req x.ty))
      else if !(Ty.wf req y.ty) then
        throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted req y.ty))
      else finishBin sp op expected site a b x y
  termination_by 1 + sizeOf a + sizeOf b
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- Build the operator node after coercing two resolved operands. -/
  def finishBin (sp : Span) (op : Syntax.BinOp) (expected : Option Ty)
      (site : Option Span) (a b : Syntax.Expr) (x y : SExpr) : RM SExpr := do
    let (x', y') ←
      if x.ty == y.ty then pure (x, y)
      else
        match Zjson.Elab.arithCoercion? x.ty y.ty with
        | some c => pure ((.coerce (Syntax.Expr.span a) c x : SExpr), y)
        | none =>
            match Zjson.Elab.arithCoercion? y.ty x.ty with
            | some c => pure (x, (.coerce (Syntax.Expr.span b) c y : SExpr))
            | none => throw (elabError sp (.typeMismatch x.ty y.ty))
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
    | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)

  /-- Resolve a bitwise-or or left-shift expression. Both operands are the same
  unsigned type; a literal operand is elaborated at the other operand's type
  rather than guessing a width. No arithmetic coercion is applied: the two
  operands must agree exactly. -/
  def bitBin (sp : Span) (site : Option Span) (op : Syntax.BinOp)
      (expected : Option Ty) (a b : Syntax.Expr) : RM SExpr := do
    let litA := isIntLitS a
    let litB := isIntLitS b
    let (x, y) ←
      if litA && litB then
        match expected with
        | none => throw (elabError (Syntax.Expr.span a) .literalNeedsType)
        | some T =>
            if !(T.isUnsigned) then
              throw (elabError (Syntax.Expr.span a) (.literalAtNonInteger T))
            else do
              let x ← resolveExpr (some T) none a
              let y ← resolveExpr (some T) none b
              pure (x, y)
      else if litA then do
        let y ← resolveExpr none none b
        if !(Ty.wf .unsigned y.ty) then
          throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted .unsigned y.ty))
        else do
          let x ← resolveExpr (some y.ty) none a
          pure (x, y)
      else if litB then do
        let x ← resolveExpr none none a
        if !(Ty.wf .unsigned x.ty) then
          throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted .unsigned x.ty))
        else do
          let y ← resolveExpr (some x.ty) none b
          pure (x, y)
      else do
        let x ← resolveExpr none none a
        let y ← resolveExpr none none b
        if !(Ty.wf .unsigned x.ty) then
          throw (elabError (Syntax.Expr.span a) (.operandNotAdmitted .unsigned x.ty))
        else if !(Ty.wf .unsigned y.ty) then
          throw (elabError (Syntax.Expr.span b) (.operandNotAdmitted .unsigned y.ty))
        else pure (x, y)
    if !(x.ty == y.ty) then
      throw (elabError sp (.typeMismatch x.ty y.ty))
    else
      let node : SExpr :=
        match op with
        | .bitOr => .bitOr sp x y
        | _ => .shl sp x y
      match expected with
      | none => pure node
      | some T => liftExceptD (coerceSE (siteSpanS sp site) T node)
  termination_by 1 + sizeOf a + sizeOf b
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- Resolve an assignment target. -/
  def resolveLValue (l : Syntax.LValue) : RM LvPlanE :=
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
                else if d.ty.isManyPtr then
                  if d.ty.ptrConst? == some false then do
                    let i' ← resolveExpr (some .usize) none idx
                    pure (.ptrStore (.local bsp d.id d.ty) i')
                  else throw (elabError sp .readonlyStore)
                else throw (elabError sp .nonStoreTarget)
        | _ => throw (elabError sp .nonStoreTarget)
    | .deref sp base =>
        match base with
        | .ident bsp name => do
            let ctx ← get
            match Zjson.Elab.lookupName ctx.env name with
            | none => throw (elabError bsp (.unboundName name))
            | some d =>
                if d.ty.isSinglePtr then
                  if d.ty.ptrConst? == some false then
                    pure (.derefStore (.local bsp d.id d.ty))
                  else throw (elabError sp .readonlyStore)
                else throw (elabError sp .nonStoreTarget)
        | _ => throw (elabError sp .nonStoreTarget)
    | .derefExpr sp _ => throw (elabError sp .nonStoreTarget)
    | .indexExpr sp _ _ => throw (elabError sp .nonStoreTarget)
    | .field sp _ _ => throw (elabError sp .nonStoreTarget)
  termination_by sizeOf l
  decreasing_by all_goals (simp_wf; omega)

  /-- Resolve an argument list against a parameter list, each argument at its
  parameter's type. -/
  def resolveArgs (callSpan : Span) (ps : List Param) (es : List Syntax.Expr) :
      RM (List SExpr) :=
    match ps, es with
    | [], [] => pure []
    | p :: ps, e :: es => do
        let e' ← resolveExpr (some p.ty) none e
        let rest ← resolveArgs callSpan ps es
        pure (e' :: rest)
    | _, _ => throw ⟨callSpan, .unsupportedCall⟩
  termination_by sizeOf es
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- Resolve a statement-root call to an earlier resolved function. -/
  def resolveCall (callSpan : Span) (callee : Syntax.Expr)
      (args : Array Syntax.Expr) : RM (SFunc × List SExpr) := do
    let ctx ← get
    match callee with
    | .ident _ name =>
        match ctx.funcs.find? (fun f => f.name == name) with
        | none => throw ⟨callSpan, .unsupportedCall⟩
        | some sf =>
            if args.size != sf.params.length then
              throw ⟨callSpan, .unsupportedCall⟩
            else do
              let args' ← resolveArgs callSpan sf.params args.toList
              pure (sf, args')
    | _ => throw ⟨callSpan, .unsupportedCall⟩
  termination_by sizeOf args.toList
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- Resolve a statement list as a sequence, checking each `ret` against the
  function's result type (`none` is void). -/
  def resolveStmts (retTy : Option Ty) (ss : List Syntax.Stmt)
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
                match init with
                | .call csp callee args => do
                    let (sf, args') ← resolveCall csp callee args
                    let ef := sf.toE
                    match ef.ret with
                    | none =>
                        throw (⟨csp, .unsupportedExpr "void value"⟩ : DenoteError)
                    | some rt =>
                        let ty ← match tyOpt with
                          | some sty => do
                              let t ← liftExceptD (resolveTyE sty)
                              if t == rt then pure t
                              else throw (elabError (Syntax.Ty.span sty)
                                (.typeMismatch t rt))
                          | none => pure rt
                        let d ← freshSE name ty .const
                        let body ← resolveStmts retTy rest blockSpan
                        pure (.call csp sf args' .const d.id body)
                | _ =>
                    match tyOpt with
                    | some sty => do
                        let ty ← liftExceptD (resolveTyE sty)
                        let init' ← resolveExpr (some ty) none init
                        let d ← freshSE name ty .const
                        let body ← resolveStmts retTy rest blockSpan
                        pure (.decl sp .const d.id d.ty init' body)
                    | none => do
                        let init' ← resolveExpr none none init
                        let d ← freshSE name init'.ty .const
                        let body ← resolveStmts retTy rest blockSpan
                        pure (.decl sp .const d.id d.ty init' body)
        | .letVar sp name tyOpt init => do
            let ctx ← get
            match checkBindingD sp name ctx.env with
            | some err => throw err
            | none =>
                match init with
                | .call csp callee args => do
                    let (sf, args') ← resolveCall csp callee args
                    let ef := sf.toE
                    match ef.ret with
                    | none =>
                        throw (⟨csp, .unsupportedExpr "void value"⟩ : DenoteError)
                    | some rt =>
                        let ty ← match tyOpt with
                          | some sty => do
                              let t ← liftExceptD (resolveTyE sty)
                              if t == rt then pure t
                              else throw (elabError (Syntax.Ty.span sty)
                                (.typeMismatch t rt))
                          | none => pure rt
                        let d ← freshSE name ty .var
                        let body ← resolveStmts retTy rest blockSpan
                        pure (.call csp sf args' .var d.id body)
                | _ =>
                    match tyOpt with
                    | some sty => do
                        let ty ← liftExceptD (resolveTyE sty)
                        let init' ← resolveExpr (some ty) none init
                        let d ← freshSE name ty .var
                        let body ← resolveStmts retTy rest blockSpan
                        pure (.decl sp .var d.id d.ty init' body)
                    | none => do
                        let init' ← resolveExpr none none init
                        let d ← freshSE name init'.ty .var
                        let body ← resolveStmts retTy rest blockSpan
                        pure (.decl sp .var d.id d.ty init' body)
        | .assign sp lhs op value =>
          match op with
          /- `count.* += 1` is a read-add-write through a writable single-item
          pointer. It desugars to a checked add of the dereference and the right
          operand, stored back through the same pointer; every other target and
          operator stays outside the fragment. -/
          | .subEq => throw (⟨sp, .unsupportedOperator "-="⟩ : DenoteError)
          | .orEq => throw (⟨sp, .unsupportedOperator "|="⟩ : DenoteError)
          | .andEq => throw (⟨sp, .unsupportedOperator "&="⟩ : DenoteError)
          | .addEq => do
            match ← resolveLValue lhs with
            | .derefStore base => do
                let elemTy := (base.ty.ptrElem?).getD .u8
                let rhs ← resolveExpr (some elemTy) none value
                let body ← resolveStmts retTy rest blockSpan
                pure (.seq (Span.join sp (SStmt.span body))
                  (.derefStore sp base
                    (.add sp (.derefPtr sp base) rhs)) body)
            | _ => throw (⟨sp, .unsupportedOperator "+="⟩ : DenoteError)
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
            | .ptrStore base idx => do
                let v ← resolveExpr (some ((base.ty.ptrElem?).getD .u8)) none value
                let body ← resolveStmts retTy rest blockSpan
                pure (.seq (Span.join sp (SStmt.span body))
                  (.ptrStore sp base idx v) body)
            | .derefStore base => do
                let v ← resolveExpr (some ((base.ty.ptrElem?).getD .u8)) none value
                let body ← resolveStmts retTy rest blockSpan
                pure (.seq (Span.join sp (SStmt.span body))
                  (.derefStore sp base v) body)
        | .discard sp _ => throw ⟨sp, .unsupportedStmt "discard"⟩
        | .exprStmt sp (.call csp callee args) => do
            let (sf, args') ← resolveCall csp callee args
            let ef := sf.toE
            match ef.ret with
            | none => do
                let x ← freshIdE
                let body ← resolveStmts retTy rest blockSpan
                pure (.call csp sf args' .const x body)
            | some rt => do
                let d ← freshSE "$discard" rt .const
                let body ← resolveStmts retTy rest blockSpan
                pure (.call csp sf args' .const d.id body)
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
                  pure (.seq (Span.join sp (SStmt.span body))
                    (.while sp c' b') body)
        | .ret sp (some (.call csp callee args)) =>
          match retTy with
          | none =>
              throw (⟨sp, .unsupportedStmt "return value in a void function"⟩ :
                DenoteError)
          | some rt => do
              let (sf, args') ← resolveCall csp callee args
              let ef := sf.toE
              match ef.ret with
              | none =>
                  throw (⟨csp, .unsupportedExpr "void value"⟩ : DenoteError)
              | some rt' =>
                  if rt' != rt then
                    throw (elabError sp (.typeMismatch rt rt'))
                  else do
                    let d ← freshSE "$ret" rt' .const
                    pure (.call csp sf args' .const d.id
                      (.ret sp (.local sp d.id rt')))
        | .ret sp (some e) =>
          match retTy with
          | none =>
              throw (⟨sp, .unsupportedStmt "return value in a void function"⟩ :
                DenoteError)
          | some rt => do
              let v' ← resolveExpr (some rt) none e
              let body ← resolveStmts retTy rest blockSpan
              pure (.seq (Span.join sp (SStmt.span body)) (.ret sp v') body)
        | .ret sp none => throw ⟨sp, .unsupportedStmt "return without a value"⟩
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
  decreasing_by all_goals (simp_wf; (try rw [sizeOf_toList]); try omega)

  /-- Resolve a block. -/
  def resolveBlock (retTy : Option Ty) (b : Syntax.Block) : RM SStmt := do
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
`const`. -/
def resolveParamsE (i : Nat) (seen : List (String × LocalDecl))
    (ps : List Syntax.Param) :
    Except DenoteError (List Param × List (String × LocalDecl)) :=
  match ps with
  | [] => .ok ([], seen)
  | (.mk name ty sp _) :: rest =>
      if Zjson.Surface.isReservedName name then
        .error (elabError sp (.reservedBinding name))
      else if seen.any (fun entry => entry.1 == name) then
        .error (elabError sp (.duplicateBinding name))
      else
        match resolveTyE ty with
        | .error e => .error e
        | .ok ty' =>
            match resolveParamsE (i + 1)
                ((name, (⟨i, ty', .const⟩ : LocalDecl)) :: seen) rest with
            | .error e => .error e
            | .ok (cps, env) =>
                .ok ((⟨toCoreSpan sp, i, ty'⟩ : Param) :: cps, env)

/-- Resolve one body-carrying function against the earlier resolved functions. -/
def resolveFunctionE (funcs : List SFunc) (f : Syntax.FnDecl) :
    Except DenoteError SFunc :=
  match f with
  | .mk name params retTy body _ _ _ _ sp =>
      match body with
      | none => .error ⟨sp, .unsupportedItem "function with no body"⟩
      | some b =>
          match Denote.checkNoComptimeParams params.toList with
          | .error e => .error e
          | .ok _ =>
              match resolveParamsE 0 [] params.toList with
              | .error e => .error e
              | .ok (cps, env) =>
                  match resolveRetTyE retTy with
                  | .error e => .error e
                  | .ok ret =>
                      match (resolveBlock ret b).run
                          ({ env := env, next := params.size, funcs := funcs } : RCtx) with
                      | .error e => .error e
                      | .ok (s, _) => .ok ⟨name, sp, cps, ret, s⟩

/-- Resolve every body-carrying function in source order. A call may target
only a function already in the accumulator, so a call to a later function is
rejected. -/
def resolveAll : List Syntax.FnDecl → List SFunc → Except DenoteError (List SFunc)
  | [], acc => .ok acc
  | f :: rest, acc =>
      match resolveFunctionE acc f with
      | .error e => .error e
      | .ok rf => resolveAll rest (acc ++ [rf])

/-! ## Items and the module -/

/-- The accumulated result of scanning a module's items. -/
structure ScanStateE where
  tables : Denote.Tables := {}
  funcs  : List Syntax.FnDecl := []
  names  : List String := []

/-- Scan one top-level item. -/
def scanItemE (acc : ScanStateE) (it : Syntax.Item) : Except DenoteError ScanStateE :=
  match it with
  | .constDecl sp _ name tyOpt init => do
      let (layouts, calls) ← Denote.scanConstInit name tyOpt init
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
                Denote.checkNoComptimeParams params.toList
                .ok { acc with tables :=
                  { acc.tables with
                      externs := acc.tables.externs ++ [⟨name, params, retTy, sp⟩] } }
          else
            match body with
            | none => .error ⟨sp, .unsupportedItem "non-extern function with no body"⟩
            | some _ =>
                if acc.names.contains name then
                  .error ⟨sp, .unsupportedItem s!"duplicate function {name}"⟩
                else
                  .ok { acc with
                    funcs := acc.funcs ++ [f],
                    names := acc.names ++ [name] }

/-- Fold the item list into the accumulated state. -/
def scanItemsE : List Syntax.Item → ScanStateE → Except DenoteError ScanStateE
  | [], acc => .ok acc
  | it :: rest, acc => do
      let acc' ← scanItemE acc it
      scanItemsE rest acc'

/-! ## Denotation -/

/-- A denoted module: the optional resolved surface command, the optional
extended core entry, its well-formedness guarantee, every resolved function in
source order, and the recorded declaration tables. -/
structure Denotation where
  surface   : Option SStmt
  entry     : Option EFunc
  entry_wf  : ∀ f, entry = some f → EFunc.wf f = true
  functions : List SFunc
  externs   : List Denote.ExternDecl
  consts    : List Denote.ConstDecl
  layouts   : List Denote.LayoutDecl
  calls     : List Denote.CallDecl

/-- The total denotation of a surface module: scan the items, resolve every
body-carrying function in source order, and admit the last as the entry. -/
def denote (m : Syntax.Module) : Except DenoteError Denotation :=
  match scanItemsE m.items.toList {} with
  | .error e => .error e
  | .ok st =>
      match resolveAll st.funcs [] with
      | .error e => .error e
      | .ok fs =>
          match fs.getLast? with
          | none =>
              .ok { surface := none
                    entry := none
                    entry_wf := fun f h => by cases h
                    functions := []
                    externs := st.tables.externs
                    consts := st.tables.consts
                    layouts := st.tables.layouts
                    calls := st.tables.calls }
          | some sf =>
              let ef := sf.toE
              if h : ef.wf then
                .ok { surface := some sf.body
                      entry := some ef
                      entry_wf := fun f hf => by cases hf; exact h
                      functions := fs
                      externs := st.tables.externs
                      consts := st.tables.consts
                      layouts := st.tables.layouts
                      calls := st.tables.calls }
              else
                .error ⟨sf.span, .nonWellFormed⟩

end Zjson.JsonSurface.DenoteExt
