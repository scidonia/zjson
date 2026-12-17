/-
Elaborator for the admitted record unit.

The unit is `const Node = extern struct { payload: u32, next: ?*Node };`
followed by one function over the closed node types `bool`, `u32`, `*Node`
and `?*Node`. Elaboration is total and pure: every rejection is a value of
`NodeError` carrying the span of the construct that failed, and every accepted
record unit yields a `NodeModule` whose terms the reversal and verification
items consume directly.
-/

import Zjson.Elab.Basic

namespace Zjson.Elab.Node

/-! ## Node types and their layout -/

/-- The closed node type set. -/
inductive NodeTy where
  | bool
  | u32
  | ptr
  | optPtr
  deriving Repr, BEq, DecidableEq

/-- The field type of a record field. -/
def fieldTy : Surface.NodeField → NodeTy
  | .payload => .u32
  | .next => .optPtr

/-- The spelling of a record field. -/
def fieldName : Surface.NodeField → String
  | .payload => "payload"
  | .next => "next"

/-- Whether a node type is a pointer type (`*Node` or `?*Node`). -/
def isPointerTy : NodeTy → Bool
  | .ptr | .optPtr => true
  | .bool | .u32 => false

/-! ## The typed node term -/

/-- A typed node expression. Every node carries its source span. -/
inductive NodeExpr where
  | boolLit (span : Core.Span) (b : Bool)
  | u32Lit (span : Core.Span) (v : UInt32)
  | nullLit (span : Core.Span)
  | local (span : Core.Span) (id : Core.LocalId) (ty : NodeTy)
  | field (span : Core.Span) (recv : NodeExpr) (field : Surface.NodeField)
  | unwrap (span : Core.Span) (e : NodeExpr)
  | coerceOpt (span : Core.Span) (e : NodeExpr)
  | cmp (span : Core.Span) (op : Core.CmpOp) (a b : NodeExpr)
  | add (span : Core.Span) (a b : NodeExpr)
  | sub (span : Core.Span) (a b : NodeExpr)
  | addWrap (span : Core.Span) (a b : NodeExpr)
  deriving Repr, BEq

/-- The type of a node expression. -/
def NodeExpr.ty : NodeExpr → NodeTy
  | .boolLit _ _ => .bool
  | .u32Lit _ _ => .u32
  | .nullLit _ => .optPtr
  | .local _ _ ty => ty
  | .field _ _ f => fieldTy f
  | .unwrap _ _ => .ptr
  | .coerceOpt _ _ => .optPtr
  | .cmp _ _ _ _ => .bool
  | .add _ _ _ => .u32
  | .sub _ _ _ => .u32
  | .addWrap _ _ _ => .u32

/-- The source span of a node expression. -/
def NodeExpr.span : NodeExpr → Core.Span
  | .boolLit s _ => s
  | .u32Lit s _ => s
  | .nullLit s => s
  | .local s _ _ => s
  | .field s _ _ => s
  | .unwrap s _ => s
  | .coerceOpt s _ => s
  | .cmp s _ _ _ => s
  | .add s _ _ => s
  | .sub s _ _ => s
  | .addWrap s _ _ => s

/-- An elaborated assignment target. -/
inductive NodeLValue where
  | local (id : Core.LocalId) (ty : NodeTy)
  | fieldStore (base : NodeExpr) (field : Surface.NodeField) (ty : NodeTy)
  deriving Repr, BEq

/-- A typed node statement. -/
inductive NodeStmt where
  | skip (span : Core.Span)
  | seq (span : Core.Span) (a b : NodeStmt)
  | decl (span : Core.Span) (m : Core.Mutability) (x : Core.LocalId) (ty : NodeTy)
      (init : NodeExpr) (body : NodeStmt)
  | assign (span : Core.Span) (x : Core.LocalId) (rhs : NodeExpr)
  | fieldStore (span : Core.Span) (base : NodeExpr) (field : Surface.NodeField)
      (value : NodeExpr)
  | block (span : Core.Span) (body : NodeStmt)
  | ite (span : Core.Span) (cond : NodeExpr) (then_ else_ : NodeStmt)
  | while (span : Core.Span) (cond : NodeExpr) (body : NodeStmt)
  | ret (span : Core.Span) (e : NodeExpr)
  deriving Repr, BEq

/-- The source span of a node statement. -/
def NodeStmt.span : NodeStmt → Core.Span
  | .skip s => s
  | .seq s _ _ => s
  | .decl s _ _ _ _ _ => s
  | .assign s _ _ => s
  | .fieldStore s _ _ _ => s
  | .block s _ => s
  | .ite s _ _ _ => s
  | .while s _ _ => s
  | .ret s _ => s

/-- A typed node parameter. -/
structure NodeParam where
  span : Core.Span
  id : Core.LocalId
  ty : NodeTy
  deriving Repr, BEq

/-- A typed node function. -/
structure NodeFunc where
  span : Core.Span
  name : String
  params : List NodeParam
  ret : NodeTy
  body : NodeStmt
  deriving Repr, BEq

/-- An elaborated record unit: the record declaration and its function. -/
structure NodeModule where
  record : Surface.RecordDecl
  func : NodeFunc
  span : Core.Span
  deriving Repr, BEq

/-! ## The closed node rejection vocabulary -/

/-- Why a record unit was rejected. The set is closed, so a caller can dispatch
on the whole vocabulary without inspecting a rendered message. -/
inductive NodeErrorKind where
  /-- The module carries no record unit. -/
  | notRecordUnit
  /-- The record declaration has a name other than `Node`. -/
  | recordName (found : String)
  /-- A record field has a name other than the admitted one. -/
  | recordFieldName (found : String)
  /-- The first field is not `u32`. -/
  | recordPayloadType
  /-- The second field is not `?*Node`. -/
  | recordNextType
  /-- A name is not bound in the current scope. -/
  | unboundName (name : String)
  /-- A binding repeats a name already in scope. -/
  | duplicateBinding (name : String)
  /-- A binding uses a reserved spelling. -/
  | reservedBinding (name : String)
  /-- An assignment targets a `const` binding or a parameter. -/
  | immutableWrite (name : String)
  /-- An `if` or `while` condition is not exactly `bool`. -/
  | nonBoolCondition
  /-- A field is read through an optional pointer. -/
  | fieldOnOptional
  /-- A field is read through a non-pointer receiver. -/
  | fieldOnNonPointer
  /-- `.?` is applied to a non-optional receiver. -/
  | unwrapNonOptional
  /-- `null` is used where `?*Node` is not the expected type. -/
  | nullNeedsPointer
  /-- An ordering operator is applied to a pointer. -/
  | pointerOrdering (op : String)
  /-- An arithmetic operator is applied to a pointer. -/
  | pointerArithmetic (op : String)
  /-- A field-store base is not `*Node`. -/
  | fieldStoreBaseNotPointer
  /-- A field-store base is the optional pointer `?*Node`. -/
  | fieldStoreBaseOptional
  /-- An expression form is not admitted in a record unit. -/
  | unsupportedExpression (form : String)
  /-- A store form is not admitted in a record unit. -/
  | unsupportedStore (form : String)
  /-- A type spelling is not admitted in a record unit. -/
  | unsupportedType (found : String)
  /-- An integer literal has no expected type. -/
  | literalNeedsType
  /-- An integer literal appears where a non-integer type is expected. -/
  | literalAtNonInteger
  /-- An integer literal does not fit `u32`. -/
  | literalOutOfRange (value : Nat)
  /-- Two typed operands do not unify. -/
  | typeMismatch (expected actual : NodeTy)
  /-- A function body contains no terminating statement. -/
  | nonTerminatingBody
  /-- A module holds more than one function. -/
  | multipleFunctions
  /-- A module holds no function. -/
  | noFunction
  deriving Repr, BEq, DecidableEq

/-- A node rejection: the failed construct's span and its kind. -/
structure NodeError where
  span : Core.Span
  kind : NodeErrorKind
  deriving Repr, BEq, DecidableEq

/-! ## Elaboration state -/

/-- A node local declaration. -/
structure Decl where
  id : Core.LocalId
  ty : NodeTy
  «mut» : Core.Mutability

/-- Elaboration state: the name environment, innermost first, and the fresh
identifier counter, which is global to the function. -/
structure Ctx where
  env : List (String × Decl) := []
  next : Nat := 0

/-- The node elaboration monad. -/
abbrev M (α : Type) := StateT Ctx (Except NodeError) α

/-- Lift a pure rejection result into the elaboration monad. -/
def liftExcept {α : Type} (x : Except NodeError α) : M α :=
  fun s =>
    match x with
    | .ok a => .ok (a, s)
    | .error e => .error e

/-- Look up a binding by name in an innermost-first environment. -/
def lookupName (env : List (String × Decl)) (n : String) : Option Decl :=
  match env with
  | [] => none
  | (m, d) :: rest => if m == n then some d else lookupName rest n

/-- Allocate a fresh identifier for a binding and record it in the
environment, returning the declaration. -/
def fresh (name : String) (ty : NodeTy) (m : Core.Mutability) : M Decl := do
  let s ← get
  let d : Decl := ⟨s.next, ty, m⟩
  set { s with env := (name, d) :: s.env, next := s.next + 1 }
  pure d

/-- The spelling of a surface type, for a rejection. -/
def tyName : Surface.Ty → String
  | .bool _ => "bool"
  | .u8 _ => "u8"
  | .u32 _ => "u32"
  | .u64 _ => "u64"
  | .usize _ => "usize"
  | .slice _ isConst _ => if isConst then "[]const u8" else "[]u8"
  | .nodePtr _ => "*Node"
  | .nodeOptPtr _ => "?*Node"

/-- Map an admitted record-unit type to its node type. -/
def nodeTyOf (t : Surface.Ty) : Except NodeError NodeTy :=
  match t with
  | .bool _ => .ok .bool
  | .u32 _ => .ok .u32
  | .nodePtr _ => .ok .ptr
  | .nodeOptPtr _ => .ok .optPtr
  | other => .error ⟨toCoreSpan (Surface.Ty.span other), .unsupportedType (tyName other)⟩

/-- Coerce a node expression to a target type: identity at a matching type,
the `*Node → ?*Node` coercion, and a rejection otherwise. -/
def coerceTo (site : Core.Span) (target : NodeTy) (e : NodeExpr) :
    Except NodeError NodeExpr :=
  if e.ty == target then .ok e
  else
    match e.ty, target with
    | .ptr, .optPtr => .ok (.coerceOpt site e)
    | _, _ => .error ⟨site, .typeMismatch target e.ty⟩

/-- Apply an expected type to an expression node. -/
def applyExpected (expected : Option NodeTy) (sp : Surface.Span)
    (site : Option Core.Span) (e : NodeExpr) : Except NodeError NodeExpr :=
  match expected with
  | none => .ok e
  | some T => coerceTo (siteSpan sp site) T e

/-- Whether a surface expression is an integer literal. -/
def isIntLit : Surface.Expr → Bool
  | .intLit _ _ => true
  | _ => false

/-- Whether a surface expression is the `null` literal. -/
def isNullLit : Surface.Expr → Bool
  | .nullLit _ => true
  | _ => false

/-- Elaborate an integer literal at its expected type. -/
def elabNodeLit (sp : Surface.Span) (expected : Option NodeTy) (v : Nat) :
    Except NodeError NodeExpr :=
  match expected with
  | none => .error ⟨toCoreSpan sp, .literalNeedsType⟩
  | some .u32 =>
      if v > 2 ^ 32 - 1 then .error ⟨toCoreSpan sp, .literalOutOfRange v⟩
      else .ok (.u32Lit (toCoreSpan sp) (UInt32.ofNat v))
  | some _ => .error ⟨toCoreSpan sp, .literalAtNonInteger⟩

/-- The core comparison operator of a surface comparison operator. -/
def cmpOpOf : Surface.BinOp → Core.CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .add => .eq
  | .addWrap => .eq
  | .sub => .eq

/-- The source spelling of a surface binary operator. -/
def binOpName : Surface.BinOp → String
  | .eq => "=="
  | .ne => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .add => "+"
  | .addWrap => "+%"
  | .sub => "-"

/-- The rejection for an ordering or arithmetic operator applied to a pointer
type, when the operator is one and the type is a pointer. -/
def pointerOpError? (sp : Core.Span) (op : Surface.BinOp) (ty : NodeTy) :
    Option NodeError :=
  match op with
  | .lt | .le | .gt | .ge =>
      if isPointerTy ty then some ⟨sp, .pointerOrdering (binOpName op)⟩ else none
  | .add | .sub | .addWrap =>
      if isPointerTy ty then some ⟨sp, .pointerArithmetic (binOpName op)⟩ else none
  | _ => none

/-- Check a binding name against the surface's closed reserved set and the
current environment, outermost rejection first. -/
def checkBinding (sp : Surface.Span) (name : String)
    (env : List (String × Decl)) : Option NodeError :=
  if Surface.isReservedName name then
    some ⟨toCoreSpan sp, .reservedBinding name⟩
  else if env.any (fun entry => entry.1 == name) then
    some ⟨toCoreSpan sp, .duplicateBinding name⟩
  else none

/-- Elaborate a parameter list: identifiers `0..n-1` in source order, all
`const`, rejecting a reserved or repeated name at the later parameter. -/
def elabParams (i : Nat) (seen : List (String × Decl))
    (ps : List Surface.Param) :
    Except NodeError (List NodeParam × List (String × Decl)) :=
  match ps with
  | [] => .ok ([], seen)
  | p :: rest =>
      if Surface.isReservedName p.name then
        .error ⟨toCoreSpan p.span, .reservedBinding p.name⟩
      else if seen.any (fun entry => entry.1 == p.name) then
        .error ⟨toCoreSpan p.span, .duplicateBinding p.name⟩
      else
        match nodeTyOf p.ty with
        | .error e => .error e
        | .ok ty =>
            match elabParams (i + 1) ((p.name, (⟨i, ty, .const⟩ : Decl)) :: seen) rest with
            | .ok (cps, env) =>
                .ok ((⟨toCoreSpan p.span, i, ty⟩ : NodeParam) :: cps, env)
            | .error e => .error e

/-! ## Termination of a body -/

private theorem nodeBlockSizeOf (b : Surface.Block) :
    sizeOf b = 1 + sizeOf b.stmts + sizeOf b.span := by
  cases b
  simp [Surface.Block.stmts, Surface.Block.span]

private theorem nodeStmtsSizeOf (ss : Array Surface.Stmt) :
    sizeOf ss = 1 + sizeOf ss.toList := rfl

#print axioms nodeBlockSizeOf
#print axioms nodeStmtsSizeOf

attribute [local simp] nodeBlockSizeOf nodeStmtsSizeOf

/-! ## The elaborator -/

mutual

  /-- Elaborate an expression at an expected type. -/
  def elabExpr (expected : Option NodeTy) (site : Option Core.Span)
      (e : Surface.Expr) : M NodeExpr :=
    match e with
    | .intLit sp v => liftExcept (elabNodeLit sp expected v)
    | .boolLit sp b => do
        let node : NodeExpr := .boolLit (toCoreSpan sp) b
        liftExcept (applyExpected expected sp site node)
    | .nullLit sp =>
        match expected with
        | some .optPtr => pure (.nullLit (toCoreSpan sp))
        | _ => throw (⟨toCoreSpan sp, .nullNeedsPointer⟩ : NodeError)
    | .var sp name => do
        let ctx ← get
        match lookupName ctx.env name with
        | none => throw (⟨toCoreSpan sp, .unboundName name⟩ : NodeError)
        | some d => do
            let node : NodeExpr := .local (toCoreSpan sp) d.id d.ty
            liftExcept (applyExpected expected sp site node)
    | .field sp recv f => do
        let r' ← elabExpr none none recv
        let rsp := toCoreSpan (Surface.Expr.span recv)
        match r'.ty with
        | .optPtr => throw (⟨rsp, .fieldOnOptional⟩ : NodeError)
        | .ptr => do
            let node : NodeExpr := .field (toCoreSpan sp) r' f
            liftExcept (applyExpected expected sp site node)
        | _ => throw (⟨rsp, .fieldOnNonPointer⟩ : NodeError)
    | .unwrap sp inner => do
        let i' ← elabExpr none none inner
        let isp := toCoreSpan (Surface.Expr.span inner)
        match i'.ty with
        | .optPtr => do
            let node : NodeExpr := .unwrap (toCoreSpan sp) i'
            liftExcept (applyExpected expected sp site node)
        | _ => throw (⟨isp, .unwrapNonOptional⟩ : NodeError)
    | .bin sp op a b => do
        let aLit := isIntLit a
        let bLit := isIntLit b
        let aNull := isNullLit a
        let bNull := isNullLit b
        let node ←
          if (op == .eq || op == .ne) && (aNull || bNull) then do
            if aNull && bNull then
              throw (⟨toCoreSpan (Surface.Expr.span a), .nullNeedsPointer⟩ : NodeError)
            else if aNull then do
              let o' ← elabExpr none none b
              let nullE : NodeExpr := .nullLit (toCoreSpan (Surface.Expr.span a))
              let osp := toCoreSpan (Surface.Expr.span b)
              match o'.ty with
              | .ptr => pure (.cmp (toCoreSpan sp) (cmpOpOf op) nullE (.coerceOpt osp o'))
              | .optPtr => pure (.cmp (toCoreSpan sp) (cmpOpOf op) nullE o')
              | _ => throw (⟨osp, .typeMismatch .optPtr o'.ty⟩ : NodeError)
            else do
              let o' ← elabExpr none none a
              let nullE : NodeExpr := .nullLit (toCoreSpan (Surface.Expr.span b))
              let osp := toCoreSpan (Surface.Expr.span a)
              match o'.ty with
              | .ptr => pure (.cmp (toCoreSpan sp) (cmpOpOf op) (.coerceOpt osp o') nullE)
              | .optPtr => pure (.cmp (toCoreSpan sp) (cmpOpOf op) o' nullE)
              | _ => throw (⟨osp, .typeMismatch .optPtr o'.ty⟩ : NodeError)
          else if aNull || bNull then
            match op with
            | .lt | .le | .gt | .ge =>
                throw (⟨toCoreSpan sp, .pointerOrdering (binOpName op)⟩ : NodeError)
            | _ =>
                throw (⟨toCoreSpan sp, .pointerArithmetic (binOpName op)⟩ : NodeError)
          else if aLit && bLit then
            throw (⟨toCoreSpan (Surface.Expr.span a), .literalNeedsType⟩ : NodeError)
          else do
            let (x, y) ←
              if aLit then do
                let y ← elabExpr none none b
                match pointerOpError? (toCoreSpan sp) op y.ty with
                | some err => throw err
                | none => do
                    let x ← elabExpr (some y.ty) none a
                    pure (x, y)
              else if bLit then do
                let x ← elabExpr none none a
                match pointerOpError? (toCoreSpan sp) op x.ty with
                | some err => throw err
                | none => do
                    let y ← elabExpr (some x.ty) none b
                    pure (x, y)
              else do
                let x ← elabExpr none none a
                let y ← elabExpr none none b
                pure (x, y)
            match op with
            | .eq | .ne => do
                let (x', y') ←
                  if isPointerTy x.ty && isPointerTy y.ty then
                    match x.ty, y.ty with
                    | .ptr, .optPtr =>
                        pure ((.coerceOpt (toCoreSpan (Surface.Expr.span a)) x : NodeExpr), y)
                    | .optPtr, .ptr =>
                        pure (x, (.coerceOpt (toCoreSpan (Surface.Expr.span b)) y : NodeExpr))
                    | _, _ => pure (x, y)
                  else if x.ty == y.ty then pure (x, y)
                  else
                    throw (⟨toCoreSpan sp, .typeMismatch x.ty y.ty⟩ : NodeError)
                pure (.cmp (toCoreSpan sp) (cmpOpOf op) x' y')
            | .lt | .le | .gt | .ge => do
                if isPointerTy x.ty || isPointerTy y.ty then
                  throw (⟨toCoreSpan sp, .pointerOrdering (binOpName op)⟩ : NodeError)
                else if x.ty == .u32 && y.ty == .u32 then
                  pure (.cmp (toCoreSpan sp) (cmpOpOf op) x y)
                else
                  throw (⟨toCoreSpan sp, .typeMismatch x.ty y.ty⟩ : NodeError)
            | .add | .sub | .addWrap => do
                if isPointerTy x.ty || isPointerTy y.ty then
                  throw (⟨toCoreSpan sp, .pointerArithmetic (binOpName op)⟩ : NodeError)
                else if x.ty == .u32 && y.ty == .u32 then
                  match op with
                  | .add => pure (.add (toCoreSpan sp) x y)
                  | .sub => pure (.sub (toCoreSpan sp) x y)
                  | _ => pure (.addWrap (toCoreSpan sp) x y)
                else
                  throw (⟨toCoreSpan sp, .typeMismatch x.ty y.ty⟩ : NodeError)
        liftExcept (applyExpected expected sp site node)
    | .len sp _ =>
        throw (⟨toCoreSpan sp, .unsupportedExpression ".len"⟩ : NodeError)
    | .index sp _ _ =>
        throw (⟨toCoreSpan sp, .unsupportedExpression "index"⟩ : NodeError)
    | .subslice sp _ _ _ =>
        throw (⟨toCoreSpan sp, .unsupportedExpression "subslice"⟩ : NodeError)
    | .ascribe sp _ _ =>
        throw (⟨toCoreSpan sp, .unsupportedExpression "@as"⟩ : NodeError)
    | .intCast sp _ =>
        throw (⟨toCoreSpan sp, .unsupportedExpression "@intCast"⟩ : NodeError)
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf; omega)

  /-- Elaborate an assignment target. -/
  def elabLValue (l : Surface.LValue) : M NodeLValue :=
    match l with
    | .local sp name => do
        let ctx ← get
        match lookupName ctx.env name with
        | none => throw (⟨toCoreSpan sp, .unboundName name⟩ : NodeError)
        | some d =>
            if d.mut != .var then
              throw (⟨toCoreSpan sp, .immutableWrite name⟩ : NodeError)
            else pure (.local d.id d.ty)
    | .fieldStore _ base f => do
        let b' ← elabExpr none none base
        let bsp := toCoreSpan (Surface.Expr.span base)
        match b'.ty with
        | .ptr => pure (.fieldStore b' f (fieldTy f))
        | .optPtr => throw (⟨bsp, .fieldStoreBaseOptional⟩ : NodeError)
        | _ => throw (⟨bsp, .fieldStoreBaseNotPointer⟩ : NodeError)
    | .byteStore sp _ _ =>
        throw (⟨toCoreSpan sp, .unsupportedStore "byte store"⟩ : NodeError)

  /-- Elaborate a statement list as a sequence. -/
  def elabStmts (retTy : NodeTy) (ss : List Surface.Stmt)
      (blockSpan : Core.Span) : M NodeStmt :=
    match ss with
    | [] => pure (.skip blockSpan)
    | s :: rest =>
        match s with
        | .letConst sp name tyOpt init => do
            let ctx ← get
            match checkBinding sp name ctx.env with
            | some err => throw err
            | none =>
                match tyOpt with
                | some sty => do
                    let ty ← liftExcept (nodeTyOf sty)
                    let init' ← elabExpr (some ty) none init
                    let d ← fresh name ty .const
                    let body ← elabStmts retTy rest blockSpan
                    pure (.decl (toCoreSpan sp) .const d.id d.ty init' body)
                | none => do
                    let init' ← elabExpr none none init
                    let d ← fresh name init'.ty .const
                    let body ← elabStmts retTy rest blockSpan
                    pure (.decl (toCoreSpan sp) .const d.id d.ty init' body)
        | .letVar sp name tyOpt init => do
            let ctx ← get
            match checkBinding sp name ctx.env with
            | some err => throw err
            | none =>
                match tyOpt with
                | some sty => do
                    let ty ← liftExcept (nodeTyOf sty)
                    let init' ← elabExpr (some ty) none init
                    let d ← fresh name ty .var
                    let body ← elabStmts retTy rest blockSpan
                    pure (.decl (toCoreSpan sp) .var d.id d.ty init' body)
                | none => do
                    let init' ← elabExpr none none init
                    let d ← fresh name init'.ty .var
                    let body ← elabStmts retTy rest blockSpan
                    pure (.decl (toCoreSpan sp) .var d.id d.ty init' body)
        | .assign sp lhs value => do
            match ← elabLValue lhs with
            | .local id ty => do
                let rhs ← elabExpr (some ty) none value
                let body ← elabStmts retTy rest blockSpan
                pure (.seq (joinSpan (toCoreSpan sp) body.span)
                  (.assign (toCoreSpan sp) id rhs) body)
            | .fieldStore base f ty => do
                let rhs ← elabExpr (some ty) none value
                let body ← elabStmts retTy rest blockSpan
                pure (.seq (joinSpan (toCoreSpan sp) body.span)
                  (.fieldStore (toCoreSpan sp) base f rhs) body)
        | .nestedBlock b => do
            let head ← elabBlock retTy b
            let body ← elabStmts retTy rest blockSpan
            pure (.seq (joinSpan (toCoreSpan b.span) body.span) head body)
        | .ifThen sp cond thenB elseB => do
            let c' ← elabExpr none none cond
            if c'.ty != .bool then
              throw (⟨toCoreSpan (Surface.Expr.span cond), .nonBoolCondition⟩ : NodeError)
            else do
              let t' ← elabBlock retTy thenB
              let e' ← match elseB with
                | some b => elabBlock retTy b
                | none => pure (.skip (toCoreSpan sp))
              let body ← elabStmts retTy rest blockSpan
              pure (.seq (joinSpan (toCoreSpan sp) body.span)
                (.ite (toCoreSpan sp) c' t' e') body)
        | .whileLoop sp cond bodyB => do
            let c' ← elabExpr none none cond
            if c'.ty != .bool then
              throw (⟨toCoreSpan (Surface.Expr.span cond), .nonBoolCondition⟩ : NodeError)
            else do
              let b' ← elabBlock retTy bodyB
              let body ← elabStmts retTy rest blockSpan
              pure (.seq (joinSpan (toCoreSpan sp) body.span)
                (.while (toCoreSpan sp) c' b') body)
        | .ret sp value => do
            let v' ← elabExpr (some retTy) none value
            let body ← elabStmts retTy rest blockSpan
            pure (.seq (joinSpan (toCoreSpan sp) body.span)
              (.ret (toCoreSpan sp) v') body)
  termination_by sizeOf ss
  decreasing_by all_goals (simp_wf; omega)

  /-- Elaborate a block: a `block` node over its statements, with the names
  it introduces leaving scope afterwards while its fresh identifiers persist. -/
  def elabBlock (retTy : NodeTy) (b : Surface.Block) : M NodeStmt := do
    let saved := (← get).env
    let inner ← elabStmts retTy b.stmts.toList (toCoreSpan b.span)
    modify fun s => { s with env := saved }
    pure (.block (toCoreSpan b.span) inner)
  termination_by sizeOf b
  decreasing_by
    simp_wf
    have _h1 : sizeOf b = 1 + sizeOf b.stmts + sizeOf b.span := by
      cases b; simp [Surface.Block.stmts, Surface.Block.span]
    have _h2 : sizeOf b.stmts = 1 + sizeOf b.stmts.toList := rfl
    omega

end

/-- Validate the admitted record shape: name `Node`, then `payload: u32` and
`next: ?*Node`. -/
def checkRecord (r : Surface.RecordDecl) : Except NodeError Unit :=
  if r.name != "Node" then
    .error ⟨toCoreSpan r.nameSpan, .recordName r.name⟩
  else
    match r.fields.toList with
    | [f1, f2] =>
        if f1.name != "payload" then
          .error ⟨toCoreSpan f1.nameSpan, .recordFieldName f1.name⟩
        else
          match f1.ty with
          | .u32 _ =>
              if f2.name != "next" then
                .error ⟨toCoreSpan f2.nameSpan, .recordFieldName f2.name⟩
              else
                match f2.ty with
                | .nodeOptPtr _ => .ok ()
                | other =>
                    .error ⟨toCoreSpan (Surface.Ty.span other), .recordNextType⟩
          | other =>
              .error ⟨toCoreSpan (Surface.Ty.span other), .recordPayloadType⟩
    | _ =>
        .error ⟨toCoreSpan r.span, .recordFieldName "field count"⟩

/-- Elaborate a parsed record unit. -/
def elaborateNode (m : Surface.Module) : Except NodeError NodeModule :=
  match m.nodeUnit with
  | none => .error ⟨toCoreSpan m.span, .notRecordUnit⟩
  | some u =>
      match checkRecord u.record with
      | .error e => .error e
      | .ok () =>
          match nodeTyOf u.func.retTy with
          | .error e => .error e
          | .ok retTy =>
              match elabParams 0 [] u.func.params.toList with
              | .error e => .error e
              | .ok (params, env) =>
                  if !terminatesBlock u.func.body then
                    .error ⟨toCoreSpan (closingBrace (Surface.Block.span u.func.body)),
                      .nonTerminatingBody⟩
                  else
                    match (elabBlock retTy u.func.body).run
                        { env := env, next := u.func.params.size } with
                    | .error e => .error e
                    | .ok (body, _) =>
                        .ok { record := u.record,
                              func := { span := toCoreSpan u.func.span,
                                        name := u.func.name, params := params,
                                        ret := retTy, body := body },
                              span := toCoreSpan m.span }

end Zjson.Elab.Node
