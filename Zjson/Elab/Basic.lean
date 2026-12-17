/-
The elaborator: name resolution, mutability, the admitted coercions, and the
typed core term produced from a surface module.

Elaboration is total and pure: every rejection is a value of `ElabError`
carrying the span of the construct that failed, and every accepted program
yields a `Core.Func` whose expressions and statements are well formed.
-/

import Zjson.Core.Basic
import Zjson.Surface.Ast
import Zjson.Elab.Error

namespace Zjson.Elab

/-! ## Spans -/

/-- Surface and core spans are both half-open byte ranges; conversion is
field-for-field. -/
def toCoreSpan (s : Surface.Span) : Core.Span := ⟨s.start, s.stop⟩

/-- The range from the first span's start to the second span's stop.
Callers pass the two in source order. -/
def joinSpan (a b : Core.Span) : Core.Span := ⟨a.start, b.stop⟩

/-- The span attributed to an expression node's expected-type coercion: the
node's own span unless an enclosing `@as` overrides it. -/
def siteSpan (sp : Surface.Span) (site : Option Core.Span) : Core.Span :=
  match site with
  | some s => s
  | none => toCoreSpan sp

/-! ## Context and monad -/

/-- Elaboration state: the name environment, innermost first, and the fresh
identifier counter, which is global to the function. -/
structure Ctx where
  env : List (String × Core.LocalDecl) := []
  next : Nat := 0

/-- The elaboration monad: a rejection at its span, or a value and the
advanced state. -/
abbrev M (α : Type) := StateT Ctx (Except ElabError) α

/-- Lift a pure rejection result into the elaboration monad. -/
def liftExcept {α : Type} (x : Except ElabError α) : M α :=
  fun s =>
    match x with
    | .ok a => .ok (a, s)
    | .error e => .error e

/-! ## Types and names -/

/-- Map a surface type to its core type. The parser admits only the seven
core spellings, and a slice element is always `u8`. -/
def elabTy : Surface.Ty → Core.Ty
  | .bool _ => .bool
  | .u8 _ => .u8
  | .u32 _ => .u32
  | .u64 _ => .u64
  | .usize _ => .usize
  | .slice _ isConst _ => match isConst with
      | true => .sliceConstU8
      | false => .sliceU8
  -- A directly constructed module may place these types in `funcs`, outside
  -- the scalar elaborator's domain; `parse` never does, because a record unit
  -- lives in `Module.nodeUnit` with an empty `funcs`. The pointer-width image
  -- exists only to keep `elaborate` total, not as an admission.
  | .nodePtr _ => .usize
  | .nodeOptPtr _ => .usize

/-- Look up a binding by name in an innermost-first environment. -/
def lookupName (env : List (String × Core.LocalDecl)) (n : String) :
    Option Core.LocalDecl :=
  match env with
  | [] => none
  | (m, d) :: rest => if m == n then some d else lookupName rest n

/-- Allocate a fresh identifier for a binding and record it in the
environment, returning the declaration. -/
def fresh (name : String) (ty : Core.Ty) (m : Core.Mutability) :
    M Core.LocalDecl := do
  let s ← get
  let d : Core.LocalDecl := ⟨s.next, ty, m⟩
  set { s with env := (name, d) :: s.env, next := s.next + 1 }
  pure d

/-! ## Coercions -/

/-- The eight admitted coercions, as a pair test. Identity is not a
coercion; a same-type pair needs no node. -/
def coercion? («from» to : Core.Ty) : Option Core.Coercion :=
  match «from», to with
  | .u8, .u32 => some .u8ToU32
  | .u8, .u64 => some .u8ToU64
  | .u8, .usize => some .u8ToUsize
  | .u32, .u64 => some .u32ToU64
  | .u32, .usize => some .u32ToUsize
  | .u64, .usize => some .u64ToUsize
  | .usize, .u64 => some .usizeToU64
  | .sliceU8, .sliceConstU8 => some .sliceU8ToConst
  | _, _ => none

/-- The coercion subset admitted between arithmetic and comparison operands:
the widening pairs only, never the same-width `u64`/`usize` conversions. -/
def arithCoercion? («from» to : Core.Ty) : Option Core.Coercion :=
  match «from», to with
  | .u8, .u32 => some .u8ToU32
  | .u8, .u64 => some .u8ToU64
  | .u8, .usize => some .u8ToUsize
  | .u32, .u64 => some .u32ToU64
  | .u32, .usize => some .u32ToUsize
  | _, _ => none

/-- Coerce an expression to a target type: the identity at a matching type,
an admitted coercion node at a coercible pair, and a rejection otherwise. -/
def coerceTo (site : Core.Span) (target : Core.Ty) (e : Core.Expr) :
    Except ElabError Core.Expr :=
  if e.ty == target then .ok e
  else
    match coercion? e.ty target with
    | some c => .ok (.coerce site c e)
    | none => .error ⟨site, .coercionRejected e.ty target⟩

/-! ## Literals -/

/-- Elaborate an integer literal directly at its expected type: the literal
constructor for that type after the width check. A literal is never coerced. -/
def elabLit (sp : Surface.Span) (expected : Option Core.Ty) (v : Nat) :
    Except ElabError Core.Expr :=
  match expected with
  | none => .error ⟨toCoreSpan sp, .literalNeedsType⟩
  | some T =>
      if !T.isUnsigned then .error ⟨toCoreSpan sp, .literalAtNonInteger T⟩
      else if v > T.maxValue then .error ⟨toCoreSpan sp, .literalOutOfRange v T⟩
      else
        match T with
        | .u8 => .ok (.u8Lit (toCoreSpan sp) (UInt8.ofNat v))
        | .u32 => .ok (.u32Lit (toCoreSpan sp) (UInt32.ofNat v))
        | .u64 => .ok (.u64Lit (toCoreSpan sp) (UInt64.ofNat v))
        | .usize => .ok (.usizeLit (toCoreSpan sp) (UInt64.ofNat v))
        | .bool | .sliceConstU8 | .sliceU8 =>
            .error ⟨toCoreSpan sp, .literalAtNonInteger T⟩
        | .manyPtr _ _ | .ptr _ _ =>
            .error ⟨toCoreSpan sp, .literalAtNonInteger T⟩

/-- Whether an expression is an integer literal. -/
def isIntLit : Surface.Expr → Bool
  | .intLit _ _ => true
  | _ => false

/-- The span and value of an integer literal, when the expression is one. -/
def intLit? : Surface.Expr → Option (Surface.Span × Nat)
  | .intLit sp v => some (sp, v)
  | _ => none

/-! ## Assignment targets -/

/-- An elaborated assignment target: a local to assign, or a slice base and
index to store through. -/
inductive LvPlan where
  | local (id : Core.LocalId) (ty : Core.Ty)
  | store (base idx : Core.Expr)

/-- Check a binding name against the surface's closed reserved set
(`Surface.isReservedName`, shared with the parser) and the current environment,
outermost rejection first. The parser already refuses these spellings, so this
guard covers a caller that hands `elaborate` a directly constructed `Module`. -/
def checkBinding (sp : Surface.Span) (name : String)
    (env : List (String × Core.LocalDecl)) : Option ElabError :=
  if Surface.isReservedName name then
    some ⟨toCoreSpan sp, .reservedBinding name⟩
  else if env.any (fun entry => entry.1 == name) then
    some ⟨toCoreSpan sp, .duplicateBinding name⟩
  else none

/-- Elaborate a parameter list: identifiers `0..n-1` in source order, all
`const`, rejecting a reserved or repeated name at the later parameter. -/
def elabParams (i : Nat) (seen : List (String × Core.LocalDecl))
    (ps : List Surface.Param) :
    Except ElabError (List Core.Param × List (String × Core.LocalDecl)) :=
  match ps with
  | [] => .ok ([], seen)
  | p :: rest =>
      if Surface.isReservedName p.name then
        .error ⟨toCoreSpan p.span, .reservedBinding p.name⟩
      else if seen.any (fun entry => entry.1 == p.name) then
        .error ⟨toCoreSpan p.span, .duplicateBinding p.name⟩
      else
        match elabParams (i + 1)
            ((p.name, (⟨i, elabTy p.ty, .const⟩ : Core.LocalDecl)) :: seen) rest with
        | .ok (cps, env) =>
            .ok ((⟨toCoreSpan p.span, i, elabTy p.ty⟩ : Core.Param) :: cps, env)
        | .error e => .error e

/-! ## The elaborator -/

mutual

  /-- Elaborate an expression at an expected type. `site` is the span of the
  node's expected-type coercion, `none` meaning the node's own span. -/
  def elabExpr (expected : Option Core.Ty) (site : Option Core.Span)
      (e : Surface.Expr) : M Core.Expr :=
    match e with
    | .intLit sp v => liftExcept (elabLit sp expected v)
    | .boolLit sp b => do
        let node : Core.Expr := .boolLit (toCoreSpan sp) b
        match expected with
        | none => pure node
        | some T => liftExcept (coerceTo (siteSpan sp site) T node)
    | .var sp name => do
        let ctx ← get
        match lookupName ctx.env name with
        | none => throw (⟨toCoreSpan sp, .unboundName name⟩ : ElabError)
        | some d => do
            let node : Core.Expr := .local (toCoreSpan sp) d.id d.ty
            match expected with
            | none => pure node
            | some T => liftExcept (coerceTo (siteSpan sp site) T node)
    | .bin sp op a b => do
        let req : Core.TyReq :=
          match op with
          | .eq | .ne => .scalar
          | _ => .unsigned
        let litA := isIntLit a
        let litB := isIntLit b
        let (x, y) ←
          if litA && litB then
            match expected with
            | none =>
                throw (⟨toCoreSpan (Surface.Expr.span a), .literalNeedsType⟩ : ElabError)
            | some T =>
                if !T.isUnsigned then
                  throw (⟨toCoreSpan (Surface.Expr.span a),
                    .literalAtNonInteger T⟩ : ElabError)
                else do
                  let x ← elabExpr (some T) none a
                  let y ← elabExpr (some T) none b
                  pure (x, y)
          else if litA then do
            let y ← elabExpr none none b
            if !(Core.Ty.wf req y.ty) then
              throw (⟨toCoreSpan (Surface.Expr.span b),
                .operandNotAdmitted req y.ty⟩ : ElabError)
            else do
              let x ← elabExpr (some y.ty) none a
              pure (x, y)
          else if litB then do
            let x ← elabExpr none none a
            if !(Core.Ty.wf req x.ty) then
              throw (⟨toCoreSpan (Surface.Expr.span a),
                .operandNotAdmitted req x.ty⟩ : ElabError)
            else do
              let y ← elabExpr (some x.ty) none b
              pure (x, y)
          else do
            let x ← elabExpr none none a
            let y ← elabExpr none none b
            if !(Core.Ty.wf req x.ty) then
              throw (⟨toCoreSpan (Surface.Expr.span a),
                .operandNotAdmitted req x.ty⟩ : ElabError)
            else if !(Core.Ty.wf req y.ty) then
              throw (⟨toCoreSpan (Surface.Expr.span b),
                .operandNotAdmitted req y.ty⟩ : ElabError)
            else pure (x, y)
        let (x', y') ←
          if x.ty == y.ty then pure (x, y)
          else
            match arithCoercion? x.ty y.ty with
            | some c =>
                pure ((.coerce (toCoreSpan (Surface.Expr.span a)) c x : Core.Expr), y)
            | none =>
                match arithCoercion? y.ty x.ty with
                | some c =>
                    pure (x, (.coerce (toCoreSpan (Surface.Expr.span b)) c y : Core.Expr))
                | none =>
                    throw (⟨toCoreSpan sp, .typeMismatch x.ty y.ty⟩ : ElabError)
        let node : Core.Expr :=
          match op with
          | .add => .add (toCoreSpan sp) x' y'
          | .sub => .sub (toCoreSpan sp) x' y'
          | .addWrap => .addWrap (toCoreSpan sp) x' y'
          | .eq => .cmp (toCoreSpan sp) .eq x' y'
          | .ne => .cmp (toCoreSpan sp) .ne x' y'
          | .lt => .cmp (toCoreSpan sp) .lt x' y'
          | .le => .cmp (toCoreSpan sp) .le x' y'
          | .gt => .cmp (toCoreSpan sp) .gt x' y'
          | .ge => .cmp (toCoreSpan sp) .ge x' y'
        match expected with
        | none => pure node
        | some T => liftExcept (coerceTo (siteSpan sp site) T node)
    | .len sp s => do
        let s' ← elabExpr none none s
        if !(Core.Ty.wf .slice s'.ty) then
          throw (⟨toCoreSpan (Surface.Expr.span s),
            .operandNotAdmitted .slice s'.ty⟩ : ElabError)
        else do
          let node : Core.Expr := .len (toCoreSpan sp) s'
          match expected with
          | none => pure node
          | some T => liftExcept (coerceTo (siteSpan sp site) T node)
    | .index sp s idx => do
        let s' ← elabExpr none none s
        if !(Core.Ty.wf .slice s'.ty) then
          throw (⟨toCoreSpan (Surface.Expr.span s),
            .operandNotAdmitted .slice s'.ty⟩ : ElabError)
        else do
          let i' ← elabExpr (some .usize) none idx
          let node : Core.Expr := .loadByte (toCoreSpan sp) s' i'
          match expected with
          | none => pure node
          | some T => liftExcept (coerceTo (siteSpan sp site) T node)
    | .subslice sp s lo hi => do
        let s' ← elabExpr none none s
        if !(Core.Ty.wf .slice s'.ty) then
          throw (⟨toCoreSpan (Surface.Expr.span s),
            .operandNotAdmitted .slice s'.ty⟩ : ElabError)
        else do
          let lo' ← elabExpr (some .usize) none lo
          let hi' ← elabExpr (some .usize) none hi
          let node : Core.Expr := .subslice (toCoreSpan sp) s' lo' hi'
          match expected with
          | none => pure node
          | some T => liftExcept (coerceTo (siteSpan sp site) T node)
    | .ascribe sp ty x => do
        let inner ← elabExpr (some (elabTy ty)) (some (toCoreSpan sp)) x
        match expected with
        | none => pure inner
        | some T => liftExcept (coerceTo (toCoreSpan sp) T inner)
    | .intCast sp x =>
        match expected with
        | none => throw (⟨toCoreSpan sp, .castNeedsExpected⟩ : ElabError)
        | some T =>
            match intLit? x with
            | some (lsp, v) => liftExcept (elabLit lsp (some T) v)
            | none => do
                let x' ← elabExpr none none x
                liftExcept (coerceTo (toCoreSpan sp) T x')
    -- Record-unit expressions are outside the scalar elaborator's domain: the
    -- parser never places them in `Module.funcs`, so these arms are reachable
    -- only by direct construction of a record-free module.
    | .nullLit sp =>
        throw (⟨toCoreSpan sp, .operandNotAdmitted .any .usize⟩ : ElabError)
    | .field sp _ _ =>
        throw (⟨toCoreSpan sp, .operandNotAdmitted .any .usize⟩ : ElabError)
    | .unwrap sp _ =>
        throw (⟨toCoreSpan sp, .operandNotAdmitted .any .usize⟩ : ElabError)
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf; omega)

  /-- Elaborate an assignment target to a local assignment or a slice store,
  applying the store-target rule. -/
  def elabLValue (l : Surface.LValue) : M LvPlan :=
    match l with
    | .local sp name => do
        let ctx ← get
        match lookupName ctx.env name with
        | none => throw (⟨toCoreSpan sp, .unboundName name⟩ : ElabError)
        | some d =>
            if d.mut != .var then
              throw (⟨toCoreSpan sp, .immutableWrite name⟩ : ElabError)
            else pure (.local d.id d.ty)
    | .byteStore sp base idx =>
        match base with
        | .var bsp name => do
            let ctx ← get
            match lookupName ctx.env name with
            | none => throw (⟨toCoreSpan bsp, .unboundName name⟩ : ElabError)
            | some d =>
                if d.ty == .sliceU8 then do
                  let i' ← elabExpr (some .usize) none idx
                  pure (.store (.local (toCoreSpan bsp) d.id d.ty) i')
                else if d.ty == .sliceConstU8 then
                  throw (⟨toCoreSpan sp, .readonlyStore⟩ : ElabError)
                else
                  throw (⟨toCoreSpan sp, .nonStoreTarget⟩ : ElabError)
        | _ => throw (⟨toCoreSpan sp, .nonStoreTarget⟩ : ElabError)
    | .fieldStore sp _ _ =>
        throw (⟨toCoreSpan sp, .nonStoreTarget⟩ : ElabError)

  /-- Elaborate a statement list as a sequence: declarations wrap their tail,
  other statements sequence onto it, and an empty list is `skip` at the block
  span. -/
  def elabStmts (retTy : Core.Ty) (ss : List Surface.Stmt)
      (blockSpan : Core.Span) : M Core.Stmt :=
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
                    let ty := elabTy sty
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
                    let ty := elabTy sty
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
            | .store base idx => do
                let v ← elabExpr (some .u8) none value
                let body ← elabStmts retTy rest blockSpan
                pure (.seq (joinSpan (toCoreSpan sp) body.span)
                  (.store (toCoreSpan sp) base idx v) body)
        | .nestedBlock b => do
            let head ← elabBlock retTy b
            let body ← elabStmts retTy rest blockSpan
            pure (.seq (joinSpan (toCoreSpan b.span) body.span) head body)
        | .ifThen sp cond thenB elseB => do
            let c' ← elabExpr none none cond
            if c'.ty != .bool then
              throw (⟨toCoreSpan (Surface.Expr.span cond),
                .typeMismatch .bool c'.ty⟩ : ElabError)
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
              throw (⟨toCoreSpan (Surface.Expr.span cond),
                .typeMismatch .bool c'.ty⟩ : ElabError)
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
  def elabBlock (retTy : Core.Ty) (b : Surface.Block) : M Core.Stmt := do
    let saved := (← get).env
    let inner ← elabStmts retTy b.stmts.toList (toCoreSpan b.span)
    modify fun s => { s with env := saved }
    pure (.block (toCoreSpan b.span) inner)
  termination_by sizeOf b
  decreasing_by
    simp_wf
    have h1 : sizeOf b = 1 + sizeOf b.stmts + sizeOf b.span := by
      cases b; simp [Surface.Block.stmts, Surface.Block.span]
    have h2 : sizeOf b.stmts = 1 + sizeOf b.stmts.toList := rfl
    omega

end

/-! ## Termination of a body -/

/-- A block's size decomposes into its statement array and its span; the
recursion into a block's statements decreases this measure. -/
private theorem blockSizeOf (b : Surface.Block) :
    sizeOf b = 1 + sizeOf b.stmts + sizeOf b.span := by
  cases b
  simp [Surface.Block.stmts, Surface.Block.span]

/-- The size of a statement array is one more than the size of its list. -/
private theorem stmtsSizeOf (ss : Array Surface.Stmt) :
    sizeOf ss = 1 + sizeOf ss.toList := rfl

#print axioms blockSizeOf
#print axioms stmtsSizeOf

attribute [local simp] blockSizeOf stmtsSizeOf

mutual

  /-- Whether a statement terminates: a `return`, a terminating nested block,
  or an `if` whose every branch terminates. -/
  def terminatesStmt (s : Surface.Stmt) : Bool :=
    match s with
    | .letConst _ _ _ _ => false
    | .letVar _ _ _ _ => false
    | .assign _ _ _ => false
    | .nestedBlock b => terminatesList b.stmts.toList
    | .ifThen _ _ thenB elseB =>
        terminatesList thenB.stmts.toList &&
        (match elseB with
         | some b => terminatesList b.stmts.toList
         | none => false)
    | .whileLoop _ _ _ => false
    | .ret _ _ => true
  termination_by sizeOf s
  decreasing_by all_goals (simp_wf; omega)

  /-- Whether a statement list contains a terminating statement. -/
  def terminatesList (ss : List Surface.Stmt) : Bool :=
    match ss with
    | [] => false
    | s :: rest => terminatesStmt s || terminatesList rest
  termination_by sizeOf ss
  decreasing_by all_goals (simp_wf; omega)

end

/-- Whether a block's statement list terminates. -/
def terminatesBlock (b : Surface.Block) : Bool := terminatesList b.stmts.toList

/-- The closing brace of a block: the last byte of its span. -/
def closingBrace (s : Surface.Span) : Surface.Span := ⟨s.stop - 1, s.stop⟩

/-! ## Entry points -/

/-- Elaborate one function: result type, then parameters, then the body's
termination, then the body. -/
def elaborateFunc (f : Surface.Func) : Except ElabError Core.Func :=
  if !(Core.Ty.wf .scalar (elabTy f.retTy)) then
    .error ⟨toCoreSpan (Surface.Ty.span f.retTy), .nonScalarResult (elabTy f.retTy)⟩
  else
    match elabParams 0 [] f.params.toList with
    | .error e => .error e
    | .ok (params, env) =>
        if !(terminatesBlock f.body) then
          .error ⟨toCoreSpan (closingBrace (Surface.Block.span f.body)),
            .nonTerminatingBody⟩
        else
          match (elabBlock (elabTy f.retTy) f.body).run
              { env := env, next := f.params.size } with
          | .error e => .error e
          | .ok (body, _) =>
              .ok { span := toCoreSpan f.span, name := f.name, params := params,
                    ret := elabTy f.retTy, body := body }

/-- Elaborate a module: exactly one function, and that function's term. -/
def elaborate (m : Surface.Module) : Except ElabError Core.Func :=
  match m.funcs.toList with
  | [] => .error ⟨toCoreSpan m.span, .noFunction⟩
  | [f] => elaborateFunc f
  | _ :: g :: _ => .error ⟨toCoreSpan g.span, .multipleFunctions⟩

end Zjson.Elab
