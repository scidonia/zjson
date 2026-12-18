/-
The signed pre-resolution rewrite: `c_int` becomes `c_uint` in every type
position, an admitted negative literal becomes its exact `u32` image, and a
tracked `c_int` comparison becomes the signed expansion of `SignedEval`.

The rewrite is additive: it composes with L6's own erasure (`c_uint` erases to
`u32` exactly as `c_int` does), so the kernel denotation and the machine run
on the same erased program. The tracked-type environment is deliberately
conservative: a name whose type is not tracked never makes a comparison
signed, which keeps every admitted positive-range program unchanged.
-/

import Zjson.JsonSurface.DenoteSigned.SignedEval
import Zjson.JsonSurface.DenoteKernel.Aty
import Zjson.JsonSurface.DenoteKernel.Resolve

namespace Zjson.JsonSurface.DenoteSigned

open Zjson.Core (CmpOp)
open Zjson.JsonSurface.DenoteExt
open Zjson.JsonSurface.DenoteKernel
open Zjson.Surface (Span)

/-! ## The type rewrite -/

/-- Whether a type mentions `c_int` in any element position. -/
def hasCIntTy : Syntax.Ty → Bool
  | .prim _ "c_int" => true
  | .prim _ _ => false
  | .int _ _ _ => false
  | .slice _ _ elem => hasCIntTy elem
  | .array _ _ elem => hasCIntTy elem
  | .manyPtr _ _ elem => hasCIntTy elem
  | .ptr _ _ _ elem => hasCIntTy elem
  | .vector _ _ elem => hasCIntTy elem
  | .optional _ elem => hasCIntTy elem
  | .errorUnion _ errs ok => hasCIntTy errs || hasCIntTy ok

/-- Rewrite `c_int` to `c_uint` in every type position. Array and vector
elements are rewritten too even though L6 rejects those spellings in a kernel
slot; the walker is total on the syntax. An aligned pointer's alignment
expression is left in place because L6 rejects aligned pointers entirely. -/
def signedTy : Syntax.Ty → Syntax.Ty
  | .prim sp n => if n = "c_int" then .prim sp "c_uint" else .prim sp n
  | .int sp s b => .int sp s b
  | .slice sp c e => .slice sp c (signedTy e)
  | .array sp n e => .array sp n (signedTy e)
  | .manyPtr sp c e => .manyPtr sp c (signedTy e)
  | .ptr sp c align e => .ptr sp c align (signedTy e)
  | .vector sp n e => .vector sp n (signedTy e)
  | .optional sp e => .optional sp (signedTy e)
  | .errorUnion sp errs ok => .errorUnion sp (signedTy errs) (signedTy ok)

/-- The rewritten type mentions no `c_int`. -/
theorem signedTy_no_cInt : (t : Syntax.Ty) → hasCIntTy (signedTy t) = false
  | .prim sp n => by
      by_cases h : n = "c_int"
      · simp [signedTy, hasCIntTy, h]
      · simp [signedTy, hasCIntTy, h]
  | .int sp s b => rfl
  | .slice sp c e => signedTy_no_cInt e
  | .array sp n e => signedTy_no_cInt e
  | .manyPtr sp c e => signedTy_no_cInt e
  | .ptr sp c align e => signedTy_no_cInt e
  | .vector sp n e => signedTy_no_cInt e
  | .optional sp e => signedTy_no_cInt e
  | .errorUnion sp errs ok => by
      simp [signedTy, hasCIntTy, signedTy_no_cInt errs, signedTy_no_cInt ok]
termination_by t => sizeOf t

/-- A type with no `c_int` is fixed by the rewrite. -/
theorem signedTy_fixes : (t : Syntax.Ty) → hasCIntTy t = false → signedTy t = t
  | .prim sp n => by
      intro h
      by_cases hc : n = "c_int"
      · simp [signedTy, hasCIntTy, hc] at h
      · simp [signedTy, hc]
  | .int sp s b => by intro _; rfl
  | .slice sp c e => by
      intro h
      simp only [signedTy]
      rw [signedTy_fixes e h]
  | .array sp n e => by
      intro h
      simp only [signedTy]
      rw [signedTy_fixes e h]
  | .manyPtr sp c e => by
      intro h
      simp only [signedTy]
      rw [signedTy_fixes e h]
  | .ptr sp c align e => by
      intro h
      simp only [signedTy]
      rw [signedTy_fixes e h]
  | .vector sp n e => by
      intro h
      simp only [signedTy]
      rw [signedTy_fixes e h]
  | .optional sp e => by
      intro h
      simp only [signedTy]
      rw [signedTy_fixes e h]
  | .errorUnion sp errs ok => by
      intro h
      cases he : hasCIntTy errs with
      | true => simp [hasCIntTy, he] at h
      | false =>
          cases ho : hasCIntTy ok with
          | true => simp [hasCIntTy, he, ho] at h
          | false =>
              simp [signedTy, he, ho, signedTy_fixes errs he,
                signedTy_fixes ok ho]
termination_by t => sizeOf t

/-! ## The exact literal image -/

/-- A signed literal `-n` (with `1 ≤ n ≤ 2^31`) is represented by the exact
`u32` pattern `2^32 - n`. -/
theorem signedLit_exact {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ 31) :
    u32ToSInt (UInt32.ofNat (2 ^ 32 - n)) = -(n : Int) := by
  have hmod : (2 ^ 32 - n) % 2 ^ 32 = 2 ^ 32 - n := by
    apply Nat.mod_eq_of_lt
    omega
  have hto : (UInt32.ofNat (2 ^ 32 - n)).toNat = 2 ^ 32 - n := by
    rw [uint32_ofNat_toNat, hmod]
  have hge : 2 ^ 31 ≤ 2 ^ 32 - n := by omega
  rw [u32ToSInt_of_ge (by omega), hto, Int.natCast_sub (by omega)]
  omega


/-! ## The tracked environment and the expression rewrite -/

/-- The tracked environment: names whose ABI type is known. -/
abbrev SEnv := List (String × Aty)

/-- Look up a name's tracked ABI type, innermost binding first. -/
def lookupSEnv : SEnv → String → Option Aty
  | [], _ => none
  | (m, a) :: rest, n => if m = n then some a else lookupSEnv rest n

/-- The signed comparison a binary operator denotes, if it is a comparison. -/
def cmpOpOf : Syntax.BinOp → Option CmpOp
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

/-- Whether an expression is an integer literal, negated or not. -/
def isLitExpr : Syntax.Expr → Bool
  | .intLit _ _ => true
  | .unary _ .neg (.intLit _ _) => true
  | _ => false

/-- Whether an expression is tracked at the signed `c_int` ABI type. -/
def isCIntExpr (env : SEnv) : Syntax.Expr → Bool
  | .ident _ n => lookupSEnv env n == some .cInt
  | .builtin _ .asCast (.asArg ty _) => syntacticAty? ty == some .cInt
  | _ => false

/-- A non-negated `c_int` literal is admitted up to `2^31 - 1`. -/
def signedCheckLit (sp : Span) (v : Nat) : Except Zjson.JsonSurface.Denote.DenoteError Unit :=
  if v ≤ Aty.cIntMax then .ok ()
  else .error (elabError sp (.literalOutOfRange v .u32))

/-- A negated `c_int` literal `-v` is admitted for `v ≤ 2^31` and becomes the
exact `u32` pattern `2^32 - v` (`-0` is `0`). -/
def signedNegLit (sp : Span) (v : Nat) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.Expr :=
  if v ≤ 2 ^ 31 then .ok (.intLit sp (if v = 0 then 0 else 2 ^ 32 - v))
  else .error (elabError sp (.literalOutOfRange v .u32))

/-- Rewrite an optional type annotation. -/
def signedTyOpt : Option Syntax.Ty → Except Zjson.JsonSurface.Denote.DenoteError (Option Syntax.Ty)
  | none => .ok none
  | some t => .ok (some (signedTy t))

/-- The tracked environment a parameter list introduces. -/
def signedParamEnv : List Syntax.Param → SEnv
  | [] => []
  | .mk nm ty _ _ :: rest =>
      match syntacticAty? ty with
      | some a => (nm, a) :: signedParamEnv rest
      | none => signedParamEnv rest

/-- The tracked ABI type of an assignment target's local, if known. -/
def lhsAty? (env : SEnv) (lv : Syntax.LValue) : Option Aty :=
  match lv with
  | .ident _ n => lookupSEnv env n
  | _ => none

/-- The result ABI type of a direct known callee. -/
def callRetAty? (ctx : List (String × List Aty × Aty)) (callee : Syntax.Expr) : Option Aty :=
  match callee with
  | .ident _ name => (ctx.find? (fun p => p.1 = name)).map (fun p => p.2.2)
  | _ => none

/-- Extend the environment with a binding: its annotation's tracked type, or
an inferred `c_int` from a tracked-`c_int` initializer. -/
def extendEnv (env : SEnv) (ctx : List (String × List Aty × Aty)) (nm : String)
    (tyOpt : Option Syntax.Ty) (init : Syntax.Expr) : SEnv :=
  match tyOpt with
  | some ty =>
      match syntacticAty? ty with
      | some a => (nm, a) :: env
      | none => env
  | none =>
      let inferred :=
        match init with
        | .call _ callee _ => callRetAty? ctx callee
        | _ => none
      if isCIntExpr env init || inferred == some .cInt then
        (nm, .cInt) :: env
      else env

/-- Except sequencing with a fixed error type. -/
def bindE {α β : Type} (x : Except Zjson.JsonSurface.Denote.DenoteError α)
    (f : α → Except Zjson.JsonSurface.Denote.DenoteError β) : Except Zjson.JsonSurface.Denote.DenoteError β :=
  match x with
  | .ok a => f a
  | .error e => .error e


/-- The callee's ABI parameter types when the callee is a direct known name. -/
def callParams? (ctx : List (String × List Aty × Aty)) (callee : Syntax.Expr)
    (n : Nat) : List (Option Aty) :=
  match callee with
  | .ident _ name =>
      match ctx.find? (fun p => p.1 = name) with
      | some ps => ps.2.1.map some
      | none => List.replicate n none
  | _ => List.replicate n none

/-- An integer literal recovered from the bottom of a chain of admitted
conversions: its own span, the literal node (the unary node for a negation),
its value, and whether it is negated. -/
structure LitLeaf where
  span : Span
  expr : Syntax.Expr
  value : Nat
  negated : Bool

/-- Recover the integer literal at the bottom of a chain of `@as` conversions
and single-argument `@intCast` calls, mirroring the kernel's literal recovery
(`Resolve.literalOf?`), and additionally recognising an admitted literal
negation. This is how a `c_int` slot sees a literal that reaches it through a
conversion: the check belongs to the slot, exactly as in the kernel layer. -/
def litLeaf? : Nat → Syntax.Expr → Option LitLeaf
  | 0, _ => none
  | n + 1, e =>
      match e with
      | .intLit sp v => some ⟨sp, e, v, false⟩
      | .unary sp .neg (.intLit lsp v) => some ⟨lsp, e, v, true⟩
      | .builtin _ .asCast (.asArg _ x) => litLeaf? n x
      | .builtin _ .intCast (.exprs es) =>
          match es.toList with
          | [x] => litLeaf? n x
          | _ => none
      | _ => none

mutual

def signedExpr (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat) (expected : Option Aty)
    (e : Syntax.Expr) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.Expr :=
  match fuel with
  | 0 => .error ⟨Syntax.Expr.span e, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match e with
      | .intLit sp v =>
          match expected with
          | some .cInt => bindE (signedCheckLit sp v) fun _ => .ok e
          | _ => .ok e
      | .unary sp .neg (.intLit lsp v) =>
          match expected with
          | some .cInt => signedNegLit lsp v
          | _ => .ok e
      | .ident _ _ => .ok e
      | .charLit _ _ => .ok e
      | .stringLit _ _ => .ok e
      | .boolLit _ _ => .ok e
      | .nullLit _ => .ok e
      | .undefinedLit _ => .ok e
      | .field sp r nm =>
          bindE (signedExpr env ctx n none r) fun r' => .ok (.field sp r' nm)
      | .deref sp x =>
          bindE (signedExpr env ctx n none x) fun x' => .ok (.deref sp x')
      | .index sp base idx =>
          bindE (signedExpr env ctx n none base) fun base' =>
          bindE (signedExpr env ctx n none idx) fun idx' => .ok (.index sp base' idx')
      | .range sp base lo hi =>
          bindE (signedExpr env ctx n none base) fun base' =>
          bindE (signedExpr env ctx n none lo) fun lo' =>
          bindE (signedExpr env ctx n none hi) fun hi' => .ok (.range sp base' lo' hi')
      | .call sp callee args =>
          bindE (signedExpr env ctx n none callee) fun callee' =>
          bindE (signedArgs env ctx n (callParams? ctx callee args.size) args.toList)
            fun args' => .ok (.call sp callee' args'.toArray)
      | .builtin sp b args =>
          match expected with
          | some .cInt =>
              match litLeaf? (n + 1) (.builtin sp b args) with
              | some leaf =>
                  if leaf.negated then
                    bindE (signedBuiltinArgs env ctx n (some .cInt) b args) fun args' =>
                      .ok (.builtin sp b args')
                  else
                    bindE (signedCheckLit leaf.span leaf.value) fun _ =>
                    bindE (signedBuiltinArgs env ctx n (some .cInt) b args) fun args' =>
                      .ok (.builtin sp b args')
              | none =>
                  bindE (signedBuiltinArgs env ctx n (some .cInt) b args) fun args' =>
                    .ok (.builtin sp b args')
          | _ =>
              bindE (signedBuiltinArgs env ctx n expected b args) fun args' =>
                .ok (.builtin sp b args')
      | .structLit sp ty fields =>
          bindE (signedFieldInits env ctx n fields) fun fields' =>
            .ok (.structLit sp ty fields')
      | .anonStruct sp isE items =>
          bindE (signedStructItems env ctx n items) fun items' =>
            .ok (.anonStruct sp isE items')
      | .unary sp op x =>
          bindE (signedExpr env ctx n none x) fun x' => .ok (.unary sp op x')
      | .bin sp op a b =>
          match cmpOpOf op with
          | some cop =>
              if isLitExpr a && isLitExpr b then
                bindE (signedExpr env ctx n none a) fun a' =>
                bindE (signedExpr env ctx n none b) fun b' => .ok (.bin sp op a' b')
              else if isLitExpr a then
                if isCIntExpr env b then
                  bindE (signedExpr env ctx n (some .cInt) a) fun a' =>
                  bindE (signedExpr env ctx n (some .cInt) b) fun b' =>
                    .ok (signedCmpSyn sp cop a' b')
                else
                  bindE (signedExpr env ctx n none a) fun a' =>
                  bindE (signedExpr env ctx n none b) fun b' => .ok (.bin sp op a' b')
              else if isLitExpr b then
                if isCIntExpr env a then
                  bindE (signedExpr env ctx n (some .cInt) a) fun a' =>
                  bindE (signedExpr env ctx n (some .cInt) b) fun b' =>
                    .ok (signedCmpSyn sp cop a' b')
                else
                  bindE (signedExpr env ctx n none a) fun a' =>
                  bindE (signedExpr env ctx n none b) fun b' => .ok (.bin sp op a' b')
              else if isCIntExpr env a && isCIntExpr env b then
                bindE (signedExpr env ctx n (some .cInt) a) fun a' =>
                bindE (signedExpr env ctx n (some .cInt) b) fun b' =>
                  .ok (signedCmpSyn sp cop a' b')
              else
                bindE (signedExpr env ctx n none a) fun a' =>
                bindE (signedExpr env ctx n none b) fun b' => .ok (.bin sp op a' b')
          | none =>
              bindE (signedExpr env ctx n none a) fun a' =>
              bindE (signedExpr env ctx n none b) fun b' => .ok (.bin sp op a' b')
      | .ifExpr sp c t f =>
          bindE (signedExpr env ctx n none c) fun c' =>
          bindE (signedExpr env ctx n none t) fun t' =>
          bindE (signedExpr env ctx n none f) fun f' => .ok (.ifExpr sp c' t' f')
      | .comptimeExpr sp x =>
          bindE (signedExpr env ctx n none x) fun x' => .ok (.comptimeExpr sp x')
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

def signedExprs (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (es : Array Syntax.Expr) : Except Zjson.JsonSurface.Denote.DenoteError (Array Syntax.Expr) :=
  match fuel with
  | 0 =>
      match es.toList with
      | [] => .ok #[]
      | x :: _ => .error ⟨Syntax.Expr.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 => bindE (signedExprList env ctx n es.toList) fun l => .ok l.toArray

def signedExprList (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (es : List Syntax.Expr) : Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.Expr) :=
  match fuel with
  | 0 =>
      match es with
      | [] => .ok []
      | x :: _ => .error ⟨Syntax.Expr.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match es with
      | [] => .ok []
      | x :: xs =>
          bindE (signedExpr env ctx n none x) fun x' =>
          bindE (signedExprList env ctx n xs) fun xs' => .ok (x' :: xs')


def signedArgs (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (ps : List (Option Aty)) (es : List Syntax.Expr)
    : Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.Expr) :=
  match fuel with
  | 0 =>
      match es with
      | [] => .ok []
      | x :: _ => .error ⟨Syntax.Expr.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match ps, es with
      | [], [] => .ok []
      | p :: ps, e :: es' =>
          bindE (signedExpr env ctx n p e) fun e' =>
          bindE (signedArgs env ctx n ps es') fun rest => .ok (e' :: rest)
      | _, _ => .ok es

def signedBuiltinArgs (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (expected : Option Aty) (b : Syntax.Builtin)
    (args : Syntax.BuiltinArgs) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.BuiltinArgs :=
  match fuel with
  | 0 =>
      match args with
      | .exprs es =>
          match es.toList with
          | [] => .ok (.exprs #[])
          | x :: _ => .error ⟨Syntax.Expr.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
      | .asArg _ e => .error ⟨Syntax.Expr.span e, .unsupportedExpr "signed rewrite fuel exhausted"⟩
      | .sizeOf ty => .error ⟨Syntax.Ty.span ty, .unsupportedExpr "signed rewrite fuel exhausted"⟩
      | .offsetOf ty _ => .error ⟨Syntax.Ty.span ty, .unsupportedExpr "signed rewrite fuel exhausted"⟩
      | .importPath _ => .error ⟨default, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match args with
      | .exprs es =>
          match b, es.toList with
          | .intCast, [x] =>
              bindE (signedExpr env ctx n expected x) fun x' => .ok (.exprs #[x'])
          | _, _ => bindE (signedExprs env ctx n es) fun es' => .ok (.exprs es')
      | .asArg ty x =>
          bindE (.ok (signedTy ty)) fun ty' =>
          bindE (signedExpr env ctx n (syntacticAty? ty) x) fun x' =>
            .ok (.asArg ty' x')
      | .sizeOf ty => .ok (.sizeOf (signedTy ty))
      | .offsetOf ty f => .ok (.offsetOf (signedTy ty) f)
      | .importPath p => .ok (.importPath p)

def signedFieldInits (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (fs : Array Syntax.FieldInit) : Except Zjson.JsonSurface.Denote.DenoteError (Array Syntax.FieldInit) :=
  match fuel with
  | 0 =>
      match fs.toList with
      | [] => .ok #[]
      | x :: _ => .error ⟨Syntax.FieldInit.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 => bindE (signedFieldInitList env ctx n fs.toList) fun l => .ok l.toArray

def signedFieldInitList (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (fs : List Syntax.FieldInit) : Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.FieldInit) :=
  match fuel with
  | 0 =>
      match fs with
      | [] => .ok []
      | x :: _ => .error ⟨Syntax.FieldInit.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match fs with
      | [] => .ok []
      | .mk nm nsp v sp :: rest =>
          bindE (signedExpr env ctx n none v) fun v' =>
          bindE (signedFieldInitList env ctx n rest) fun rest' =>
            .ok (.mk nm nsp v' sp :: rest')

def signedStructItem (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (it : Syntax.StructItem) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.StructItem :=
  match fuel with
  | 0 => .error ⟨Syntax.StructItem.span it, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match it with
      | .field (.mk nm nsp ty d sp) =>
          bindE (.ok (signedTy ty)) fun ty' =>
          match d with
          | some e =>
              bindE (signedExpr env ctx n (syntacticAty? ty) e) fun e' =>
                .ok (.field (.mk nm nsp ty' (some e') sp))
          | none => .ok (.field (.mk nm nsp ty' none sp))
      | .fnDecl f =>
          bindE (signedFn env ctx n f) fun f' => .ok (.fnDecl f')

def signedStructItems (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (its : Array Syntax.StructItem) : Except Zjson.JsonSurface.Denote.DenoteError (Array Syntax.StructItem) :=
  match fuel with
  | 0 =>
      match its.toList with
      | [] => .ok #[]
      | x :: _ => .error ⟨Syntax.StructItem.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 => bindE (signedStructItemList env ctx n its.toList) fun l => .ok l.toArray

def signedStructItemList (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (its : List Syntax.StructItem) : Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.StructItem) :=
  match fuel with
  | 0 =>
      match its with
      | [] => .ok []
      | x :: _ => .error ⟨Syntax.StructItem.span x, .unsupportedExpr "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match its with
      | [] => .ok []
      | x :: xs =>
          bindE (signedStructItem env ctx n x) fun x' =>
          bindE (signedStructItemList env ctx n xs) fun xs' => .ok (x' :: xs')

/-- The signed rewrite of one parameter: its type is rewritten, the name,
span and comptime flag are kept. -/
def signedParam (p : Syntax.Param) : Syntax.Param :=
  match p with | .mk nm ty sp ic => .mk nm (signedTy ty) sp ic

/-- Rewrite a parameter list's types. A parameter carries no expression, so
this is structural recursion with no fuel: the rewrite reaches every
parameter, and a signature never depends on the walker's budget. -/
def signedParams (env : SEnv) (ctx : List (String × List Aty × Aty)) :
    List Syntax.Param → Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.Param)
  | [] => .ok []
  | .mk nm ty sp isComptime :: rest =>
      bindE (signedParams env ctx rest) fun rest' =>
        .ok (signedParam (.mk nm ty sp isComptime) :: rest')


def signedFn (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (f : Syntax.FnDecl) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.FnDecl :=
  match fuel with
  | 0 => .error ⟨Syntax.FnDecl.span f, .unsupportedItem "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match f with
      | .mk nm params retTy body isPub isInline isExtern callconv sp =>
          bindE (signedParams env ctx params.toList) fun params' =>
          match body with
          | some b =>
              bindE (signedBlock (signedParamEnv params.toList) ctx n
                (syntacticAty? retTy) b) fun b' =>
                .ok (.mk nm params'.toArray (signedTy retTy) (some b') isPub isInline
                  isExtern callconv sp)
          | none =>
              .ok (.mk nm params'.toArray (signedTy retTy) none isPub isInline isExtern
                callconv sp)

def signedStmts (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat) (retAty : Option Aty)
    (ss : List Syntax.Stmt) : Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.Stmt) :=
  match fuel with
  | 0 =>
      match ss with
      | [] => .ok []
      | x :: _ => .error ⟨Syntax.Stmt.span x, .unsupportedStmt "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match ss with
      | [] => .ok []
      | s :: rest =>
          match s with
          | .letConst sp nm tyOpt init =>
              bindE (signedExpr env ctx n (tyOpt.bind syntacticAty?) init) fun init' =>
              bindE (signedTyOpt tyOpt) fun tyOpt' =>
              bindE (signedStmts (extendEnv env ctx nm tyOpt init) ctx n retAty rest)
                fun rest' => .ok (.letConst sp nm tyOpt' init' :: rest')
          | .letVar sp nm tyOpt init =>
              bindE (signedExpr env ctx n (tyOpt.bind syntacticAty?) init) fun init' =>
              bindE (signedTyOpt tyOpt) fun tyOpt' =>
              bindE (signedStmts (extendEnv env ctx nm tyOpt init) ctx n retAty rest)
                fun rest' => .ok (.letVar sp nm tyOpt' init' :: rest')
          | .assign sp lhs op value =>
              bindE (signedExpr env ctx n (lhsAty? env lhs) value) fun value' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.assign sp lhs op value' :: rest')
          | .discard sp value =>
              bindE (signedExpr env ctx n none value) fun value' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.discard sp value' :: rest')
          | .exprStmt sp e =>
              bindE (signedExpr env ctx n none e) fun e' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.exprStmt sp e' :: rest')
          | .ifThen sp c t el =>
              bindE (signedExpr env ctx n none c) fun c' =>
              bindE (signedBranch env ctx n retAty t) fun t' =>
              bindE (match el with
                | some b => bindE (signedBranch env ctx n retAty b) fun b' => .ok (some b')
                | none => .ok none) fun el' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.ifThen sp c' t' el' :: rest')
          | .whileLoop sp c bodyB cont =>
              bindE (signedExpr env ctx n none c) fun c' =>
              bindE (signedBranch env ctx n retAty bodyB) fun bodyB' =>
              bindE (match cont with
                | some cs =>
                    bindE (signedStmts env ctx n retAty [cs]) fun cs' =>
                      .ok (match cs' with | [x] => some x | _ => none)
                | none => .ok none) fun cont' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.whileLoop sp c' bodyB' cont' :: rest')
          | .ret sp value =>
              bindE (match value with
                | some e => bindE (signedExpr env ctx n retAty e) fun e' => .ok (some e')
                | none => .ok none) fun value' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.ret sp value' :: rest')
          | .nestedBlock b =>
              bindE (signedBlock env ctx n retAty b) fun b' =>
              bindE (signedStmts env ctx n retAty rest) fun rest' =>
                .ok (.nestedBlock b' :: rest')
          | .continueStmt sp => .error ⟨sp, .unsupportedStmt "continue"⟩
          | .breakStmt sp => .error ⟨sp, .unsupportedStmt "break"⟩
          | .switchStmt sp _ _ _ => .error ⟨sp, .unsupportedStmt "switch"⟩
          | .sliceFor sp _ _ _ => .error ⟨sp, .unsupportedStmt "slice for-loop"⟩
          | .inlineFor sp _ _ _ _ => .error ⟨sp, .unsupportedStmt "inline for-loop"⟩
          | .deferStmt sp _ => .error ⟨sp, .unsupportedStmt "defer"⟩
          | .errdeferStmt sp _ => .error ⟨sp, .unsupportedStmt "errdefer"⟩
          | .ifOptThen sp _ _ _ _ =>
              .error ⟨sp, .unsupportedStmt "optional if capture"⟩

def signedBranch (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat) (retAty : Option Aty)
    (br : Syntax.Branch) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.Branch :=
  match fuel with
  | 0 =>
      match br with
      | .block b => .error ⟨b.span, .unsupportedStmt "signed rewrite fuel exhausted"⟩
      | .stmt s => .error ⟨s.span, .unsupportedStmt "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match br with
      | .block b => bindE (signedBlock env ctx n retAty b) fun b' => .ok (.block b')
      | .stmt s =>
          bindE (signedStmts env ctx n retAty [s]) fun ss' =>
            .ok (match ss' with | [x] => .stmt x | _ => .stmt s)

def signedBlock (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat) (retAty : Option Aty)
    (b : Syntax.Block) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.Block :=
  match fuel with
  | 0 => .error ⟨b.span, .unsupportedStmt "signed rewrite fuel exhausted"⟩
  | n + 1 =>
      match b with
      | .mk ss sp =>
          bindE (signedStmts env ctx n retAty ss.toList) fun ss' =>
            .ok (.mk ss'.toArray sp)

end

/-- A parameter list's rewritten form is the pointwise `signedTy` of its
types; no fuel is involved. -/
theorem signedParams_eq (env : SEnv) (ctx : List (String × List Aty × Aty)) :
    ∀ ps : List Syntax.Param,
      signedParams env ctx ps = .ok (ps.map signedParam)
  | [] => rfl
  | .mk nm ty sp ic :: ps => by
      simp [signedParams, bindE, signedParams_eq env ctx ps]


/-! ## Items and the module -/

def signedItem (ctx : List (String × List Aty × Aty)) (fuel : Nat) (it : Syntax.Item) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.Item :=
  match it with
  | .fnItem f => bindE (signedFn [] ctx fuel f) fun f' => .ok (.fnItem f')
  | .constDecl sp isPub nm tyOpt init =>
      bindE (signedTyOpt tyOpt) fun tyOpt' =>
      bindE (signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init) fun init' =>
        .ok (.constDecl sp isPub nm tyOpt' init')
  | .varDecl sp isPub nm tyOpt init =>
      bindE (signedTyOpt tyOpt) fun tyOpt' =>
      bindE (signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init) fun init' =>
        .ok (.varDecl sp isPub nm tyOpt' init')
  | .comptimeBlock sp b =>
      bindE (signedBlock [] ctx fuel none b) fun b' => .ok (.comptimeBlock sp b')
  | .errorSetDecl sp isPub nm parts =>
      .ok (.errorSetDecl sp isPub nm parts)

def signedItems (ctx : List (String × List Aty × Aty)) (fuel : Nat) : List Syntax.Item → Except Zjson.JsonSurface.Denote.DenoteError (List Syntax.Item)
  | [] => .ok []
  | it :: rest =>
      bindE (signedItem ctx fuel it) fun it' =>
      bindE (signedItems ctx fuel rest) fun rest' => .ok (it' :: rest')

/-- The ABI types of a function's runtime parameters, from its types only. -/
def signedParamAtys? (layouts : List String) :
    List Syntax.Param → Option (List Aty)
  | [] => some []
  | .mk _ ty _ ic :: rest =>
      if ic then signedParamAtys? layouts rest
      else
        match eraseTy layouts ty with
        | .error _ => none
        | .ok (a, _) =>
            (signedParamAtys? layouts rest).map (fun as_ => a :: as_)

/-- A body-carrying function's signature from its types only. -/
def signedFnSig? (layouts : List String) (f : Syntax.FnDecl) : Option KFuncSig :=
  match f with
  | .mk name params retTy _ _ _ _ _ _ =>
      match eraseTy layouts retTy with
      | .error _ => none
      | .ok (ret, _) =>
          (signedParamAtys? layouts params.toList).map
            (fun ps => ⟨name, ps, ret⟩)

/-- A signature-only extern table: an extern whose parameter or result type
does not resolve to an ABI scalar is omitted. The kernel's own extern scan
rejects such a module before any denotation exists, so this table never
depends on a body check. -/
def signedExternTable (layouts : List String) :
    List Syntax.Item → List ExternSig
  | [] => []
  | it :: rest =>
      match it with
      | .fnItem (.mk name params retTy body _ _ isExtern _ sp) =>
          if isExtern then
            match body with
            | some _ => signedExternTable layouts rest
            | none =>
                match externParams layouts params.toList, externRetAty layouts retTy with
                | .ok as_, .ok r => ⟨name, as_, r, sp⟩ :: signedExternTable layouts rest
                | _, _ => signedExternTable layouts rest
          else signedExternTable layouts rest
      | _ => signedExternTable layouts rest

/-- Every body-carrying, non-extern function's signature from its types only,
in source order. -/
def signedFnTable (m : Syntax.Module) : List KFuncSig :=
  let layouts := layoutNames m.items.toList
  m.items.toList.filterMap (fun it =>
    match it with
    | .fnItem f =>
        match f with
        | .mk _ _ _ body _ _ isExtern _ _ =>
            match body with
            | some _ => if isExtern then none else signedFnSig? layouts f
            | none => none
    | _ => none)

/-- The call signature table of a module: extern parameters first, then the
body-carrying functions' parameter types. Both parts are signature-only scans
over the original types; the kernel body check does not run here, so an
out-of-range call argument in one body cannot erase another callee's signature
from the table. -/
def signedCallCtx (m : Syntax.Module) : List (String × List Aty × Aty) :=
  let layouts := layoutNames m.items.toList
  (signedExternTable layouts m.items.toList).map (fun s => (s.name, s.params, s.ret)) ++
    (signedFnTable m).map (fun s => (s.name, s.params, s.ret))

/-- The span of the first body-less struct constant whose name shadows a C ABI
spelling (`c_int`/`c_uint`), if any. The signed rewrite renames pointer
pointees, so such a layout name is rejected at its declaration rather than
rewritten through. -/
def shadowLayoutSpan? : List Syntax.Item → Option Zjson.Surface.Span
  | [] => none
  | it :: rest =>
      match it with
      | .constDecl sp _ name _ init =>
          match init with
          | .anonStruct _ _ _ =>
              if name = "c_int" ∨ name = "c_uint" then some sp else shadowLayoutSpan? rest
          | _ => shadowLayoutSpan? rest
      | _ => shadowLayoutSpan? rest

/-- The signed pre-resolution rewrite of a module. A layout constant may not be
named `c_int`
or `c_uint`, because the rewrite renames pointer pointees and the erasure
classifies a layout by its name. -/
def signedModule (m : Syntax.Module) : Except Zjson.JsonSurface.Denote.DenoteError Syntax.Module :=
  match shadowLayoutSpan? m.items.toList with
  | some sp => .error ⟨sp, .unsupportedItem "layout name shadows a C ABI spelling"⟩
  | none =>
      match signedItems (signedCallCtx m) m.span.stop m.items.toList with
      | .error e => .error e
      | .ok items => .ok { m with items := items.toArray }


/-! ## The signed ABI identity and the entry point -/

/-- The signed-to-erased ABI map: `c_int` erases to `c_uint`, everything else
is unchanged. -/
def eraseSignedAty : Aty → Aty
  | .cInt => .cUInt
  | a => a

/-- Map a kernel function signature's ABI types. -/
def mapSig (f : Aty → Aty) (s : KFuncSig) : KFuncSig :=
  { s with params := s.params.map f, ret := f s.ret }

/-- Map an extern signature's ABI types. -/
def mapExtern (f : Aty → Aty) (e : ExternSig) : ExternSig :=
  { e with params := e.params.map f, ret := f e.ret }

theorem scalarElem?_prim_none (sp : Zjson.Surface.Span) (n : String) (h8 : n ≠ "u8")
    (h32 : n ≠ "u32") (h64 : n ≠ "u64") :
    scalarElem? (Syntax.Ty.prim sp n) = none := by
  simp [scalarElem?, h8, h32, h64]

theorem eraseTy_signedTy (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts)
    (t : Syntax.Ty) (a : Aty) (t' : Syntax.Ty)
    (h : eraseTy layouts t = .ok (a, t')) :
    eraseTy layouts (signedTy t) = .ok (eraseSignedAty a, t') := by
  cases t with
  | prim sp n =>
      by_cases hc : n = "c_int"
      · subst hc
        simp [signedTy, eraseTy, eraseSignedAty] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        simp [eraseSignedAty]
      · have hs : signedTy (.prim sp n) = .prim sp n := by simp [signedTy, hc]
        rw [hs]
        by_cases hcu : n = "c_uint" <;> by_cases hb : n = "bool" <;>
        by_cases h8 : n = "u8" <;> by_cases h32 : n = "u32" <;>
        by_cases h64 : n = "u64" <;> by_cases hus : n = "usize" <;>
        simp [eraseTy, eraseSignedAty, hc, hcu, hb, h8, h32, h64, hus] at h ⊢
        all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
  | «int» sp sgn b =>
      have hs0 : signedTy (.int sp sgn b) = .int sp sgn b := rfl
      rw [hs0]
      by_cases hs : sgn = true <;> by_cases h8 : b = 8 <;> by_cases h32 : b = 32 <;>
      by_cases h64 : b = 64 <;>
      simp [eraseTy, eraseSignedAty, hs, h8, h32, h64] at h ⊢
      all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
  | slice sp c e =>
      cases e with
      | prim p n =>
          by_cases hc : n = "c_int"
          · subst hc; simp [signedTy, eraseTy] at h
          · have hs : signedTy (.slice sp c (.prim p n)) = .slice sp c (.prim p n) := by simp [signedTy, hc]
            rw [hs]
            by_cases h8 : n = "u8" <;> by_cases hcu : n = "c_uint" <;>
            by_cases hb : n = "bool" <;> by_cases h32 : n = "u32" <;>
            by_cases h64 : n = "u64" <;> by_cases hus : n = "usize" <;>
            simp [eraseTy, eraseSignedAty, hc, h8, hcu, hb, h32, h64, hus] at h ⊢
            all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
      | «int» p sgn b =>
          have hs0 : signedTy (.slice sp c (.int p sgn b)) = .slice sp c (.int p sgn b) := by simp [signedTy]
          rw [hs0]
          by_cases hs : sgn = true <;> by_cases h8 : b = 8 <;> by_cases h32 : b = 32 <;>
          by_cases h64 : b = 64 <;>
          simp [eraseTy, eraseSignedAty, scalarElem?, hs, h8, h32, h64] at h ⊢
          all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
      | _ => simp [eraseTy, scalarElem?] at h
  | array sp n e => simp [signedTy, eraseTy] at h
  | manyPtr sp c e =>
      cases e with
      | prim p n =>
          by_cases hc : n = "c_int"
          · subst hc; simp [signedTy, eraseTy, scalarElem?] at h
          · have hs : signedTy (.manyPtr sp c (.prim p n)) = .manyPtr sp c (.prim p n) := by simp [signedTy, hc]
            rw [hs]
            by_cases h8 : n = "u8" <;> by_cases h32 : n = "u32" <;> by_cases h64 : n = "u64" <;>
            by_cases hcu : n = "c_uint" <;> by_cases hb : n = "bool" <;> by_cases hus : n = "usize" <;>
            simp [eraseTy, eraseSignedAty, scalarElem?, hc, h8, h32, h64, hcu, hb, hus] at h ⊢
            all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
      | «int» p sgn b =>
          have hs0 : signedTy (.manyPtr sp c (.int p sgn b)) = .manyPtr sp c (.int p sgn b) := by simp [signedTy]
          rw [hs0]
          by_cases hs : sgn = true <;> by_cases h8 : b = 8 <;> by_cases h32 : b = 32 <;>
          by_cases h64 : b = 64 <;>
          simp [eraseTy, eraseSignedAty, scalarElem?, hs, h8, h32, h64] at h ⊢
          all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
      | _ => simp [eraseTy, scalarElem?] at h
  | «ptr» sp c align e =>
      cases align with
      | some a => simp [signedTy, eraseTy] at h
      | none =>
        cases e with
        | prim p n =>
            by_cases hc : n = "c_int"
            · subst hc
              have hnc : "c_uint" ∉ layouts := hlay.2
              have hc' : "c_int" ∉ layouts := hlay.1
              simp [signedTy, eraseTy, scalarElem?, hc', hnc] at h ⊢
            · have hs : signedTy (.ptr sp c none (.prim p n)) = .ptr sp c none (.prim p n) := by simp [signedTy, hc]
              rw [hs]
              simp only [eraseTy] at h ⊢
              by_cases hmem : n ∈ layouts
              · simp [hmem] at h ⊢
                rcases h with ⟨rfl, rfl⟩
                simp [eraseSignedAty]
              · simp [hmem] at h ⊢
                by_cases h8 : n = "u8" <;> by_cases h32 : n = "u32" <;> by_cases h64 : n = "u64" <;>
                by_cases hb : n = "bool" <;> by_cases hu : n = "usize" <;> by_cases hcu : n = "c_uint" <;>
                simp [scalarElem?, scalarSyntax, hc, h8, h32, h64, hb, hu, hcu] at h ⊢
                all_goals (first
                  | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done)
                  | (simp at h; done)
                  | simp_all)
        | «int» p sgn b =>
            have hs0 : signedTy (.ptr sp c none (.int p sgn b)) = .ptr sp c none (.int p sgn b) := by simp [signedTy]
            rw [hs0]
            by_cases hs : sgn = true <;> by_cases h8 : b = 8 <;> by_cases h32 : b = 32 <;>
            by_cases h64 : b = 64 <;>
            simp [eraseTy, eraseSignedAty, scalarElem?, hs, h8, h32, h64] at h ⊢
            all_goals (first | (rcases h with ⟨rfl, rfl⟩; simp [eraseSignedAty]; done) | (split at h ⊢ <;> simp_all [eraseSignedAty]; done) | (exfalso; simp_all; done) | (simp at h; exact False.elim h) | (simp_all [eraseSignedAty]; done) | exact h)
        | _ => simp [eraseTy, scalarElem?] at h
  | vector sp n e => simp [eraseTy] at h
  | optional sp e => simp [signedTy, eraseTy] at h
  | errorUnion sp errs ok => simp [signedTy, eraseTy] at h

/-- The runtime parameter ABI types of a signature, with `comptime` parameters
elided. The types are the original `Aty`s, so an elided runtime `c_int` stays
`cInt`. No body check runs. -/
theorem externParamAty_false (layouts : List String) (nm : String) (ty : Syntax.Ty)
    (sp : Zjson.Surface.Span) :
    externParamAty layouts (.mk nm ty sp false) = (eraseTy layouts ty).map Prod.fst := rfl

theorem externParamAty_signedParam (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (p : Syntax.Param) (a : Aty)
    (h : externParamAty layouts p = .ok a) :
    externParamAty layouts (signedParam p) = .ok (eraseSignedAty a) := by
  cases p with
  | mk nm ty sp ic =>
      cases ic
      · show externParamAty layouts (signedParam (.mk nm ty sp false)) = .ok (eraseSignedAty a)
        rw [show signedParam (.mk nm ty sp false) = .mk nm (signedTy ty) sp false from rfl]
        rw [externParamAty_false] at h
        rw [externParamAty_false]
        cases hty : eraseTy layouts ty with
        | error e =>
            rw [hty] at h
            change Except.error e = Except.ok a at h
            cases h
        | ok x =>
            obtain ⟨a0, t0⟩ := x
            rw [eraseTy_signedTy layouts hlay ty a0 t0 hty]
            simp_all [Except.map]
      · simp [externParamAty] at h

theorem externParams_signedParams (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) :
    ∀ (ps : List Syntax.Param) (as_ : List Aty),
      externParams layouts ps = .ok as_ →
      externParams layouts (ps.map signedParam) = .ok (as_.map eraseSignedAty)
  | [], as_, h => by
      simp only [externParams] at h
      cases h
      rfl
  | p :: ps, as_, h => by
      simp only [externParams] at h
      cases hp : externParamAty layouts p with
      | error e =>
          rw [hp] at h
          change Except.error e = Except.ok as_ at h
          cases h
      | ok a =>
          cases hrest : externParams layouts ps with
          | error e =>
              rw [hp, hrest] at h
              change Except.error e = Except.ok as_ at h
              cases h
          | ok as' =>
              simp [hp, hrest] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [externParams, externParamAty_signedParam layouts hlay p a hp,
                externParams_signedParams layouts hlay ps as' hrest]
              rfl

theorem externRetAty_signedTy (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (ty : Syntax.Ty) (a : Aty)
    (h : externRetAty layouts ty = .ok a) :
    externRetAty layouts (signedTy ty) = .ok (eraseSignedAty a) := by
  simp only [externRetAty] at h ⊢
  cases hty : eraseTy layouts ty with
  | error e =>
      rw [hty] at h
      change Except.error e = Except.ok a at h
      cases h
  | ok x =>
      obtain ⟨a0, t0⟩ := x
      rw [hty] at h
      rw [eraseTy_signedTy layouts hlay ty a0 t0 hty]
      cases a0 with
      | cInt =>
          change Except.ok Aty.cInt = Except.ok a at h
          change Except.ok Aty.cUInt = Except.ok (eraseSignedAty a)
          cases h
          rfl
      | cUInt =>
          change Except.ok Aty.cUInt = Except.ok a at h
          change Except.ok Aty.cUInt = Except.ok (eraseSignedAty a)
          cases h
          rfl
      | prim t' =>
          change (if t'.isUnsigned then Except.ok (Aty.prim t')
            else Except.error (⟨ty.span, .unsupportedType "extern result"⟩ : Denote.DenoteError)) = Except.ok a at h
          by_cases hu : t'.isUnsigned
          · simp [hu] at h ⊢
            cases h
            change (if t'.isUnsigned then Except.ok (Aty.prim t')
              else Except.error (⟨(signedTy ty).span, .unsupportedType "extern result"⟩ : Denote.DenoteError)) =
                Except.ok (Aty.prim t')
            simp [hu]
          · simp [hu] at h
      | layout c n =>
          change (Except.error _ : Except Denote.DenoteError Aty) = Except.ok a at h
          cases h

theorem signedFn_facts (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (f f' : Syntax.FnDecl) (h : signedFn env ctx fuel f = .ok f') :
    ∀ nm ps rt body pub inl ext cc sp, f = .mk nm ps rt body pub inl ext cc sp →
    ∃ ps' body',
      f' = .mk nm ps' (signedTy rt) body' pub inl ext cc sp ∧
      ps'.toList = ps.toList.map signedParam ∧ body'.isSome = body.isSome := by
  intro nm ps rt body pub inl ext cc sp hf
  subst hf
  cases fuel with
  | zero => simp [signedFn] at h
  | succ n =>
      simp only [signedFn] at h
      cases hp : signedParams env ctx ps.toList with
      | error e => simp [bindE, hp] at h
      | ok ps' =>
          simp only [bindE, hp] at h
          rw [signedParams_eq] at hp
          cases hp
          cases body with
          | none =>
              simp at h
              obtain rfl := h
              exact ⟨_, none, rfl, by simp, rfl⟩
          | some b =>
              cases hb : signedBlock (signedParamEnv ps.toList) ctx n (syntacticAty? rt) b with
              | error e => simp [hb] at h
              | ok b' =>
                  simp [hb] at h
                  obtain rfl := h
                  exact ⟨_, some b', rfl, by simp, rfl⟩

/-- The extern scan of a rewritten item list is the erasure of the original's. -/
theorem scanKernelExterns_signedItems (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) :
    ∀ (items items' : List Syntax.Item) (externs : List ExternSig),
      signedItems ctx fuel items = .ok items' →
      scanKernelExterns layouts items = .ok externs →
      scanKernelExterns layouts items' = .ok (externs.map (mapExtern eraseSignedAty))
  | [], items', externs, hs, he => by
      simp only [signedItems] at hs
      cases hs
      simp only [scanKernelExterns] at he
      cases he
      rfl
  | it :: rest, items', externs, hs, he => by
      simp only [signedItems] at hs
      cases hsi : signedItem ctx fuel it with
      | error e => simp [bindE, hsi] at hs
      | ok it' =>
          simp only [bindE, hsi] at hs
          cases hsr : signedItems ctx fuel rest with
          | error e => simp [bindE, hsr] at hs
          | ok rest' =>
              simp only [bindE, hsr] at hs
              cases hs
              cases it with
              | fnItem f =>
                  cases f with
                  | mk nm ps rt body pub inl ext cc sp =>
                      simp only [signedItem] at hsi
                      cases hfn : signedFn [] ctx fuel (.mk nm ps rt body pub inl ext cc sp) with
                      | error e => simp [bindE, hfn] at hsi
                      | ok f' =>
                          simp only [bindE, hfn] at hsi
                          cases hsi
                          cases ext
                          · -- non-extern: both scans skip
                            obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
                              signedFn_facts [] ctx fuel _ f' hfn nm ps rt body pub inl false cc sp rfl
                            subst hshape
                            have hskip : scanKernelExterns layouts
                                (Syntax.Item.fnItem (.mk nm ps rt body pub inl false cc sp) :: rest)
                                = scanKernelExterns layouts rest := by
                              simp only [scanKernelExterns, Bool.false_eq_true]
                            rw [hskip] at he
                            have hskip' : scanKernelExterns layouts
                                (Syntax.Item.fnItem (.mk nm ps' (signedTy rt) body' pub inl false cc sp) :: rest')
                                = scanKernelExterns layouts rest' := by
                              simp only [scanKernelExterns, Bool.false_eq_true]
                            rw [hskip']
                            exact scanKernelExterns_signedItems layouts hlay ctx fuel rest rest' externs hsr he
                          · cases body with
                            | some b =>
                                simp [scanKernelExterns] at he
                            | none =>
                                cases hpe : externParams layouts ps.toList with
                                | error e =>
                                    simp only [scanKernelExterns] at he
                                    rw [hpe] at he
                                    change Except.error e = Except.ok externs at he
                                    cases he
                                | ok as_ =>
                                    cases hre : externRetAty layouts rt with
                                    | error e =>
                                        simp only [scanKernelExterns] at he
                                        rw [hpe, hre] at he
                                        change Except.error e = Except.ok externs at he
                                        cases he
                                    | ok r =>
                                        cases hre2 : scanKernelExterns layouts rest with
                                        | error e =>
                                            simp only [scanKernelExterns] at he
                                            rw [hpe, hre, hre2] at he
                                            change Except.error e = Except.ok externs at he
                                            cases he
                                        | ok restEx =>
                                            simp only [scanKernelExterns] at he
                                            rw [hpe, hre, hre2] at he
                                            change Except.ok (⟨nm, as_, r, sp⟩ :: restEx) = Except.ok externs at he
                                            cases he
                                            obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
                                              signedFn_facts [] ctx fuel _ f' hfn nm ps rt none pub inl true cc sp rfl
                                            have hbody' : body' = none := by
                                              have h := hbody
                                              simp at h
                                              exact h
                                            subst hbody'
                                            subst hshape
                                            simp only [scanKernelExterns]
                                            have hp' := externParams_signedParams layouts hlay ps.toList as_ hpe
                                            have hp'' : externParams layouts ps'.toList = .ok (as_.map eraseSignedAty) := by
                                              simpa [hmap] using hp'
                                            rw [hp'']
                                            have hr' := externRetAty_signedTy layouts hlay rt r hre
                                            rw [hr']
                                            have hrest' := scanKernelExterns_signedItems layouts hlay ctx fuel rest rest' restEx hsr hre2
                                            rw [hrest']
                                            rfl
              | constDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          have hskip : scanKernelExterns layouts
                              (Syntax.Item.constDecl sp2 isPub nm2 tyOpt init :: rest)
                              = scanKernelExterns layouts rest := by
                            simp only [scanKernelExterns]
                          rw [hskip] at he
                          have hskip' : scanKernelExterns layouts
                              (Syntax.Item.constDecl sp2 isPub nm2 ty' init' :: rest')
                              = scanKernelExterns layouts rest' := by
                            simp only [scanKernelExterns]
                          rw [hskip']
                          exact scanKernelExterns_signedItems layouts hlay ctx fuel rest rest' externs hsr he
              | varDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          have hskip : scanKernelExterns layouts
                              (Syntax.Item.varDecl sp2 isPub nm2 tyOpt init :: rest)
                              = scanKernelExterns layouts rest := by
                            simp only [scanKernelExterns]
                          rw [hskip] at he
                          have hskip' : scanKernelExterns layouts
                              (Syntax.Item.varDecl sp2 isPub nm2 ty' init' :: rest')
                              = scanKernelExterns layouts rest' := by
                            simp only [scanKernelExterns]
                          rw [hskip']
                          exact scanKernelExterns_signedItems layouts hlay ctx fuel rest rest' externs hsr he
              | comptimeBlock sp2 b =>
                  simp only [signedItem] at hsi
                  cases hb : signedBlock [] ctx fuel none b with
                  | error e => simp [bindE, hb] at hsi
                  | ok b' =>
                      simp only [bindE, hb] at hsi
                      cases hsi
                      have hskip : scanKernelExterns layouts
                          (Syntax.Item.comptimeBlock sp2 b :: rest) = scanKernelExterns layouts rest := by
                        simp only [scanKernelExterns]
                      rw [hskip] at he
                      have hskip' : scanKernelExterns layouts
                          (Syntax.Item.comptimeBlock sp2 b' :: rest') = scanKernelExterns layouts rest' := by
                        simp only [scanKernelExterns]
                      rw [hskip']
                      exact scanKernelExterns_signedItems layouts hlay ctx fuel rest rest' externs hsr he
              | errorSetDecl sp2 isPub nm2 parts =>
                  simp only [signedItem] at hsi
                  cases hsi
                  have hskip : scanKernelExterns layouts
                      (Syntax.Item.errorSetDecl sp2 isPub nm2 parts :: rest) =
                      scanKernelExterns layouts rest := by
                    simp only [scanKernelExterns]
                  rw [hskip] at he
                  have hskip' : scanKernelExterns layouts
                      (Syntax.Item.errorSetDecl sp2 isPub nm2 parts :: rest') =
                      scanKernelExterns layouts rest' := by
                    simp only [scanKernelExterns]
                  rw [hskip']
                  exact scanKernelExterns_signedItems layouts hlay ctx fuel rest rest' externs hsr he

/-- The signed entry signature from the original module, with `c_int` slots
intact: the last body-carrying, non-extern function's name, its runtime
parameter ABI types, and its result ABI type, `comptime` parameters elided.
This is a signature-only scan over the original types; the body check is not
re-run here (a denoting signed module has already passed the kernel scan of
the rewritten module). -/
def signedEntryOf (m : Syntax.Module) : Option KFuncSig :=
  let layouts := layoutNames m.items.toList
  let fns := m.items.toList.filterMap (fun it =>
    match it with
    | .fnItem (.mk _ _ _ body _ _ isExtern _ _) =>
        match body with
        | some _ => if isExtern then none else some it
        | none => none
    | _ => none)
  (fns.getLast?).bind (fun it =>
    match it with
    | .fnItem f => signedFnSig? layouts f
    | _ => none)

/-- The signed extern table scanned from the original module. -/
def signedExternsOf (m : Syntax.Module) : List ExternSig :=
  let layouts := layoutNames m.items.toList
  match scanKernelExterns layouts m.items.toList with
  | .error _ => []
  | .ok externs => externs

/-- The signed extern table is exactly the kernel extern scan over the
original module, `c_int` slots included; a failed scan yields the empty
table. -/
theorem signedExternsOf_eq (m : Syntax.Module) :
    signedExternsOf m =
      (let layouts := layoutNames m.items.toList
       match scanKernelExterns layouts m.items.toList with
       | .error _ => []
       | .ok externs => externs) := rfl

/-- A signed entry signature is the signature-only scan of a body-carrying
function over the original types, so its slots can still be `c_int`. -/
theorem signedEntryOf_some {m : Syntax.Module} {s : KFuncSig}
    (h : signedEntryOf m = some s) :
    ∃ f : Syntax.FnDecl, signedFnSig? (layoutNames m.items.toList) f = some s := by
  unfold signedEntryOf at h
  dsimp only at h
  cases hlast : (m.items.toList.filterMap (fun it =>
      match it with
      | .fnItem (.mk _ _ _ body _ _ isExtern _ _) =>
          match body with
          | some _ => if isExtern then none else some it
          | none => none
      | _ => none)).getLast? with
  | none => simp [hlast] at h
  | some it =>
      simp only [hlast, Option.bind] at h
      cases it with
      | fnItem f => exact ⟨f, h⟩
      | constDecl _ _ _ _ _ => simp at h
      | varDecl _ _ _ _ _ => simp at h
      | comptimeBlock _ _ => simp at h
      | errorSetDecl _ _ _ _ => simp at h

/-- A denoted signed module: the kernel denotation of the rewritten module,
the entry signature with its `c_int` slots intact, and the extern table with
its `c_int` slots intact. -/
structure SignedDenotation where
  kernel        : KDenotation
  signedEntry   : Option KFuncSig
  signedExterns : List ExternSig

/-- The signed entry point: rewrite, run the kernel denotation, and keep the
signed signature tables beside it. -/
def denoteSigned (m : Syntax.Module) : Except Zjson.JsonSurface.Denote.DenoteError SignedDenotation :=
  match signedModule m with
  | .error e => .error e
  | .ok m' =>
      match DenoteKernel.denoteKernel m' with
      | .error e => .error e
      | .ok k =>
          .ok { kernel := k
                signedEntry := signedEntryOf m
                signedExterns := signedExternsOf m }


/-! ## Walker invariants -/

/-- An admitted negated `c_int` literal becomes its exact `u32` image. -/
theorem signedExpr_negLit (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (sp lsp : Span) (v : Nat) (hv : v ≤ 2 ^ 31) :
    signedExpr env ctx (fuel + 1) (some .cInt) (.unary sp .neg (.intLit lsp v)) =
      .ok (.intLit lsp (if v = 0 then 0 else 2 ^ 32 - v)) := by
  simp [signedExpr, signedNegLit, hv]

/-- A literal reaching a `c_int` slot through an `@intCast` is checked at that
slot: an admitted positive literal is kept. -/
theorem signedExpr_intCastLit (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (sp lsp : Span) (v : Nat) (hv : v ≤ Aty.cIntMax) :
    signedExpr env ctx (fuel + 3) (some .cInt)
        (.builtin sp .intCast (.exprs #[.intLit lsp v])) =
      .ok (.builtin sp .intCast (.exprs #[.intLit lsp v])) := by
  have hleaf : litLeaf? (fuel + 3) (.builtin sp .intCast (.exprs #[.intLit lsp v])) =
      some ⟨lsp, .intLit lsp v, v, false⟩ := by
    simp [litLeaf?]
  simp [signedExpr, hleaf, signedCheckLit, hv, bindE, signedBuiltinArgs]

/-- A literal reaching a `c_int` slot through an `@intCast` is checked at that
slot: an out-of-range positive literal is rejected at its own span. -/
theorem signedExpr_intCastLit_outOfRange (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (sp lsp : Span) (v : Nat) (hv : Aty.cIntMax < v) :
    ∃ e, signedExpr env ctx (fuel + 3) (some .cInt)
        (.builtin sp .intCast (.exprs #[.intLit lsp v])) = .error e := by
  have hleaf : litLeaf? (fuel + 3) (.builtin sp .intCast (.exprs #[.intLit lsp v])) =
      some ⟨lsp, .intLit lsp v, v, false⟩ := by
    simp [litLeaf?]
  simp [signedExpr, hleaf, signedCheckLit, Nat.not_le.mpr hv, bindE]

/-- A comparison with one tracked `c_int` operand and one literal rewrites
both operands at the `c_int` slot before the expansion, so the literal is
checked or rewritten at that slot rather than at the unsigned type. -/
theorem signedExpr_cmpLitRight (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (sp : Span) (op : Syntax.BinOp) (cop : CmpOp)
    (a : Syntax.Expr) (lsp : Span) (v : Nat)
    (hop : cmpOpOf op = some cop) (hla : isLitExpr a = false)
    (ha : isCIntExpr env a = true) :
    signedExpr env ctx (fuel + 2) none (.bin sp op a (.intLit lsp v)) =
      (match signedExpr env ctx (fuel + 1) (some .cInt) a with
       | .error e => .error e
       | .ok a' =>
           (match signedExpr env ctx (fuel + 1) (some .cInt) (.intLit lsp v) with
            | .error e => .error e
            | .ok b' => .ok (signedCmpSyn sp cop a' b'))) := by
  conv => lhs; unfold signedExpr
  simp [hop, hla, show isLitExpr (.intLit lsp v) = true from rfl, ha, bindE]
  cases h1 : signedExpr env ctx (fuel + 1) (some .cInt) a with
  | error e => simp [h1]
  | ok a' =>
      cases h2 : signedExpr env ctx (fuel + 1) (some .cInt) (.intLit lsp v) with
      | error e => simp [h1, h2]
      | ok b' => simp [h1, h2]

/-- The mirror of `signedExpr_cmpLitRight`: a literal on the left of a tracked
`c_int` operand is rewritten at the same `c_int` slot before the expansion. -/
theorem signedExpr_cmpLitLeft (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (sp : Span) (op : Syntax.BinOp) (cop : CmpOp)
    (b : Syntax.Expr) (lsp : Span) (v : Nat)
    (hop : cmpOpOf op = some cop) (hlb : isLitExpr b = false)
    (hb : isCIntExpr env b = true) :
    signedExpr env ctx (fuel + 2) none (.bin sp op (.intLit lsp v) b) =
      (match signedExpr env ctx (fuel + 1) (some .cInt) (.intLit lsp v) with
       | .error e => .error e
       | .ok a' =>
           (match signedExpr env ctx (fuel + 1) (some .cInt) b with
            | .error e => .error e
            | .ok b' => .ok (signedCmpSyn sp cop a' b'))) := by
  conv => lhs; unfold signedExpr
  simp [hop, hlb, show isLitExpr (.intLit lsp v) = true from rfl, hb, bindE]
  cases h1 : signedExpr env ctx (fuel + 1) (some .cInt) (.intLit lsp v) with
  | error e => simp [h1]
  | ok a' =>
      cases h2 : signedExpr env ctx (fuel + 1) (some .cInt) b with
      | error e => simp [h1, h2]
      | ok b' => simp [h1, h2]

/-- A comparison whose two operands are tracked `c_int` and neither is a
literal becomes the signed expansion over the operands rewritten at the
`c_int` slot. -/
theorem signedExpr_signedCmp (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (sp : Span) (op : Syntax.BinOp) (cop : CmpOp)
    (a b : Syntax.Expr) (hop : cmpOpOf op = some cop)
    (hla : isLitExpr a = false) (hlb : isLitExpr b = false)
    (ha : isCIntExpr env a = true) (hb : isCIntExpr env b = true) :
    ∀ a' b', signedExpr env ctx fuel (some .cInt) a = .ok a' →
      signedExpr env ctx fuel (some .cInt) b = .ok b' →
      signedExpr env ctx (fuel + 1) none (.bin sp op a b) =
        .ok (signedCmpSyn sp cop a' b') := by
  intro a' b' ha' hb'
  conv => lhs; unfold signedExpr
  simp [hop, hla, hlb, ha, hb, bindE]
  rw [ha', hb']

end Zjson.JsonSurface.DenoteSigned
