/-
The pinned-call expression AST and the runtime snapshot state.

Each of the nine recorded extern calls in `kernel/json/zig/walk.zig` is
transcribed as a list of typed expressions in C parameter order.  `Expr.eval`
is total and computable, so the argument values at a snapshot are the evaluated
lists; the source cross-check in `checks/` pins the transcription to the pinned
text.

`World` is a snapshot of the C-side state at a call: a byte map, one allocation
extent per named buffer or output cell, and the runtime scalars.  It carries no
`Mem` and no `PhaseState`; `World.mem` (in `Layout.lean`) and `World.env` are
the only bridges.
-/
import Zjson.Externs.Contracts
import Zjson.ParserProof.Core.Phases

namespace Zjson.ParserProof.SourceModel

open Zjson.Externs
open Zjson.ParserProof.Core

/-! ## Buffers, variables, expressions -/

/-- The named buffers and output cells of the two extern-calling phases. -/
inductive Buf where
  | win | xp | scratch | ep | doc
  | xjCell | reasonCell | offCell
  | at319 | sur319
  | outnCell | errOffCell
  | nc366 | sur366
  | at391 | sur391
  | hasErr707 | gapOff707
  | hasErr735 | gapOff735
  | hasErr744 | gapOff744
deriving Repr, DecidableEq, Inhabited

/-- The runtime variables the pinned argument expressions read. -/
inductive Var where
  | b | n | nxp | k | quote | close | ixLen | outn | noncharAt | p | form
deriving Repr, DecidableEq

/-- A typed expression over the runtime variables: a variable, a literal, the
start address of a buffer, addition, `Nat` subtraction, and the u64 maximum. -/
inductive Expr where
  | var (v : Var)
  | lit (n : Nat)
  | addrOf (b : Buf)
  | add (a b : Expr)
  | sub (a b : Expr)
  | u64max
deriving Repr, DecidableEq

/-- The scalar environment an expression is evaluated in. -/
structure Env where
  cell : Buf → Nat
  b : Nat
  n : Nat
  nxp : Nat
  k : Nat
  quote : Nat
  close : Nat
  ixLen : Nat
  outn : Nat
  noncharAt : Nat
  p : Nat
  form : Nat
  sourceOf : Nat → Nat

/-- The runtime variable's value. -/
def Env.get (E : Env) : Var → Nat
  | .b => E.b
  | .n => E.n
  | .nxp => E.nxp
  | .k => E.k
  | .quote => E.quote
  | .close => E.close
  | .ixLen => E.ixLen
  | .outn => E.outn
  | .noncharAt => E.noncharAt
  | .p => E.p
  | .form => E.form

/-- The total evaluator.  The only subtraction the pinned expressions use is
`close - quote - 1`, guarded by `quote < close` in every precondition. -/
def Expr.eval (E : Env) : Expr → Nat
  | .var v => E.get v
  | .lit n => n
  | .addrOf b => E.cell b
  | .add a b => Expr.eval E a + Expr.eval E b
  | .sub a b => Expr.eval E a - Expr.eval E b
  | .u64max => 18446744073709551615

/-! ## Snapshot state -/

/-- A snapshot of the C-side state at a call: the byte map, one allocation
extent per named buffer or cell, and the runtime scalars. -/
structure World where
  bytes : Nat → Nat
  ext : Buf → Region
  bBase : Nat
  n : Nat
  nxp : Nat
  k : Nat
  quote : Nat
  close : Nat
  ixLen : Nat
  outnValue : Nat
  noncharAt : Nat
  form : Nat
  xjValue : Nat
  p : Nat
  sourceOf : Nat → Nat

/-- The start address of a buffer's allocation extent. -/
def World.cell (W : World) (b : Buf) : Nat := (W.ext b).start

/-- The expression environment of a snapshot. -/
def World.env (W : World) : Env :=
  { cell := W.cell, b := W.bBase, n := W.n, nxp := W.nxp, k := W.k,
    quote := W.quote, close := W.close, ixLen := W.ixLen,
    outn := W.outnValue, noncharAt := W.noncharAt, p := W.p,
    form := W.form, sourceOf := W.sourceOf }

/-- The scalars a `walkBody` input is represented by.  This is a scalar
relation only, not a compiled-run refinement. -/
structure BodyWorldRep (i : BodyInput) (W : World) : Prop where
  quote : W.quote = i.quote
  close : W.close = i.close
  n : W.n = i.base.n

/-- The scalars a `scalarAt` input is represented by. -/
structure ScalarWorldRep (i : ScalarInput) (W : World) : Prop where
  n : W.n = i.base.n
  p : W.p = i.p
  k : W.k = i.k
  ixLen : W.ixLen = i.base.ep.length

/-! ## Argument-expression records -/

/-- The five typed argument-expression records.  Field order is the C parameter
order; for `StringBody` and `SourceOffset`, the caller facts `quote`/`close` and
`n`/`decodedLen`/`sourceOf` are filled by `toArgs`, not by the C call. -/
structure ValidateBodyExprs where
  win : Expr
  quote : Expr
  close : Expr
  xp : Expr
  xj : Expr
  nxp : Expr
  reason : Expr
  off : Expr
structure BodyScanExprs where
  p : Expr
  n : Expr
  nc : Expr
  sur : Expr
structure StringBodyExprs where
  base : Expr
  n : Expr
  p : Expr
  len : Expr
  dst : Expr
  outn : Expr
  xp : Expr
  xj : Expr
  nxp : Expr
  errOff : Expr
structure SourceOffsetExprs where
  b : Expr
  quote : Expr
  close : Expr
  d : Expr
structure GapRecoverExprs where
  b : Expr
  n : Expr
  ix : Expr
  nix : Expr
  k : Expr
  pos : Expr
  hasErr : Expr
  errOff : Expr

def ValidateBodyExprs.toArgs (e : ValidateBodyExprs) (E : Env) : ValidateBodyArgs :=
  { win := Expr.eval E e.win, quote := Expr.eval E e.quote,
    close := Expr.eval E e.close, xp := Expr.eval E e.xp,
    xj := Expr.eval E e.xj, nxp := Expr.eval E e.nxp,
    reason := Expr.eval E e.reason, off := Expr.eval E e.off }

def BodyScanExprs.toArgs (e : BodyScanExprs) (E : Env) : BodyScanArgs :=
  { p := Expr.eval E e.p, n := Expr.eval E e.n,
    nc := Expr.eval E e.nc, sur := Expr.eval E e.sur }

def StringBodyExprs.toArgs (e : StringBodyExprs) (E : Env) : StringBodyArgs :=
  { base := Expr.eval E e.base, n := Expr.eval E e.n, p := Expr.eval E e.p,
    len := Expr.eval E e.len, dst := Expr.eval E e.dst,
    outn := Expr.eval E e.outn, xp := Expr.eval E e.xp,
    xj := Expr.eval E e.xj, nxp := Expr.eval E e.nxp,
    errOff := Expr.eval E e.errOff, quote := E.quote, close := E.close }

def SourceOffsetExprs.toArgs (e : SourceOffsetExprs) (E : Env) : SourceOffsetArgs :=
  { b := Expr.eval E e.b, n := E.n, quote := Expr.eval E e.quote,
    close := Expr.eval E e.close, d := Expr.eval E e.d,
    decodedLen := E.outn, sourceOf := E.sourceOf }

def GapRecoverExprs.toArgs (e : GapRecoverExprs) (E : Env) : GapRecoverArgs :=
  { b := Expr.eval E e.b, n := Expr.eval E e.n, ix := Expr.eval E e.ix,
    nix := Expr.eval E e.nix, k := Expr.eval E e.k, pos := Expr.eval E e.pos,
    hasErr := Expr.eval E e.hasErr, errOff := Expr.eval E e.errOff,
    ixLen := E.ixLen }

def ValidateBodyExprs.toList (e : ValidateBodyExprs) : List Expr :=
  [e.win, e.quote, e.close, e.xp, e.xj, e.nxp, e.reason, e.off]
def BodyScanExprs.toList (e : BodyScanExprs) : List Expr := [e.p, e.n, e.nc, e.sur]
def StringBodyExprs.toList (e : StringBodyExprs) : List Expr :=
  [e.base, e.n, e.p, e.len, e.dst, e.outn, e.xp, e.xj, e.nxp, e.errOff]
def SourceOffsetExprs.toList (e : SourceOffsetExprs) : List Expr :=
  [e.b, e.quote, e.close, e.d]
def GapRecoverExprs.toList (e : GapRecoverExprs) : List Expr :=
  [e.b, e.n, e.ix, e.nix, e.k, e.pos, e.hasErr, e.errOff]

/-! ## The pinned expressions -/

/-- `walk.zig:308`. -/
def validateBodyExprs : ValidateBodyExprs :=
  { win := .addrOf .win, quote := .var .quote, close := .var .close,
    xp := .addrOf .xp, xj := .addrOf .xjCell, nxp := .var .nxp,
    reason := .addrOf .reasonCell, off := .addrOf .offCell }

/-- `walk.zig:319`. -/
def bodyScan319Exprs : BodyScanExprs :=
  { p := .add (.add (.addrOf .win) (.var .quote)) (.lit 1),
    n := .sub (.sub (.var .close) (.var .quote)) (.lit 1),
    nc := .addrOf .at319, sur := .addrOf .sur319 }

/-- `walk.zig:366`. -/
def bodyScan366Exprs : BodyScanExprs :=
  { p := .addrOf .scratch, n := .var .outn,
    nc := .addrOf .nc366, sur := .addrOf .sur366 }

/-- `walk.zig:391`, conditional on the `form == 1` branch at lines 380-386:
the source span `bodyp`/`len` at `form = 1`, the decoded `c.scratch`/`outn`
otherwise. -/
def bodyScan391Exprs : Bool → BodyScanExprs
  | true =>
    { p := .add (.add (.addrOf .win) (.var .quote)) (.lit 1),
      n := .sub (.sub (.var .close) (.var .quote)) (.lit 1),
      nc := .addrOf .at391, sur := .addrOf .sur391 }
  | false =>
    { p := .addrOf .scratch, n := .var .outn,
      nc := .addrOf .at391, sur := .addrOf .sur391 }

/-- `walk.zig:347`. -/
def stringBodyExprs : StringBodyExprs :=
  { base := .addrOf .win, n := .var .n,
    p := .add (.add (.addrOf .win) (.var .quote)) (.lit 1),
    len := .sub (.sub (.var .close) (.var .quote)) (.lit 1),
    dst := .addrOf .scratch, outn := .addrOf .outnCell, xp := .addrOf .xp,
    xj := .addrOf .xjCell, nxp := .var .nxp, errOff := .addrOf .errOffCell }

/-- `walk.zig:373`; the first argument is `c.win`. -/
def sourceOffsetExprs : SourceOffsetExprs :=
  { b := .addrOf .win, quote := .var .quote, close := .var .close,
    d := .var .noncharAt }

/-- `walk.zig:707/735/744`; the first argument is the pinned `b` variable. -/
def gapRecoverExprs (hasErr errOff : Buf) : GapRecoverExprs :=
  { b := .var .b, n := .var .n, ix := .addrOf .ep, nix := .u64max,
    k := .var .k, pos := .var .p, hasErr := .addrOf hasErr,
    errOff := .addrOf errOff }

/-! ## Argument values -/

def validateBodyArg (E : Env) : ValidateBodyArgs := validateBodyExprs.toArgs E
def bodyScan319Arg (E : Env) : BodyScanArgs := bodyScan319Exprs.toArgs E
def bodyScan366Arg (E : Env) : BodyScanArgs := bodyScan366Exprs.toArgs E
def bodyScan391Arg (E : Env) : BodyScanArgs :=
  (bodyScan391Exprs (decide (E.form = 1))).toArgs E
def stringBodyArg (E : Env) : StringBodyArgs := stringBodyExprs.toArgs E
def sourceOffsetArg (E : Env) : SourceOffsetArgs := sourceOffsetExprs.toArgs E
def gapRecoverArg (E : Env) (hasErr errOff : Buf) : GapRecoverArgs :=
  (gapRecoverExprs hasErr errOff).toArgs E
def gapRecover707Arg (E : Env) : GapRecoverArgs := gapRecoverArg E .hasErr707 .gapOff707
def gapRecover735Arg (E : Env) : GapRecoverArgs := gapRecoverArg E .hasErr735 .gapOff735
def gapRecover744Arg (E : Env) : GapRecoverArgs := gapRecoverArg E .hasErr744 .gapOff744

/-- The nine recorded call kinds. -/
inductive CallKind where
  | validateBody308 | bodyScan319 | stringBody347 | bodyScan366
  | sourceOffset373 | bodyScan391 | gapRecover707 | gapRecover735 | gapRecover744
deriving Repr, DecidableEq

/-- The pinned argument expression list of each call, in C parameter order.  The
391 row is parameterized by the `form == 1` branch. -/
def callExprs : CallKind → Bool → List Expr
  | .validateBody308, _ => validateBodyExprs.toList
  | .bodyScan319, _ => bodyScan319Exprs.toList
  | .stringBody347, _ => stringBodyExprs.toList
  | .bodyScan366, _ => bodyScan366Exprs.toList
  | .sourceOffset373, _ => sourceOffsetExprs.toList
  | .bodyScan391, form1 => (bodyScan391Exprs form1).toList
  | .gapRecover707, _ => (gapRecoverExprs .hasErr707 .gapOff707).toList
  | .gapRecover735, _ => (gapRecoverExprs .hasErr735 .gapOff735).toList
  | .gapRecover744, _ => (gapRecoverExprs .hasErr744 .gapOff744).toList

/-- Evaluate a pinned argument list at an environment. -/
def evalArgs (E : Env) (xs : List Expr) : List Nat := xs.map (Expr.eval E)

/-! ## Definitional projections

Each `...Arg` is by definition its expression record evaluated at the
environment.  These are `rfl`-closed definitional projections, not evidence of
the call-site identity; the derived memory preconditions (`*MemPre_of_world`),
the model pre/outcome theorems, and the concrete witness carry that content.
-/

theorem validateBodyArg_eq_exprs (E : Env) :
    validateBodyArg E = validateBodyExprs.toArgs E := rfl
#print axioms validateBodyArg_eq_exprs
theorem bodyScan319Arg_eq_exprs (E : Env) :
    bodyScan319Arg E = bodyScan319Exprs.toArgs E := rfl
#print axioms bodyScan319Arg_eq_exprs
theorem bodyScan366Arg_eq_exprs (E : Env) :
    bodyScan366Arg E = bodyScan366Exprs.toArgs E := rfl
#print axioms bodyScan366Arg_eq_exprs
theorem bodyScan391Arg_eq_exprs (E : Env) :
    bodyScan391Arg E = (bodyScan391Exprs (decide (E.form = 1))).toArgs E := rfl
#print axioms bodyScan391Arg_eq_exprs
theorem stringBodyArg_eq_exprs (E : Env) :
    stringBodyArg E = stringBodyExprs.toArgs E := rfl
#print axioms stringBodyArg_eq_exprs
theorem sourceOffsetArg_eq_exprs (E : Env) :
    sourceOffsetArg E = sourceOffsetExprs.toArgs E := rfl
#print axioms sourceOffsetArg_eq_exprs
theorem gapRecover707Arg_eq_exprs (E : Env) :
    gapRecover707Arg E = (gapRecoverExprs .hasErr707 .gapOff707).toArgs E := rfl
#print axioms gapRecover707Arg_eq_exprs
theorem gapRecover735Arg_eq_exprs (E : Env) :
    gapRecover735Arg E = (gapRecoverExprs .hasErr735 .gapOff735).toArgs E := rfl
#print axioms gapRecover735Arg_eq_exprs
theorem gapRecover744Arg_eq_exprs (E : Env) :
    gapRecover744Arg E = (gapRecoverExprs .hasErr744 .gapOff744).toArgs E := rfl
#print axioms gapRecover744Arg_eq_exprs

end Zjson.ParserProof.SourceModel
