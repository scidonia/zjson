/-
Build-time checks for the denotation: one admitted fixture per construct
family, plus one rejection per reachable `DenoteErrorKind`.

Every check is a `#guard`, evaluated by the compiler, so a mismatch fails this
module's build at its own line and introduces no axiom. The shape checks use
small tag traversals over the recorded surface command because `SStmt` has no
`BEq`; the computed run outcome asserts the behavior on the surface machine.
-/

import Zjson.JsonSurface.Denote.Simulation
import Zjson.JsonSurface.Syntax.Parser

namespace Zjson.JsonSurface.Denote

open Zjson.Semantics.Model
open Zjson.Semantics.Exec

namespace Witness

/-! ## Drivers -/

/-- Parse a fixture source, or `none` when the parser rejects it. -/
def parseModule? (src : String) : Option Syntax.Module :=
  match Syntax.parse src with
  | .ok m => some m
  | .error _ => none

/-- The denotation, when the module denotes. -/
def denotationOf? (m : Syntax.Module) : Option Denotation :=
  match denote m with
  | .ok d => some d
  | .error _ => none

/-- The stable code of a rejection, when the module does not denote. -/
def denoteErrorCode? (m : Syntax.Module) : Option String :=
  match denote m with
  | .error e => some e.code
  | .ok _ => none

/-- The failing surface span of a rejection. -/
def denoteErrorSpan? (m : Syntax.Module) : Option Zjson.Surface.Span :=
  match denote m with
  | .error e => some e.span
  | .ok _ => none

/-- Iterate the surface step function. -/
def iterateS : Nat → SConfig → SConfig
  | 0, sc => sc
  | n + 1, sc => iterateS n (stepS sc)

/-- Run the recorded surface body on the surface machine, if there is one. -/
def runSurface (locals : Env) (heap : Heap) (fuel : Nat)
    (d : Denotation) : Option Outcome :=
  match d.surface with
  | some s => some (outcomeS (iterateS fuel (SConfig.initial locals heap s)))
  | none => none

/-- The outcome of running the denotation's surface body. -/
def outcomeOfModule (locals : Env) (heap : Heap) (fuel : Nat)
    (m : Syntax.Module) : Option Outcome :=
  match denotationOf? m with
  | none => none
  | some d => runSurface locals heap fuel d

/-- Run the surface body and ask whether its outcome is permitted at the
recorded entry's result type. -/
def checkModule (locals : Env) (heap : Heap) (fuel : Nat)
    (m : Syntax.Module) : Bool :=
  match denotationOf? m with
  | none => false
  | some d =>
      match d.entry, d.surface with
      | some f, some s =>
          permits f.ret (outcomeS (iterateS fuel (SConfig.initial locals heap s)))
      | _, _ => false

/-- Whether a module denotes with no body-carrying function. -/
def denotesWithoutEntry (m : Syntax.Module) : Bool :=
  match denote m with
  | .ok d => d.entry.isNone
  | .error _ => false

/-- The recorded call callee names. -/
def callNames (m : Syntax.Module) : Option (List String) :=
  (denotationOf? m).map fun d => d.calls.map fun c =>
    match c.callee with
    | .name n => n
    | .compound => "<compound>"

/-- The recorded call arities. -/
def callArities (m : Syntax.Module) : Option (List Nat) :=
  (denotationOf? m).map fun d => d.calls.map (·.argCount)

/-- The recorded call result types. -/
def callResultTys (m : Syntax.Module) : Option (List (Option Syntax.Ty)) :=
  (denotationOf? m).map fun d => d.calls.map (·.resultTy)

/-- The recorded extern names. -/
def externNames (m : Syntax.Module) : Option (List String) :=
  (denotationOf? m).map fun d => d.externs.map (·.name)

/-- The recorded layout operand types. -/
def layoutOperands (m : Syntax.Module) : Option (List Syntax.Ty) :=
  (denotationOf? m).map fun d => d.layouts.map (·.operandTy)

/-- The recorded layout field names. -/
def layoutFields (m : Syntax.Module) : Option (List (Option String)) :=
  (denotationOf? m).map fun d => d.layouts.map (·.field)

/-- The recorded layout kinds. -/
def layoutKinds (m : Syntax.Module) : Option (List LayoutKind) :=
  (denotationOf? m).map fun d => d.layouts.map (·.kind)

/-- A short word for a surface type, used to read a layout operand shape. -/
def tyWord : Syntax.Ty → String
  | .prim _ n => n
  | .int _ signed bits =>
      (if signed then "i" else "u") ++ toString bits
  | .slice _ c _ => if c then "[]const" else "[]"
  | .array _ n _ => "[" ++ toString n ++ "]"
  | .manyPtr _ c _ => if c then "[*]const" else "[*]"
  | .ptr _ c _ _ => if c then "*const" else "*"
  | .vector _ n _ => "@Vector(" ++ toString n ++ ")"
  | .optional _ _ => "?"
  | .errorUnion _ _ _ => "errorUnion"

/-- The recorded layout operand shapes, as words. -/
def layoutOperandWords (m : Syntax.Module) : Option (List String) :=
  (layoutOperands m).map fun ts => ts.map tyWord

/-! ## Surface tags -/

/-- One tag per resolved statement form. -/
inductive StmtTag where
  | skip | seq | decl | assign | store | block | ite | while | ret
deriving Repr, BEq, DecidableEq

/-- One tag per resolved expression form. -/
inductive ExprTag where
  | boolLit | u8Lit | u32Lit | u64Lit | usizeLit | local | cmp | andE | orE
  | notE | addWrap | add | sub | loadByte | len | coerce | subslice
deriving Repr, BEq, DecidableEq

/-- The tags of a resolved expression and its subexpressions. -/
def exprTags : SExpr → List ExprTag
  | .boolLit _ _ => [.boolLit]
  | .u8Lit _ _ => [.u8Lit]
  | .u32Lit _ _ => [.u32Lit]
  | .u64Lit _ _ => [.u64Lit]
  | .usizeLit _ _ => [.usizeLit]
  | .local _ _ _ => [.local]
  | .cmp _ _ a b => .cmp :: (exprTags a ++ exprTags b)
  | .andE _ a b => .andE :: (exprTags a ++ exprTags b)
  | .orE _ a b => .orE :: (exprTags a ++ exprTags b)
  | .notE _ e => .notE :: exprTags e
  | .addWrap _ a b => .addWrap :: (exprTags a ++ exprTags b)
  | .add _ a b => .add :: (exprTags a ++ exprTags b)
  | .sub _ a b => .sub :: (exprTags a ++ exprTags b)
  | .loadByte _ s i => .loadByte :: (exprTags s ++ exprTags i)
  | .len _ s => .len :: exprTags s
  | .coerce _ _ e => .coerce :: exprTags e
  | .subslice _ s lo hi => .subslice :: (exprTags s ++ (exprTags lo ++ exprTags hi))

/-- The tags of every expression appearing in a resolved statement. -/
def stmtExprTags : SStmt → List ExprTag
  | .skip _ => []
  | .seq _ a b => stmtExprTags a ++ stmtExprTags b
  | .decl _ _ _ _ init body => exprTags init ++ stmtExprTags body
  | .assign _ _ rhs => exprTags rhs
  | .store _ sl i v => exprTags sl ++ (exprTags i ++ exprTags v)
  | .block _ body => stmtExprTags body
  | .ite _ c t e => exprTags c ++ (stmtExprTags t ++ stmtExprTags e)
  | .while _ c body => exprTags c ++ stmtExprTags body
  | .ret _ e => exprTags e

/-- The tags of a resolved statement and its sub-statements. -/
def stmtTags : SStmt → List StmtTag
  | .skip _ => [.skip]
  | .seq _ a b => .seq :: (stmtTags a ++ stmtTags b)
  | .decl _ _ _ _ _ body => .decl :: stmtTags body
  | .assign _ _ _ => [.assign]
  | .store _ _ _ _ => [.store]
  | .block _ body => .block :: stmtTags body
  | .ite _ _ t e => .ite :: (stmtTags t ++ stmtTags e)
  | .while _ _ body => .while :: stmtTags body
  | .ret _ _ => [.ret]

/-- The recorded surface body, when the module denotes. -/
def surfaceBody? (m : Syntax.Module) : Option SStmt :=
  (denotationOf? m).bind (·.surface)

/-- Whether the recorded surface body contains a statement form. -/
def surfaceHasStmtTag (m : Syntax.Module) (t : StmtTag) : Bool :=
  match surfaceBody? m with
  | some s => (stmtTags s).contains t
  | none => false

/-- Whether the recorded surface body contains an expression form. -/
def surfaceHasExprTag (m : Syntax.Module) (t : ExprTag) : Bool :=
  match surfaceBody? m with
  | some s => (stmtExprTags s).contains t
  | none => false

/-! ## Fixture sources -/

def castsSrc : String := "fn f(x: u8) u32 { return @as(u32, x); }"
def intCastSrc : String := "fn f(x: u8) u32 { return @intCast(x); }"
def layoutsSrc : String :=
  "const REC = @sizeOf(Rec); const TAG = @offsetOf(Rec, \"tag\"); " ++
  "fn f() u8 { return 0; }"
def layoutRejectSrc : String := "fn f() u8 { return @sizeOf(u8); }"
def sliceSrc : String := "fn f(s: []u8) u8 { s[0] = 7; return s[0]; }"
def pointerSrc : String := "fn f(p: *u8) u8 { return 0; }"
def derefSrc : String := "fn f(p: *u8) u8 { return p.*; }"
def externSrc : String :=
  "extern fn write(p: [*]const u8, q: *const c_uint) c_uint; " ++
  "fn f() u8 { return 0; }"
def controlSrc : String :=
  "fn f(n: u64) u8 { var i: u64 = 0; while (i < n) i = i + 1; " ++
  "if (i == n) { return 1; } else { return 2; } }"
def callBodySrc : String := "fn f(x: u8) u8 { return g(x); }"
def boolSrc : String :=
  "fn f(a: bool, b: bool) bool { return (a and b) or !a; }"

def itemRejectSrc : String := "var counter: u64 = 0;"
def exprRejectSrc : String := "fn f(x: u8) u8 { return x.y; }"
def literalRejectSrc : String := "fn f() u8 { return 'a'; }"
def stmtRejectSrc : String := "fn f() u8 { _ = 0; return 7; }"
def operatorRejectSrc : String := "fn f(x: u64) u64 { return x * x; }"
def comptimeRejectSrc : String := "comptime { }"
def multiFnRejectSrc : String :=
  "fn f() u8 { return 0; } fn g() u8 { return 1; }"
def elabRejectSrc : String := "fn f() u8 { return true; }"

/-- A declaration-only module whose constant initializer calls a function,
built as an AST literal so the recorded annotation is a `prim` spelling. -/
def callsModule : Syntax.Module :=
  { items := #[.constDecl ⟨0, 0⟩ false "X" (some (.prim ⟨0, 0⟩ "u64"))
      (.call ⟨0, 0⟩ (.ident ⟨0, 0⟩ "g") #[.intLit ⟨0, 0⟩ 1])]
    span := ⟨0, 0⟩ }

/-! ## Admitted families -/

#guard (match parseModule? castsSrc with
  | some m =>
      surfaceHasExprTag m .coerce &&
      outcomeOfModule [⟨0, .scalar (.u8 200), .const⟩] Heap.empty 3 m ==
        some (.returned (.scalar (.u32 200)))
  | none => false)

#guard (match parseModule? intCastSrc with
  | some m =>
      surfaceHasExprTag m .coerce &&
      outcomeOfModule [⟨0, .scalar (.u8 7), .const⟩] Heap.empty 3 m ==
        some (.returned (.scalar (.u32 7)))
  | none => false)

#guard (match parseModule? layoutsSrc with
  | some m =>
      layoutOperandWords m == some ["Rec", "Rec"] &&
      layoutFields m == some [none, some "tag"] &&
      layoutKinds m == some [.sizeOf, .offsetOf] &&
      outcomeOfModule [] Heap.empty 3 m ==
        some (.returned (.scalar (.u8 0)))
  | none => false)

#guard (match parseModule? sliceSrc with
  | some m =>
      surfaceHasStmtTag m .store && surfaceHasExprTag m .loadByte &&
      outcomeOfModule [⟨0, .slice ⟨0, 0, 4, .writable⟩, .const⟩]
        (Heap.setAlloc Heap.empty 0 (Alloc.empty 4)) 8 m ==
        some (.returned (.scalar (.u8 7)))
  | none => false)

#guard (match parseModule? externSrc with
  | some m =>
      externNames m == some ["write"] &&
      outcomeOfModule [] Heap.empty 3 m ==
        some (.returned (.scalar (.u8 0)))
  | none => false)

#guard (match parseModule? controlSrc with
  | some m =>
      surfaceHasStmtTag m .decl && surfaceHasStmtTag m .while &&
      surfaceHasStmtTag m .ite && surfaceHasStmtTag m .ret &&
      outcomeOfModule [⟨0, .scalar (.u64 2), .const⟩] Heap.empty 30 m ==
        some (.returned (.scalar (.u8 1)))
  | none => false)

#guard (match parseModule? boolSrc with
  | some m =>
      surfaceHasExprTag m .andE && surfaceHasExprTag m .orE &&
      surfaceHasExprTag m .notE &&
      outcomeOfModule [⟨0, .scalar (.bool true), .const⟩,
                       ⟨1, .scalar (.bool false), .const⟩] Heap.empty 3 m ==
        some (.returned (.scalar (.bool false))) &&
      checkModule [⟨0, .scalar (.bool true), .const⟩,
                   ⟨1, .scalar (.bool false), .const⟩] Heap.empty 3 m
  | none => false)

#guard (denotesWithoutEntry callsModule &&
  callNames callsModule == some ["g"] &&
  callArities callsModule == some [1] &&
  callResultTys callsModule == some [some (.prim ⟨0, 0⟩ "u64")])

/-! ## Rejections, one per reachable kind -/

#guard (match parseModule? layoutRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_BUILTIN" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 19 30)
  | none => false)

#guard (match parseModule? pointerSrc with
  | some m =>
      denoteErrorCode? m == some "D_TYPE" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 8 11)
  | none => false)

#guard (match parseModule? derefSrc with
  | some m =>
      denoteErrorCode? m == some "D_TYPE" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 8 11)
  | none => false)

#guard (match parseModule? callBodySrc with
  | some m =>
      denoteErrorCode? m == some "D_CALL" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 24 28)
  | none => false)

#guard (match parseModule? itemRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_ITEM" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 0 21)
  | none => false)

#guard (match parseModule? exprRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_EXPR" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 24 27)
  | none => false)

#guard (match parseModule? literalRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_LITERAL" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 19 22)
  | none => false)

#guard (match parseModule? stmtRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_STMT" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 12 18)
  | none => false)

#guard (match parseModule? operatorRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_OPERATOR" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 26 31)
  | none => false)

#guard (match parseModule? comptimeRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_COMPTIME" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 0 12)
  | none => false)

#guard (match parseModule? multiFnRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_MULTI_FN" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 24 47)
  | none => false)

#guard (match parseModule? elabRejectSrc with
  | some m =>
      denoteErrorCode? m == some "D_ELAB" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 19 23)
  | none => false)

end Witness


/-! ## Non-triviality witness

A concrete one-function module, `fn f() u8 { return 7; }`, built as an AST
literal over the spans of that text. The denotation records its resolved
surface body and core entry; the surface machine takes three steps from the
initial configuration and returns `7`; the translated core machine takes the
same three steps; and the terminal outcomes agree. The denotation equality is
proved from the resolver's structural equations, not by `decide` on the
resolver.
-/

open Zjson.Semantics.Exec
open Zjson.Semantics.Model

/-- The inner sequence of the witness body: `return 7;` followed by the empty
tail the resolver appends. -/
def witnessInner : SStmt :=
  SStmt.seq ⟨12, 23⟩ (SStmt.ret ⟨12, 21⟩ (SExpr.u8Lit ⟨19, 20⟩ (UInt8.ofNat 7)))
    (SStmt.skip ⟨10, 23⟩)

/-- The resolved surface body of `fn f() u8 { return 7; }`. -/
def witnessBody : SStmt := SStmt.block ⟨10, 23⟩ witnessInner

/-- The one-function module literal for `fn f() u8 { return 7; }`. -/
def witnessFn : Syntax.FnDecl :=
  Syntax.FnDecl.mk "f" #[] (Syntax.Ty.prim ⟨7, 9⟩ "u8")
    (some (Syntax.Block.mk #[Syntax.Stmt.ret ⟨12, 21⟩ (some (Syntax.Expr.intLit ⟨19, 20⟩ 7))]
      ⟨10, 23⟩))
    false false false none ⟨0, 23⟩

/-- The witness module. -/
def witnessModule : Syntax.Module := { items := #[Syntax.Item.fnItem witnessFn], span := ⟨0, 23⟩ }

/-- The resolver's record for the witness function. -/
def witnessResolved : ResolvedFunc :=
  { name := "f", span := ⟨0, 23⟩, params := [], ret := .u8, body := witnessBody }

/-- The core entry the denotation records for the witness function. -/
def witnessCore : Zjson.Core.Func :=
  { span := toCoreSpan ⟨0, 23⟩, name := "f", params := [], ret := .u8,
    body := toCoreStmt witnessBody }

/-- The witness entry is well formed. -/
theorem witnessCore_wf : witnessCore.wf = true := rfl

/-- The concrete denotation the witness module records. -/
def witnessDenotation : Denotation :=
  { surface := some witnessBody
    entry := some witnessCore
    entry_wf := fun f hf => by cases hf; exact witnessCore_wf
    externs := []
    consts := []
    layouts := []
    calls := [] }

/-- The resolver returns the recorded resolved body for the witness module. -/
theorem witnessResolve : resolveFunction witnessFn = .ok witnessResolved := by
  have hstmts :
      (Syntax.Block.mk #[Syntax.Stmt.ret ⟨12, 21⟩ (some (Syntax.Expr.intLit ⟨19, 20⟩ 7))]
        ⟨10, 23⟩).stmts.toList =
      [Syntax.Stmt.ret ⟨12, 21⟩ (some (Syntax.Expr.intLit ⟨19, 20⟩ 7))] := rfl
  simp only [witnessFn, witnessResolved, witnessBody, witnessInner,
    resolveFunction.eq_def, resolveParams.eq_1, resolveTy, toSurfaceTy, Elab.elabTy,
    resolveBlock.eq_1, hstmts, resolveStmts.eq_def, resolveExpr.eq_def,
    litS, Elab.elabLit]
  rfl

/-- The witness module denotes to the concrete denotation. -/
theorem witnessDenotation_denotes : denote witnessModule = .ok witnessDenotation := by
  have hscan :
      scanItems [Syntax.Item.fnItem witnessFn] {} = .ok { func := some witnessFn } := rfl
  simp only [denote, witnessModule, hscan, witnessResolve, witnessDenotation]
  rfl

/-- The witness start configuration. -/
def witnessStart : SConfig := SConfig.initial [] Heap.empty witnessBody

/-- The configuration after the `block` step. -/
def witnessStep1 : SConfig := ⟨[], Heap.empty, .run witnessInner, [.block]⟩

/-- The configuration after the `seq` step. -/
def witnessStep2 : SConfig :=
  ⟨[], Heap.empty, .run (.ret ⟨12, 21⟩ (.u8Lit ⟨19, 20⟩ (UInt8.ofNat 7))),
    [.seq (.skip ⟨10, 23⟩), .block]⟩

/-- The witness final configuration: `7` returned. -/
def witnessFinal : SConfig := ⟨[], Heap.empty, .ret (.scalar (.u8 7)), []⟩

/-- The three surface steps of the witness run. -/
theorem witnessSteps : SSteps 3 witnessStart witnessFinal :=
  SSteps.succ (n := 2) (sc' := witnessStep1)
    (SStep.block [] Heap.empty [] ⟨10, 23⟩ witnessInner)
    (SSteps.succ (n := 1) (sc' := witnessStep2)
      (SStep.seq [] Heap.empty [.block] ⟨12, 23⟩
        (.ret ⟨12, 21⟩ (.u8Lit ⟨19, 20⟩ (UInt8.ofNat 7))) (.skip ⟨10, 23⟩))
      (SSteps.succ (n := 0) (sc' := witnessFinal)
        (SStep.ret [] Heap.empty [.seq (.skip ⟨10, 23⟩), .block] ⟨12, 21⟩
          (.u8Lit ⟨19, 20⟩ (UInt8.ofNat 7)))
        (SSteps.zero witnessFinal)))

/-- The concrete witness: the module denotes to the recorded surface body and
core entry, the surface machine runs three steps to the returned `7`, the
translated core machine takes the same three steps, and the terminal outcomes
agree at a permitted returned `u8`. -/
theorem denote_simulates_witness :
    denote witnessModule = .ok witnessDenotation ∧
    witnessDenotation.surface = some witnessBody ∧
    witnessDenotation.entry = some witnessCore ∧
    SSteps 3 witnessStart witnessFinal ∧
    Zjson.Semantics.Exec.Steps 3 (toCoreConfig witnessStart) (toCoreConfig witnessFinal) ∧
    outcomeS witnessFinal = .returned (.scalar (.u8 7)) ∧
    outcomeOf (toCoreConfig witnessFinal) = .returned (.scalar (.u8 7)) ∧
    Permits .u8 (outcomeS witnessFinal) := by
  refine ⟨witnessDenotation_denotes, rfl, rfl, witnessSteps, ssteps_simulates witnessSteps,
    rfl, rfl, rfl⟩

/-- The witness run instantiates `denote_simulates` at its first surface step:
the theorem's one-step core run with `n = 1`, from the translated initial
configuration to the translated residual configuration. -/
theorem denote_simulates_witness_step :
    ∃ (n : Nat) (c' : Zjson.Semantics.Exec.Config),
      Zjson.Semantics.Exec.Steps n (toCoreConfig witnessStart) c' ∧ n = 1 ∧
      DenoteConfig witnessStep1 c' := by
  have hsim := (denote_simulates witnessDenotation_denotes).2 witnessStart
    (toCoreConfig witnessStart) rfl
  exact hsim.1 witnessStep1 (SStep.block [] Heap.empty [] ⟨10, 23⟩ witnessInner)

/-! ## Axiom report -/

#check @denote_simulates
#check @denote_simulates_witness
#print axioms evalS_eq
#print axioms finishS_eq
#print axioms outcomeS_eq
#print axioms denote_core_eq
#print axioms toCoreConfig_stepSkipS
#print axioms toCoreConfig_stepSeqS
#print axioms toCoreConfig_stepDeclS
#print axioms toCoreConfig_stepAssignS
#print axioms toCoreConfig_stepStoreS
#print axioms toCoreConfig_stepBlockS
#print axioms toCoreConfig_stepIteS
#print axioms toCoreConfig_stepWhileS
#print axioms toCoreConfig_stepRetS
#print axioms toCoreConfig_stepS
#print axioms stepS_sound
#print axioms step_run
#print axioms stepS_simulates
#print axioms ssteps_simulates
#print axioms outcomeS_permits_iff
#print axioms denote_simulates
#print axioms witnessCore_wf
#print axioms witnessResolve
#print axioms witnessDenotation_denotes
#print axioms witnessSteps
#print axioms denote_simulates_witness
#print axioms denote_simulates_witness_step

end Zjson.JsonSurface.Denote
