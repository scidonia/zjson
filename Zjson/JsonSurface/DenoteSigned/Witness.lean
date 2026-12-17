/-
Build-time checks for the signed denotation: the signed literal rule including
literals recovered through nested `@as`/`@intCast` conversions, the signed
comparison over the full range with its literal operands rewritten at the
`c_int` slot, call arguments to an earlier body-carrying `c_int` callee, the
signed comparison of a call result tracked through the signature-only call
table, the preserved positive-range and unchanged-rejection behaviour,
the extern boundary, the struct fixture with an extern table, and a replay of
the kernel layer's own positive fixture through both denotations.

Every check is a `#guard`, evaluated by the compiler, so a mismatch fails this
module's build at its own line and introduces no axiom. A comparison fixture
uses an `if` whose condition is the comparison and whose branches return
`c_int`, because the kernel layer's function results are unsigned integer
scalars only; the *comparison* outcome is the branch value (1 for true, 0 for
false), which is the signed order's observable.
-/

import Zjson.JsonSurface.DenoteSigned.SignedResolve
import Zjson.JsonSurface.DenoteSigned.SignedMachine
import Zjson.JsonSurface.DenoteKernel.Machine
import Zjson.JsonSurface.DenoteKernel.Witness
import Zjson.JsonSurface.DenoteExt.Machine
import Zjson.JsonSurface.Syntax.Parser

namespace Zjson.JsonSurface.DenoteSigned.Witness

open Zjson.JsonSurface.DenoteExt
open Zjson.Semantics.Model
open Zjson.JsonSurface.DenoteKernel

/-! ## Drivers -/

def parseM? (src : String) : Option Syntax.Module :=
  match Zjson.JsonSurface.Syntax.parse src with
  | .ok m => some m
  | .error _ => none

def signedDen? (m : Syntax.Module) : Option SignedDenotation :=
  match denoteSigned m with
  | .ok d => some d
  | .error _ => none

def signedError? (m : Syntax.Module) : Option (String × Zjson.Surface.Span) :=
  match denoteSigned m with
  | .error e => some (e.code, e.span)
  | .ok _ => none

def kernelDen? (m : Syntax.Module) : Option KDenotation :=
  match DenoteKernel.denoteKernel m with
  | .ok d => some d
  | .error _ => none

def runSigned (m : Syntax.Module) (locals : EEnv)
    (oracle : String → List EValue → Option EValue) (fuel : Nat) : Option EOutcome :=
  match signedDen? m with
  | none => none
  | some d =>
      match d.kernel.surface with
      | some s =>
          some (outcomeS (iterateK d.kernel.externs oracle fuel
            (SConfig.initial locals Heap.empty s)))
      | none => none

def runKernel (m : Syntax.Module) (locals : EEnv)
    (oracle : String → List EValue → Option EValue) (fuel : Nat) : Option EOutcome :=
  match kernelDen? m with
  | none => none
  | some d =>
      match d.surface with
      | some s =>
          some (outcomeS (iterateK d.externs oracle fuel
            (SConfig.initial locals Heap.empty s)))
      | none => none

/-- Run the signed denotation's surface body on a concrete heap. -/
def runSignedH (m : Syntax.Module) (locals : EEnv) (heap : Heap)
    (oracle : String → List EValue → Option EValue) (fuel : Nat) : Option EOutcome :=
  match signedDen? m with
  | none => none
  | some d =>
      match d.kernel.surface with
      | some s =>
          some (outcomeS (iterateK d.kernel.externs oracle fuel
            (SConfig.initial locals heap s)))
      | none => none

/-- Run the kernel denotation's surface body on a concrete heap. -/
def runKernelH (m : Syntax.Module) (locals : EEnv) (heap : Heap)
    (oracle : String → List EValue → Option EValue) (fuel : Nat) : Option EOutcome :=
  match kernelDen? m with
  | none => none
  | some d =>
      match d.surface with
      | some s =>
          some (outcomeS (iterateK d.externs oracle fuel
            (SConfig.initial locals heap s)))
      | none => none

/-- The signed entry signature with its `c_int` slots. -/
def signedEntry? (m : Syntax.Module) : Option KFuncSig :=
  (signedDen? m).bind (fun d => d.signedEntry)

def signedKernelEntry? (m : Syntax.Module) : Option KFuncSig :=
  (signedDen? m).bind (fun d => d.kernel.entrySig)

/-! ## Structural check: the denoted body contains the sign constant -/

mutual

def sExprHasSignConst : SExpr → Bool
  | .u32Lit _ v => v == 2147483648
  | .cmp _ _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .addWrap _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .add _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .sub _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .bitOr _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .shl _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .andE _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .orE _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .notE _ a => sExprHasSignConst a
  | .loadByte _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .len _ a => sExprHasSignConst a
  | .coerce _ _ a => sExprHasSignConst a
  | .subslice _ a b c => sExprHasSignConst a || sExprHasSignConst b || sExprHasSignConst c
  | .addPtr _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .subPtr _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .ptrLoad _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .derefPtr _ a => sExprHasSignConst a
  | _ => false

def sStmtHasSignConst : SStmt → Bool
  | .skip _ => false
  | .seq _ a b => sStmtHasSignConst a || sStmtHasSignConst b
  | .decl _ _ _ _ init body => sExprHasSignConst init || sStmtHasSignConst body
  | .assign _ _ rhs => sExprHasSignConst rhs
  | .store _ a b c => sExprHasSignConst a || sExprHasSignConst b || sExprHasSignConst c
  | .block _ b => sStmtHasSignConst b
  | .ite _ c t e => sExprHasSignConst c || sStmtHasSignConst t || sStmtHasSignConst e
  | .while _ c b => sExprHasSignConst c || sStmtHasSignConst b
  | .ret _ e => sExprHasSignConst e
  | .ptrStore _ a b c => sExprHasSignConst a || sExprHasSignConst b || sExprHasSignConst c
  | .derefStore _ a b => sExprHasSignConst a || sExprHasSignConst b
  | .call _ _ args _ _ body => args.any sExprHasSignConst || sStmtHasSignConst body

end

def bodyHasSignConst (m : Syntax.Module) : Bool :=
  match signedDen? m with
  | none => false
  | some d =>
      match d.kernel.surface with
      | some s => sStmtHasSignConst s
      | none => false

/-! ## Fixtures -/

def noOracle : String → List EValue → Option EValue := fun _ _ => none

def oracleNegOne : String → List EValue → Option EValue :=
  fun _ _ => some (.scalar (.u32 4294967295))

def P (a b : UInt32) : EEnv :=
  [⟨0, .scalar (.u32 a), .const⟩, ⟨1, .scalar (.u32 b), .const⟩]

def cmpSrc (op : String) : String :=
  "fn f(a: c_int, b: c_int) c_int { if (a " ++ op ++ " b) { return 1; } return 0; }"

def maxC : UInt32 := 2147483647
def minC : UInt32 := 2147483648
def allOnes : UInt32 := 4294967295

/-! ## F1–F6: the literal rule -/

def f1Src := "fn f() c_int { return -1; }"
def f2Src := "fn f() c_int { return -2147483648; }"
def f3Src := "fn f() c_int { return -2147483649; }"
def f4Src := "fn f() c_int { return 2147483647; }"
def f5Src := "fn f() c_int { return 2147483648; }"
def f6Src := "fn f() c_int { return -0; }"

#guard (match parseM? f1Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

#guard (match parseM? f2Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 2147483648)))
  | none => false)

#guard (match parseM? f3Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 23 33)
  | none => false)

#guard (match parseM? f4Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 2147483647)))
  | none => false)

#guard (match parseM? f5Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 22 32)
  | none => false)

#guard (match parseM? f6Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 0)))
  | none => false)

/-! ## F27–F31: the literal rule through nested conversions -/

def f27Src := "fn f() c_int { return @intCast(2147483648); }"
def f28Src := "fn f() c_int { return @intCast(-1); }"
def f29Src := "fn f() c_int { return @as(c_int, @intCast(-2147483648)); }"
def f30Src := "fn f() c_int { return @as(c_int, @intCast(2147483648)); }"
def f31Src := "fn f() c_int { return @intCast(7); }"

#guard (match parseM? f27Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 31 41)
  | none => false)

#guard (match parseM? f28Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

#guard (match parseM? f29Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 2147483648)))
  | none => false)

#guard (match parseM? f30Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 42 52)
  | none => false)

#guard (match parseM? f31Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 7)))
  | none => false)

/-! ## F7–F14: signed comparison -/

#guard (match parseM? (cmpSrc "<") with
  | some m => runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 0 allOnes) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P 4294967294 allOnes) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P minC maxC) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P maxC minC) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

#guard (match parseM? (cmpSrc "<") with
  | some m => runSigned m (P 0 minC) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P minC 0) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      sStmtHasSignConst (match signedDen? m with
        | some d => d.kernel.surface.getD (.skip ⟨0, 0⟩)
        | none => .skip ⟨0, 0⟩)
  | none => false)

#guard (match parseM? (cmpSrc "<=") with
  | some m => runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 0 allOnes) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P 1 1) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P minC maxC) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P maxC minC) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

#guard (match parseM? (cmpSrc ">") with
  | some m => runSigned m (P minC maxC) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P maxC minC) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P 0 allOnes) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 1 1) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

#guard (match parseM? (cmpSrc ">=") with
  | some m => runSigned m (P minC maxC) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P maxC minC) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P 0 allOnes) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 1 1) noOracle 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

#guard (match parseM? (cmpSrc "==") with
  | some m => runSigned m (P allOnes allOnes) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

#guard (match parseM? (cmpSrc "!=") with
  | some m => runSigned m (P allOnes allOnes) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

/-! ## F14 (continued): an extern result compared with a `c_int` local -/

def f14eqSrc := "extern fn ext() c_int; fn f() c_int { const x = ext(); const y: c_int = -1; if (x == y) { return 1; } return 0; }"
def f14neSrc := "extern fn ext() c_int; fn f() c_int { const x = ext(); const y: c_int = -1; if (x != y) { return 1; } return 0; }"

#guard (match parseM? f14eqSrc with
  | some m => runSigned m [] oracleNegOne 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

#guard (match parseM? f14neSrc with
  | some m => runSigned m [] oracleNegOne 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

/-! ## F32–F36: comparison operands rewritten at the `c_int` slot -/

def f32Src := "fn f(x: c_int) c_int { if (x < -1) { return 1; } return 0; }"
def f33Src := "fn f(x: c_int) c_int { if (x < 2147483648) { return 1; } return 0; }"
def f34Src := "fn f(x: c_int) c_int { if (x < 2147483647) { return 1; } return 0; }"
def f35Src := "fn f(x: c_int) c_int { if (x < -2147483649) { return 1; } return 0; }"
def f36Src := "fn f(x: c_int) c_int { if (-1 < x) { return 1; } return 0; }"

#guard (match parseM? f32Src with
  | some m => runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P 4294967294 0) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 0 0) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

#guard (match parseM? f33Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 31 41)
  | none => false)

#guard (match parseM? f34Src with
  | some m => runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 0 0) noOracle 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

#guard (match parseM? f35Src with
  | some m => (signedError? m).map Prod.fst == some "D_ELAB"
  | none => false)

#guard (match parseM? f36Src with
  | some m => runSigned m (P 0 0) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

/-! ## F15–F16: the extern boundary -/

def f15Src := "extern fn ext(x: c_int) c_int; fn f() c_int { return ext(-1); }"
def f16Src := "extern fn ext() c_int; fn f() c_int { return ext(); }"

#guard (match parseM? f15Src with
  | some m => runSigned m [] oracleNegOne 30 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

#guard (match parseM? f16Src with
  | some m => runSigned m [] oracleNegOne 30 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

/-! ## F17–F18: unchanged L5 rejections -/

def f17Src := "fn f() u8 { const x: u32 = -5; return 0; }"
def f18Src := "fn f() u8 { const x: c_uint = -1; return 0; }"

#guard (match parseM? f17Src with
  | some m => signedError? m == some ("D_OPERATOR", Zjson.Surface.Span.of 27 29)
  | none => false)

#guard (match parseM? f18Src with
  | some m => signedError? m == some ("D_OPERATOR", Zjson.Surface.Span.of 30 32)
  | none => false)

/-! ## F19–F20: arithmetic and positive-range regression -/

def f19Src := "fn f() c_int { const x: c_int = 0; const y: c_int = x - 1; return y; }"
def f20Src := "fn f() c_int { const x: c_int = 5; const y: c_int = x + 3; return y; }"

#guard (match parseM? f19Src with
  | some m => runSigned m [] noOracle 40 == some (.faulted .underflow)
  | none => false)

#guard (match parseM? f20Src with
  | some m =>
      runSigned m [] noOracle 40 == some (.returned (.scalar (.u32 8))) &&
      runKernel m [] noOracle 40 == runSigned m [] noOracle 40
  | none => false)

/-! ## F21–F25: tracked environments and mixed comparisons -/

def f21Src := "fn f() c_int { const a: c_int = -5; const b = a; if (b < 0) { return 1; } return 0; }"
def f22Src := "fn f(a: c_int, b: u32) c_int { if (a < b) { return 1; } return 0; }"
def f23Src := "fn f() u8 { return -1 < 0; }"
def f24Src := "fn f(x: c_int) c_int { return -x; }"
def f25Src := "extern fn ext() c_int; fn f() c_int { const x = ext(); if (x < 0) { return 1; } return 0; }"

#guard (match parseM? f21Src with
  | some m => runSigned m [] noOracle 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

#guard (match parseM? f22Src with
  | some m => runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

#guard (match parseM? f23Src with
  | some m => signedError? m == some ("D_OPERATOR", Zjson.Surface.Span.of 19 21)
  | none => false)

#guard (match parseM? f24Src with
  | some m => signedError? m == some ("D_OPERATOR", Zjson.Surface.Span.of 30 32)
  | none => false)

#guard (match parseM? f25Src with
  | some m => runSigned m [] oracleNegOne 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

/-! ## F26: the struct fixture and the signed tables -/

def f26Src := "const Rec = extern struct { tag: c_int, win: [*]const u8, }; extern fn ext(x: c_int) c_int; fn f(p: *Rec) c_int { return 0; }"

#guard (match parseM? f26Src with
  | some m =>
      runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 0))) &&
      (match signedDen? m with
       | some d =>
           (d.signedEntry.map (mapSig eraseSignedAty)) == d.kernel.entrySig &&
           (d.signedExterns.map (mapExtern eraseSignedAty)) == d.kernel.externs &&
           d.signedExterns.map (fun s => (s.name, s.params, s.ret)) == [("ext", [.cInt], .cInt)] &&
           d.kernel.externs.map (fun s => (s.name, s.params, s.ret)) == [("ext", [.cUInt], .cUInt)]
       | none => false)
  | none => false)

/-! ## F37–F38: the positive-range regression, replayed from the kernel fixture -/

-- The L6 positive fixture, replayed through both denotations: the signed
-- rewrite preserves the kernel denotation's success and its observable outcome,
-- and keeps the entry's `c_int` slot.
#guard (let m := Zjson.JsonSurface.DenoteKernel.Witness.kernelModule
  let locals := Zjson.JsonSurface.DenoteKernel.Witness.initialLocals
  let heap := Zjson.JsonSurface.DenoteKernel.Witness.heap34
  let oracle := Zjson.JsonSurface.DenoteKernel.Witness.fixtureOracle
  runKernelH m locals heap oracle 30 == some (.returned (.scalar (.u32 421))) &&
  runSignedH m locals heap oracle 30 == some (.returned (.scalar (.u32 421))) &&
  runSignedH m locals heap oracle 30 == runKernelH m locals heap oracle 30 &&
  (match signedDen? m with
   | some d => d.signedEntry == some ⟨"f",
       [.prim .sliceConstU8, .cInt, .layout false "Ctx"], .cInt⟩
   | none => false))

-- A positive-range comparison keeps the kernel outcome under both
-- denotations.
#guard (match parseM? (cmpSrc "<") with
  | some m =>
      runSigned m (P 3 5) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runKernel m (P 3 5) noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      runSigned m (P 3 5) noOracle 40 == runKernel m (P 3 5) noOracle 40 &&
      runSigned m (P 5 3) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runKernel m (P 5 3) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

/-! ## F39–F41: call arguments to an earlier body-carrying `c_int` callee -/

-- The call table is a signature-only scan, so `g`'s `c_int` parameter survives
-- into the rewrite even though no body check has run. An out-of-range argument
-- is therefore rejected at its own literal span instead of reaching the kernel
-- as an admitted `c_uint` value.
def f39Src := "fn g(y: c_int) c_int { return y; } fn f() c_int { return g(2147483648); }"
def f40Src := "fn g(y: c_int) c_int { return y; } fn f() c_int { return g(@intCast(2147483648)); }"
def f41Src := "fn g(y: c_int) c_int { return y; } fn f() c_int { return g(-1); }"

#guard (match parseM? f39Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 59 69)
  | none => false)

#guard (match parseM? f40Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 68 78)
  | none => false)

#guard (match parseM? f41Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

/-! ## F42–F43: a failed callee body does not poison `c_int` inference -/

-- The module the signature-only call table must reject: `bad`'s argument is out
-- of range, so the module is `D_ELAB` at that literal rather than denoting and
-- letting `const x = g()` fall back to an unsigned comparison. The control
-- `bodyHasSignConst` of F43 shows the sign constant is present when the
-- out-of-range call is removed.
def f42Src := "fn h(y: c_int) c_int { return y; } fn bad() c_int { return h(2147483648); } fn g() c_int { return -1; } fn f() c_int { const x = g(); if (x < 0) { return 1; } return 0; }"

def f43Src := "fn g() c_int { return -1; } fn f() c_int { const x = g(); if (x < 0) { return 1; } return 0; }"

#guard (match parseM? f42Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 61 71)
  | none => false)

#guard (match parseM? f43Src with
  | some m => runSigned m [] noOracle 40 == some (.returned (.scalar (.u32 1))) &&
      bodyHasSignConst m
  | none => false)

/-! ## F44: an untracked arithmetic operand keeps the unsigned comparison -/

def f44Src := "fn f(x: c_int) c_int { if (x + 0 < 0) { return 1; } return 0; }"

#guard (match parseM? f44Src with
  | some m => runSigned m (P allOnes 0) noOracle 40 == some (.returned (.scalar (.u32 0))) &&
      runSigned m (P minC 0) noOracle 40 == some (.returned (.scalar (.u32 0)))
  | none => false)

/-! ## F45–F46: a typed local's initializer and assignment -/

def f45Src := "fn f() c_int { var x: c_int = 0; x = -1; return x; }"
def f46Src := "fn f() c_int { var x: c_int = -1; return x; }"

#guard (match parseM? f45Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

#guard (match parseM? f46Src with
  | some m => runSigned m [] noOracle 20 == some (.returned (.scalar (.u32 allOnes)))
  | none => false)

/-! ## F47–F48: a negative literal in an untracked position is not rewritten -/

-- No expected type supplies a `c_int` slot, so the kernel's own conversion
-- check rejects the literal at the whole `@intCast` expression; an
-- `if` expression is rejected by L5 at the whole expression before its
-- branches are reached, even when the slot it is written into is `c_int`.
def f47Src := "fn f() c_int { const x = @intCast(-1); return 0; }"
def f48Src := "fn f() c_int { var x: c_int = if (1 == 1) -1 else 0; return x; }"

#guard (match parseM? f47Src with
  | some m => signedError? m == some ("D_ELAB", Zjson.Surface.Span.of 25 37)
  | none => false)

#guard (match parseM? f48Src with
  | some m => signedError? m == some ("D_EXPR", Zjson.Surface.Span.of 30 51)
  | none => false)

/-! ## F49: a converted operand is not a both-literal comparison -/

-- `@as(c_int, -1)` is not a syntactic literal, so the comparison is rewritten
-- at its tracked operand and read as the signed order: `-1 < 5` is true.
def f49Src := "fn f() c_int { if (@as(c_int, -1) < 5) { return 1; } return 0; }"

#guard (match parseM? f49Src with
  | some m => runSigned m [] noOracle 40 == some (.returned (.scalar (.u32 1)))
  | none => false)

/-! ## F50: a layout constant named `c_int` is rejected at its declaration -/

def f50Src := "const c_int = struct { n: u32, }; fn f() u8 { return 0; }"

#guard (match parseM? f50Src with
  | some m => signedError? m == some ("D_ITEM", Zjson.Surface.Span.of 0 33)
  | none => false)

/-! ## Axiom report -/

#print axioms Zjson.JsonSurface.DenoteSigned.u32ToSInt_in_range
#print axioms Zjson.JsonSurface.DenoteSigned.u32ToSInt_sIntToU32
#print axioms Zjson.JsonSurface.DenoteSigned.sIntToU32_u32ToSInt
#print axioms Zjson.JsonSurface.DenoteSigned.sLtEnc_spec
#print axioms Zjson.JsonSurface.DenoteSigned.sCmp_spec
#print axioms Zjson.JsonSurface.DenoteSigned.signed_offset_iff
#print axioms Zjson.JsonSurface.DenoteSigned.toEExpr_signedCmpS
#print axioms Zjson.JsonSurface.DenoteSigned.evalE_signedCmp
#print axioms Zjson.JsonSurface.DenoteSigned.resolveExpr_site_irrelevant
#print axioms Zjson.JsonSurface.DenoteSigned.resolveExpr_signedCmpSyn
#print axioms Zjson.JsonSurface.DenoteSigned.signedTy_no_cInt
#print axioms Zjson.JsonSurface.DenoteSigned.signedTy_fixes
#print axioms Zjson.JsonSurface.DenoteSigned.signedLit_exact
#print axioms Zjson.JsonSurface.DenoteSigned.signedExpr_negLit
#print axioms Zjson.JsonSurface.DenoteSigned.signedExpr_signedCmp
#print axioms Zjson.JsonSurface.DenoteSigned.signedExpr_intCastLit
#print axioms Zjson.JsonSurface.DenoteSigned.signedExpr_intCastLit_outOfRange
#print axioms Zjson.JsonSurface.DenoteSigned.signedExpr_cmpLitRight
#print axioms Zjson.JsonSurface.DenoteSigned.signedExpr_cmpLitLeft
#print axioms Zjson.JsonSurface.DenoteSigned.signedExternsOf_eq
#print axioms Zjson.JsonSurface.DenoteSigned.signedEntryOf_some
#print axioms Zjson.JsonSurface.DenoteSigned.signedEntry_erases
#print axioms Zjson.JsonSurface.DenoteSigned.signedExterns_erase
#print axioms Zjson.JsonSurface.DenoteSigned.kernelEntrySig_not_cInt
#print axioms Zjson.JsonSurface.DenoteSigned.kernelExterns_not_cInt
#print axioms Zjson.JsonSurface.DenoteSigned.denoteSigned_kernel
#print axioms Zjson.JsonSurface.DenoteSigned.denoteSigned_simulates

end Zjson.JsonSurface.DenoteSigned.Witness
