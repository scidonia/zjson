/-
Build-time checks for the kernel denotation: the kernel-shaped fixture, one
rejection per class the kernel layer keeps outside the subset, the boundary
faults, and the fixture instance of the simulation theorem.

Every check is a `#guard`, evaluated by the compiler, so a mismatch fails this
module's build at its own line and introduces no axiom. The source strings are
byte-exact; a span assertion that fails at a construct's own span is corrected
to the parser's reported span for that construct.
-/

import Zjson.JsonSurface.DenoteKernel.Limits
import Zjson.JsonSurface.DenoteKernel.Simulation
import Zjson.JsonSurface.Syntax.Parser

namespace Zjson.JsonSurface.DenoteKernel.Witness

open Zjson.Core (LocalId Mutability Ty)
open Zjson.JsonSurface.DenoteExt
open Zjson.Semantics.Model

/-! ## Drivers -/

/-- Parse a fixture source. -/
def parseModule? (src : String) : Option Syntax.Module :=
  match Zjson.JsonSurface.Syntax.parse src with
  | .ok m => some m
  | .error _ => none

/-- The kernel denotation, when the module denotes. -/
def denotationKernel? (m : Syntax.Module) : Option KDenotation :=
  match denoteKernel m with
  | .ok d => some d
  | .error _ => none

/-- Whether the module denotes into the kernel layer. -/
def denotes (m : Syntax.Module) : Bool := (denotationKernel? m).isSome

/-- The stable code of a kernel rejection. -/
def denoteKernelErrorCode? (m : Syntax.Module) : Option String :=
  match denoteKernel m with
  | .error e => some e.code
  | .ok _ => none

/-- The failing surface span of a kernel rejection. -/
def denoteKernelErrorSpan? (m : Syntax.Module) : Option Zjson.Surface.Span :=
  match denoteKernel m with
  | .error e => some e.span
  | .ok _ => none

/-- Run the recorded surface body under a kernel extern table and oracle. -/
def runKernel (X : List ExternSig) (Ω : Oracle) (locals : EEnv) (heap : Heap)
    (fuel : Nat) (m : Syntax.Module) : Option EOutcome :=
  match denotationKernel? m with
  | none => none
  | some d =>
      match d.surface with
      | some s =>
          some (outcomeS (iterateK X Ω fuel
            (SConfig.initial locals heap s)))
      | none => none

/-- The final kernel surface configuration of a run. -/
def runConfigK (X : List ExternSig) (Ω : Oracle) (locals : EEnv) (heap : Heap)
    (fuel : Nat) (m : Syntax.Module) : Option SConfig :=
  match denotationKernel? m with
  | none => none
  | some d =>
      match d.surface with
      | some s =>
          some (iterateK X Ω fuel (SConfig.initial locals heap s))
      | none => none

/-- The entry's kernel signature. -/
def entrySig? (m : Syntax.Module) : Option KFuncSig :=
  (denotationKernel? m).bind (fun d => d.entrySig)

/-- The recorded extern names. -/
def externNames (d : KDenotation) : List String := d.externs.map (fun s => s.name)

/-- The recorded `comptime` parameters as `(function, parameter, type)`. -/
def comptimeNames (d : KDenotation) : List (String × String × Aty) :=
  d.comptime.map (fun c => (c.fnName, c.name, c.aty))

/-! ## K-F1 — the admitted kernel fixture -/

def kernelSrc : String :=
  "extern fn k_step(out: *Ctx, b: u8) c_int; " ++
  "extern fn k_count() c_uint; " ++
  "const Ctx = extern struct { n: u32, }; " ++
  "pub fn f(comptime fast: bool, s: []const u8, n: c_int, out: *Ctx) c_int " ++
  "{ const x = k_step(out, s[0]); const c = k_count(); " ++
  "return x + n + @as(c_int, c); }"

/-- The kernel-shaped fixture module. -/
def kernelModule : Syntax.Module :=
  match Zjson.JsonSurface.Syntax.parse kernelSrc with
  | .ok m => m
  | .error _ => { items := #[], span := ⟨0, 0⟩ }

/-- Two initialized bytes: 3 at offset 0 and 4 at offset 1. -/
def heap34 : Heap := Heap.setAlloc Heap.empty 0
  { extent := 2
    bytes := fun i => if i = 0 then 3 else if i = 1 then 4 else 0
    init := fun _ => true }

/-- The fixture's initial locals, innermost first. -/
def initialLocals : EEnv :=
  [⟨0, .slice ⟨0, 0, 2, .readOnly⟩, .const⟩,
   ⟨1, .scalar (.u32 100), .const⟩,
   ⟨2, .ptr ⟨1, 0, .u8, false, false⟩, .const⟩]

/-- The fixture's oracle: `k_step` returns 314, `k_count` returns 7. -/
def fixtureOracle : Oracle := fun name _ =>
  if name = "k_step" then some (.scalar (.u32 314))
  else if name = "k_count" then some (.scalar (.u32 7))
  else none

#guard (match denotationKernel? kernelModule with
  | some d =>
      externNames d == ["k_step", "k_count"] &&
      d.externs.map (fun s => (s.name, s.params, s.ret)) ==
        [("k_step", [.layout false "Ctx", .prim .u8], .cInt),
         ("k_count", [], .cUInt)] &&
      comptimeNames d == [("f", "fast", .prim .bool)] &&
      d.entrySig == some ⟨"f",
        [.prim .sliceConstU8, .cInt, .layout false "Ctx"], .cInt⟩ &&
      d.layouts == ["Ctx"] &&
      (match Heap.lookup heap34 0 with
       | some a =>
           a.extent == 2 && a.bytes 0 == (3 : UInt8) &&
           a.bytes 1 == (4 : UInt8) && a.init 0 && a.init 1
       | none => false) &&
      (match evalS initialLocals heap34
          (.loadByte ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceConstU8)
            (.usizeLit ⟨0, 0⟩ 0)) with
       | .ok v => v == .scalar (.u8 3)
       | .error _ => false) &&
      runKernel d.externs fixtureOracle initialLocals heap34 30 kernelModule ==
        some (.returned (.scalar (.u32 421))) &&
      permits (some .u32) (.returned (.scalar (.u32 421)))
  | none => false)

/-! ## K-F2 — a `c_int` literal outside the value set -/

def kf2Src : String := "fn f() c_int { return 2147483648; }"

#guard (match parseModule? kf2Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ELAB" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 22 32)
  | none => false)

/-- The explicitly typed local half: the literal is checked at the annotated
`c_int` type, not only at a whole `return`. -/
def kf2bSrc : String :=
  "fn f() u8 { const x: c_int = 2147483648; return 0; }"

#guard (match parseModule? kf2bSrc with
  | some m =>
      denoteKernelErrorCode? m == some "D_ELAB" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 29 39)
  | none => false)

/-! ## K-F3 — layout-pointer access -/

def kf3Src : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) u8 { return p.*; }"

#guard (match parseModule? kf3Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 58 61)
  | none => false)

/-! ## K-F4 — an undeclared named pointee -/

def kf4Src : String := "fn f(p: *Unknown) u8 { return 0; }"

#guard (match parseModule? kf4Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 9 16)
  | none => false)

/-! ## K-F5 — an aligned pointer -/

def kf5Src : String := "fn f(p: *align(1) Ctx) u8 { return 0; }"

#guard (match parseModule? kf5Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 8 21)
  | none => false)

/-! ## K-F6 — `c_uint` accepts the full unsigned range, `c_int` does not -/

def kf6aSrc : String := "extern fn g() c_uint; fn f() c_uint { return g(); }"
def kf6bSrc : String := "extern fn g() c_int; fn f() c_int { return g(); }"

def oracleMax : Oracle := fun _ _ => some (.scalar (.u32 4294967295))

#guard (match parseModule? kf6aSrc, parseModule? kf6bSrc with
  | some ma, some mb =>
      denotes ma &&
      (match denotationKernel? ma with
       | some d =>
           runKernel d.externs oracleMax [] Heap.empty 20 ma ==
             some (.returned (.scalar (.u32 4294967295)))
       | none => false) &&
      (match denotationKernel? mb with
       | some d =>
           runKernel d.externs oracleMax [] Heap.empty 20 mb ==
             some (.faulted .typeMismatch)
       | none => false)
  | _, _ => false)

/-! ## K-F7 — a `comptime` parameter outside the specialisation set -/

def kf7aSrc : String := "fn f(comptime p: *Unknown) u8 { return 0; }"
def kf7bSrc : String :=
  "extern fn g(comptime n: u32) u32; fn f() u8 { return 0; }"

#guard (match parseModule? kf7aSrc, parseModule? kf7bSrc with
  | some ma, some mb =>
      denoteKernelErrorCode? ma == some "D_COMPTIME" &&
      denoteKernelErrorSpan? ma == some (Zjson.Surface.Span.of 5 25) &&
      denoteKernelErrorCode? mb == some "D_COMPTIME" &&
      denoteKernelErrorSpan? mb == some (Zjson.Surface.Span.of 12 27)
  | _, _ => false)

/-! ## K-F8 — `comptime` forms at runtime -/

def kf8aSrc : String := "fn f(comptime n: u32) u32 { return n; }"
def kf8bSrc : String := "fn f() u8 { return comptime 1; }"

#guard (match parseModule? kf8aSrc, parseModule? kf8bSrc with
  | some ma, some mb =>
      denoteKernelErrorCode? ma == some "D_COMPTIME" &&
      denoteKernelErrorSpan? ma == some (Zjson.Surface.Span.of 35 36) &&
      denoteKernelErrorCode? mb == some "D_COMPTIME" &&
      denoteKernelErrorSpan? mb == some (Zjson.Surface.Span.of 19 29)
  | _, _ => false)

/-! ## K-F9 — a named type in a value position -/

def kf9Src : String :=
  "const Ctx = struct { n: u32, }; fn f(c: Ctx) u8 { return 0; }"

#guard (match parseModule? kf9Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 40 43)
  | none => false)

/-! ## K-F10 — an extern declaration with a body -/

def kf10Src : String := "extern fn g() u32 { return 0; } fn f() u8 { return 0; }"

#guard (match parseModule? kf10Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ITEM" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 7 31)
  | none => false)

/-! ## K-F11 — extern signatures outside the model -/

def kf11aSrc : String := "extern fn g() void; fn f() u8 { return 0; }"
def kf11bSrc : String :=
  "extern fn g(x: [2]u8) u32; fn f() u8 { return 0; }"

#guard (match parseModule? kf11aSrc, parseModule? kf11bSrc with
  | some ma, some mb =>
      denoteKernelErrorCode? ma == some "D_TYPE" &&
      denoteKernelErrorSpan? ma == some (Zjson.Surface.Span.of 14 18) &&
      denoteKernelErrorCode? mb == some "D_TYPE" &&
      denoteKernelErrorSpan? mb == some (Zjson.Surface.Span.of 15 20)
  | _, _ => false)

/-! ## K-F12 — a nested extern call -/

def kf12Src : String :=
  "extern fn g() u32; fn f() u32 { return @as(u32, g()); }"

#guard (match parseModule? kf12Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_CALL" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 48 51)
  | none => false)

/-! ## K-F13 — an extern call at a statement root is never dropped -/

def kf13aSrc : String := "extern fn g() u32; fn f() u8 { g(); return 0; }"
def kf13bSrc : String := "extern fn g() u32; fn f() u8 { _ = g(); return 0; }"

def oracleNine : Oracle := fun _ _ => some (.scalar (.u32 9))
def oracleNone : Oracle := fun _ _ => none

#guard (match parseModule? kf13aSrc, parseModule? kf13bSrc with
  | some ma, some mb =>
      (match denotationKernel? ma with
       | some d =>
           runKernel d.externs oracleNine [] Heap.empty 20 ma ==
             some (.returned (.scalar (.u8 0))) &&
           (match runConfigK d.externs oracleNine [] Heap.empty 20 ma with
            | some c => Heap.live c.heap 0 == false
            | none => false) &&
           runKernel d.externs oracleNone [] Heap.empty 20 ma ==
             some (.faulted .typeMismatch)
       | none => false) &&
      denoteKernelErrorCode? mb == some "D_STMT" &&
      denoteKernelErrorSpan? mb == some (Zjson.Surface.Span.of 31 39)
  | _, _ => false)

/-! ## K-F14 — an extern call at the wrong arity -/

def kf14Src : String :=
  "extern fn g(a: u8) u32; fn f() u8 { const x = g(1, 2); return 0; }"

#guard (match parseModule? kf14Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_CALL" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 46 53)
  | none => false)

/-! ## K-F15 — the callee body is not run -/

#guard (match denotationKernel? kernelModule with
  | some d =>
      runKernel d.externs fixtureOracle initialLocals heap34 30 kernelModule ==
        some (.returned (.scalar (.u32 421)))
  | none => false)

/-! ## K-F16 — no oracle answer and an out-of-range result fault -/

def oracleWide : Oracle := fun _ _ => some (.scalar (.u32 4294967295))

#guard (match denotationKernel? kernelModule with
  | some d =>
      runKernel d.externs oracleNone initialLocals heap34 30 kernelModule ==
        some (.faulted .typeMismatch) &&
      runKernel d.externs oracleWide initialLocals heap34 30 kernelModule ==
        some (.faulted .typeMismatch)
  | none => false)

/-! ## K-F17 — a module whose only body would be an extern stub -/

def kf17Src : String := "extern fn g() u32;"

#guard (match parseModule? kf17Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ITEM" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 0 18)
  | none => false)

/-! ## The prepended stub makes an extern call never forward -/

/-- An extern declared after its caller still resolves: the stub is prepended,
so the statement-root call targets an earlier function and the entry stays the
caller `f`. -/
def preludeSrc : String :=
  "fn f() c_int { return g(); } extern fn g() c_int;"

def oracleFive : Oracle := fun _ _ => some (.scalar (.u32 5))

#guard (match parseModule? preludeSrc with
  | some m =>
      denotes m &&
      (match denotationKernel? m with
       | some d =>
           runKernel d.externs oracleFive [] Heap.empty 20 m ==
             some (.returned (.scalar (.u32 5)))
       | none => false)
  | none => false)

/-! ## K-F18 — a tainted alias is rejected, annotated or not -/

def kf18aSrc : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) u8 { const q = p; return q.*; }"
def kf18bSrc : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) u8 { const q: *u8 = p; return q.*; }"

#guard (match parseModule? kf18aSrc, parseModule? kf18bSrc with
  | some ma, some mb =>
      denoteKernelErrorCode? ma == some "D_TYPE" &&
      denoteKernelErrorSpan? ma == some (Zjson.Surface.Span.of 61 62) &&
      denoteKernelErrorCode? mb == some "D_TYPE" &&
      denoteKernelErrorSpan? mb == some (Zjson.Surface.Span.of 76 79)
  | _, _ => false)

/-! ## K-F19 — an `@as` alias does not launder the pointer -/

def kf19Src : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) u8 { const q: *u8 = @as(*u8, p); return q.*; }"

#guard (match parseModule? kf19Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 86 89)
  | none => false)

/-! ## K-F20 — a tainted argument cannot reach a modelled call -/

def kf20Src : String :=
  "const Ctx = struct { n: u32, }; fn g(q: *u8) u8 { return q.*; } fn f(p: *Ctx) u8 { return g(p); }"

#guard (match parseModule? kf20Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 90 94)
  | none => false)

/-! ## K-F21 — a tainted value cannot escape through assignment -/

def kf21Src : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx, r: *u8) u8 { var x: *u8 = r; x = p; return 0; }"

#guard (match parseModule? kf21Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 75 81)
  | none => false)

/-! ## K-F22 — every kernel function result is an integer scalar -/

def kf22Src : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) *Ctx { return p; }"

#guard (match parseModule? kf22Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 46 50)
  | none => false)

/-! ## K-F23 — prefix dereference of a tainted pointer -/

def kf23Src : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) u8 { return *p; }"

#guard (match parseModule? kf23Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 58 60)
  | none => false)

/-! ## K-F24 — a literal assigned to a typed local is range-checked -/

def kf24Src : String :=
  "fn f() c_int { var x: c_int = 0; x = 2147483648; return x; }"

#guard (match parseModule? kf24Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ELAB" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 37 47)
  | none => false)

/-! ## K-F25 — `@intCast` does not launder a tainted pointer -/

def kf25Src : String :=
  "const Ctx = struct { n: u32, }; fn f(p: *Ctx) u8 { const q: *u8 = @intCast(p); return q.*; }"

#guard (match parseModule? kf25Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_TYPE" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 86 89)
  | none => false)

/-! ## K-F26 — a literal argument to an internal call is range-checked -/

def kf26Src : String :=
  "fn g(x: c_int) c_int { return x; } fn f() c_int { return g(2147483648); }"

#guard (match parseModule? kf26Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ELAB" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 59 69)
  | none => false)

/-! ## K-F27 — a literal argument to an extern call is range-checked -/

def kf27Src : String :=
  "extern fn g(x: c_int) c_int; fn f() c_int { return g(2147483648); }"

#guard (match parseModule? kf27Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ELAB" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 53 63)
  | none => false)

/-! ## K-F28 — a negative literal is rejected, not truncated -/

def kf28Src : String := "fn f() c_int { return -1; }"

#guard (match parseModule? kf28Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_OPERATOR" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 22 24)
  | none => false)

/-! ## K-F29 — the `@as` slot range-checks its literal -/

def kf29Src : String := "fn f() c_int { return @as(c_int, 2147483648); }"

#guard (match parseModule? kf29Src with
  | some m =>
      denoteKernelErrorCode? m == some "D_ELAB" &&
      denoteKernelErrorSpan? m == some (Zjson.Surface.Span.of 33 43)
  | none => false)

/-! ## K-F30 — an out-of-range c_int argument faults at the boundary -/

def kf30Src : String :=
  "extern fn g(x: c_int) c_int; fn f(n: u32) c_int { return g(n); }"

def oracleZero : Oracle := fun _ _ => some (.scalar (.u32 0))

#guard (match parseModule? kf30Src with
  | some m =>
      denotes m &&
      (match denotationKernel? m with
       | some d =>
           runKernel d.externs oracleZero
             [⟨0, .scalar (.u32 4294967295), .const⟩] Heap.empty 20 m ==
             some (.faulted .typeMismatch)
       | none => false)
  | none => false)

/-! ## The erasure pair -/

#guard (match eraseTy ["Ctx"] (.prim ⟨0, 0⟩ "c_int") with
  | .ok (a, t) => a == .cInt && t == .prim ⟨0, 0⟩ "u32"
  | .error _ => false) &&
  (match eraseTy ["Ctx"] (.prim ⟨0, 0⟩ "c_uint") with
   | .ok (a, t) => a == .cUInt && t == .prim ⟨0, 0⟩ "u32"
   | .error _ => false) &&
  (match eraseTy ["Ctx"] (.ptr ⟨0, 0⟩ false none (.prim ⟨0, 0⟩ "Ctx")) with
   | .ok (a, t) =>
       a == .layout false "Ctx" &&
       t == .ptr ⟨0, 0⟩ false none (.prim ⟨0, 0⟩ "u8")
   | .error _ => false) &&
  (match eraseTy [] (.slice ⟨0, 0⟩ true (.prim ⟨0, 0⟩ "u8")) with
   | .ok (a, t) =>
       a == .prim .sliceConstU8 &&
       t == .slice ⟨0, 0⟩ true (.prim ⟨0, 0⟩ "u8")
   | .error _ => false) &&
  (match eraseTy [] (.manyPtr ⟨0, 0⟩ true (.prim ⟨0, 0⟩ "u8")) with
   | .ok (a, t) =>
       a == .prim (.manyPtr true .u8) &&
       t == .manyPtr ⟨0, 0⟩ true (.prim ⟨0, 0⟩ "u8")
   | .error _ => false)

/-! ## K-E1's concrete boundary configuration -/

/-- A stub function with the given body; only its name matters to the boundary
extraction. -/
def fixtureStub (body : SStmt) : SFunc :=
  { name := "k_step", span := ⟨0, 0⟩, params := [], ret := some .u32, body := body }

/-- The concrete call configuration of the boundary commutation witness. -/
def fixtureSc : SConfig :=
  ⟨[⟨0, .scalar (.u32 5), .const⟩], Heap.empty,
    .run (.call ⟨0, 0⟩ (fixtureStub (.ret ⟨0, 0⟩ (.u32Lit ⟨0, 0⟩ 0)))
      [.local ⟨0, 0⟩ 0 .u32] .const 1
      (.ret ⟨0, 0⟩ (.local ⟨0, 0⟩ 1 .u32))), []⟩

def fixtureSig : ExternSig := ⟨"k_step", [.prim .u32], .prim .u32, ⟨0, 0⟩⟩
def fixtureExts : List ExternSig := [fixtureSig]
def fixtureFlatOracle : Oracle := fun _ _ => some (.scalar (.u32 9))

/- The boundary branch is the one compared: `externCall?` fires on it. -/
#guard (externCall? fixtureExts fixtureSc).isSome

example : toEConfig (stepK fixtureExts fixtureFlatOracle fixtureSc) =
    stepKE fixtureExts fixtureFlatOracle (toEConfig fixtureSc) :=
  toEConfig_stepK fixtureExts fixtureFlatOracle fixtureSc

/-! ## K-E2's boundary witnesses -/

/-- The boundary `ExtCall` of `fixtureSc`'s statement-root call. -/
def fixtureEc : ExtCall :=
  ⟨fixtureSig, ⟨0, 0⟩, [.local ⟨0, 0⟩ 0 .u32], .const, 1,
    .ret ⟨0, 0⟩ (.u32Lit ⟨0, 0⟩ 0)⟩

/-- The boundary leaves the heap unchanged. -/
example : (stepExternS fixtureFlatOracle fixtureEc fixtureSc).heap =
    fixtureSc.heap := rfl

/-- The boundary binds the result local: the second frame disjunct holds,
because the argument admits and the oracle answers an in-range `u32`. -/
example : (stepExternS fixtureFlatOracle fixtureEc fixtureSc).frames =
    SFrame.decl fixtureEc.x :: fixtureSc.frames := rfl

/-- The extraction ignores the callee body: two `k_step` stubs whose bodies
return different literals are intercepted identically. -/
example :
    externCall? fixtureExts
      ⟨fixtureSc.locals, fixtureSc.heap,
        .run (.call ⟨0, 0⟩ (fixtureStub (.ret ⟨0, 0⟩ (.u32Lit ⟨0, 0⟩ 0)))
          [.local ⟨0, 0⟩ 0 .u32] .const 1
          (.ret ⟨0, 0⟩ (.local ⟨0, 0⟩ 1 .u32))), fixtureSc.frames⟩ =
    externCall? fixtureExts
      ⟨fixtureSc.locals, fixtureSc.heap,
        .run (.call ⟨0, 0⟩ (fixtureStub (.ret ⟨0, 0⟩ (.u32Lit ⟨0, 0⟩ 1)))
          [.local ⟨0, 0⟩ 0 .u32] .const 1
          (.ret ⟨0, 0⟩ (.local ⟨0, 0⟩ 1 .u32))), fixtureSc.frames⟩ :=
  externCall?_body_irrelevant fixtureExts ⟨0, 0⟩
    (fixtureStub (.ret ⟨0, 0⟩ (.u32Lit ⟨0, 0⟩ 0)))
    (fixtureStub (.ret ⟨0, 0⟩ (.u32Lit ⟨0, 0⟩ 1)))
    [.local ⟨0, 0⟩ 0 .u32] .const 1
    (.ret ⟨0, 0⟩ (.local ⟨0, 0⟩ 1 .u32))
    fixtureSc.locals fixtureSc.heap fixtureSc.frames rfl

/-! ## The fixture simulation instance -/

theorem denoteKernel_simulates_witness
    (d : Zjson.JsonSurface.DenoteKernel.KDenotation)
    (h : Zjson.JsonSurface.DenoteKernel.denoteKernel kernelModule = .ok d) :
    Option.map EFunc.body d.entry =
      Option.map Zjson.JsonSurface.DenoteExt.toEStmt d.surface ∧
    (∀ (X : List Zjson.JsonSurface.DenoteKernel.ExternSig)
      (Ω : Zjson.JsonSurface.DenoteKernel.Oracle),
      X = d.externs →
      ∀ (sc : Zjson.JsonSurface.DenoteExt.SConfig)
        (c : Zjson.JsonSurface.DenoteExt.EConfig),
        Zjson.JsonSurface.DenoteExt.DenoteConfig sc c →
        (∀ (sc' : Zjson.JsonSurface.DenoteExt.SConfig),
          Zjson.JsonSurface.DenoteKernel.KStep X Ω sc sc' →
          ∃ (n : Nat) (c' : Zjson.JsonSurface.DenoteExt.EConfig),
            Zjson.JsonSurface.DenoteKernel.KESteps X Ω n c c' ∧
            n = 1 ∧
            Zjson.JsonSurface.DenoteExt.DenoteConfig sc' c') ∧
        Zjson.JsonSurface.DenoteExt.outcomeS sc =
          Zjson.JsonSurface.DenoteExt.outcomeOf c) :=
  Zjson.JsonSurface.DenoteKernel.denoteKernel_simulates h

/-! ## Axiom report -/

#print axioms Zjson.JsonSurface.DenoteExt.evalS_eq
#print axioms Zjson.JsonSurface.DenoteExt.evalArgsS_eq
#print axioms Zjson.JsonSurface.DenoteExt.toEConfig_stepS
#print axioms Zjson.JsonSurface.DenoteExt.stepS_simulates
#print axioms Zjson.JsonSurface.DenoteExt.ssteps_simulates
#print axioms Zjson.JsonSurface.DenoteExt.outcomeS_eq
#print axioms Zjson.JsonSurface.DenoteExt.denote_core_eq
#print axioms toEConfig_stepK
#print axioms KStep_sound
#print axioms KStep_complete
#print axioms stepK_simulates
#print axioms KSteps_simulates
#print axioms stepExternS_heap
#print axioms stepExternS_frames
#print axioms externCall?_body_irrelevant
#print axioms denoteKernel_simulates
#print axioms denoteKernel_simulates_witness

end Zjson.JsonSurface.DenoteKernel.Witness
