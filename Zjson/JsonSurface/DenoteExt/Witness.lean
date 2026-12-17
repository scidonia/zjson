/-
Build-time checks for the extended denotation: admitted pointer and call
fixtures, the pointer-free regression, and one rejection per class the item
keeps outside the subset.

Every check is a `#guard`, evaluated by the compiler, so a mismatch fails this
module's build at its own line and introduces no axiom. The fixture theorem
instantiates `denote_simulates_ext` at the kernel-shaped module.
-/

import Zjson.JsonSurface.DenoteExt.Simulation
import Zjson.JsonSurface.Syntax.Parser

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Semantics.Model

namespace Witness

/-! ## Drivers -/

/-- Parse a fixture source. -/
def parseModule? (src : String) : Option Syntax.Module :=
  match Zjson.JsonSurface.Syntax.parse src with
  | .ok m => some m
  | .error _ => none

/-- The denotation, when the module denotes. -/
def denotationOf? (m : Syntax.Module) : Option Denotation :=
  match denote m with
  | .ok d => some d
  | .error _ => none

/-- Whether the module denotes. -/
def denotes (m : Syntax.Module) : Bool := (denotationOf? m).isSome

/-- The stable code of a rejection. -/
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

/-- Run the recorded surface body on the surface machine. -/
def runSurface (locals : EEnv) (heap : Heap) (fuel : Nat)
    (d : Denotation) : Option EOutcome :=
  match d.surface with
  | some s => some (outcomeS (iterateS fuel (SConfig.initial locals heap s)))
  | none => none

/-- The outcome of running the denotation's surface body. -/
def outcomeOfModule (locals : EEnv) (heap : Heap) (fuel : Nat)
    (m : Syntax.Module) : Option EOutcome :=
  match denotationOf? m with
  | none => none
  | some d => runSurface locals heap fuel d

/-- Whether the module denotes a surface body whose outcome is permitted at
the entry's result type. -/
def checkModule (locals : EEnv) (heap : Heap) (fuel : Nat)
    (m : Syntax.Module) : Bool :=
  match denotationOf? m with
  | none => false
  | some d =>
      match d.entry, d.surface with
      | some f, some s =>
          permits f.ret (outcomeS (iterateS fuel (SConfig.initial locals heap s)))
      | _, _ => false

/-- The number of resolved functions a module records. -/
def functionCount (m : Syntax.Module) : Option Nat :=
  (denotationOf? m).map (·.functions.length)

/-- The entry's result type; `none` when the entry is void or the module does
not denote. -/
def entryRet? (m : Syntax.Module) : Option Zjson.Core.Ty :=
  (denotationOf? m).bind fun d => d.entry.bind fun f => f.ret

/-! ## Fixture sources -/

def kernelSrc : String :=
  "fn byte(p: [*]const u8, i: u64) u8 { return p[i]; } " ++
  "fn entry(p: [*]const u8) u32 { const a = byte(p, 0); const b = byte(p, 1); " ++
  "return @as(u32, a) + @as(u32, b); }"

def ptrFreeSrc : String := "fn f(x: u8) u32 { return @as(u32, x); }"
def singlePtrSrc : String := "fn f(p: *const u8) u8 { return p.*; }"
def ptrArithSrc : String := "fn f(p: [*]const u8, i: usize) u8 { return (p + i).*; }"
def u64DerefSrc : String := "fn f(p: *const u64) u64 { return p.*; }"
def u64StoreSrc : String := "fn f(p: *u64) u64 { p.* = 9; return p.*; }"
def manyU64Src : String := "fn f(p: [*]u64) u64 { return p[0]; }"
def manyStoreSrc : String := "fn f(p: [*]u64) u64 { p[0] = 9; return p[0]; }"

def nestedSrc : String :=
  "fn g(x: u8) u8 { return x; } fn f() u8 { return g(g(1)); }"
def recursiveSrc : String := "fn f(x: u8) u8 { return f(x); }"
def forwardSrc : String := "fn f() u8 { return g(); } fn g() u8 { return 1; }"
def alignedSrc : String := "fn f(p: *align(1) u8) u8 { return 0; }"
def boolElemSrc : String := "fn f(p: [*]bool) u8 { return 0; }"
def addrOfSrc : String := "fn f(x: u8) u8 { return &x; }"
def constStoreSrc : String := "fn f(p: *const u8) u8 { p.* = 1; return 0; }"
def arrayElemSrc : String := "fn f(p: *[2]u8) u8 { return 0; }"

/-- The kernel-shaped fixture module. -/
def kernelModule : Syntax.Module :=
  match Zjson.JsonSurface.Syntax.parse kernelSrc with
  | .ok m => m
  | .error _ => { items := #[], span := ⟨0, 0⟩ }

/-! ## Heaps and pointer values -/

/-- Two initialized bytes: 3 at offset 0 and 4 at offset 1. -/
def heap34 : Heap := Heap.setAlloc Heap.empty 0
  { extent := 2
    bytes := fun i => if i = 0 then 3 else if i = 1 then 4 else 0
    init := fun _ => true }

/-- An eight-byte allocation whose low byte is 7 (little-endian `u64 7`). -/
def heap7u64 : Heap := Heap.setAlloc Heap.empty 0
  { extent := 8
    bytes := fun i => if i = 0 then 7 else 0
    init := fun _ => true }

/-- An eight-byte zeroed, initialized allocation. -/
def heapZerosU64 : Heap := Heap.setAlloc Heap.empty 0
  { extent := 8, bytes := fun _ => 0, init := fun _ => true }

/-- A one-byte allocation holding 7. -/
def heap7u8 : Heap := Heap.setAlloc Heap.empty 0
  { extent := 1, bytes := fun _ => 7, init := fun _ => true }

/-- A many-item const `u8` pointer at allocation 0, offset 0. -/
def p8 : EValue := .ptr
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

/-- A single-item const `u8` pointer. -/
def p8single : EValue := .ptr
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := false }

/-- A const single-item `u64` pointer. -/
def pU64c : EValue := .ptr
  { alloc := 0, offset := 0, elem := .u64, isConst := true, many := false }

/-- A writable single-item `u64` pointer. -/
def pU64 : EValue := .ptr
  { alloc := 0, offset := 0, elem := .u64, isConst := false, many := false }

/-- A writable many-item `u64` pointer. -/
def pmU64 : EValue := .ptr
  { alloc := 0, offset := 0, elem := .u64, isConst := false, many := true }

/-! ## Admitted fixtures -/

#guard denotes kernelModule &&
  functionCount kernelModule == some 2 &&
  entryRet? kernelModule == some .u32 &&
  outcomeOfModule [⟨0, p8, .const⟩] heap34 60 kernelModule ==
    some (.returned (.scalar (.u32 7))) &&
  checkModule [⟨0, p8, .const⟩] heap34 60 kernelModule

#guard (match parseModule? ptrFreeSrc with
  | some m =>
      outcomeOfModule [⟨0, .scalar (.u8 200), .const⟩] Heap.empty 6 m ==
        some (.returned (.scalar (.u32 200))) &&
      checkModule [⟨0, .scalar (.u8 200), .const⟩] Heap.empty 6 m
  | none => false)

#guard (match parseModule? singlePtrSrc with
  | some m =>
      outcomeOfModule [⟨0, p8single, .const⟩] heap7u8 6 m ==
        some (.returned (.scalar (.u8 7)))
  | none => false)

#guard (match parseModule? ptrArithSrc with
  | some m =>
      outcomeOfModule [⟨0, p8, .const⟩, ⟨1, .scalar (.usize 1), .const⟩]
        heap34 6 m == some (.returned (.scalar (.u8 4)))
  | none => false)

#guard (match parseModule? u64DerefSrc with
  | some m =>
      outcomeOfModule [⟨0, pU64c, .const⟩] heap7u64 6 m ==
        some (.returned (.scalar (.u64 7)))
  | none => false)

#guard (match parseModule? manyU64Src with
  | some m =>
      outcomeOfModule [⟨0, pmU64, .const⟩] heap7u64 6 m ==
        some (.returned (.scalar (.u64 7)))
  | none => false)

#guard (match parseModule? u64StoreSrc with
  | some m =>
      outcomeOfModule [⟨0, pU64, .const⟩] heapZerosU64 20 m ==
        some (.returned (.scalar (.u64 9)))
  | none => false)

#guard (match parseModule? manyStoreSrc with
  | some m =>
      outcomeOfModule [⟨0, pmU64, .const⟩] heapZerosU64 20 m ==
        some (.returned (.scalar (.u64 9)))
  | none => false)

/-! ## Rejections, one per kept class -/

#guard (match parseModule? nestedSrc with
  | some m =>
      denoteErrorCode? m == some "D_CALL" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 50 54)
  | none => false)

#guard (match parseModule? recursiveSrc with
  | some m =>
      denoteErrorCode? m == some "D_CALL" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 24 28)
  | none => false)

#guard (match parseModule? forwardSrc with
  | some m =>
      denoteErrorCode? m == some "D_CALL" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 19 22)
  | none => false)

#guard (match parseModule? alignedSrc with
  | some m =>
      denoteErrorCode? m == some "D_TYPE" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 8 20)
  | none => false)

#guard (match parseModule? boolElemSrc with
  | some m =>
      denoteErrorCode? m == some "D_TYPE" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 11 15)
  | none => false)

#guard (match parseModule? addrOfSrc with
  | some m =>
      denoteErrorCode? m == some "D_OPERATOR" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 24 26)
  | none => false)

#guard (match parseModule? constStoreSrc with
  | some m =>
      denoteErrorCode? m == some "D_ELAB" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 24 27)
  | none => false)

#guard (match parseModule? arrayElemSrc with
  | some m =>
      denoteErrorCode? m == some "D_TYPE" &&
      denoteErrorSpan? m == some (Zjson.Surface.Span.of 9 14)
  | none => false)

/-! ## The fixture simulation instance -/

/-- The simulation theorem instantiated at the kernel-shaped fixture: for any
denotation the fixture resolves to, the recorded extended core body is the
translation of the recorded surface body, every surface step has exactly one
extended core step, and terminal outcomes agree. The `#guard` above witnesses
that the fixture does denote and runs to `.u32 7`. -/
theorem denote_simulates_witness (d : Denotation)
    (h : denote kernelModule = .ok d) :
    Option.map EFunc.body d.entry = Option.map toEStmt d.surface ∧
    (∀ (sc : SConfig) (c : EConfig), DenoteConfig sc c →
      (∀ (sc' : SConfig), SStep sc sc' →
        ∃ (n : Nat) (c' : EConfig),
          ESteps n c c' ∧ n = 1 ∧ DenoteConfig sc' c') ∧
      outcomeS sc = outcomeOf c) :=
  denote_simulates_ext h

/-! ## Axiom report -/

#print axioms evalS_eq
#print axioms evalArgsS_eq
#print axioms bindParamsS_eq
#print axioms finishS_eq
#print axioms outcomeS_eq
#print axioms denote_core_eq
#print axioms toEConfig_stepS
#print axioms stepS_simulates
#print axioms ssteps_simulates
#print axioms outcomeS_permits_iff
#print axioms denote_simulates_ext
#print axioms denote_simulates_witness

end Witness

end Zjson.JsonSurface.DenoteExt
