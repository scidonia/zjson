/-
The writer-shaped fixture for the extended denotation.

The fixture is the pinned `pushRec` body from `kernel/json/zig/walk.zig:425-428`
together with the caller shape of `valueAtToken` at 453/464: the caller passes
its `*u64` count parameter through, having established room with a bounds test.
It exercises the void return and its call frame, the indexed word store, the
mutable count dereference and increment, and the packed-field `|`/`<<`
expression.

Every `#guard` is evaluated by the compiler, so a mismatch fails this module's
build at its own line and introduces no axiom. The `#guard denotes` is the
satisfiability witness for the simulation theorem below: it shows the module
the theorem is instantiated at actually denotes and runs.
-/

import Zjson.JsonSurface.Writer.Contract
import Zjson.JsonSurface.DenoteExt.Simulation
import Zjson.JsonSurface.Syntax.Parser
import Zjson.Semantics.Model.Basic

namespace Zjson.JsonSurface.Writer

open Zjson.Semantics.Model
open Zjson.JsonSurface.DenoteExt
open Zjson.Core (PtrDesc)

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

/-- The entry's result type; `none` when the entry is void or absent. -/
def entryRet? (m : Syntax.Module) : Option Zjson.Core.Ty :=
  (denotationOf? m).bind fun d => d.entry.bind fun f => f.ret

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

/-- Whether the module denotes a surface body whose outcome is permitted at the
entry's result type. A void entry (`ret = none`) is permitted when it halts. -/
def checkModule (locals : EEnv) (heap : Heap) (fuel : Nat)
    (m : Syntax.Module) : Bool :=
  match denotationOf? m with
  | none => false
  | some d =>
      match d.entry, d.surface with
      | some f, some s =>
          permits f.ret (outcomeS (iterateS fuel (SConfig.initial locals heap s)))
      | _, _ => false

/-- The final surface configuration after a run, when the module denotes. -/
def finalConfig? (locals : EEnv) (heap : Heap) (fuel : Nat)
    (m : Syntax.Module) : Option SConfig :=
  match denotationOf? m with
  | none => none
  | some d =>
      match d.surface with
      | some s => some (iterateS fuel (SConfig.initial locals heap s))
      | none => none

/-- A pointer element read as a natural number, if the read succeeds. -/
def heapWord? (h : Heap) (p : PtrDesc) (i : Nat) : Option Nat :=
  match Ptr.read? p h i with
  | .ok n => some n
  | .error _ => none

/-! ## The pinned source and its inputs -/

/-- The pinned `pushRec` body at `walk.zig:425-428` and the `valueAtToken`
caller shape at 453/464: the caller establishes room with `count.* < 4`
against a four-word tape and passes its `*u64` parameter through. -/
def writerSrc : String :=
  "fn pushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {" ++
  " rec[@intCast(count.*)] = tag | (start << 4) | (stop << 34);" ++
  " count.* += 1; } " ++
  "fn entry(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) u64 {" ++
  " const k = count.*;" ++
  " if (k < 4) { pushRec(rec, count, tag, start, stop); }" ++
  " return count.*; }"

/-- The writer-shaped fixture module. -/
def writerModule : Syntax.Module :=
  match Zjson.JsonSurface.Syntax.parse writerSrc with
  | .ok m => m
  | .error _ => { items := #[], span := ⟨0, 0⟩ }

/-- The tape: four zeroed, initialized `u64` words (32 bytes). -/
def writerTape : Alloc :=
  { extent := 32, bytes := fun _ => 0, init := fun _ => true }

/-- The count cell: one `u64` whose value is 1, initialized. -/
def writerCountCell : Alloc :=
  { extent := 8
    bytes := fun i => if i = 0 then 1 else 0
    init := fun _ => true }

/-- The fixture heap: the tape at allocation 0 and the count cell at 1. -/
def writerHeap : Heap :=
  Heap.setAlloc (Heap.setAlloc Heap.empty 0 writerTape) 1 writerCountCell

/-- A writable many-item `u64` pointer at allocation 0 (the tape). -/
def writerRecDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u64, isConst := false, many := true }

/-- A writable single-item `u64` pointer at allocation 1 (the count cell). -/
def writerCountDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u64, isConst := false, many := false }

/-- The tape pointer as a runtime value. -/
def writerRecVal : EValue := .ptr writerRecDesc

/-- The count pointer as a runtime value. -/
def writerCountVal : EValue := .ptr writerCountDesc

/-- The entry's locals, in parameter order: `rec`, `count`, `tag`, `start`,
`stop` with the S1 harness open-object case `tag = 2`, `start = 10`,
`stop = 11`. -/
def writerLocals : EEnv :=
  [ ⟨0, writerRecVal, .const⟩
  , ⟨1, writerCountVal, .const⟩
  , ⟨2, .scalar (.u64 2), .const⟩
  , ⟨3, .scalar (.u64 10), .const⟩
  , ⟨4, .scalar (.u64 11), .const⟩ ]

/-- The final configuration of the fixture run. -/
def writerFinalConfig? : Option SConfig :=
  finalConfig? writerLocals writerHeap 80 writerModule

/-- The final heap of the fixture run. -/
def writerFinalHeap? : Option Heap := writerFinalConfig?.map (·.heap)

/-! ## Guards -/

-- The module denotes and its entry returns `u64`.
#guard denotes writerModule
#guard entryRet? writerModule == some .u64

-- The entry runs to `.returned (.u64 2)`: the call to the void writer
-- completed and the increment advanced the count from 1 to 2.
#guard outcomeOfModule writerLocals writerHeap 80 writerModule ==
  some (.returned (.scalar (.u64 2)))

-- The fixture run produces a final heap.
#guard writerFinalHeap?.isSome

-- Tape word 1 holds the packed open-object record, compared against the
-- contract's `packedWord` rather than only against the numeral.
#guard writerFinalHeap?.bind (fun h => heapWord? h writerRecDesc 1) ==
  some (packedWord 2 10 11)

-- The entry's `k < 4` bounds test is the contract's `room k 4` (definition:
-- `count < capacity`): the initial count read from the cell is 1, the tape
-- holds four words, and `room_fixture` proves `room 1 4`.
#guard heapWord? writerHeap writerCountDesc 0 == some 1
#guard @decide (room 1 4) (Nat.decLt 1 4)

-- The contract's packed word, evaluated by the compiler, agrees with its
-- theorem. The `#guard` command needs the elaborator, so it lives here beside
-- the other guards rather than in the import-free contract module.
#guard packedWord 2 10 11 == 188978561186

-- A shift count at the operand width is a dynamic fault, not a rejection:
-- `1 << 64` on a `u64` faults `.overflow` at run time.
#guard (match parseModule? "fn f(a: u64) u64 { return a << 64; }" with
  | some m =>
      outcomeOfModule [⟨0, .scalar (.u64 1), .const⟩] Heap.empty 10 m ==
        some (.faulted .overflow)
  | none => false)

-- A `void` entry denotes, has no result type, halts, and is permitted at the
-- absent result type: `permits` accepts a halt there.
#guard (match parseModule? "fn f() void { }" with
  | some m =>
      denotes m && entryRet? m == none &&
      outcomeOfModule [] Heap.empty 5 m == some .halted &&
      checkModule [] Heap.empty 5 m
  | none => false)

-- The count cell advanced from 1 to 2.
#guard writerFinalHeap?.bind (fun h => heapWord? h writerCountDesc 0) == some 2

-- The tape words before and after the written slot are untouched.
#guard writerFinalHeap?.bind (fun h => heapWord? h writerRecDesc 0) == some 0
#guard writerFinalHeap?.bind (fun h => heapWord? h writerRecDesc 2) == some 0
#guard writerFinalHeap?.bind (fun h => heapWord? h writerRecDesc 3) == some 0

/-! ## Rejections

One guard per form the writer fragment keeps outside itself, asserted by its
stable code. The limits note beside this module names each with its anchor. -/

-- `void` in parameter position is not a type.
#guard (match parseModule? "fn f(p: void) u8 { return 0; }" with
  | some m => denoteErrorCode? m == some "D_TYPE"
  | none => false)

-- A value returned from a void function.
#guard (match parseModule? "fn g() void { return 1; }" with
  | some m => denoteErrorCode? m == some "D_STMT"
  | none => false)

-- A void call outside statement-root position.
#guard (match parseModule?
    "fn v() void { } fn f() u8 { const x = v(); return 0; }" with
  | some m => denoteErrorCode? m == some "D_EXPR"
  | none => false)

-- Binary `&` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64, b: u64) u64 { return a & b; }" with
  | some m => denoteErrorCode? m == some "D_OPERATOR"
  | none => false)

-- `>>` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64, b: u64) u64 { return a >> b; }" with
  | some m => denoteErrorCode? m == some "D_OPERATOR"
  | none => false)

-- `@truncate` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64) u64 { return @truncate(a); }" with
  | some m => denoteErrorCode? m == some "D_BUILTIN"
  | none => false)

-- Compound assignment to a local stays outside the fragment.
#guard (match parseModule?
    "fn f() u8 { var x: u8 = 1; x += 1; return 0; }" with
  | some m => denoteErrorCode? m == some "D_OPERATOR"
  | none => false)

-- Compound assignment resolves its target first: an immutable binding is an
-- immutable write before the "+=" operator is considered.
#guard (match parseModule?
    "fn f() u8 { const x: u8 = 1; x += 1; return 0; }" with
  | some m => denoteErrorCode? m == some "D_ELAB"
  | none => false)

-- `&local` is not representable: the address-of operator is rejected.
#guard (match parseModule? "fn f(p: *u64) u64 { const q = &p; return 0; }" with
  | some m => denoteErrorCode? m == some "D_OPERATOR"
  | none => false)

-- `void` in a local declaration type is not a type.
#guard (match parseModule? "fn f() u8 { const x: void = 0; return 0; }" with
  | some m => denoteErrorCode? m == some "D_TYPE"
  | none => false)

-- `return;` in a `void` function is still a return without a value.
#guard (match parseModule? "fn g() void { return; }" with
  | some m => denoteErrorCode? m == some "D_STMT"
  | none => false)

-- A void call as the returned value of a value-returning function.
#guard (match parseModule? "fn v() void { } fn f() u8 { return v(); }" with
  | some m => denoteErrorCode? m == some "D_EXPR"
  | none => false)

-- A void call nested in an argument is an unsupported call.
#guard (match parseModule?
    "fn v() void { } fn g(x: u8) u8 { return x; } fn f() u8 { return g(v()); }" with
  | some m => denoteErrorCode? m == some "D_CALL"
  | none => false)

-- `return e` in a `void` function takes precedence over the void-call rule.
#guard (match parseModule? "fn v() void { } fn w() void { return v(); }" with
  | some m => denoteErrorCode? m == some "D_STMT"
  | none => false)

-- Unary `~` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64) u64 { return ~a; }" with
  | some m => denoteErrorCode? m == some "D_OPERATOR"
  | none => false)

-- Binary `*` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64, b: u64) u64 { return a * b; }" with
  | some m => denoteErrorCode? m == some "D_OPERATOR"
  | none => false)

-- `@bitCast` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64) u64 { return @bitCast(a); }" with
  | some m => denoteErrorCode? m == some "D_BUILTIN"
  | none => false)

-- `@ptrCast` stays outside the fragment.
#guard (match parseModule? "fn f(a: u64) u64 { return @ptrCast(a); }" with
  | some m => denoteErrorCode? m == some "D_BUILTIN"
  | none => false)

/-! ## The fixture simulation instance -/

/-- The simulation theorem instantiated at the writer fixture: for any
denotation the fixture resolves to, the recorded extended core body is the
translation of the recorded surface body, every surface step has exactly one
extended core step, and terminal outcomes agree. The guards above witness that
the fixture denotes, runs to `.u64 2`, stores the packed word, and advances the
count. -/
theorem denote_simulates_writer (d : Denotation)
    (h : denote writerModule = .ok d) :
    Option.map EFunc.body d.entry = Option.map toEStmt d.surface ∧
    (∀ (sc : SConfig) (c : EConfig), DenoteConfig sc c →
      (∀ (sc' : SConfig), SStep sc sc' →
        ∃ (n : Nat) (c' : EConfig),
          ESteps n c c' ∧ n = 1 ∧ DenoteConfig sc' c') ∧
      outcomeS sc = outcomeOf c) :=
  denote_simulates_ext h

/-! ## Axiom report -/

#print axioms Zjson.JsonSurface.Writer.packedWord_fixture
#print axioms Zjson.JsonSurface.Writer.room_fixture
#print axioms Zjson.JsonSurface.DenoteExt.evalS_eq
#print axioms Zjson.JsonSurface.DenoteExt.evalS_bitOr
#print axioms Zjson.JsonSurface.DenoteExt.evalS_shl
#print axioms Zjson.JsonSurface.DenoteExt.finishS_eq
#print axioms Zjson.JsonSurface.DenoteExt.finishS_callDoneVoid
#print axioms Zjson.JsonSurface.DenoteExt.dropToCall_map
#print axioms Zjson.JsonSurface.DenoteExt.toEConfig_stepS
#print axioms Zjson.JsonSurface.DenoteExt.denote_simulates_ext
#print axioms denote_simulates_writer

end Zjson.JsonSurface.Writer
