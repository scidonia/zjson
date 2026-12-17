/-
ABI reflection for the admitted `{payload: u32, next: ?*Node}` record at the
pinned x86-64 SysV target.

Every value here is an alias of the corresponding `Zjson.Surface.Record`
definition, and the emitted reversal body's field addresses are restated with the
ABI's `nextOffset` so a change to the body's offset breaks this module at
compile time. The module proves no reversal statement: the native C harness, the
Zig extern-struct probe and the emitted-body census are the independent
witnesses that the recorded layout is the one actually used.
-/
import Zjson.Lowering.Reverse.Basic
import Zjson.Surface.Record

namespace Zjson.Artifact.Pointer

open LeanLLVM

/-! ## Layout values -/

/-- Byte offset of the `u32` payload at the selected ABI. -/
def payloadOffset : Nat := 0

/-- Byte size of the payload. -/
def payloadSize : Nat := 4

/-- Alignment of the payload. -/
def payloadAlign : Nat := 4

/-- Byte offset of the optional pointer `next`. -/
def nextOffset : Nat := 8

/-- Byte size of the optional pointer. -/
def nextSize : Nat := 8

/-- Alignment of the optional pointer. -/
def nextAlign : Nat := 8

/-- Byte size of the whole record. -/
def recordSize : Nat := 16

/-- Alignment of the whole record. -/
def recordAlign : Nat := 8

/-- Byte size of a record pointer. -/
def pointerSize : Nat := 8

/-- The address the null optional pointer encodes. -/
def nullAddress : Nat := 0

/-! ## Literal values -/

theorem payloadOffset_eq : payloadOffset = 0 := rfl

theorem payloadSize_eq : payloadSize = 4 := rfl

theorem payloadAlign_eq : payloadAlign = 4 := rfl

theorem nextOffset_eq : nextOffset = 8 := rfl

theorem nextSize_eq : nextSize = 8 := rfl

theorem nextAlign_eq : nextAlign = 8 := rfl

theorem recordSize_eq : recordSize = 16 := rfl

theorem recordAlign_eq : recordAlign = 8 := rfl

theorem pointerSize_eq : pointerSize = 8 := rfl

theorem nullAddress_eq : nullAddress = 0 := rfl

/-! ## Tie to the surface record -/

theorem payloadOffset_eq_record :
    payloadOffset = Zjson.Surface.Record.payloadOffset := rfl

theorem payloadSize_eq_record :
    payloadSize = Zjson.Surface.Record.payloadSize := rfl

theorem payloadAlign_eq_record :
    payloadAlign = Zjson.Surface.Record.payloadAlign := rfl

theorem nextOffset_eq_record :
    nextOffset = Zjson.Surface.Record.nextOffset := rfl

theorem nextSize_eq_record :
    nextSize = Zjson.Surface.Record.nextSize := rfl

theorem nextAlign_eq_record :
    nextAlign = Zjson.Surface.Record.nextAlign := rfl

theorem recordSize_eq_record :
    recordSize = Zjson.Surface.Record.size := rfl

theorem recordAlign_eq_record :
    recordAlign = Zjson.Surface.Record.align := rfl

theorem pointerSize_eq_record :
    pointerSize = Zjson.Surface.Record.ptrSize := rfl

theorem nullAddress_eq_record :
    nullAddress = Zjson.Surface.Record.nullAddress := rfl

/-! ## Pointer encoding -/

/-- The null operand of the header's `icmpPtr` and entry phi evaluates to the
ABI's null address. -/
theorem null_operand_value :
    Const.toValue .null = some (.ptr nullAddress) := rfl

/-- The null address encodes as eight all-zero bytes. -/
theorem null_bytes :
    natToBytes nullAddress nextSize = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-! ## Emitted body census -/

/-- The emitted body's instruction census, with the ABI's `nextOffset` in both
field-address `getelementptr` instructions. -/
theorem emittedReverse_census :
    Zjson.Lowering.Reverse.emittedReverse.blocks.flatMap (·.instrs) =
      [.phi "%r0" .ptr [("bb0", .imm .null), ("bb2", .reg "%r1")],
       .phi "%r1" .ptr [("bb0", .reg (Zjson.Lowering.Emit.paramName 0)),
         ("bb2", .reg "%r4")],
       .icmpPtr "%r2" .ne (.reg "%r1") (.imm .null),
       .gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
       .load "%r4" .ptr (.reg "%r3"),
       .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
       .store .ptr (.reg "%r0") (.reg "%r5")] := rfl

/-- The body's field-address block, with both `getelementptr` offsets the ABI's
`nextOffset`. -/
theorem emittedReverse_field_addresses :
    (Zjson.Lowering.Reverse.emittedReverse.findBlock "bb2").map (·.instrs) =
      some [.gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
            .load "%r4" .ptr (.reg "%r3"),
            .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
            .store .ptr (.reg "%r0") (.reg "%r5")] := rfl

/-! ## Axiom report -/

#print axioms payloadOffset
#print axioms payloadSize
#print axioms payloadAlign
#print axioms nextOffset
#print axioms nextSize
#print axioms nextAlign
#print axioms recordSize
#print axioms recordAlign
#print axioms pointerSize
#print axioms nullAddress
#print axioms payloadOffset_eq
#print axioms payloadSize_eq
#print axioms payloadAlign_eq
#print axioms nextOffset_eq
#print axioms nextSize_eq
#print axioms nextAlign_eq
#print axioms recordSize_eq
#print axioms recordAlign_eq
#print axioms pointerSize_eq
#print axioms nullAddress_eq
#print axioms payloadOffset_eq_record
#print axioms payloadSize_eq_record
#print axioms payloadAlign_eq_record
#print axioms nextOffset_eq_record
#print axioms nextSize_eq_record
#print axioms nextAlign_eq_record
#print axioms recordSize_eq_record
#print axioms recordAlign_eq_record
#print axioms pointerSize_eq_record
#print axioms nullAddress_eq_record
#print axioms null_operand_value
#print axioms null_bytes
#print axioms emittedReverse_census
#print axioms emittedReverse_field_addresses

end Zjson.Artifact.Pointer
