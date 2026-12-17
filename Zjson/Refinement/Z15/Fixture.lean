/-
Z15 typed-core fixture, its failing variants, and the emitted bodies.
-/

import Zjson.Core.Basic
import Zjson.Lowering.Emit.Function
import LeanLLVM.Syntax

namespace Zjson.Refinement.Z15

open Zjson.Core
open Zjson.Lowering.Emit
open LeanLLVM

/-- The fixture's source span: an empty, well-formed span. -/
def z15Span : Span := ⟨0, 0⟩

/-- The typed-core fixture: store the byte `42` through the writable view of
allocation 0 at offset 1, then return the byte read through the read-only view of
the same allocation and offset. -/
def z15Fixture : Func where
  span   := z15Span
  name   := "z15"
  params := [⟨z15Span, 0, .sliceU8⟩, ⟨z15Span, 1, .sliceConstU8⟩]
  ret    := .u8
  body   :=
    .seq z15Span
      (.store z15Span (.local z15Span 0 .sliceU8) (.usizeLit z15Span 0)
        (.u8Lit z15Span 42))
      (.ret z15Span
        (.loadByte z15Span (.local z15Span 1 .sliceConstU8) (.usizeLit z15Span 0)))

/-- The byte immediate the emitter builds for the source literal `42`: exactly
`immInt 8 (42 : UInt8).toNat` unfolded, kept as a name so the emitted body is
definitionally the lowering result without assuming how `UInt8.toNat` reduces. -/
def z15Stored : BitVec 8 := BitVec.ofNat 8 (42 : UInt8).toNat

/-- The byte the store writes: the low byte of the stored immediate. Its defining
equation is `natToBytes z15Stored.toNat 1 = [z15Byte]` by `rfl`. -/
def z15Byte : UInt8 := UInt8.ofNat (z15Stored.toNat % 256)

/-- The value the byte load returns from the written byte: the read's own
`BitVec.ofNat 8 byte.toNat`, named so the statement needs no reduction. -/
def z15Loaded : BitVec 8 := BitVec.ofNat 8 z15Byte.toNat

/-- The function `lower z15Fixture` returns, written out: one block, the byte
store through `%p0`, the byte load through `%p1`, and the return of the loaded
register. -/
def z15Function : Function where
  name   := "z15"
  retTy  := .int 8
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks :=
    [{ name := "bb0"
       instrs :=
         [ .gep "%r0" (.int 8) (.reg "%p0") (.imm (.int 64 0)),
           .store (.int 8) (.imm (.int 8 z15Stored)) (.reg "%r0"),
           .gep "%r1" (.int 8) (.reg "%p1") (.imm (.int 64 0)),
           .load "%r2" (.int 8) (.reg "%r1") ]
       term := .ret (.int 8) (some (.reg "%r2")) }]

/-- The fixture with the initializing write removed. -/
def z15FixtureNoWrite : Func where
  span   := z15Span
  name   := "z15_no_write"
  params := [⟨z15Span, 0, .sliceU8⟩, ⟨z15Span, 1, .sliceConstU8⟩]
  ret    := .u8
  body   :=
    .ret z15Span
      (.loadByte z15Span (.local z15Span 1 .sliceConstU8) (.usizeLit z15Span 0))

/-- The body `lower z15FixtureNoWrite` returns. -/
def z15NoWriteFunction : Function where
  name   := "z15_no_write"
  retTy  := .int 8
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks :=
    [{ name := "bb0"
       instrs :=
         [ .gep "%r0" (.int 8) (.reg "%p1") (.imm (.int 64 0)),
           .load "%r1" (.int 8) (.reg "%r0") ]
       term := .ret (.int 8) (some (.reg "%r1")) }]

/-- The fixture whose reader is granted one byte (`z15Ro.length = 1`) but
requests index 1: the same write, then a read past the granted length. -/
def z15FixtureShortRead : Func where
  span   := z15Span
  name   := "z15_short_read"
  params := [⟨z15Span, 0, .sliceU8⟩, ⟨z15Span, 1, .sliceConstU8⟩]
  ret    := .u8
  body   :=
    .seq z15Span
      (.store z15Span (.local z15Span 0 .sliceU8) (.usizeLit z15Span 0)
        (.u8Lit z15Span 42))
      (.ret z15Span
        (.loadByte z15Span (.local z15Span 1 .sliceConstU8) (.usizeLit z15Span 1)))

/-- The body `lower z15FixtureShortRead` returns. -/
def z15ShortReadFunction : Function where
  name   := "z15_short_read"
  retTy  := .int 8
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks :=
    [{ name := "bb0"
       instrs :=
         [ .gep "%r0" (.int 8) (.reg "%p0") (.imm (.int 64 0)),
           .store (.int 8) (.imm (.int 8 z15Stored)) (.reg "%r0"),
           .gep "%r1" (.int 8) (.reg "%p1") (.imm (.int 64 1)),
           .load "%r2" (.int 8) (.reg "%r1") ]
       term := .ret (.int 8) (some (.reg "%r2")) }]

theorem z15_fixture_wf : z15Fixture.wf = true := by
  decide

theorem z15_lower : lower z15Fixture = .ok z15Function := by
  simp [lower, z15Fixture, z15Function, z15Span,
    lowerParamList, lowerParam, paramName, lowerStmt, lowerExpr, finish,
    llvmTy, llvmTy?, lookupLocal, fromExcept, expectSlice, indexOperand,
    byteOperand, freshReg, emit, ensureBlock, terminate, appendBlock,
    openBlock, immInt, StateT.run, StateT.pure,
    StateT.bind, Except.bind, Except.pure, Bind.bind, Pure.pure]
  simp_all (config := { failIfUnchanged := false })
  repeat' (first | rfl | split <;> simp_all)
  all_goals rfl

theorem z15_byte_value :
    z15Stored.toNat = 42 ∧ z15Byte = 42 ∧ z15Loaded = 42 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [z15Stored, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · simp [z15Byte, z15Stored, Nat.mod_eq_of_lt]
  · simp [z15Loaded, z15Byte, z15Stored, Nat.mod_eq_of_lt]

theorem z15_no_write_wf : z15FixtureNoWrite.wf = true := by
  decide

theorem z15_lower_no_write :
    lower z15FixtureNoWrite = .ok z15NoWriteFunction := by
  simp [lower, z15FixtureNoWrite, z15NoWriteFunction, z15Span,
    lowerParamList, lowerParam, paramName, lowerStmt, lowerExpr, finish,
    llvmTy, llvmTy?, lookupLocal, fromExcept, expectSlice, indexOperand,
    freshReg, emit, ensureBlock, terminate, appendBlock,
    openBlock, immInt, StateT.run, StateT.pure,
    StateT.bind, Except.bind, Except.pure, Bind.bind, Pure.pure]
  simp_all (config := { failIfUnchanged := false })
  repeat' (first | rfl | split <;> simp_all)
  all_goals rfl

theorem z15_short_read_wf : z15FixtureShortRead.wf = true := by
  decide

theorem z15_lower_short_read :
    lower z15FixtureShortRead = .ok z15ShortReadFunction := by
  simp [lower, z15FixtureShortRead, z15ShortReadFunction, z15Span,
    lowerParamList, lowerParam, paramName, lowerStmt, lowerExpr, finish,
    llvmTy, llvmTy?, lookupLocal, fromExcept, expectSlice, indexOperand,
    byteOperand, freshReg, emit, ensureBlock, terminate, appendBlock,
    openBlock, immInt, StateT.run, StateT.pure,
    StateT.bind, Except.bind, Except.pure, Bind.bind, Pure.pure]
  simp_all (config := { failIfUnchanged := false })
  repeat' (first | rfl | split <;> simp_all)
  all_goals rfl

#print axioms z15_fixture_wf
#print axioms z15_lower
#print axioms z15_byte_value
#print axioms z15_no_write_wf
#print axioms z15_lower_no_write
#print axioms z15_short_read_wf
#print axioms z15_lower_short_read

end Zjson.Refinement.Z15
