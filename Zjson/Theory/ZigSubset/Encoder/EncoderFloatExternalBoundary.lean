import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.MemoryBridge.Register

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps

def zigCompilerLoweringAssumption : Zjson.MemoryBridge.ExternalAssumption :=
  { system := .zigCompilerLLVM
    statement := "the stock Zig compiler and LLVM lower the pinned source to the executed machine code" }

theorem zigCompilerLoweringAssumption_mem :
    zigCompilerLoweringAssumption ∈ Zjson.MemoryBridge.externalAssumptions := by
  decide

def FloatX3CompilerBoundary (ops : FloatPrimitiveOps) : Prop :=
  zigCompilerLoweringAssumption ∈ Zjson.MemoryBridge.externalAssumptions ∧
    ZigF64OperationLowering ops

theorem floatX3CompilerBoundary_iff {ops : FloatPrimitiveOps} :
    FloatX3CompilerBoundary ops ↔ ZigF64OperationLowering ops := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨zigCompilerLoweringAssumption_mem, h⟩

theorem zigF64OperationLowering_of_machineWall {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveMachineWall ops) :
    ZigF64OperationLowering ops := by
  exact
    { isFinite_eq := hw.isFinite_eq
      signbit_eq := fun f _ => hw.signbit_eq f
      abs_eq := hw.abs_eq
      lt_eq := hw.lt_eq
      le_eq := hw.le_eq
      beq_eq := hw.beq_eq
      add_eq := hw.add_eq
      sub_eq := hw.sub_eq
      mul_eq := hw.mul_eq
      div_eq := hw.div_eq
      round_large_integral := fun f hfin hlt =>
        hw.round_large_integral f hfin hlt
      ofNat_eq := hw.ofNat_eq
      ofUInt64_eq := hw.ofUInt64_eq
      toUInt64_eq := hw.toUInt64_eq }

theorem floatX3CompilerBoundary_discharge {ops : FloatPrimitiveOps}
    (h : FloatX3CompilerBoundary ops) :
    FloatPrimitiveWall ops ∧
      RoundToIntegerRealization (zigRoundToIntegerFromOps ops) ∧
      ZigF64LiteralDenotation ∧ ZigF64Lowering ops := by
  rcases h with ⟨_, hop⟩
  have hlower : ZigF64Lowering ops :=
    { literals := zigF64LiteralDenotation_proved
      operations := hop }
  exact ⟨floatPrimitiveWall_of_operationLowering hop,
    zigF64Lowering_roundToIntegerRealization hlower,
    zigF64LiteralDenotation_proved, hlower⟩

example : FloatX3CompilerBoundary leanFloatOps :=
  ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩

example : ZigF64OperationLowering leanFloatOps :=
  zigF64OperationLowering_of_machineWall leanFloatOps_machineWall

example :
    FloatPrimitiveWall leanFloatOps ∧
      RoundToIntegerRealization (zigRoundToIntegerFromOps leanFloatOps) ∧
      ZigF64LiteralDenotation ∧ ZigF64Lowering leanFloatOps :=
  ⟨leanFloatOps_wall, zigRoundToIntegerFromOps_lean_realization,
    zigF64LiteralDenotation_proved, zigF64Lowering_lean⟩

example :
    FloatPrimitiveWall leanFloatOps ∧
      RoundToIntegerRealization (zigRoundToIntegerFromOps leanFloatOps) ∧
      ZigF64LiteralDenotation ∧ ZigF64Lowering leanFloatOps :=
  floatX3CompilerBoundary_discharge
    ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩

theorem zigRoundToInteger_eq_short_of_x3 {ops : FloatPrimitiveOps}
    (h : FloatX3CompilerBoundary ops) (value : Float)
    (hfin : Float.isFinite value = true) :
    zigRoundToIntegerFromOps ops value = shortRoundToInteger value := by
  rcases h with ⟨_, hop⟩
  unfold zigRoundToIntegerFromOps shortRoundToInteger
  rw [hop.lt_eq value (4503599627370496.0 : Float)]
  by_cases hlt : Float.lt value 4503599627370496.0 = true
  · simp [hlt, hop.add_eq, hop.sub_eq, hop.beq_eq]
  · have hltf : Float.lt value 4503599627370496.0 = false := by
      cases h' : Float.lt value 4503599627370496.0 with
      | false => rfl
      | true => exact absurd h' hlt
    simpa only [hltf, Bool.false_eq_true, if_false] using
      hop.round_large_integral value hfin hltf

#print axioms zigCompilerLoweringAssumption_mem
#print axioms floatX3CompilerBoundary_iff
#print axioms zigF64OperationLowering_of_machineWall
#print axioms floatX3CompilerBoundary_discharge
#print axioms zigRoundToInteger_eq_short_of_x3

end Zjson.Theory.ZigSubset.Encoder
