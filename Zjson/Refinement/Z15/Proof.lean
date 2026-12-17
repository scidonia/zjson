/-
Z15 kernel obligations: the run, the non-triviality witness, the public
satisfaction theorem, and the two failing variants.
-/

import Zjson.Refinement.Z15.Contract
import LeanLLVM.Memory
import LeanLLVM.Refinement.Relation

namespace Zjson.Refinement.Z15

open Zjson.Semantics.Model
open Zjson.Lowering.Emit
open LeanLLVM
open LeanLLVM.Refinement

theorem z15_run (mem : Mem) (next : Nat) :
    runFuel noCalls 1 z15Function (EntryState z15Function z15Args mem next) =
      some (.ret (some (.int 8 42))
        (writeByte mem (z15Base + z15Rw.offset) 42)) := by
  simp [runFuel, step, z15Function, Function.findBlock, findBlockList,
    Function.entry?, denoteCode, denoteRun, State.bindAll, State.bind, lookupName,
    EntryState, z15Args, List.map, evalOperand, Const.toValue, evalInstr,
    storeValue, natToBytes, Option.getD]
  have hb : UInt8.ofNat (z15Stored.toNat % 256) = 42 := by
    simpa [z15Byte] using z15_byte_value.2.1
  have hl : z15Loaded = 42 := z15_byte_value.2.2
  have load : loadValue (writeBytes mem (z15Base + z15Rw.offset)
        [UInt8.ofNat (z15Stored.toNat % 256)]) (.int 8)
        (z15Base + z15Ro.offset) = some (.int 8 z15Loaded) := by
    rw [show z15Base + z15Ro.offset = z15Base + z15Rw.offset from rfl]
    have hw : (8 + 7) / 8 = 1 := by decide
    have hread : readBytes (writeBytes mem (z15Base + z15Rw.offset)
        [UInt8.ofNat (z15Stored.toNat % 256)]) (z15Base + z15Rw.offset) 1 =
        some [UInt8.ofNat (z15Stored.toNat % 256)] :=
      readBytes_writeBytes_same mem [UInt8.ofNat (z15Stored.toNat % 256)]
    simp only [loadValue, hw, ite_eq_right (by decide : ¬ (8 = 0)), hread]
    rfl
  rw [load]
  simp [hb, hl]
  rfl

theorem z15_witness :
    z15Pre z15Args z15Mem 1 ∧
    runFuel noCalls (z15Contract.budget z15Args z15Mem) z15Function
      (EntryState z15Function z15Args z15Mem 1) =
      some (.ret (some (.int 8 42))
        (writeByte z15Mem (z15Base + z15Rw.offset) 42)) ∧
    z15Post z15Args z15Mem 1
      (.ret (some (.int 8 42))
        (writeByte z15Mem (z15Base + z15Rw.offset) 42)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨z15Base + z15Rw.offset, z15Rw.length,
            z15Base + z15Ro.offset, z15Ro.length, rfl, rfl, ?_⟩
    exact { placed := z15_initial_placed, sameAlloc := rfl, rwPtr := rfl,
            roPtr := rfl, rwLen := rfl, roLen := rfl, rwMode := rfl, roMode := rfl }
  · exact z15_run z15Mem 1
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact readByte_writeByte_same z15Mem (z15Base + z15Rw.offset) 42
    · exact readByte_writeByte_same z15Mem (z15Base + z15Rw.offset) 42
    · rw [readByte_writeByte_other z15Mem 42 (by decide)]
      rfl
    · intro a ha
      exact readByte_writeByte_other z15Mem 42 (Ne.symm ha)

theorem z15_satisfies : Satisfies noCalls z15Function z15Contract := by
  intro args mem next hpre
  obtain ⟨p0, l0, p1, l1, hargs, hretained, hrel⟩ := hpre
  have hp0 := hrel.rwPtr
  have hp1 := hrel.roPtr
  have hl0 := hrel.rwLen
  have hl1 := hrel.roLen
  subst hp0
  subst hp1
  subst hl0
  subst hl1
  subst hargs
  refine ⟨⟨some (.int 8 42),
    writeByte mem (z15Base + z15Rw.offset) 42, z15_run mem next⟩, ?_⟩
  intro o ho
  rcases ho with ⟨n, hub⟩ | ⟨n, hout⟩
  · rcases n with _ | k
    · simp [runFuel] at hub
    · have hub' : runFuel noCalls (k + 1) z15Function
          (EntryState z15Function z15Args mem next) = some .ub := hub
      have h1 := runFuel_mono_le (calls := noCalls) (f := z15Function)
        (s := EntryState z15Function z15Args mem next)
        (o := .ret (some (.int 8 42))
          (writeByte mem (z15Base + z15Rw.offset) 42))
        (by omega : 1 ≤ k + 1) (z15_run mem next)
      rw [h1] at hub'
      exact absurd hub' (by simp)
  · rcases n with _ | k
    · simp [runFuel] at hout
    · have hout' : runFuel noCalls (k + 1) z15Function
          (EntryState z15Function z15Args mem next) = some o := hout
      have h1 := runFuel_mono_le (calls := noCalls) (f := z15Function)
        (s := EntryState z15Function z15Args mem next)
        (o := .ret (some (.int 8 42))
          (writeByte mem (z15Base + z15Rw.offset) 42))
        (by omega : 1 ≤ k + 1) (z15_run mem next)
      rw [h1] at hout'
      have ho' := Option.some.inj hout'
      subst ho'
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact readByte_writeByte_same mem (z15Base + z15Rw.offset) 42
      · exact readByte_writeByte_same mem (z15Base + z15Rw.offset) 42
      · rw [readByte_writeByte_other mem 42 (by decide)]
        exact hretained
      · intro a ha
        exact readByte_writeByte_other mem 42 (Ne.symm ha)

theorem z15 (f : Function) (h : lower z15Fixture = .ok f) :
    Satisfies noCalls f z15Contract := by
  rw [z15_lower] at h
  cases h
  exact z15_satisfies

theorem z15_post_discriminates :
    z15Post z15Args z15Mem 1
        (.ret (some (.int 8 42))
          (writeByte z15Mem (z15Base + z15Rw.offset) 42)) ∧
      ¬ z15Post z15Args z15Mem 1
        (.ret (some (.ptr 0))
          (writeByte z15Mem (z15Base + z15Rw.offset) 42)) ∧
      ¬ z15Post z15Args z15Mem 1 .ub ∧
      ¬ z15Post z15Args z15Mem 1 (.ret (some (.int 8 42)) z15Mem) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact readByte_writeByte_same z15Mem (z15Base + z15Rw.offset) 42
    · exact readByte_writeByte_same z15Mem (z15Base + z15Rw.offset) 42
    · rw [readByte_writeByte_other z15Mem 42 (by decide)]
      rfl
    · intro a ha
      exact readByte_writeByte_other z15Mem 42 (Ne.symm ha)
  · intro h
    cases h.1
  · intro h
    exact h
  · intro h
    have hlen := congrArg List.length h.2.1
    simp [z15Mem, z15RetainedAddr, z15Base, z15Rw, writeByte] at hlen

theorem z15_variant_no_write_model :
    Slice.read? z15Ro z15Heap 0 = .error .uninitializedRead := by
  rfl

theorem z15_variant_no_write_ub (n : Nat) :
    runFuel noCalls (n + 1) z15NoWriteFunction
        (EntryState z15NoWriteFunction z15Args z15Mem 1) = some .ub := by
  rfl

theorem z15_variant_short_read_model :
    Slice.read? z15Ro (Heap.setByte z15Heap 0 z15Rw.offset 42) 1
      = .error .outOfBounds := by
  rfl

theorem z15_variant_short_read_ub (n : Nat) :
    runFuel noCalls (n + 1) z15ShortReadFunction
        (EntryState z15ShortReadFunction z15Args z15Mem 1) = some .ub := by
  rfl

#print axioms z15_run
#print axioms z15_witness
#print axioms z15_satisfies
#print axioms z15
#print axioms z15_post_discriminates
#print axioms z15_variant_no_write_model
#print axioms z15_variant_no_write_ub
#print axioms z15_variant_short_read_model
#print axioms z15_variant_short_read_ub

end Zjson.Refinement.Z15
