/-
Non-triviality witnesses, the scaffolding admission checks, and the axiom
report for the Z0 subset. Every closed theorem must stay within
`{propext, Classical.choice, Quot.sound}`; no `sorryAx`, no `native_decide`,
no new axiom.
-/

import Zjson.Theory.ZigSubset.Example
import Zjson.Theory.ZigSubset.Memory

namespace Zjson.Theory.ZigSubset

open Zjson.Core (SliceDesc PtrDesc AccessMode)
open Zjson.Semantics.Model

/-- The type-discipline lemma has a concrete instance. -/
example : (Val.ofIntAt? (Ty.int false 32) 7).bind Val.ty? = some (some (Ty.int false 32)) :=
  Val.ofIntAt?_ty rfl (by decide)

/-- A const pointer write is the read-only fault. -/
example : Ptr.write? ⟨0, 0, .u8, true, false⟩ Heap.empty 0 0 = .error .readOnlyWrite :=
  Ptr.write?_const rfl _ _ _

/-- A successful subslicing keeps the descriptor's identity and arithmetic. -/
example : ∃ s' : Slice,
    Slice.subslice? ⟨0, 0, 8, .readOnly⟩ 2 5 = .ok s' ∧
      s'.alloc = 0 ∧ s'.offset = 2 ∧ s'.length = 3 ∧ s'.mode = .readOnly := by
  refine ⟨⟨0, 2, 3, .readOnly⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Axiom report -/

#print axioms Val.ofIntAt?_ty
#print axioms Ptr.write?_const
#print axioms Slice.subslice?_sound
#print axioms Program.wf_comptime
#print axioms Program.wf_bodies

end Zjson.Theory.ZigSubset
