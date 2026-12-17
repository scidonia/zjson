/-
The related-state relation tying typed-core locals to Lean-LLVM registers: a
scalar local is its target scalar, a slice local is a placed pointer and its
length, and every live byte is placed.
-/

import Zjson.Lowering.Rel.Placement
import Zjson.Lowering.Emit.Function
import Zjson.Semantics.Model.Basic
import LeanLLVM.Syntax

namespace Zjson.Lowering.Rel

open Zjson.Core (AllocId LocalId)
open Zjson.Semantics.Model
open LeanLLVM
open Zjson.Lowering.Emit (paramName)

/-- A core local as it appears in the target: a scalar value or a slice
descriptor. -/
inductive RelVal where
  | scalar (v : Zjson.Core.Value)
  | slice (d : Slice)
deriving Repr, DecidableEq

/-- The related locals, innermost first. -/
abbrev Locals := List (LocalId × RelVal)

/-- The target scalar a core scalar is bound to. -/
def scalarTarget : Zjson.Core.Value → Value
  | .bool b => .int 1 (BitVec.ofNat 1 (if b then 1 else 0))
  | .u8 v => .int 8 (BitVec.ofNat 8 v.toNat)
  | .u32 v => .int 32 (BitVec.ofNat 32 v.toNat)
  | .u64 v => .int 64 (BitVec.ofNat 64 v.toNat)
  | .usize v => .int 64 (BitVec.ofNat 64 v.toNat)

/-- The typed-core locals and the target environment they are related to, over
a placed heap. -/
structure RelatedState (p : Placement) (h : Heap) (mem : Mem)
    (locals : Locals) (env : Env) : Prop where
  placed : Placed h p mem
  scalar : ∀ (x : LocalId) (v : Zjson.Core.Value), (x, .scalar v) ∈ locals →
    lookupName env (paramName x) = some (scalarTarget v)
  slice : ∀ (x : LocalId) (d : Slice), (x, .slice d) ∈ locals →
    lookupName env (paramName x) = some (.ptr (p.addr d)) ∧
    lookupName env (paramName x ++ "_len") =
      some (.int 64 (BitVec.ofNat 64 d.length))

/-- A register that shadows no parameter register of the related locals. -/
def Fresh (reg : String) (locals : Locals) : Prop :=
  (∀ (x : LocalId) (v : RelVal), (x, v) ∈ locals → reg ≠ paramName x) ∧
  (∀ (x : LocalId) (v : RelVal), (x, v) ∈ locals → reg ≠ paramName x ++ "_len")

/-- A successful checked read exposes the allocation it read from, the byte's
in-extent position, its initialized state, and the byte it holds. -/
theorem slice_read?_ok {h : Heap} {d : Slice} {i : Nat} {b : UInt8}
    (hr : Slice.read? d h i = .ok b) :
    ∃ a, h.lookup d.alloc = some a ∧
      d.offset + i < a.extent ∧ a.init (d.offset + i) = true ∧
      b = a.bytes (d.offset + i) := by
  unfold Slice.read? at hr
  split at hr
  · cases hr
  · rename_i hf
    unfold Slice.readFault? at hf
    split at hf
    · cases hf
    · rename_i hbf
      unfold Slice.boundsFault? at hbf
      split at hbf
      · cases hbf
      · rename_i a ha
        simp only [ha] at hf hr
        by_cases hi : i < d.length
        · rw [if_pos hi] at hf
          split at hf
          · rename_i hinit
            cases hr
            have hle : d.stop ≤ a.extent := by
              by_cases h : d.stop ≤ a.extent
              · exact h
              · rw [if_neg h] at hbf
                cases hbf
            exact ⟨a, ha, by simp [Slice.stop] at hle ⊢; omega, hinit, rfl⟩
          · cases hf
        · rw [if_neg hi] at hf
          cases hf

theorem slice_write?_ok {h : Heap} {d : Slice} {i : Nat} {v : UInt8} {h' : Heap}
    (hw : Slice.write? d h i v = .ok h') :
    ∃ a, h.lookup d.alloc = some a ∧ d.writable = true ∧
      i < d.length ∧ d.offset + i < a.extent ∧
      h' = Heap.setByte h d.alloc (d.offset + i) v := by
  unfold Slice.write? at hw
  cases hwf : d.writeFault? h i with
  | some f => rw [hwf] at hw; cases hw
  | none =>
    rw [hwf] at hw
    have hh' : h' = Heap.setByte h d.alloc (d.offset + i) v := by
      injection hw with hh
      exact hh.symm
    unfold Slice.writeFault? at hwf
    cases hbf : d.boundsFault? h with
    | some f => rw [hbf] at hwf; cases hwf
    | none =>
      rw [hbf] at hwf
      unfold Slice.boundsFault? at hbf
      cases hlk : h.lookup d.alloc with
      | none => rw [hlk] at hbf; cases hbf
      | some a =>
        rw [hlk] at hbf
        dsimp only at hbf
        have hle : d.stop ≤ a.extent := by
          by_cases h : d.stop ≤ a.extent
          · exact h
          · rw [if_neg h] at hbf
            cases hbf
        by_cases hi : i < d.length
        · rw [if_pos hi] at hwf
          cases hwd : d.writable
          · rw [hwd] at hwf; cases hwf
          · exact ⟨a, rfl, rfl, hi, by
              have hstop : d.offset + d.length ≤ a.extent := by
                simpa [Slice.stop] using hle
              omega, hh'⟩
        · rw [if_neg hi] at hwf; cases hwf

theorem RelatedState.read {p : Placement} {h : Heap} {mem : Mem} {locals : Locals} {env : Env} (hr : RelatedState p h mem locals env) {x : LocalId} {d : Slice} (hx : (x, .slice d) ∈ locals) {i : Nat} {b : UInt8} (hread : Slice.read? d h i = .ok b) : readByte mem (p.addr d + i) = some b := by
  obtain ⟨a, ha, hk, hinit, hb⟩ := slice_read?_ok hread
  rw [hb]
  rw [show p.addr d + i = p.base d.alloc + (d.offset + i) by
    simp [Placement.addr]
    omega]
  exact hr.placed.read ha hk hinit

theorem RelatedState.bind_fresh {p : Placement} {h : Heap} {mem : Mem} {locals : Locals} {env : Env} (hr : RelatedState p h mem locals env) {reg : String} {v : Value} (hf : Fresh reg locals) : RelatedState p h mem locals ((reg, v) :: env) := by
  refine ⟨hr.placed, ?_, ?_⟩
  · intro x v' hx
    rw [lookupName_cons_ne _ _ (hf.1 x (.scalar v') hx)]
    exact hr.scalar x v' hx
  · intro x d hx
    constructor
    · rw [lookupName_cons_ne _ _ (hf.1 x (.slice d) hx)]
      exact (hr.slice x d hx).1
    · rw [lookupName_cons_ne _ _ (hf.2 x (.slice d) hx)]
      exact (hr.slice x d hx).2

#print axioms RelVal
#print axioms Locals
#print axioms scalarTarget
#print axioms RelatedState
#print axioms Fresh
#print axioms slice_read?_ok
#print axioms slice_write?_ok
#print axioms RelatedState.read
#print axioms RelatedState.bind_fresh

end Zjson.Lowering.Rel
