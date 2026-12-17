/-
Non-triviality witnesses for the `packNonzero` contract and the axiom report.
-/

import Zjson.Theory.Source.PackNonzero

namespace Zjson.Theory.Source.Witness

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.Theory.Source

def wF : Nat → UInt8 := fun _ => 0
def wG : Nat → UInt8 := fun _ => 0
def wDi : Nat → Bool := fun _ => false
def wBase : AllocId → Option Alloc := fun _ => none

/-- The empty-input parameter instance satisfies the kernel side condition. -/
theorem wPre : PackPre 0 1 0 0 := ⟨by decide, by decide, by decide, by decide⟩

/-- The empty input runs to a return of `0`: the theorem is not vacuous, and its
postcondition computes a concrete result. -/
theorem packNonzero_empty_witness :
    ∃ (n : Nat) (l' : Env) (h' : Heap),
      Steps n
        ⟨kernelEnv (srcDesc 0 0) (dstDesc 1 0),
         heapAt 0 1 0 0 wF wG wDi 0 0 wBase, .run packNonzeroBody, []⟩
        ⟨l', h', .ret (.scalar (.usize 0)), []⟩ := by
  obtain ⟨v, h, ⟨n, l', hsteps⟩, hpost, _⟩ :=
    packNonzero_correct 0 1 0 0 wF wG wDi wBase (fun _ _ => False)
      wPre (fun _ _ h => h.elim) ⟨rfl, rfl⟩
  obtain ⟨hv, _, _, _⟩ := hpost
  have hv' : v = .scalar (.usize 0) := by rw [hv]; rfl
  exact ⟨n, l', h, by rwa [hv'] at hsteps⟩

def wF3 : Nat → UInt8 :=
  fun j => if j = 0 then 0 else if j = 1 then 7 else if j = 2 then 9 else 0

def wG3 : Nat → UInt8 := fun _ => 0
def wDi3 : Nat → Bool := fun _ => false
def wBase3 : AllocId → Option Alloc := fun _ => none

theorem countNZ_wF3_three : countNZ wF3 3 = 2 := by decide
theorem nthNZ_wF3_three_zero : nthNZ wF3 3 0 = 7 := by decide
theorem nthNZ_wF3_three_one : nthNZ wF3 3 1 = 9 := by decide

/-- The three-byte input `[0, 7, 9]` runs both loop-body branches and packs the two
nonzero bytes: the returned cursor is `2` and the destination holds `7, 9`. -/
theorem packNonzero_nonempty_witness :
    ∃ (n : Nat) (l' : Env) (h' : Heap),
      Steps n
        ⟨kernelEnv (srcDesc 0 3) (dstDesc 1 3),
         heapAt 0 1 3 3 wF3 wG3 wDi3 0 0 wBase3, .run packNonzeroBody, []⟩
        ⟨l', h', .ret (.scalar (.usize 2)), []⟩ ∧
      Heap.byte? h' 1 0 = some 7 ∧ Heap.byte? h' 1 1 = some 9 := by
  have hpre : PackPre 0 1 3 3 := ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨v, h, ⟨n, l', hsteps⟩, hpost, _⟩ :=
    packNonzero_correct 0 1 3 3 wF3 wG3 wDi3 wBase3 (fun _ _ => False)
      hpre (fun _ _ h => h.elim) ⟨rfl, rfl⟩
  obtain ⟨hv, hpref, _, _⟩ := hpost
  have hv' : v = .scalar (.usize 2) := by rw [hv, countNZ_wF3_three]; rfl
  refine ⟨n, l', h, ?_, ?_, ?_⟩
  · rwa [hv'] at hsteps
  · have h0 := (hpref 0 (by rw [countNZ_wF3_three]; decide)).1
    rwa [nthNZ_wF3_three_zero] at h0
  · have h1 := (hpref 1 (by rw [countNZ_wF3_three]; decide)).1
    rwa [nthNZ_wF3_three_one] at h1

#print axioms countNZ_succ_zero
#print axioms countNZ_succ_pos
#print axioms countNZ_le
#print axioms nthNZ_lt
#print axioms nthNZ_eq
#print axioms nthNZ_ge
#print axioms nthNZ_zero_step
#print axioms heap_eq_of_allocs
#print axioms dstAlloc_setByte
#print axioms heapAt_setByte
#print axioms heapAt_zero
#print axioms heapAt_lookup_src
#print axioms heapAt_lookup_dst
#print axioms heapAt_lookup_other
#print axioms heapAt_byte_dst_lt
#print axioms heapAt_byte_dst_ge
#print axioms heapAt_init_dst_lt
#print axioms heapAt_init_dst_ge
#print axioms read_src
#print axioms write_dst
#print axioms steps_trans
#print axioms finish_seq
#print axioms finish_decl
#print axioms finish_block
#print axioms seq_rule
#print axioms ite_true_rule
#print axioms ite_false_rule
#print axioms load_rule
#print axioms store_rule
#print axioms loop_body_rule
#print axioms while_rule
#print axioms eval_cond
#print axioms eval_load
#print axioms eval_iteCond_true
#print axioms eval_iteCond_false
#print axioms eval_add3
#print axioms eval_add2
#print axioms assign_envD_3
#print axioms assign_envD_2
#print axioms drop_envD
#print axioms bodyRun_nonzero
#print axioms bodyRun_zero
#print axioms packNonzero_correct
#print axioms wPre
#print axioms packNonzero_empty_witness
#print axioms countNZ_wF3_three
#print axioms nthNZ_wF3_three_zero
#print axioms nthNZ_wF3_three_one
#print axioms packNonzero_nonempty_witness

end Zjson.Theory.Source.Witness
