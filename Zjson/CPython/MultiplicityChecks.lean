/-
Concrete witness for the multiplicity-aware reference surface: taking the
singleton `true` twice is allowed by `MultiSafe` (owned list carries two
copies), while `Safe` refuses the duplicate owned handle because its owned
list is no longer `Nodup`.
-/
import Zjson.CPython.Multiplicity
import Zjson.CPython.Checks

set_option autoImplicit false
-- The unfolded multiplicity-safe conjunction exceeds the default
-- instance-search size; the option is local to this witness and census module.
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

theorem witness_duplicate_singleton_multiSafe :
    Invocation.MultiSafe sampleSingletons ((sampleInvocation.acquire 1).acquire 1) ∧
    ((sampleInvocation.acquire 1).acquire 1).owned = 1 :: 1 :: sampleInvocation.owned ∧
    ¬ Invocation.Safe sampleSingletons ((sampleInvocation.acquire 1).acquire 1) := by
  have hSafeSample : Invocation.Safe sampleSingletons sampleInvocation := by decide
  have hMultiSample : Invocation.MultiSafe sampleSingletons sampleInvocation :=
    hSafeSample.toMultiSafe
  have hLive : sampleInvocation.heap.live 1 = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact Invocation.acquire_duplicate_multiSafe hMultiSample hLive
  · decide
  · intro h
    have hwf : Invocation.WellFormed sampleSingletons
        ((sampleInvocation.acquire 1).acquire 1) := h.wellFormed
    have hnd := hwf.owned_nodup
    have hown : ((sampleInvocation.acquire 1).acquire 1).owned =
        1 :: 1 :: sampleInvocation.owned := by decide
    rw [hown] at hnd
    have hnot := (List.nodup_cons.mp hnd).1
    exact hnot (List.mem_cons_self ..)

/-! ### Axiom census -/

#print axioms List.removeFirstOwned
#print axioms List.occurs
#print axioms List.occurs_cons
#print axioms List.occurs_eq_zero_of_not_mem
#print axioms List.occurs_pos_of_mem
#print axioms List.occurs_eq_one_of_nodup_mem
#print axioms List.filter_ne_eq_self_of_not_mem
#print axioms List.mem_removeFirstOwned_subset
#print axioms List.removeFirstOwned_nodup
#print axioms List.occurs_removeFirstOwned
#print axioms List.occurs_removeFirstOwned_of_ne
#print axioms List.one_lt_occurs_of_mem_removeFirstOwned
#print axioms List.removeFirstOwned_eq_removeId_of_nodup
#print axioms Invocation.multiplicity
#print axioms Invocation.multiplicity_eq_occurs
#print axioms Invocation.referenceCountMulti
#print axioms Invocation.MultiSafe
#print axioms Invocation.multiplicity_acquire
#print axioms Invocation.referenceCountMulti_acquire
#print axioms Invocation.multiReferenceCount_eq_referenceCount_of_nodup
#print axioms Invocation.Safe.toMultiSafe
#print axioms Invocation.acquire_multiSafe
#print axioms Invocation.releaseOne
#print axioms Invocation.multiplicity_releaseOne
#print axioms Invocation.referenceCountMulti_releaseOne_le
#print axioms Heap.live_dropEdge_self
#print axioms Invocation.releaseOne_multiSafe
#print axioms Invocation.releaseOne_eq_release_of_nodup
#print axioms Invocation.acquire_duplicate_multiSafe
#print axioms witness_duplicate_singleton_multiSafe

end Zjson.CPython
