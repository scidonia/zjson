/-
# The native entry bridge is uninhabited

`NativeEntryBridge` carries a universal `noAlloc` field: for every input and
every outcome admitted by the staging relation at that input, the compiled
producer never takes an allocation-failure branch. The staging relation permits
allocation failure on every input whose adapter guards pass, because allocation
can fail regardless of input size. The empty byte array passes both the
input-length and the capacity guard, so the staging relation admits
`.adapterNoMemory` there, and the bridge's universal field contradicts it.

This refutes the bridge specification, not the executable: the measured
benchmark and the executable differential are observations of the built
executable and are untouched by this theorem.
-/
import Zjson.ReleaseFast.Public.Entry

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open Zjson.ReleaseFast.Staging

/-- On the empty byte array the adapter's input-length and capacity guards both
pass, so the staging relation permits the allocation-failure branch
`.adapterNoMemory`. This is the witness the bridge's universal `noAlloc` field
excludes; the empty input is not a boundary that skips the guards, since both
are discharged at length zero. -/
theorem empty_stageRun_adapterNoMemory :
    StageRun (adapterOf (ByteArray.empty : ByteArray)) .adapterNoMemory := by
  let bs : ByteArray := ByteArray.empty
  have n0 : (adapterOf bs).n = 0 := by
    simp [adapterOf, AdapterInput.n, bs]
  have hpasses : adapterCheckPasses (adapterOf bs) := by
    unfold adapterCheckPasses
    rw [n0]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hcap : capGuardPasses (adapterOf bs) := by
    change (adapterOf bs).n ≤ _
    rw [n0]
    exact Nat.zero_le _
  simpa [bs] using StageRun.adapterNoMemory hpasses hcap

/-- The native entry bridge has no inhabitant. On empty bytes both the
input-length and the capacity guards pass, so the staging relation admits
`.adapterNoMemory`; the bridge's universal `noAlloc` field excludes that same
outcome at the same input. Hence `publicTarget_of_bridge` has no premise: the
public correctness claim is held, not established by the bridge. -/
theorem noNativeEntryBridge : ¬ NativeEntryBridge := by
  intro b
  exact (b.noAlloc (ByteArray.empty : ByteArray) .adapterNoMemory
    empty_stageRun_adapterNoMemory).1 rfl

#print axioms empty_stageRun_adapterNoMemory
#print axioms noNativeEntryBridge
