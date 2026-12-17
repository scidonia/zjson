/-
The packaged reversal module: no declarations and exactly the emitted body.

`reverseModule` is what the IR driver prints. The corollary below says the
module's function list is covered by the reversal theorem, so nothing the driver
prints escapes `reverse_satisfies`.
-/
import Zjson.Artifact.Pointer.ABI

namespace Zjson.Artifact.Pointer

open LeanLLVM
open LeanLLVM.Refinement
open Zjson.Memory
open Zjson.Representation
open Zjson.Semantics.Model (Heap)
open Zjson.Lowering.Rel (Placement)

/-- The printed module: no declarations and exactly the emitted reversal body. -/
def reverseModule : Module :=
  { decls := [], functions := [Zjson.Lowering.Reverse.emittedReverse] }

/-- The module carries no declarations. -/
theorem reverseModule_decls : reverseModule.decls = [] := rfl

/-- The module's function list is exactly the emitted body. -/
theorem reverseModule_functions :
    reverseModule.functions = [Zjson.Lowering.Reverse.emittedReverse] := rfl

/-- Every function the printed module carries satisfies the reversal contract,
for every codec, placement, heap, head, payload list and node list, by
`reverse_satisfies`. -/
theorem reverseModule_satisfies (codec : PointerCodec) (p : Placement)
    (h : Heap) (head : Loc) (xs : List UInt32) (ns : List Loc) :
    ∀ f ∈ reverseModule.functions,
      Satisfies noCalls f (reversalContract codec p h head xs ns) := by
  intro f hf
  rw [reverseModule_functions, List.mem_singleton] at hf
  subst hf
  exact Zjson.Lowering.Reverse.reverse_satisfies codec p h head xs ns

/-! ## Axiom report -/

#print axioms reverseModule
#print axioms reverseModule_decls
#print axioms reverseModule_functions
#print axioms reverseModule_satisfies

end Zjson.Artifact.Pointer
