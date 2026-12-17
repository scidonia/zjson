/-
`packNonzero` as a first-class `SourceContract`.

This is the worked source kernel presented through the contract layer rather
than as a raw `SourceTotalCorrect` call: the contract carries the side
condition, canonical start state, result assertion and frame, and the theorem
proves its `SourceTriple`.
-/
import Zjson.Theory.Source.Contract
import Zjson.Theory.Source.PackNonzero

namespace Zjson.Theory.Source

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-- The worked `packNonzero` contract: the parameter side condition, canonical
start state, result assertion, and retained frame. -/
def packNonzeroContract
    (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (R : AllocId → Alloc → Prop) : SourceContract where
  pre := fun l h =>
    PackPre srcId dstId srcLen dstLen ∧
      l = kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen) ∧
      h = heapAt srcId dstId srcLen dstLen f g di 0 0 base
  post := fun v h => PackPost srcId dstId srcLen dstLen f g di base v h
  frame := R

/-- `packNonzero` satisfies its first-class contract as a core triple. -/
theorem packNonzero_triple
    (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (R : AllocId → Alloc → Prop)
    (hR : ∀ (id : AllocId) (a : Alloc), R id a → id ≠ dstId) :
    SourceTriple (packNonzeroContract srcId dstId srcLen dstLen f g di base R)
      packNonzeroBody := by
  intro l h hpre
  obtain ⟨hpack, hl, hh⟩ := hpre
  subst l
  subst h
  exact (packNonzero_correct srcId dstId srcLen dstLen f g di base R hpack hR)
    ⟨rfl, rfl⟩

/-- The same result through `SourceContract.Satisfied`, reached by the
`SourceTriple -> SourceTotalCorrect` bridge. -/
theorem packNonzero_satisfied
    (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (R : AllocId → Alloc → Prop)
    (hR : ∀ (id : AllocId) (a : Alloc), R id a → id ≠ dstId) :
    (packNonzeroContract srcId dstId srcLen dstLen f g di base R).Satisfied
      ⟨kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen),
       heapAt srcId dstId srcLen dstLen f g di 0 0 base,
       .run packNonzeroBody, []⟩ :=
  sourceTotalCorrect_of_sourceTriple
    (packNonzero_triple srcId dstId srcLen dstLen f g di base R hR)
    (kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen))
    (heapAt srcId dstId srcLen dstLen f g di 0 0 base)

#check packNonzeroContract
#check packNonzero_triple
#check packNonzero_satisfied
#print axioms packNonzero_triple
#print axioms packNonzero_satisfied

end Zjson.Theory.Source
