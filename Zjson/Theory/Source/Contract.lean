/-
First-class source contracts over the core statement machine.

`SourceContract` packages the precondition, result assertion and retained
allocation frame that `SourceTotalCorrect` consumes. `SourceTriple` is the
corresponding total-correctness triple for a core statement at the empty
continuation. The bridge below turns a proved triple into the interface's
`SourceTotalCorrect`, so callers state and compose contracts without
reconstructing the semantic predicate by hand.

This is a thin contract layer, not a second copy of the surface `STriple`
machine. It uses the existing core `Stmt`/`Config`/`Steps` semantics.
-/
import Zjson.Theory.Source.Basic

namespace Zjson.Theory.Source

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-- A first-class source contract: precondition, result assertion, and the
allocation frame that must survive the statement. -/
structure SourceContract where
  pre : StateAssertion
  post : ResultAssertion
  frame : AllocId → Alloc → Prop

/-- A total-correctness triple for a core statement, starting from any local
environment and heap satisfying the contract's precondition with an empty
continuation. -/
def SourceTriple (K : SourceContract) (s : Stmt) : Prop :=
  ∀ l h, K.pre l h →
    ∃ v h', TerminatesTo ⟨l, h, .run s, []⟩ v h' ∧
      K.post v h' ∧ FramePreserved h h' K.frame

/-- The contract's semantic satisfaction at a configuration. This is the
`SourceTotalCorrect` interface with the contract fields substituted. -/
def SourceContract.Satisfied (K : SourceContract) (c : Config) : Prop :=
  SourceTotalCorrect c K.pre K.post K.frame

/-- A proved core triple is exactly the total-correctness statement at its
initial statement configuration. -/
theorem sourceTotalCorrect_of_sourceTriple {K : SourceContract} {s : Stmt}
    (h : SourceTriple K s) (l : Env) (h0 : Heap) :
    SourceTotalCorrect ⟨l, h0, .run s, []⟩ K.pre K.post K.frame :=
  h l h0

/-- The same bridge stated as contract satisfaction. -/
theorem satisfied_of_sourceTriple {K : SourceContract} {s : Stmt}
    (h : SourceTriple K s) (l : Env) (h0 : Heap) :
    K.Satisfied ⟨l, h0, .run s, []⟩ :=
  sourceTotalCorrect_of_sourceTriple h l h0

/-- Conversely, a total-correctness proof at every initial state is a core
triple. This gives the contract interface an exact inverse. -/
theorem sourceTriple_of_sourceTotalCorrect {K : SourceContract} {s : Stmt}
    (h : ∀ l h0, SourceTotalCorrect ⟨l, h0, .run s, []⟩ K.pre K.post K.frame) :
    SourceTriple K s :=
  fun l h0 => h l h0

/-- The triple and the total-correctness statement are definitionally the same
obligation at the empty continuation. -/
theorem sourceTriple_iff_sourceTotalCorrect {K : SourceContract} {s : Stmt} :
    SourceTriple K s ↔
      ∀ l h, SourceTotalCorrect ⟨l, h, .run s, []⟩ K.pre K.post K.frame :=
  ⟨fun h l h0 => sourceTotalCorrect_of_sourceTriple h l h0,
   sourceTriple_of_sourceTotalCorrect⟩

/- Checks: the bridge and the contract surface are exported. -/
#check SourceContract
#check SourceTriple
#check SourceContract.Satisfied
#check sourceTotalCorrect_of_sourceTriple
#check satisfied_of_sourceTriple
#check sourceTriple_of_sourceTotalCorrect
#check sourceTriple_iff_sourceTotalCorrect
#print axioms sourceTotalCorrect_of_sourceTriple
#print axioms satisfied_of_sourceTriple
#print axioms sourceTriple_of_sourceTotalCorrect
#print axioms sourceTriple_iff_sourceTotalCorrect

end Zjson.Theory.Source
