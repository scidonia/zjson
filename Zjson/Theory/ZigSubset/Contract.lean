/-
The source-level program interface and the refinement placeholder for Z3/Z7.

`Program.run` is the observable outcome of the entry function: a returned
value, a Zig error, a semantic fault, or fuel exhaustion. `Outcome.returns`
and `Outcome.erroredAs` are computable observations, so the example proofs and
`Refines` do not depend on a decision procedure for aggregate equality. The
final heap is available from `runRaw` when a consumer needs it.

`SourceModel`/`Refines` are the placeholder hand-off to Z3 (parser) and Z7
(encoder). A model admits an input domain `init`, a set of permitted returned
values `beh`, and a set of permitted Zig errors `refusals`. `Refines` requires
every admitted input's source execution to be non-exhausted and to land in one
of those sets. Z3/Z7 supply the model, the extern oracle, and the proof. No
theorem here claims that a shipped Zig parser, sink, DOM, builder, or encoder
refines a `SourceModel`; `Refines` is a definition, not an axiom. The concrete
realization in `Example.lean` is for the sanitized example only.
-/

import Zjson.Theory.ZigSubset.Semantics

namespace Zjson.Theory.ZigSubset

open Zjson.Semantics.Model

/-! ## Observable outcomes -/

/-- The observable outcome of a program run. The final heap is available from
`runRaw` if a consumer needs it. -/
inductive Outcome where
  | returned (v : Val)
  | errored (e : Nat)
  | faulted (f : SemFault)
  | exhausted
deriving Repr, BEq

namespace Outcome

/-- Whether the outcome returned `v`. -/
def returns (o : Outcome) (v : Val) : Bool :=
  match o with
  | .returned w => w == v
  | _ => false

/-- Whether the outcome ended in the Zig error `e`. -/
def erroredAs (o : Outcome) (e : Nat) : Bool :=
  match o with
  | .errored f => f == e
  | _ => false

end Outcome

namespace Program

/-- Run the entry function and discard the final heap. -/
def run (p : Program) (o : ExternOracle) (fuel : Nat) (args : List Val) : Outcome :=
  match runRaw p o fuel args with
  | .ok v _ => .returned v
  | .err e _ => .errored e
  | .fault f => .faulted f
  | .exhausted => .exhausted

/-- A program denotes a returned value and final heap when some fuel produces
them. This uses `runRaw` rather than the heap-free `run`, so a Z3/Z7 model can
observe parser input bytes and encoder output bytes. -/
def Denotes (p : Program) (o : ExternOracle) (args : List Val) (v : Val)
    (h : Heap) : Prop :=
  ∃ fuel st, runRaw p o fuel args = .ok v st ∧ st.heap = h

/-- A program denotes a Zig error and final heap when some fuel produces them. -/
def DenotesError (p : Program) (o : ExternOracle) (args : List Val) (e : Nat)
    (h : Heap) : Prop :=
  ∃ fuel st, runRaw p o fuel args = .err e st ∧ st.heap = h

end Program

/-! ## The refinement placeholder -/

/-- A semantic model of a source program's observable behavior: the admitted
input domain, the permitted returned values with their final heap, and the
permitted Zig errors with their final heap. -/
structure SourceModel where
  admits : List Val → Prop
  beh : List Val → Val → Heap → Prop
  refusals : List Val → Nat → Heap → Prop

/-- The refinement obligation Z3/Z7 instantiate: every admitted input's source
execution is non-exhausted and is either a permitted returned value or a
permitted Zig error. This is a definition. It is deliberately not instantiated
for any shipped Zig in Z0; `example_refines` realizes it only for the sanitized
example. -/
def Refines (p : Program) (o : ExternOracle) (m : SourceModel) : Prop :=
  ∀ args, m.admits args →
    (∃ v h, p.Denotes o args v h ∧ m.beh args v h) ∨
    (∃ e h, p.DenotesError o args e h ∧ m.refusals args e h)

/-! ## Well-formedness projections -/

/-- `Program.wf` exposes the comptime assertions. A well-formed program's
`@sizeOf`/`@offsetOf` checks all hold under its layout table. -/
theorem Program.wf_comptime {p : Program} (h : p.wf = true) :
    p.asserts.all (ComptimeAssertion.holds p.layout) = true := by
  unfold Program.wf at h
  simp_all only [Bool.and_eq_true]

/-- `Program.wf` exposes every function body's typing. -/
theorem Program.wf_bodies {p : Program} (h : p.wf = true) :
    p.funcs.all (Func.wf p) = true := by
  unfold Program.wf at h
  simp_all only [Bool.and_eq_true]

end Zjson.Theory.ZigSubset
