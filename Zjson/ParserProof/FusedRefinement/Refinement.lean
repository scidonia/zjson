/-
# The source-refinement relation

A bounded interface between Z0 `Program`/`ExternOracle` execution and the M1
input-buffer and memory-safety contract.  The relation is a definition; it is
not instantiated for the shipped parser.
-/
import Zjson.ParserProof.FusedRefinement.Inventory
import Zjson.ParserProof.FusedRefinement.Assumptions
import Zjson.ParserProof.FusedRefinement.MemorySafety
import Zjson.Theory.ZigSubset.Contract
import Zjson.ParserProof.ModelFused.Entry

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open Classical
open LeanLLVM.JSON
open Zjson.ParserProof.ModelFused
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

inductive InternalFailure where
  | noMemory
  | pythonError
  | badTape
deriving Repr, DecidableEq

inductive SourceVerdict where
  | accepted (v : Value)
  | refused (r : ModelFused.Refusal)
  | depthExceeded (offset : Nat)
  | internal (f : InternalFailure)
deriving Repr

namespace SourceVerdict
def toDocument? : SourceVerdict → Option ModelFused.Outcome
  | .accepted v => some (.ok v)
  | .refused r => some (.invalid r)
  | .depthExceeded o => some (.depthExceeded o)
  | .internal _ => none

def kind : SourceVerdict → RunOutcomeKind
  | .accepted _ => .accepted
  | .refused _ => .refused
  | .depthExceeded _ => .depthExceeded
  | .internal .noMemory => .noMemory
  | .internal .pythonError => .pythonError
  | .internal .badTape => .badTape
end SourceVerdict

structure SourceObservation where
  verdict : SourceVerdict
  finalMem : Mem
  events : List BoundaryEvent
  initialError : Bool
  finalError : Bool

def Z0InitialState (m : Mem) : State :=
  { env := [], heap := m.toHeap, defers := [], nextAlloc := m.nextId }

def RunCompletes : RunRes → Prop
  | .ok _ _ => True
  | .err _ _ => True
  | .fault _ => False
  | .exhausted => False


def HeapImage (r : RunRes) (m : Mem) : Prop :=
  match r with
  | .ok _ st => st.heap = m.toHeap
  | .err _ st => st.heap = m.toHeap
  | .fault _ => False
  | .exhausted => False

structure FusedSourceModel where
  admits : DocPtr → Mem → Bytes → List Val → Prop
  observes : DocPtr → Mem → Bytes → RunRes → SourceObservation → Prop
  valueOf : Val → Option Value
  refusalOf : Nat → Option ModelFused.Refusal
  depthOf : Nat → Option Nat
  internalOf : Nat → Option InternalFailure
  boundary : BoundaryAssumptions

namespace FusedSourceModel
def verdictMatches (model : FusedSourceModel) (r : RunRes) (v : SourceVerdict) : Prop :=
  match v, r with
  | .accepted j, .ok z _ => model.valueOf z = some j
  | .refused ref, .err e _ => model.refusalOf e = some ref
  | .depthExceeded o, .err e _ => model.depthOf e = some o
  | .internal f, .err e _ => model.internalOf e = some f
  | _, _ => False
end FusedSourceModel

def VerdictMatchesRun (model : FusedSourceModel) (r : RunRes)
    (v : SourceVerdict) : Prop :=
  model.verdictMatches r v

def DocumentAgreement (bs : Bytes) (v : SourceVerdict) : Prop :=
  match v.toDocument? with
  | some out => out = ModelFused.entry bs
  | none => True

/-- The observed completion of a Z0 run: either the run completed and the
model accepted the observation, or it did not. -/
inductive Z0RunResult where
  | done (r : RunRes) (obs : SourceObservation)
  | notDone

/-- A completion-indexed source run.  The observation is an explicit index, so
the relation only speaks about the observation that was actually produced. -/
noncomputable def Z0RunFrom (p : Program) (o : ExternOracle) (m : Mem)
    (fuel : Nat) (args : List Val) (model : FusedSourceModel) (d : DocPtr)
    (bs : Bytes) {obs : SourceObservation} : Z0RunResult :=
  let r := call p o fuel p.entry args (Z0InitialState m)
  if h : RunCompletes r ∧ model.observes d m bs r obs then
    .done r obs
  else .notDone

/-- Extracts the components of a `.done` run. This is an eliminator for the
completion-indexed relation; the consequence lemmas project directly from
`RefinesSource` and do not need it. -/
theorem Z0RunFrom_done
    {p : Program} {o : ExternOracle} {m : Mem} {fuel : Nat}
    {args : List Val} {model : FusedSourceModel} {d : DocPtr}
    {bs : Bytes} {obs : SourceObservation} {r : RunRes}
    (h : Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs) :
    call p o fuel p.entry args (Z0InitialState m) = r ∧
      RunCompletes r ∧ model.observes d m bs r obs := by
  unfold Z0RunFrom at h
  dsimp only at h
  split at h
  · rename_i hcond
    injection h with hcall hobs
    subst hcall
    exact ⟨rfl, hcond.1, hcond.2⟩
  · cases h

def FuelAdequate (p : Program) (o : ExternOracle)
    (model : FusedSourceModel) : Prop :=
  ∀ (d : DocPtr) (m : Mem) (bs : Bytes) (args : List Val),
    model.admits d m bs args →
    ∃ (fuel : Nat) (r : RunRes) (obs : SourceObservation),
      Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs

/-- The source refines the model for every observation the run actually
produces, and some completing fuel exists for each admitted input. -/
def RefinesSource (p : Program) (o : ExternOracle)
    (model : FusedSourceModel) : Prop :=
  (∀ (d : DocPtr) (m : Mem) (bs : Bytes) (fuel : Nat) (args : List Val)
      (r : RunRes) (obs : SourceObservation),
      model.admits d m bs args →
      Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs →
      model.observes d m bs r obs ∧
      RunCompletes r ∧
      model.verdictMatches r obs.verdict ∧
      DocumentAgreement bs obs.verdict ∧
      HeapImage r obs.finalMem ∧
      obs.initialError = false ∧
      MemorySafety model.boundary d m obs.finalMem bs obs.events
        obs.verdict.kind obs.initialError obs.finalError) ∧
  FuelAdequate p o model

/-- The all-fuel relation is retained solely as the target of the fuel-zero
wall theorem. -/
def RefinesSourceAllFuel (p : Program) (o : ExternOracle)
    (model : FusedSourceModel) : Prop :=
  (∀ (d : DocPtr) (m : Mem) (bs : Bytes) (fuel : Nat) (args : List Val)
      (r : RunRes) (obs : SourceObservation),
      model.admits d m bs args →
      Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs →
      model.observes d m bs r obs ∧ RunCompletes r ∧
      model.verdictMatches r obs.verdict ∧
      DocumentAgreement bs obs.verdict ∧
      HeapImage r obs.finalMem ∧ obs.initialError = false ∧
      MemorySafety model.boundary d m obs.finalMem bs obs.events
        obs.verdict.kind obs.initialError obs.finalError) ∧
  (∀ (d : DocPtr) (m : Mem) (bs : Bytes) (fuel : Nat) (args : List Val),
      model.admits d m bs args →
      ∃ (r : RunRes) (obs : SourceObservation),
        Z0RunFrom p o m fuel args model d bs (obs := obs) = .done r obs)

end Zjson.ParserProof.FusedRefinement
