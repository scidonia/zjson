/-
# ReleaseFast safety: allocation provenance and the abort channel

Under `AdapterPre` the staging allocation fits `size_t` and the adapter
capacity guard holds; the staged domain never returns `.aborted`; a failed
push is exactly the `count = capacity` sink abort, and it leaves the read
surface framed; and a writer push from an empty staged tape preserves the
writer's `TapeRep` at the staged capacity, reusing `PushRecPre` rather than the
writer body.

Anchors: `Zjson/ReleaseFast/Staging/Run.lean:149,234,268`
(`allocPasses`, `sizeMax64_capBound`, `stageBytes_le`),
`Zjson/ParserProof/ReferenceFull/AbortFree.lean:567` (`abort_free`),
`Zjson/ParserProof/ModelFull/Safety.lean:172,184`
(`pushWord_fail_full`, `abort_branch_guarded`),
`Zjson/ParserProof/Consume/WriterProjection.lean:57` (`pushRec_consume`).
-/
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ParserProof.ReferenceFull.AbortFree
import Zjson.ParserProof.ModelFull.Safety
import Zjson.ParserProof.Consume.WriterProjection
import Zjson.Writer.PushRecSource
import Zjson.JsonSurface.Writer.Fixture

set_option autoImplicit false

namespace Zjson.ReleaseFast.Safety

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Core
open Zjson.Semantics.Model
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ModelFull.Safety
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Consume
open Zjson.Writer
open Zjson.JsonSurface.Writer
open Zjson.JsonSurface.DenoteExt (EEnv EConfig ESteps toEStmt)
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin

theorem staged_allocPasses {a : AdapterInput} (h : AdapterPre a) : allocPasses a := by
  unfold allocPasses
  exact Nat.le_trans (stageBytes_le (adapterPre_inputBound h)) (by decide)

theorem staged_capGuardPasses {a : AdapterInput} (h : AdapterPre a) : capGuardPasses a := by
  unfold capGuardPasses
  have hb : a.n ≤ 1073741823 := by
    simpa [inputBound_eq] using adapterPre_inputBound h
  show a.cap ≤ (sizeMax64 - 16) / 8
  rw [show a.cap = a.n from rfl, sizeMax64_capBound]
  omega

theorem staged_abort_free {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) (cfg : WalkConfig) :
    (walkFull (stagedEntryInput cfg st) (stagedState st)).res ≠ .aborted := by
  intro hab
  have hp := staged_scoredPre cfg hpre h
  have hcov := scoredPre_covered hp
  have heq : walkFull (stagedEntryInput cfg st) (stagedState st) =
      walkFull ⟨cfgCovered, stagedBase st⟩ (stagedState st) := rfl
  rw [heq] at hab
  exact abort_free hcov hab

theorem sink_abort_channel {s : PhaseState} {w k refuseOff errOff : Nat}
    (h : (pushWord s w).2 = false) :
    (abortOut s k refuseOff errOff).res = .aborted ∧
    (abortOut s k refuseOff errOff).state.error = some ⟨.aborted, .sinkAbort, errOff⟩ ∧
    s.capacity ≤ s.count ∧
    Frame s (abortOut s k refuseOff errOff).state := by
  refine ⟨rfl, rfl, (pushWord_fail_full s w h).1, ?_⟩
  simp [Frame, abortOut]

theorem staged_writer_push {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k : Nat} {st : Staged} {s' : PhaseState}
    (hpre : PushRecPre env h rec cnt tag start stop k st.capacity [])
    (hrep : TapeRep h rec (stagedState st))
    (hpush : TapePush (stagedState st) s' tag start stop) :
    ∃ (n : Nat) (h' : Heap),
      ESteps n (EConfig.initial env h (toEStmt pushRecBody)) ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k [] ∧ TapeRep h' rec s' := by
  exact pushRec_consume hpre hrep (by rfl) hpush

/-! ## Witness fixtures -/

/-- The writer's fixture heap with the count cell at allocation `1` replaced by
a zeroed, initialized `u64` (the empty-prefix count cell). -/
def r4WriterHeap : Heap :=
  Heap.setAlloc writerHeap 1 ⟨8, fun _ => 0, fun _ => true⟩

theorem r4WriterPre :
    PushRecPre (pushRecEnv writerRecDesc writerCountDesc 2 10 11)
      r4WriterHeap writerRecDesc writerCountDesc 2 10 11 0 4 [] := by
  refine
    { recVal := rfl
      cntVal := rfl
      tagVal := rfl
      startVal := rfl
      stopVal := rfl
      recElem := rfl
      recMany := rfl
      recWritable := rfl
      cntElem := rfl
      cntSingle := rfl
      cntWritable := rfl
      recAligned := by decide
      cntAligned := by decide
      countValue := rfl
      countWritable := rfl
      roomBound := by unfold room; decide
      tapeExtent := ⟨writerTape, by rfl, by decide⟩
      «prefix» := by
        intro i hi
        have hi' : i < 0 := hi
        exact absurd hi' (Nat.not_lt_zero i)
      prefixLen := rfl
      slotDisjointCount := by unfold ElemDisjoint; left; decide
      prefixDisjointCount := by unfold PrefixDisjoint; left; decide
      castDefined := by decide
      incrementDefined := by decide
      tagFits := by decide
      startFits := by decide
      stopFits := by decide }

/-- The staged state the writer push runs against: capacity `4`, empty tape and
count `0` by construction of `stagedState`. -/
def r4Staged : Staged :=
  { n := 0, doc := [], win := [], ep := [], xp := [], nxp := 0,
    asciiOk := false, noncharHi := false, anyHi := false, capacity := 4,
    depthLimit := Limits.default.maxDepth }

/-- Witness: the empty staged tape is linked to the zeroed writer tape. -/
theorem r4Staged_tapeRep :
    TapeRep r4WriterHeap writerRecDesc (stagedState r4Staged) :=
  ⟨by
    intro i hi
    have hlen : (stagedState r4Staged).tape.length = 0 := rfl
    omega, rfl⟩

/-- The post-state of one record pushed onto the empty staged tape. -/
def r4StagedPush : PhaseState :=
  { stagedState r4Staged with tape := [packedWord 2 10 11], count := 1 }

/-- Witness: one record push from the empty staged tape. -/
theorem r4Staged_push :
    TapePush (stagedState r4Staged) r4StagedPush 2 10 11 :=
  ⟨rfl, rfl⟩

end Zjson.ReleaseFast.Safety
