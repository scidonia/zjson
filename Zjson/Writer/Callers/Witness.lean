import Zjson.Writer.Callers.Contract
import Zjson.JsonSurface.Writer.Fixture

namespace Zjson.Writer.Callers

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.Writer
open Zjson.JsonSurface.DenoteExt (EEnv EConfig ESteps)

/-- S2's open-object fixture satisfies the shared caller state at
`tag = 2`, `start = 10`, `stop = 11`, one-word prefix, four-word tape. -/
theorem openObject_witness_state :
    CallerState writerLocals writerHeap writerRecDesc writerCountDesc
      TAG_OPEN_OBJECT 10 11 1 4 [0] :=
  let p := pushRecPre_witness
  { recVal := p.recVal
    cntVal := p.cntVal
    tagVal := p.tagVal
    startVal := p.startVal
    stopVal := p.stopVal
    recElem := p.recElem
    recMany := p.recMany
    recWritable := p.recWritable
    cntElem := p.cntElem
    cntSingle := p.cntSingle
    cntWritable := p.cntWritable
    recAligned := p.recAligned
    cntAligned := p.cntAligned
    countValue := p.countValue
    countWritable := p.countWritable
    tapeExtent := p.tapeExtent
    «prefix» := p.«prefix»
    prefixLen := p.prefixLen
    slotDisjointCount := p.slotDisjointCount
    prefixDisjointCount := p.prefixDisjointCount
    castDefined := p.castDefined
    incrementDefined := p.incrementDefined }

/-- Non-vacuity: the opening-object caller obligations hold at S2's fixture,
and the writer then reports count `2` and the packed open-object word. -/
theorem openObject_witness :
    ∃ (h' : Heap) (nsteps : Nat),
      PushRecPost writerHeap h' writerRecDesc writerCountDesc
        TAG_OPEN_OBJECT 10 11 1 [0] ∧
      Ptr.read? writerCountDesc h' 0 = .ok 2 ∧
      Ptr.read? writerRecDesc h' 1 = .ok (packedWord TAG_OPEN_OBJECT 10 11) := by
  obtain ⟨nsteps, h', _, hpost⟩ :=
    openObject_contract openObject_witness_state (n := 11)
      (by decide) (by decide) room_fixture
  exact ⟨h', nsteps, hpost, post_count hpost, post_slot hpost rfl⟩

/-- The object-loop fixture's caller environment: S2's tape and count
descriptors with the close-object kind and the `walk.zig:511` span. -/
def closeObjectLocals : EEnv :=
  pushRecEnv writerRecDesc writerCountDesc TAG_CLOSE_OBJECT 40 41

/-- The object-loop fixture satisfies the shared caller state at
`tag = 3`, `start = 40`, `stop = 41`, one-word prefix, four-word tape. -/
theorem objectLoop_witness_state :
    CallerState closeObjectLocals writerHeap writerRecDesc writerCountDesc
      TAG_CLOSE_OBJECT 40 41 1 4 [0] :=
  let p := pushRecPre_witness
  { recVal := rfl
    cntVal := rfl
    tagVal := rfl
    startVal := rfl
    stopVal := rfl
    recElem := p.recElem
    recMany := p.recMany
    recWritable := p.recWritable
    cntElem := p.cntElem
    cntSingle := p.cntSingle
    cntWritable := p.cntWritable
    recAligned := p.recAligned
    cntAligned := p.cntAligned
    countValue := p.countValue
    countWritable := p.countWritable
    tapeExtent := p.tapeExtent
    «prefix» := p.«prefix»
    prefixLen := p.prefixLen
    slotDisjointCount := p.slotDisjointCount
    prefixDisjointCount := p.prefixDisjointCount
    castDefined := p.castDefined
    incrementDefined := p.incrementDefined }

/-- Non-vacuity: the object-loop caller obligations hold at the close-object
fixture, and the writer then reports count `2` and the packed close-object
word. -/
theorem objectLoop_witness :
    ∃ (h' : Heap) (nsteps : Nat),
      PushRecPost writerHeap h' writerRecDesc writerCountDesc
        TAG_CLOSE_OBJECT 40 41 1 [0] ∧
      Ptr.read? writerCountDesc h' 0 = .ok 2 ∧
      Ptr.read? writerRecDesc h' 1 = .ok (packedWord TAG_CLOSE_OBJECT 40 41) := by
  obtain ⟨nsteps, h', _, hpost⟩ :=
    objectLoop_contract objectLoop_witness_state (n := 41)
      (Or.inl rfl) (by decide) (by decide) room_fixture
  exact ⟨h', nsteps, hpost, post_count hpost, post_slot hpost rfl⟩

/-- The caller state is inhabited, so the site statements are not vacuous. -/
example : CallerState writerLocals writerHeap writerRecDesc writerCountDesc
    TAG_OPEN_OBJECT 10 11 1 4 [0] :=
  openObject_witness_state

/-- A concrete instance of the object-loop derived bounds. -/
example : TAG_CLOSE_OBJECT < 2 ^ 4 ∧ 40 < 2 ^ 30 ∧ 41 < 2 ^ 30 ∧
    40 < 41 ∧ 41 ≤ 41 :=
  objectLoop_bounds (Or.inl rfl) (by decide) (by decide)

/-- The fixture slot word is the numeral S1's harness recorded. -/
example : packedWord TAG_OPEN_OBJECT 10 11 = 188978561186 := by
  simpa [TAG_OPEN_OBJECT] using packedWord_fixture

#print axioms callerState_pre
#print axioms openObject_bounds
#print axioms objectLoop_bounds
#print axioms run_post
#print axioms post_count
#print axioms post_slot
#print axioms post_prefix
#print axioms post_frame
#print axioms openObject_contract
#print axioms objectLoop_contract
#print axioms openObject_witness_state
#print axioms openObject_witness
#print axioms objectLoop_witness_state
#print axioms objectLoop_witness

end Zjson.Writer.Callers
